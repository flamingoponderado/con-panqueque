import ConPanqueque.Lift.Checker.TabStart
import ConPanqueque.Lift.Checker.ClsLater

/-!
# the engine's invariant when a region is kept

Between two declarations the front end adds nodes, levels and constants and does not touch the words of the engine. **`epre_later`**: the invariant holds in the larger state. The ids
of the nodes are handed out in order, so the translation `I` is the same.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW pair pair_lo pair_inj MemoFlat Fld ld32_congr)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State VRec FRec NEnt)

variable {σ : Type}

/-- The state `fs'` has more nodes, levels and constants than `fs`; the rest is the same. -/
structure More (fs fs' : State) : Prop where
  vals : fs'.vals = fs.vals
  frames : fs'.frames = fs.frames
  c : fs'.c = fs.c
  atoms : fs.atoms.Ext fs'.atoms
  nodes : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → fs'.nodes[n]? = some e
  ct : ∀ c, (fs.ct c).kind ≠ 0 ∨ (fs.ct c).tbl ≠ none → fs'.ct c = fs.ct c
  nat : fs.cfg.natLit = true → fs'.cfg.natLit = true

theorem More.later {fs fs' : State} (h : More fs fs') : Later fs fs' where
  atoms := h.atoms
  vals i r q := by rw [h.vals]; exact q
  frames i r q := by rw [h.frames]; exact q
  wcc k r q := by rw [h.c]; exact q
  w k r q := by rw [h.c]; exact q
  nodes := h.nodes
  ct := h.ct
  nat := h.nat

/-- `fs'` with the constants of `fs`. -/
def oldCt (fs fs' : State) : State := { fs' with ct := fs.ct, cfg := fs.cfg }

theorem More.le {fs fs' : State} (h : More fs fs') : fs.Le (oldCt fs fs') where
  atoms := h.atoms
  nodes := h.nodes
  vals := h.later.vals
  frames := h.later.frames
  ct := rfl
  cfg := rfl
  wcc := h.later.wcc
  w := h.later.w

theorem More.nle {fs fs' : State} (h : More fs fs') : fs.nodes.size ≤ fs'.nodes.size := by
  refine Nat.le_of_not_lt fun q => ?_
  have q1 := h.nodes _ _ (Array.getElem?_eq_getElem q)
  exact absurd (Array.getElem?_eq_some_iff.mp q1).1 (Nat.lt_irrefl _)

/-- The type column without the nodes from `nn` on. -/
def Gh.cut (g : Gh) (nn : Nat) : Gh := { g with ty := fun f n => if n < nn then g.ty f n else 0 }

/-! ### The machine -/

theorem Rng.more {nv nf nn nn' : Nat} {r : VRec} (h : Rng nv nf nn r) (hn : nn ≤ nn') : Rng nv nf nn' r := by
  cases r <;> simp only [Rng] at h ⊢ <;> first | exact h | exact ⟨Nat.lt_of_lt_of_le h.1 hn, h.2⟩

section
variable {C : Ctx} {A : W → Prop} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array NM.L2.FCell} {nn nn' nf nv : Nat} {fs fs' : State} {ty : Gh}

theorem IdOK.more (h : IdOK I nv nf nn) (h1 : ∀ n, n < nn' → (I.N n).toNat < 2 ^ 32) (h2 : ∀ n n', n < nn' → n' < nn' → I.N n = I.N n' → n = n') : IdOK I nv nf nn' :=
  { h with N_lt := h1, N_inj := h2 }

theorem VFlat.more {vals : Array VRec} (h : VFlat I S nf nn vals) (hn : nn ≤ nn') (hi : IdOK I vals.size nf nn') : VFlat I S nf nn' vals :=
  { h with
    ids := hi
    rng := fun v r h0 hv => Rng.more (h.rng v r h0 hv) hn
    tys := fun n f h0 => ⟨(h.tys n f h0).1, ⟨Nat.lt_of_lt_of_le (h.tys n f h0).2.1.1 hn, (h.tys n f h0).2.1.2⟩, (h.tys n f h0).2.2⟩ }

/-- **The entry memo has nothing of the new nodes.** -/
theorem MemoFlat.more {ev : List ((Nat × Nat) × Nat)} {t : Nat → Nat → W} (h : MemoFlat C A I nf nn m ev t) (hn : nn ≤ nn') (hi : IdOK I nv nf nn') (h0 : ∀ n, n < nn' → I.N n ≠ 0)
    (he : ∀ p ∈ ev, p.1.2 < nn) : MemoFlat C A I nf nn' m ev fun f n => if n < nn then t f n else 0 := by
  obtain ⟨g, hg, hcov, hc⟩ := h
  refine ⟨g, hg, fun o k ho hk => ?_, fun f hf => ?_⟩
  · obtain ⟨f, n, a, b, c⟩ := hcov o k ho hk; exact ⟨f, n, a, Nat.lt_of_lt_of_le b hn, c⟩
  obtain ⟨mn, me, mt, c⟩ := hc f hf
  -- the table has no entry at a new node
  have hz : ∀ o n, n < nn' → ¬ n < nn → Fld o → g o (pair (I.F f) (I.N n)) = 0 := fun o n h1 h2 ho => Decidable.byContradiction fun hne => by
    obtain ⟨f1, n1, a, b, e⟩ := hcov o _ ho hne
    obtain ⟨-, e2⟩ := pair_inj (hi.F_lt f hf) (hi.N_lt n h1) (hi.F_lt f1 a) (hi.N_lt n1 (Nat.lt_of_lt_of_le b hn)) e
    exact h2 (hi.N_inj n n1 h1 (Nat.lt_of_lt_of_le b hn) e2 ▸ b)
  have hl : ∀ mv o n, n < nn' → ¬ n < nn → Fld o → Memo.look g mn mv o (pair (I.F f) (I.N n)) = 0 := fun mv o n h1 h2 ho => by
    have hne : mn ≠ I.N n := fun e => by
      rcases c.own with q | ⟨n1, b, q⟩
      · exact h0 n h1 (e.symm.trans q)
      · exact h2 (hi.N_inj n n1 h1 (Nat.lt_of_lt_of_le b hn) (e.symm.trans q) ▸ b)
    unfold Memo.look
    rw [pair_lo (hi.F_lt f hf) (hi.N_lt n h1), ite_eq_right hne]
    split
    · rfl
    · exact hz o n h1 h2 ho
  refine ⟨mn, me, mt, { c with
    emp := fun e => ⟨(c.emp e).1, (c.emp e).2.1, fun o n h1 ho => ?_⟩
    hev := fun n h1 => ?_
    hty := fun n h1 => ?_
    own := c.own.imp id fun ⟨n, a, b⟩ => ⟨n, Nat.lt_of_lt_of_le a hn, b⟩ }⟩
  · by_cases q : n < nn
    · exact (c.emp e).2.2 o n q ho
    · exact hz o n h1 q ho
  · by_cases q : n < nn
    · exact c.hev n q
    · rw [hl _ _ n h1 q (.inl rfl)]
      cases e : NM.assoc (f, n) ev with
      | none => rfl
      | some v => exact absurd (he _ (assoc_in e)) q
  · by_cases q : n < nn
    · dsimp only; rw [ite_eq_left q]; exact c.hty n q
    · dsimp only; rw [hl _ _ n h1 q (.inr rfl), ite_eq_right q]

/-- The words of the machine are the same. -/
theorem Mach.quiet {m' : W → W} (h : Mach C m I S F cells nn fs ty) (hm : ∀ a, AreaS a → m' a = m a) (hc : ∀ a, AreaFC a → m' a = m a) : Mach C m' I S F cells nn fs ty := by
  have r := IdExt.refl I fs
  have mV : ∀ a, AreaV S a → m' a = m a := fun a ha => hm a (.inl (h.inV a ha))
  have mF : ∀ a, AreaF F a → m' a = m a := fun a ha => hm a (.inr (.inl (h.inF a ha)))
  have mL : ∀ a : W, 2 ^ 32 ≤ a.toNat → a.toNat < 12884901888 → m' a = m a := fun a a1 a2 => mV a (.inl ⟨a1, a2⟩)
  exact { h with
    st := { h.st with val := h.st.val.frame mV, fra := h.st.fra.frame mF }
    memo := h.memo.frame (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun a ha => hm a (.inr (.inr ha))) fun f hf o ho => by
      have q := h.st.cell_in hf ho
      exact ld32_congr (h.cells.al f hf o ho) (mF _ q.2)
    org := h.org.frame r rfl (Nat.le_refl _) rfl fun v h0 h1 => by
      obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
      exact mL _ (by omega) (by omega)
    col := h.col.frame h.st (fun _ _ => rfl) fun a ha => by
      rcases ha with ha | ha
      · exact mL a (by omega) (by omega)
      · exact mV a (.inr (.inr (.inr (.inl ha))))
    pool := h.pool.frame h.st.val.sp1 fun a a1 a2 => mL a (by omega) (by omega)
    dep := h.dep.frame h.st r rfl rfl fun a ha => by
      rcases ha with ha | ⟨f, hf, rfl⟩ | ha
      · exact mL a (by omega) (by omega)
      · obtain ⟨e1, -, -⟩ := h.st.fw_al hf
        obtain ⟨-, i1, i2, -⟩ := h.st.fr_id hf
        have n1 := h.st.fra.n1
        exact mF _ (.inl (by omega))
      · exact hc a ha }

/-- **The machine with more nodes.** -/
theorem Mach.more (h : Mach C m I S F cells nn fs ty) (hM : More fs fs') (hn : nn ≤ nn') (h0 : ∀ n, n < nn' → I.N n ≠ 0)
    (h1 : ∀ n, n < nn' → (I.N n).toNat < 2 ^ 32) (h2 : ∀ n n', n < nn' → n' < nn' → I.N n = I.N n' → n = n') (he : ∀ p ∈ fs.c.ev, p.1.2 < nn) :
    Mach C m I S F cells nn' fs' (ty.cut nn) := by
  have hi := IdOK.more h.st.vf.ids h1 h2
  have hd := h.dep.frame h.st (.refl _ _) hM.vals hM.frames fun _ _ => rfl
  have ho := h.org.frame (fs' := fs') (.refl _ _) (by rw [hM.vals]) (by rw [hM.frames]; exact Nat.le_refl _) (by rw [hM.c]) fun _ _ _ => rfl
  exact {
    st := { h.st with
      vf := by rw [hM.vals, hM.frames]; exact VFlat.more h.st.vf hn hi
      ff := by rw [hM.vals, hM.frames]; exact h.st.ff }
    memo := by rw [hM.frames, hM.c]; exact MemoFlat.more h.memo hn hi h0 he
    inV := h.inV
    inF := h.inF
    evOK := by rw [hM.vals, hM.frames, hM.c]; exact h.evOK
    tyOK := fun f n q => by
      rw [hM.frames] at q
      show (if n < nn then ty.ty f n else 0) = 0
      rw [h.tyOK f n q]; split <;> rfl
    n0 := h0
    v0 := h.v0
    org := ho
    col := by rw [hM.vals]; exact ⟨h.col.rd, h.col.zero, h.col.lrd⟩
    pool := ⟨h.pool.le, h.pool.rd⟩
    dep := hd }
end

/-! ### The tables that name nodes -/

section
variable {C : Ctx} {ch : W} {g : Gh} {m : W → W} {I : IdMap} {fs fs' : State}

theorem KNode.more (h : More fs fs') {n : Nat} (hn : n < fs.nodes.size) : KNode fs' n ↔ KNode fs n := by
  have q := Array.getElem?_eq_getElem hn
  unfold KNode; rw [q, h.nodes n _ q]

theorem TyRep.more (h : TyRep C ch g m I fs) (hM : More fs fs') (hwf : fs.WF) : TyRep C ch (g.cut fs.nodes.size) m I fs' where
  vz v hv := h.vz v (by rw [← hM.vals]; exact hv)
  kok p hp := by
    rw [hM.c] at hp
    obtain ⟨h1, h2⟩ := h.kok p hp
    refine ⟨by unfold NM.L2.VOK at h1 ⊢; rw [hM.vals]; exact h1, ?_⟩
    obtain ⟨k, t⟩ := p
    cases k with
    | val v => unfold KeyOK NM.L2.VOK at h2 ⊢; rw [hM.vals]; exact h2
    | node n f =>
      obtain ⟨a, b, c⟩ := h2
      refine ⟨Nat.lt_of_lt_of_le a hM.nle, by rw [hM.frames]; exact b, c.imp (KNode.more hM a).mpr fun ⟨v, a, b⟩ => ⟨v, ?_, by rw [hM.vals]; exact b⟩⟩
      unfold NM.L2.VOK at a ⊢; rw [hM.vals]; exact a
  gok p hp := by
    rw [hM.c] at hp
    have h1 := h.gok p hp
    unfold NM.L2.VOK at h1 ⊢; rw [hM.vals]; exact h1
  plain v r v0 hv hr := by rw [hM.vals] at hv; rw [hM.c]; exact h.plain v r v0 hv hr
  thunk v n f hv hu hk := by
    rw [hM.vals] at hv hu
    rw [hM.c]
    obtain ⟨⟨e, h1, -⟩, -⟩ := hwf.rows v _ hv
    exact h.thunk v n f hv hu fun q => hk ((KNode.more hM (Array.getElem?_eq_some_iff.mp h1).1).mpr q)
  bind v n f hv := by rw [hM.vals] at hv; exact h.bind v n f hv
  tyi := by
    obtain ⟨F, f1, f2, f3⟩ := h.tyi
    rw [hM.c]
    refine ⟨F, f1, fun k hk => ?_, fun n f t hk ha => ?_⟩
    · obtain ⟨n, f, t, a, b, c⟩ := f2 k hk
      exact ⟨n, f, t, (KNode.more hM (h.kok _ (assoc_inT b)).2.1).mpr a, b, c⟩
    · exact f3 n f t ((KNode.more hM (h.kok _ (assoc_inT ha)).2.1).mp hk) ha
  gua := by rw [hM.c]; exact h.gua
  chp := h.chp

theorem EntOK.more (hM : More fs fs') {q : NM.L2.TKey × (NM.L2.T2 × NM.L2.Pend2)} (h : EntOK I fs q) : EntOK I fs' q := by
  obtain ⟨k, t, p⟩ := q
  have ha : AppK fs k → AppK fs' k := fun h => by
    cases k with
    | val v => obtain ⟨a, b, h⟩ := h; exact ⟨a, b, by rw [hM.vals]; exact h⟩
    | node n f => obtain ⟨a, b, c, h⟩ := h; exact ⟨a, b, c, nodeRow_le hM.le h⟩
  refine ⟨?_, ?_, ?_⟩
  · have hk := h.key
    cases k with
    | val v => unfold FkOK NM.L2.VOK at hk ⊢; rw [hM.vals]; exact hk
    | node n f => exact ⟨Nat.lt_of_lt_of_le hk.1 hM.nle, by rw [hM.frames]; exact hk.2⟩
  · have q := (h.ty.up (.refl I fs) hM.le).1
    cases t <;> exact q
  · have hp := h.pend
    cases p with
    | none => trivial
    | some p =>
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨h1, h2, fun x hx => ⟨(h3 x hx).1, by rw [hM.vals]; exact (h3 x hx).2⟩, ha h4⟩

theorem FyRep.more (h : FyRep C g m I fs []) (hM : More fs fs') (hN : ∀ n, n < fs'.nodes.size → (I.N n).toNat < 4026531840) : FyRep C (g.cut fs.nodes.size) m I fs' [] where
  vz v hv := h.vz v (by rw [← hM.vals]; exact hv)
  nz f n hf := by
    show (if n < fs.nodes.size then g.ty f n else 0) = 0
    rw [h.nz f n (by rw [← hM.frames]; exact hf)]; split <;> rfl
  kok q hq := by rw [hM.c] at hq; exact (h.kok q hq).more hM
  plain v r v0 hv hr := by rw [hM.vals] at hv; rw [hM.c]; exact h.plain v r v0 hv hr
  clos v r n f0 hv hr hc := by
    rw [hM.vals] at hv
    obtain ⟨f, p, ⟨e, fr, a, b, c⟩, h2, h3⟩ := h.clos v r n f0 hv hr hc
    exact ⟨f, p, ⟨e, fr, hM.nodes n e a, by rw [hM.frames]; exact b, by rw [hM.frames]; exact c⟩, by rw [hM.c]; exact h2, h3⟩
  node n f hn hf := by
    rw [hM.frames] at hf
    rw [hM.c]
    show (if n < fs.nodes.size then g.ty f n else 0) = _
    by_cases q : n < fs.nodes.size
    · rw [ite_eq_left q]; exact h.node n f q hf
    · rw [ite_eq_right q]
      cases a : NM.assoc (NM.L2.TKey.node n f) fs.c.t.tyf with
      | none => rfl
      | some p => exact absurd (h.kok _ (NM.assoc_mem a)).key.1 q
  org := by rw [hM.c]; exact h.org
  nhi := hN
end

/-! ### The words of the engine -/

/-- The words that the engine keeps between two declarations. -/
def EngA (a : W) : Prop :=
  AreaS a ∨ AreaC a ∨ AreaL a ∨ AreaK a ∨ FcOwn a ∨ TyOwn a ∨ PrOwn a ∨ FyOwn a ∨ ChOwn a ∨ SubOwn a ∨ a = GEP ∨ AreaMa a

section
variable {C : Ctx} {ops : NM.L2.AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {I : IdMap} {fs fs' : State} {nn : Nat} {m : W → W} {φ : HolFfiState σ}

/-- **The tables when a region is kept.** -/
theorem tb_later {hD : DomL C} {S S' : SPar} {Lp Lp' : Nat → Nat} {Rl Rl' : Nat → W} {slot : Nat → Nat → Nat} {cmp : NM.L2.LvlCmp} {ch : W} {g : Gh} {m' : W → W} {φ' : HolFfiState σ}
    (h : (tb (σ := σ) C hD S Lp Rl nn slot cmp ch []).J g m φ I fs) (hM : More fs fs') (hwf : fs.WF) (hm : ∀ a, EngA a → m' a = m a)
    (hS : Stat C S' Lp' Rl' fs'.nodes.size slot cmp m' φ' I fs') : (tb (σ := σ) C hD S' Lp' Rl' fs'.nodes.size slot cmp ch []).J (g.cut fs.nodes.size) m' φ' I fs' := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hma⟩, hpf⟩, hpr⟩, hfy⟩, hch⟩, hsub⟩, -⟩, -⟩, -⟩, -⟩, hcls⟩ := h
  have r := IdExt.refl I fs
  have l := State.Le.refl fs
  have hc : (oldCt fs fs').c = fs.c := hM.c
  have ty1 := (hty.keep hD (m' := m') (g' := g) r l rfl rfl rfl (fun _ => rfl) fun q hq => hm q (by unfold EngA; simp only [hq, true_or, or_true])).more hM hwf
  have pf1 : PfRep (g.cut fs.nodes.size) fs' := by
    have q := hpf.keep (g' := g.cut fs.nodes.size) hM.le (by rw [hc]) fun _ => rfl
    exact ⟨q.vz, q.v, q.rg⟩
  have pr1 : PrRep C m' I fs' := by
    have q := hpr.keep hD (m' := m') r hM.le (fun _ => by rw [hc]) fun q hq => hm q (by unfold EngA; simp only [hq, true_or, or_true])
    exact ⟨q.ok, q.map⟩
  have fy1 := (hfy.keep hD (m' := m') (g' := g) r l rfl rfl (fun _ => rfl) rfl fun q hq => hm q (by unfold EngA; simp only [hq, true_or, or_true])).more hM hS.nhi
  have ch1 : ChRep C m' I fs' := by
    have q := hch.keep hD (m' := m') r hM.le (by rw [hc]) fun q hq => hm q (by unfold EngA; simp only [hq, true_or, or_true])
    exact ⟨q.kok, q.map⟩
  have sub1 := hsub.frame hD (m' := m') fun q hq => hm q (by unfold EngA; simp only [hq, true_or, or_true])
  have ma1 : MSnap C g.pool.ms m' I fs' := hma.keep r hM.later fun q hq => hm q (by unfold EngA; simp only [hq, or_true])
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ty1, ma1⟩, pf1⟩, pr1⟩, fy1⟩, ch1⟩, sub1⟩, hS.leq⟩, hS.ct⟩, hS.cfg⟩, hS.more⟩, ⟨fun v hv => hcls.vz v (by rw [← hM.vals]; exact hv), fun v h0 hv => ?_, hS.cls, hS.ci, hS.ar⟩⟩
  rw [hM.vals] at hv
  rcases hcls.v v h0 hv with q | ⟨r, q1, q2⟩
  · exact .inl q
  · cases r with
    | none => exact .inl q1
    | some b => exact .inr ⟨some b, q1, q2.later hM.later⟩

/-- **The invariant when a region is kept**: the front end has written none of the engine's words. -/
theorem epre_later {L' : LvlSvc σ C ops X} {T : RestSvc σ L.A} {T' : RestSvc σ L'.A} {ty : Gh} {b b' : W} {s s' : St σ} (hG : Region.Dom C) (h : EPre L T fs.nodes.size ty b s I fs) (hM : More fs fs') (hwf : fs'.WF)
    (hm : ∀ a, EngA a → s'.mem a = s.mem a) (hNr : NodeRep C s'.mem I fs'.nodes.size fs'.nodes) (hN : ∀ n, n < fs'.nodes.size → (I.N n).toNat < 2 ^ 32)
    (hNi : ∀ n n', n < fs'.nodes.size → n' < fs'.nodes.size → I.N n = I.N n' → n = n') (hL : L'.Rep s'.mem fs'.atoms) (hE : EvC L' I fs'.nodes.size) (hb : TopOK b') (hS : s'.mem GSS = b')
    (hf : DropOk s'.ffi relName) (hJ : T'.J (ty.cut fs.nodes.size) s'.mem s'.ffi I fs') : EPre L' T' fs'.nodes.size (ty.cut fs.nodes.size) b' s' I fs' := by
  obtain ⟨⟨cells, hP, hFt⟩, hC, -⟩ := h
  have r := IdExt.refl I fs
  have mS : ∀ a, AreaS a → s'.mem a = s.mem a := fun a ha => hm a (.inl ha)
  have mFc : ∀ a, FcOwn a → s'.mem a = s.mem a := fun a ha => hm a (by unfold EngA; simp only [ha, true_or, or_true])
  have hv : fs.vals.size ≤ fs'.vals.size := by rw [hM.vals]; exact Nat.le_refl _
  obtain ⟨S, F, hMa⟩ := hP.evm.mach
  have n0 : ∀ n, n < fs'.nodes.size → I.N n ≠ 0 := fun n hn e => by
    have := hNr.lo n hn
    rw [e] at this; exact absurd this (by decide)
  have hMa1 : Mach C s'.mem I S F cells fs.nodes.size fs ty := hMa.quiet mS fun a ha => mFc a (.inl ha)
  have hc1 : Cols C ty s'.mem I fs := hC.keep r (State.Le.refl fs) (Nat.le_refl _) rfl
  have hc2 : Cols C ty s'.mem I (oldCt fs fs') := hc1.keep r hM.le hv (by show fs'.c.t = _; rw [hM.c])
  have hCok : fs'.COK := by
    have q : (oldCt fs fs').COK := hP.cok.mono hP.wf hM.le hM.c
    exact q.setCt fs'.ct fs'.cfg
  refine ⟨⟨cells, ⟨{
    mach := ⟨S, F, hMa1.more hM hM.nle n0 hN hNi fun p hp => ?_⟩
    far := hP.evm.far.frame (fun _ _ => rfl) hv fun a ha => mFc a (.inl ha)
    frc := hP.evm.frc.frame (fs' := fs') r ⟨hM.later.frames, hv⟩ fun a ha => hm a (.inr (.inl ha))
    nod := hNr
    lc := fun j hj => ?_
    kv := hP.evm.kv.frame r hv (by rw [hM.c]) fun a ha => hm a (by unfold EngA; rcases ha with ha | ha <;> simp only [ha, true_or, or_true])
    lvl := hL
    ss := hS
    hint := hf }, hE, hb, hwf, hCok⟩, hFt.frame hG hP.evm.far (fun _ _ => rfl) fun q hq => mFc q (.inr hq)⟩, ?_, hJ⟩
  · exact (hP.cok.ev p hp).2.1
  · have q := hP.evm.lc.frame (fs' := fs') r hv (by rw [hM.c]) (m' := s'.mem) (fun a ha => hm a (.inr (.inr (.inl ha)))) j hj
    exact ⟨q.1, fun i n v ha => have ⟨a1, a2, a3⟩ := q.2 i n v ha; ⟨a1, Nat.lt_of_lt_of_le a2 hM.nle, a3⟩⟩
  · exact ⟨hc2.zero, hc2.wcc, hc2.w, hc2.red, hc2.unf, hc2.rwcc, hc2.rw, hc2.rred, hc2.runf, hc2.fixC, hc2.fixW, hc2.dom, hc2.rdom, hc2.ldom, hc2.rlam⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.tb_later
#print axioms ConPanqueque.Lift.Stores.epre_later
