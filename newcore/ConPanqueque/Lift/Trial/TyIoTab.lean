import ConPanqueque.Lift.Trial.LitTop
import ConPanqueque.Lift.Trial.NmInit

/-!
# Trial: the tables of cheap inference

**`TyRep`**: the column `VTY` of the values, the table `T_TYI` of the nodes and the table `T_GUARD` of the projection guard hold the model's memos
`tyio` and `guard`; the word `G_CHEAP` is the grade `ch`.  **`tyBase ch`**: these tables as a service.  **`TyIn`**: a service that holds them and lets
them change; every other layer of the engine's tables keeps this.  **`EPre.tyw`**: a step of the engine that writes them.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State VOK VRec NEnt TKey Tabs setT)

variable {σ : Type}

/-- The word of the grade. -/
def GCHP : W := 68719477808

/-- The words of the tables of cheap inference outside the value rows. -/
def TyOwn (q : W) : Prop := T64.Own nTYI.d nTYI.p 28 q ∨ T64.Own nGUARD.d nGUARD.p 24 q ∨ q = GCHP

theorem TyOwn.num {q : W} (h : TyOwn q) : (68719483904 ≤ q.toNat ∧ q.toNat < 68719483968) ∨ (196765286400 ≤ q.toNat ∧ q.toNat < 205355220992) ∨
    (68719481600 ≤ q.toNat ∧ q.toNat < 68719481664) ∨ (213945155584 ≤ q.toNat ∧ q.toNat < 214482026496) ∨ q.toNat = 68719477808 := by
  have e1 : nTYI.d.toNat = 68719483904 := rfl
  have e2 : nTYI.p.toNat = 196765286400 := rfl
  have e3 : nGUARD.d.toNat = 68719481600 := rfl
  have e4 : nGUARD.p.toNat = 213945155584 := rfl
  have e5 : GCHP.toNat = 68719477808 := rfl
  rcases h with h | h | h
  · unfold T64.Own at h; omega
  · unfold T64.Own at h; omega
  · rw [h]; omega

/-- They are no words of the engine, of the level store, of the literals, of the comparison or of the constants. -/
theorem TyOwn.sep {q : W} (h : TyOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ ¬ MemoA q ∧ ¬ AreaCt q ∧ ¬ LeqOwn q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, ?_, fun c => by unfold AreaCt at c; omega, fun c => by have := c.num; omega⟩
  · rintro (c | c | c | c | c | c | c | rfl | rfl)
    · have := c.cases; omega
    · unfold AreaC at c; omega
    · unfold AreaN at c; omega
    · unfold AreaFC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT SSBn at c; omega
    · omega
    · omega
  · have := c.imp LvA.num Lit.LtA.num; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; omega
  · rintro (c | c | rfl) <;> omega

theorem TyOwn.out {q : W} (h : TyOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.sep
  refine ⟨?_, h3, fun e => h4 (.inr (.inr e))⟩
  rintro (c | c | c | c | c | c | c)
  all_goals first | exact h2 c | exact h1 (by simp [c])

/-! ### The representation -/

/-- The nodes whose cheap type is stored under the node. -/
def KNode (fs : State) (n : Nat) : Prop := ∃ e, fs.nodes[n]? = some e ∧ ((∃ a b, e.row = .pi a b) ∨ ∃ a b c, e.row = .proj a b c)

/-- The keys that `tyio` has. -/
def KeyOK (fs : State) : TKey → Prop
  | .val v => VOK fs v
  | .node n f => n < fs.nodes.size ∧ f < fs.frames.size ∧ (KNode fs n ∨ ∃ v, VOK fs v ∧ fs.vals[v]? = some (.thunk n f))

def tyKey (I : IdMap) (n f : Nat) : W := pair (I.F f) (I.N n)
def guKey (I : IdMap) (v i : Nat) : W := pair (I.V v) (nw (i + 1))

/-- **The memos of cheap inference in memory.** -/
structure TyRep (C : Ctx) (ch : W) (g : Gh) (m : W → W) (I : IdMap) (fs : State) : Prop where
  vz : ∀ v, fs.vals.size ≤ v → g.col 3 v = 0
  kok : ∀ p ∈ fs.c.t.tyio, VOK fs p.2 ∧ KeyOK fs p.1
  gok : ∀ p ∈ fs.c.t.guard, VOK fs p.1 ∧ p.2 + 1 < 2 ^ 32
  plain : ∀ v r, 0 < v → fs.vals[v]? = some r → r.isClos = false → g.col 3 v = optW I.V (NM.assoc (.val v) fs.c.t.tyio)
  /-- at a thunk; the premises hold in a well-formed state -/
  thunk : ∀ v n f, fs.vals[v]? = some (.thunk n f) → (∀ u, fs.vals[u]? = some (.thunk n f) → u = v) → ¬ KNode fs n →
    g.col 3 v = optW I.V (NM.assoc (.node n f) fs.c.t.tyio)
  /-- a `λ` has no cheap type; that of a `∀` is stored under its node -/
  bind : ∀ v n f, fs.vals[v]? = some (.lam n f) ∨ fs.vals[v]? = some (.pi n f) → g.col 3 v = 0
  tyi : ∃ h, T64.Map64 C m nTYI.d nTYI.p 28 h ∧
    (∀ k, h k ≠ 0 → ∃ n f t, KNode fs n ∧ NM.assoc (.node n f) fs.c.t.tyio = some t ∧ k = tyKey I n f) ∧
    ∀ n f t, KNode fs n → NM.assoc (.node n f) fs.c.t.tyio = some t → h (tyKey I n f) = I.V t
  gua : ∃ h, T64.Map64 C m nGUARD.d nGUARD.p 24 h ∧ (∀ k, h k ≠ 0 → ∃ p ∈ fs.c.t.guard, k = guKey I p.1 p.2) ∧
    ∀ p ∈ fs.c.t.guard, h (guKey I p.1 p.2) ≠ 0
  chp : ld64 C m GCHP = some ch

theorem layTYI {C : Ctx} (hD : DomL C) : T64.Lay C nTYI.d nTYI.p 28 := lay16 hD.reg (by decide)
theorem layGUA {C : Ctx} (hD : DomL C) : T64.Lay C nGUARD.d nGUARD.p 24 := lay16 hD.reg (by decide)

theorem assoc_inT {α : Type} {k : TKey} {r : α} : ∀ {l : List (TKey × α)}, NM.assoc k l = some r → (k, r) ∈ l := NM.assoc_mem

theorem KNode.up {fs fs' : State} (h : fs'.nodes = fs.nodes) {n : Nat} : KNode fs' n ↔ KNode fs n := by unfold KNode; rw [h]

section
variable {C : Ctx} {ch : W} {g g' : Gh} {m m' : W → W} {I I' : IdMap} {fs fs' : State}

theorem vokUp (hle : fs.Le fs') {v : Nat} (h : VOK fs v) : VOK fs' v := ⟨h.1, hle.vlt h.2⟩

theorem KeyOK.up (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes) {k : TKey} (h : KeyOK fs k) : KeyOK fs' k := by
  cases k with
  | val v => exact vokUp hle h
  | node n f =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [hn]; exact h1, hle.flt h2, h3.imp (KNode.up hn).mpr fun ⟨v, a, b⟩ => ⟨v, vokUp hle a, hle.vals _ _ b⟩⟩

/-- **The memos stay** when the stores grow and other words are written. -/
theorem TyRep.keep (hD : DomL C) (h : TyRep C ch g m I fs) (hx : IdExt I I' fs) (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes)
    (e1 : fs'.c.t.tyio = fs.c.t.tyio) (e2 : fs'.c.t.guard = fs.c.t.guard) (hg : ∀ v, g'.col 3 v = g.col 3 v) (hm : ∀ q, TyOwn q → m' q = m q) :
    TyRep C ch g' m' I' fs' := by
  have old : ∀ {v r}, fs'.vals[v]? = some r → v < fs.vals.size → fs.vals[v]? = some r := fun {v r} h1 h2 => by
    have q := Array.getElem?_eq_getElem h2
    rw [q, ← h1]; exact (hle.vals v _ q).symm
  have hV : ∀ {k t}, NM.assoc k fs.c.t.tyio = some t → I'.V t = I.V t := fun q => hx.V _ (h.kok _ (assoc_inT q)).1.2
  have hO : ∀ k, optW I'.V (NM.assoc k fs.c.t.tyio) = optW I.V (NM.assoc k fs.c.t.tyio) := fun k => by
    cases q : NM.assoc k fs.c.t.tyio with
    | none => rfl
    | some t => exact hV q
  have hF : ∀ {n f t}, NM.assoc (.node n f) fs.c.t.tyio = some t → tyKey I' n f = tyKey I n f := fun {n f t} q => by
    unfold tyKey; rw [hx.N, hx.F f (h.kok _ (assoc_inT q)).2.2.1]
  have hGk : ∀ p ∈ fs.c.t.guard, guKey I' p.1 p.2 = guKey I p.1 p.2 := fun p hp => by unfold guKey; rw [hx.V _ (h.gok p hp).1.2]
  refine ⟨fun v hv => ?_, fun p hp => ?_, fun p hp => ?_, fun v r v0 hv hr => ?_, fun v n f hv hu hk => ?_, fun v n f hv => ?_, ?_, ?_, ?_⟩
  · rw [hg]; exact h.vz v (Nat.le_of_not_lt fun q => absurd (hle.vlt q) (Nat.not_lt.mpr hv))
  · rw [e1] at hp; exact ⟨vokUp hle (h.kok p hp).1, (h.kok p hp).2.up hle hn⟩
  · rw [e2] at hp; exact ⟨vokUp hle (h.gok p hp).1, (h.gok p hp).2⟩
  · rw [hg, e1, hO]
    by_cases q : v < fs.vals.size
    · exact h.plain v r v0 (old hv q) hr
    · rw [h.vz v (Nat.le_of_not_lt q)]
      cases a : NM.assoc (TKey.val v) fs.c.t.tyio with
      | none => rfl
      | some t => exact absurd (h.kok _ (assoc_inT a)).2.2 q
  · rw [hg, e1, hO]
    rw [KNode.up hn] at hk
    by_cases q : v < fs.vals.size
    · exact h.thunk v n f (old hv q) (fun u hu' => hu u (hle.vals _ _ hu')) hk
    · rw [h.vz v (Nat.le_of_not_lt q)]
      cases a : NM.assoc (TKey.node n f) fs.c.t.tyio with
      | none => rfl
      | some t =>
        rcases (h.kok _ (assoc_inT a)).2.2.2 with c | ⟨u, c1, c2⟩
        · exact absurd c hk
        · exact absurd (hu u (hle.vals _ _ c2) ▸ c1.2) q
  · rw [hg]
    by_cases q : v < fs.vals.size
    · exact h.bind v n f (hv.imp (old · q) (old · q))
    · exact h.vz v (Nat.le_of_not_lt q)
  · obtain ⟨F, f1, f2, f3⟩ := h.tyi
    refine ⟨F, f1.frame (layTYI hD) fun a ha => hm a (.inl ha), fun k hk => ?_, fun n f t hk ha => ?_⟩
    · obtain ⟨n, f, t, a, b, c⟩ := f2 k hk
      exact ⟨n, f, t, (KNode.up hn).mpr a, by rw [e1]; exact b, by rw [hF b]; exact c⟩
    · rw [e1] at ha
      rw [hF ha, hV ha]; exact f3 n f t ((KNode.up hn).mp hk) ha
  · obtain ⟨F, f1, f2, f3⟩ := h.gua
    rw [e2]
    refine ⟨F, f1.frame (layGUA hD) fun a ha => hm a (.inr (.inl ha)), fun k hk => ?_, fun p hp => ?_⟩
    · obtain ⟨p, a, b⟩ := f2 k hk
      exact ⟨p, a, by rw [hGk p a]; exact b⟩
    · rw [hGk p hp]; exact f3 p hp
  · rw [← h.chp, ld64, ld64, hm _ (.inr (.inr rfl))]

/-- The grade is changed. -/
theorem TyRep.flip (hD : DomL C) (h : TyRep C ch g m I fs) {ch' : W} (hm : ∀ q, q ≠ GCHP → m' q = m q) (h1 : ld64 C m' GCHP = some ch') : TyRep C ch' g m' I fs := by
  have n1 : ∀ q, T64.Own nTYI.d nTYI.p 28 q → q ≠ GCHP := fun q hq e => by subst e; revert hq; unfold T64.Own; decide
  have n2 : ∀ q, T64.Own nGUARD.d nGUARD.p 24 q → q ≠ GCHP := fun q hq e => by subst e; revert hq; unfold T64.Own; decide
  obtain ⟨F, f1, f2⟩ := h.tyi
  obtain ⟨G, g1, g2⟩ := h.gua
  exact { h with
    tyi := ⟨F, f1.frame (layTYI hD) fun a ha => hm a (n1 a ha), f2⟩
    gua := ⟨G, g1.frame (layGUA hD) fun a ha => hm a (n2 a ha), g2⟩
    chp := h1 }
end

/-! ### The service -/

theorem rest_ty {fs fs' : State} (h : restT fs'.c.t = restT fs.c.t) : fs'.c.t.tyio = fs.c.t.tyio ∧ fs'.c.t.guard = fs.c.t.guard :=
  ⟨show (restT _).tyio = (restT _).tyio from by rw [h], show (restT _).guard = (restT _).guard from by rw [h]⟩

/-- **The tables of cheap inference**, at grade `ch`. -/
def tyBase (C : Ctx) (hD : DomL C) (ch : W) : RestSvc σ AtA where
  J g m _ I fs := TyRep C ch g m I fs
  keep h _ h2 h3 h4 h5 h6 h7 := h.keep hD h2 h3 h4 (rest_ty h5).1 (rest_ty h5).2 (fun v => h6.col 3 v (by decide) (by decide) (by decide) (by decide)) fun q hq =>
    have ⟨a, b, c⟩ := hq.out
    h7 q a b c
  pool h := { h with }

theorem leqFree_tyBase {C : Ctx} (hD : DomL C) (ch : W) : LeqFree (tyBase (σ := σ) C hD ch) := fun hj _ h2 =>
  TyRep.keep hD hj (IdExt.refl _ _) (.refl _) rfl rfl rfl (fun _ => rfl) fun q hq => h2 q fun c => hq.sep.2.2.2.2.2 c

theorem clsFree_tyBase {C : Ctx} (hD : DomL C) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) (ch : W) : ClsFree C (tyBase (σ := σ) C hD ch) where
  v {g m m' φ I fs v w} hj _ _ hm := TyRep.keep hD hj (IdExt.refl _ _) (.refl _) rfl rfl rfl (fun u => by
    show (if 6 ≤ 3 ∧ u = v then (g.col 6 v ||| w) else g.col 3 u) = _
    exact ite_eq_right fun q => absurd q.1 (by decide)) fun q hq => hm q hq.sep.2.2.2.1
  c {g m m' φ I fs w x} hj hw hs := by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
    obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ ha (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    exact TyRep.keep hD hj (IdExt.refl _ _) (.refl _) rfl rfl rfl (fun _ => rfl) fun q hq => h2 q fun e => hq.sep.2.2.2.2.1 (e ▸ ha)

/-- What a step on these tables changes: the memos of the model, the column of the values. -/
structure TyStep (g g' : Gh) (m m' : W → W) (fs fs' : State) : Prop where
  le : fs.Le fs'
  nodes : fs'.nodes = fs.nodes
  atoms : fs'.atoms = fs.atoms
  col : ∀ c v, c ≠ 3 → g'.col c v = g.col c v
  out : ∀ q, ¬ MemoA q → ¬ TyOwn q → m' q = m q
  ty : g'.ty = g.ty
  /-- the other memos -/
  rest : ({ fs'.c.t with tyio := [], guard := [] } : Tabs) = { fs.c.t with tyio := [], guard := [] }

/-- **The services `T ch` hold these tables**, and let them change; `ch` is the grade. -/
structure TyIn (C : Ctx) (T : W → RestSvc σ AtA) : Prop where
  get : ∀ {ch g m φ I fs}, (T ch).J g m φ I fs → TyRep C ch g m I fs
  put : ∀ {ch ch' g g' m m' φ φ' I fs fs'}, (T ch).J g m φ I fs → SameF φ φ' → TyStep g g' m m' fs fs' → TyRep C ch' g' m' I fs' → (T ch').J g' m' φ' I fs'

theorem tyIn_tyBase {C : Ctx} (hD : DomL C) : TyIn C (tyBase (σ := σ) C hD) := ⟨fun h => h, fun _ _ _ h => h⟩

section
variable {C : Ctx} {T : W → RestSvc σ AtA}

theorem TyIn.withLeq (h : TyIn C T) (hD : DomL C) : TyIn C fun ch => (T ch).withLeq C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    rw [h2.atoms]; exact hj.2.frame hD (.refl _) fun q hq => h2.out q (fun c => c.out.2 hq) fun c => c.sep.2.2.2.2.2 hq⟩⟩

theorem TyIn.withCt (h : TyIn C T) {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} : TyIn C fun ch => (T ch).withCt C S Lp Rl nn :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    rw [h2.atoms, h2.le.ct]; exact hj.2.keep rfl (.refl _) fun q hq => h2.out q (fun c => c.out.1 hq) fun c => c.sep.2.2.2.2.1 hq⟩⟩

theorem TyIn.withCls (h : TyIn C T) {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} : TyIn C fun ch => (T ch).withCls C ops io cmp :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep ⟨h2.le, h2.nodes⟩ (fun v => h2.col 6 v (by decide))
    fun q hq => h2.out q (fun c => c.out.1 hq) fun c => c.sep.2.2.2.2.1 hq⟩⟩

theorem TyIn.withCfg {F : W → W} (h : TyIn C T) : TyIn C fun ch => (T ch).withCfg C F :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    rw [h2.atoms, h2.le.ct, h2.le.cfg]
    exact hj.2.keep h1 (.refl _) fun q hq => h2.out q (fun c => by
      rcases c with c | c | c
      · unfold Lit.AreaG at hq; omega
      · unfold Lit.AreaG at hq; omega
      · exact hq.sep.2.2 c) fun c => by have := c.num; unfold Lit.AreaG at hq; omega⟩⟩
end

/-! ### The step of the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T T' : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- **The engine writes the tables of cheap inference.** -/
theorem EPre.tyw (hV : EnvN (lvlSvc hctx hD hX slot S)) {ty ty' : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State} (f : Tabs → Tabs)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hφ : SameF s.ffi s'.ffi)
    (hM : ∀ S F cells, Mach C s.mem I S F cells nn fs ty → Mach C s'.mem I S F cells nn fs ty') (hm : ∀ a, ¬ MemoA a → ¬ TyOwn a → s'.mem a = s.mem a)
    (gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool) (h1 : (f fs.c.t).wcc = fs.c.t.wcc) (h2 : (f fs.c.t).w = fs.c.t.w) (h3 : (f fs.c.t).dom = fs.c.t.dom)
    (hc : Cols C ty' s'.mem I (setT f fs)) (hJ : T'.J ty' s'.mem s'.ffi I (setT f fs)) :
    SameF s.ffi s'.ffi ∧ EStep (lvlSvc hctx hD hX slot S) T' nn ty b s.mem s.ffi I fs ty' s' I (setT f fs) := by
  obtain ⟨⟨cells, hp, hT⟩, -, -⟩ := h
  obtain ⟨Sv, F, hMa⟩ := hp.evm.mach
  obtain ⟨hle, hwf, hcok⟩ := NM.L2.setT_spec hp.wf hp.cok f (fun _ _ q => by rw [h1]; exact q) (fun _ _ q => by rw [h2]; exact q) fun p hp => .inl (h3 ▸ hp)
  have hg : Grow fs (setT f fs) := ⟨fun _ _ q => q, Nat.le_refl _⟩
  have eF : GFUEL.toNat = 68719477800 := rfl
  have e1 := GSS_nat; have e2 := GEP_nat
  have hS : ∀ a, MemoA a → a = GFUEL ∨ AreaS a := fun a q => by
    rcases q with q | q | q
    · exact .inr (.inl (.inl (by omega)))
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inl q
  have o : ∀ a, (AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → s'.mem a = s.mem a := fun a ha => by
    refine hm a (fun q => ?_) fun q => q.sep.1 (.inr ha)
    have q : (2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat < 312995741696 + 2 ^ 30) ∨ a.toNat = 68719477800 :=
      q.imp_right fun q => q.imp_right fun q => by rw [q]; exact eF
    unfold AreaC AreaN AreaFC AreaL AreaK AreaT SSBn at ha
    rcases ha with p | p | p | p | p | p | p | p <;> first | omega | (rw [p] at q; omega)
  have hL : ∀ a, AtA a → s'.mem a = s.mem a := fun a ha => hm a
    (fun q => (hS a q).elim (fun e => hV.fuel (by rw [e] at ha; exact ha)) fun e => (lvlSvc hctx hD hX slot S).sep a ha (.inl e))
    fun q => q.sep.2.1 ha
  refine ⟨hφ, hφ, IdExt.refl _ _, rfl, hg, hle, gh, ⟨⟨cells, ⟨⟨⟨Sv, F, (hM Sv F cells hMa).setT f⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.evm.hint.same hφ⟩,
    hp.evc, hp.top, hwf, hcok⟩, ?_⟩, hc, hJ⟩, fun a a1 a2 a3 => ?_⟩
  · exact hp.evm.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha])
  · exact hp.evm.frc.frame (IdExt.refl _ _) hg fun a ha => o a (by simp [ha])
  · exact hp.evm.nod.frame (fun n hn => hMa.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha])
  · exact (lvlSvc hctx hD hX slot S).frame _ _ _ hL hp.evm.lvl
  · exact (o _ (by simp)).trans hp.evm.ss
  · refine hT.frame hV.reg hp.evm.far (fun _ _ => rfl) fun q hq => hm q (fun c => ?_) fun c => c.sep.2.2.1 (.inr hq)
    have e0 : GFC.toNat = 68719477792 := rfl
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    have c : (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ q.toNat ∧ q.toNat < 312995741696 + 2 ^ 30) ∨ q.toNat = 68719477800 :=
      c.imp_right fun q => q.imp_right fun q => by rw [q]; exact eF
    rcases hq with hq | hq
    · rw [hq] at c; omega
    · unfold T64.Own at hq; omega
  · have := hp.top.hi
    have q := align8_toNat a
    refine ld32_congr a2 (o _ (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold AreaT SSBn SSE at *; omega

/-- The step does not depend on the tables of its start. -/
theorem EStep.cast {ty ty' : Gh} {b : W} {m : W → W} {φ : HolFfiState σ} {s' : St σ} {I I' : IdMap} {fs fs' : State}
    (h : EStep (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs ty' s' I' fs') (h' : EPre (lvlSvc hctx hD hX slot S) T' nn ty' b s' I' fs') :
    EStep (lvlSvc hctx hD hX slot S) T' nn ty b m φ I fs ty' s' I' fs' := { h with pre := h' }
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.tyw
#print axioms ConPanqueque.Lift.Stores.TyIn.withCfg
