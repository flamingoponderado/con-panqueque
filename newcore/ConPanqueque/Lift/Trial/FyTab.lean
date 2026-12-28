import ConPanqueque.Lift.Trial.TytPut

/-!
# Trial: the tables of full inference

**`FyRep`**: the column `VTYF` of the values, the types of the node memo and the table `T_TYO` with the origin records hold the model's memo `tyf`.
`OrgRep l`: the origins are those of the list `l`; between `og_store` and the store of the type, `l` has an entry that `tyf` has not (`e`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqOwn)
open NM.L2 (AtomOps State VOK VRec T2 Pend2 TKey Tabs setT nodeRow SigOK trimGoI)

variable {σ : Type}

theorem assoc_consE {α : Type} {x k : TKey} {r : α} {l : List (TKey × α)} : NM.assoc k ((x, r) :: l) = if k = x then some r else NM.assoc k l := by
  rw [NM.assoc]
  by_cases q : x = k
  · rw [ite_eq_left (by simpa using q), ite_eq_left q.symm]
  · rw [ite_eq_right (by simpa using q), ite_eq_right fun e => q e.symm]

def LSRN : W := 68719477840
def LSQN : W := 68719477920

/-- The words of the origins that are stored. -/
def FyOwn (q : W) : Prop := T64.Own nTYO.d nTYO.p 26 q ∨ (151397597184 ≤ q.toNat ∧ q.toNat < 152471339008) ∨
  (153008209920 ≤ q.toNat ∧ q.toNat < 153545080832) ∨ q = LSRN ∨ q = LSQN

theorem FyOwn.num {q : W} (h : FyOwn q) : (68719481792 ≤ q.toNat ∧ q.toNat < 68719481856) ∨ (218776993792 ≤ q.toNat ∧ q.toNat < 220924477440) ∨
    (151397597184 ≤ q.toNat ∧ q.toNat < 152471339008) ∨ (153008209920 ≤ q.toNat ∧ q.toNat < 153545080832) ∨ q.toNat = 68719477840 ∨ q.toNat = 68719477920 := by
  have e1 : nTYO.d.toNat = 68719481792 := rfl
  have e2 : nTYO.p.toNat = 218776993792 := rfl
  have e3 : LSRN.toNat = 68719477840 := rfl
  have e4 : LSQN.toNat = 68719477920 := rfl
  rcases h with h | h | h | h | h
  · unfold T64.Own at h; omega
  · omega
  · omega
  · rw [h]; omega
  · rw [h]; omega

theorem FyOwn.sep {q : W} (h : FyOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ ¬ MemoA q ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q ∧ ¬ SubOwn q ∧ ¬ LspOwn q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, ?_, fun c => by unfold AreaCt at c; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega,
    fun c => by have := c.num; omega, fun c => by have := c.num; omega⟩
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

theorem FyOwn.out {q : W} (h : FyOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL :=
  ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, fun e => h.sep.2.2.2.1 (.inr (.inr e))⟩

theorem layTYO {C : Ctx} (hD : DomL C) : T64.Lay C nTYO.d nTYO.p 26 := lay16 hD.reg (by decide)

/-! ### The origin records -/

/-- The key of a type in `T_TYO`. -/
def fkW (I : IdMap) : TKey → W
  | .val v => pair (I.V v) 4294967295
  | .node n f => pair (I.F f) (I.N n)

/-- The record `r`. -/
def recA (r : Nat) : W := 151397597184 + BitVec.ofNat 64 (16 * r)
theorem recA_nat {r : Nat} (h : r ≤ 67108848) : (recA r).toNat = 151397597184 + 16 * r := by
  unfold recA; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (151397597184 : W).toNat = 151397597184 := rfl
  omega

/-- The stored pair `o`. -/
def stpA (o : Nat) : W := s8 153008209920 o
theorem stpA_nat {o : Nat} (h : o ≤ 67108848) : (stpA o).toNat = 153008209920 + 8 * o :=
  s8_nat (p := 153008209920) (by show 153008209920 + 8 * o < 2 ^ 64; omega)

/-- **The record `ri` holds the origin**; `cr`, `cq` are the numbers of records and of pairs in use. -/
def RecAt (C : Ctx) (m : W → W) (I : IdMap) (cr cq : Nat) (ri : W) : Pend2 → Prop
  | none => ri = 0
  | some (n0, f0, τ) => ∃ r off, ri = nw r ∧ 0 < r ∧ r < cr ∧ ld32 C m (recA r) = some (I.T n0 f0) ∧ ld32 C m (recA r + 4) = some (nw off) ∧
      ld32 C m (recA r + 8) = some (nw τ.length) ∧ off + τ.length ≤ cq ∧ PairsAt C m I.V (stpA off) τ

/-- The subjects whose types may have an origin. -/
def AppK (fs : State) : TKey → Prop
  | .val v => ∃ h as, fs.vals[v]? = some (.app h as)
  | .node n _ => ∃ a b c, nodeRow fs n = some (.app a b c)

def PendOK (I : IdMap) (fs : State) (k : TKey) (t : T2) : Pend2 → Prop
  | none => True
  | some (n0, f0, τ) => (∃ f, t = .lamTy n0 f) ∧ I.T n0 f0 ≠ 0 ∧ SigOK fs τ ∧ AppK fs k

/-- The keys of `tyf`. -/
def FkOK (fs : State) : TKey → Prop
  | .val v => VOK fs v ∧ ∀ r, fs.vals[v]? = some r → r.isClos = false
  | .node n f => n < fs.nodes.size ∧ f < fs.frames.size

/-- An entry of `tyf`. -/
structure EntOK (I : IdMap) (fs : State) (q : TKey × (T2 × Pend2)) : Prop where
  key : FkOK fs q.1
  ty : TyR I fs q.2.1
  pend : PendOK I fs q.1 q.2.1 q.2.2

/-- **The origins of the entries `l` in memory.** -/
def OrgRep (C : Ctx) (m : W → W) (I : IdMap) (l : List (TKey × (T2 × Pend2))) : Prop :=
  ∃ h cr cq, T64.Map64 C m nTYO.d nTYO.p 26 h ∧ ld64 C m LSRN = some (nw cr) ∧ ld64 C m LSQN = some (nw cq) ∧ 0 < cr ∧ cr ≤ 67108848 ∧ cq ≤ 67108848 ∧
    (∀ k, h k ≠ 0 → ∃ key p, NM.assoc key l = some p ∧ k = fkW I key) ∧ ∀ key p, NM.assoc key l = some p → RecAt C m I cr cq (h (fkW I key)) p.2

section
variable {C : Ctx} {m m' : W → W} {I I' : IdMap} {fs fs' : State} {l : List (TKey × (T2 × Pend2))}

theorem AppK.up (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes) {k : TKey} (h : AppK fs k) : AppK fs' k := by
  cases k with
  | val v => obtain ⟨a, b, h⟩ := h; exact ⟨a, b, hle.vals _ _ h⟩
  | node n f => obtain ⟨a, b, c, h⟩ := h; exact ⟨a, b, c, by unfold nodeRow at h ⊢; rw [hn]; exact h⟩

theorem FkOK.up (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes) {k : TKey} (h : FkOK fs k) : FkOK fs' k := by
  cases k with
  | val v =>
    refine ⟨vokUp hle h.1, fun r hr => ?_⟩
    have q := Array.getElem?_eq_getElem h.1.2
    rw [hle.vals _ _ q] at hr
    exact h.2 r (q.trans hr)
  | node n f => exact ⟨by rw [hn]; exact h.1, hle.flt h.2⟩

theorem TyR.up (hx : IdExt I I' fs) (hle : fs.Le fs') {t : T2} (h : TyR I fs t) : TyR I' fs' t ∧ tyW I' t = tyW I t := by
  cases t with
  | val v => exact ⟨vokUp hle h, hx.V v h.2⟩
  | lamTy n f =>
    obtain ⟨h1, d, b', h2⟩ := h
    have e := hx.T n f h1
    exact ⟨⟨by rw [e]; exact h1, d, b', nodeRow_le hle h2⟩, e⟩

theorem EntOK.up (hx : IdExt I I' fs) (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes) {q : TKey × (T2 × Pend2)} (h : EntOK I fs q) : EntOK I' fs' q := by
  refine ⟨h.key.up hle hn, (h.ty.up hx hle).1, ?_⟩
  obtain ⟨k, t, p⟩ := q
  have hp := h.pend
  cases p with
  | none => trivial
  | some p =>
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨h1, by rw [hx.T _ _ h2]; exact h2, fun x hx' => ⟨(h3 x hx').1, hle.vlt (h3 x hx').2⟩, h4.up hle hn⟩

/-- The memos do not matter. -/
theorem EntOK.setT {f : Tabs → Tabs} {q : TKey × (T2 × Pend2)} (h : EntOK I fs q) : EntOK I (setT f fs) q := by
  obtain ⟨k, t, p⟩ := q
  refine ⟨?_, ?_, ?_⟩
  · have := h.key; cases k <;> exact this
  · have := h.ty; cases t <;> exact this
  · have := h.pend
    cases p with
    | none => trivial
    | some p => obtain ⟨h1, h2, h3, h4⟩ := this; exact ⟨h1, h2, h3, by cases k <;> exact h4⟩

theorem EntOK.fk (hx : IdExt I I' fs) {q : TKey × (T2 × Pend2)} (h : EntOK I fs q) : fkW I' q.1 = fkW I q.1 := by
  obtain ⟨k, p⟩ := q
  have hk := h.key
  cases k with
  | val v => show pair _ _ = pair _ _; rw [hx.V v hk.1.2]
  | node n f => show pair _ _ = pair _ _; rw [hx.F f hk.2, hx.N]

/-- **A record stays** while its words and its pairs do. -/
theorem RecAt.keep {k : TKey} {t : T2} {p : Pend2} {cr cq cr' cq' : Nat} {ri : W} (h : RecAt C m I cr cq ri p) (ho : PendOK I fs k t p) (hx : IdExt I I' fs) (h1 : cr ≤ cr') (h2 : cq ≤ cq')
    (l1 : cr' ≤ 67108848) (l2 : cq' ≤ 67108848) (hr : ∀ q : W, 151397597184 ≤ q.toNat → q.toNat < 151397597184 + 16 * cr → m' q = m q)
    (hq : ∀ q : W, 153008209920 ≤ q.toNat → q.toNat < 153008209920 + 8 * cq → m' q = m q) : RecAt C m' I' cr' cq' ri p := by
  cases p with
  | none => exact h
  | some p =>
    obtain ⟨n0, f0, τ⟩ := p
    obtain ⟨r, off, a1, a2, a3, r0, r1, r2, a4, a5⟩ := h
    obtain ⟨-, b1, b2, -⟩ := ho
    have e := recA_nat (r := r) (by omega)
    have e4 : (recA r + 4).toNat = (recA r).toNat + 4 := addK _ 4 (by omega)
    have e8 : (recA r + 8).toNat = (recA r).toNat + 8 := addK _ 8 (by omega)
    have g : ∀ a : W, a.toNat % 4 = 0 → (recA r).toNat ≤ a.toNat → a.toNat < (recA r).toNat + 16 → ld32 C m' a = ld32 C m a := fun a c1 c2 c3 => by
      have := align8_toNat a
      exact ld32_congr c1 (hr _ (by omega) (by omega))
    refine ⟨r, off, a1, a2, Nat.lt_of_lt_of_le a3 h1, by rw [g _ (by omega) (Nat.le_refl _) (by omega), r0, hx.T n0 f0 b1], (g _ (by omega) (by omega) (by omega)).trans r1,
      (g _ (by omega) (by omega) (by omega)).trans r2, Nat.le_trans a4 h2, a5.mono (fun x hx' => hx.V _ (b2 x hx').2) fun a c1 c2 c3 => ?_⟩
    have := align8_toNat a
    have es := stpA_nat (o := off) (by omega)
    exact ld32_congr c1 (hq _ (by omega) (by omega))

theorem OrgRep.keep (hD : DomL C) (h : OrgRep C m I l) (hl : ∀ q ∈ l, EntOK I fs q) (hx : IdExt I I' fs) (hm : ∀ q, FyOwn q → m' q = m q) : OrgRep C m' I' l := by
  obtain ⟨t, cr, cq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨t, cr, cq, h1.frame (layTYO hD) fun a ha => hm a (.inl ha), ?_, ?_, h4, h5, h6, fun k hk => ?_, fun key p hk => ?_⟩
  · rw [← h2, ld64, ld64, hm _ (.inr (.inr (.inr (.inl rfl))))]
  · rw [← h3, ld64, ld64, hm _ (.inr (.inr (.inr (.inr rfl))))]
  · obtain ⟨key, p, a, b⟩ := h7 k hk
    exact ⟨key, p, a, b.trans ((hl _ (NM.assoc_mem a)).fk hx).symm⟩
  · have q := hl _ (NM.assoc_mem hk)
    rw [q.fk hx]
    exact (h8 key p hk).keep q.pend hx (Nat.le_refl _) (Nat.le_refl _) h5 h6 (fun a a1 a2 => hm a (.inr (.inl ⟨a1, by omega⟩)))
      fun a a1 a2 => hm a (.inr (.inr (.inl ⟨a1, by omega⟩)))

/-- An entry that is there already. -/
theorem OrgRep.dup (h : OrgRep C m I l) {k : TKey} {p : T2 × Pend2} (hk : NM.assoc k l = some p) : OrgRep C m I ((k, p) :: l) := by
  have e : ∀ key, NM.assoc key ((k, p) :: l) = NM.assoc key l := fun key => by
    rw [assoc_consE]
    by_cases q : key = k
    · subst q; rw [ite_eq_left rfl, hk]
    · rw [ite_eq_right q]
  obtain ⟨t, cr, cq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨t, cr, cq, h1, h2, h3, h4, h5, h6, fun x hx => by obtain ⟨key, p', a, b⟩ := h7 x hx; exact ⟨key, p', (e key).trans a, b⟩, fun key p' a => h8 key p' ((e key).symm.trans a)⟩

/-- **The keys are different words.** -/
theorem fkW_inj (hI : IdR I fs.frames.size fs.nodes.size) (hV : ∀ v, VOK fs v → (I.V v).toNat < 2 ^ 32) (hVi : ∀ v v', VOK fs v → VOK fs v' → I.V v = I.V v' → v = v')
    (hN : ∀ n, n < fs.nodes.size → (I.N n).toNat < 2 ^ 32 - 1) {k k' : TKey} (h : FkOK fs k) (h' : FkOK fs k') (e : fkW I k = fkW I k') : k = k' := by
  have ec : (4294967295 : W).toNat = 2 ^ 32 - 1 := rfl
  cases k with
  | val v =>
    cases k' with
    | val v' => rw [hVi v v' h.1 h'.1 (pair_inj (hV v h.1) (by omega) (hV v' h'.1) (by omega) e).1]
    | node n f =>
      have q := (pair_inj (hV v h.1) (by omega) (hI.F_lt f h'.2) (hI.N_lt n h'.1) e).2
      have := hN n h'.1; rw [← q] at this; omega
  | node n f =>
    cases k' with
    | val v =>
      have q := (pair_inj (hI.F_lt f h.2) (hI.N_lt n h.1) (hV v h'.1) (by omega) e).2
      have := hN n h.1; rw [q] at this; omega
    | node n' f' =>
      obtain ⟨a, b⟩ := pair_inj (hI.F_lt f h.2) (hI.N_lt n h.1) (hI.F_lt f' h'.2) (hI.N_lt n' h'.1) e
      rw [hI.F_inj _ _ h.2 h'.2 a, hI.N_inj _ _ h.1 h'.1 b]

/-- **A type without origin**: nothing is stored. -/
theorem OrgRep.none (h : OrgRep C m I l) (inj : ∀ k k', FkOK fs k → FkOK fs k' → fkW I k = fkW I k' → k = k') (hl : ∀ q ∈ l, EntOK I fs q) {k : TKey} (hf : FkOK fs k) {t : T2}
    (hk : NM.assoc k l = Option.none) : OrgRep C m I ((k, (t, Option.none)) :: l) := by
  obtain ⟨T, cr, cq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨T, cr, cq, h1, h2, h3, h4, h5, h6, fun x hx => ?_, fun key p a => ?_⟩
  · obtain ⟨key, p, a, b⟩ := h7 x hx
    exact ⟨key, p, by rw [assoc_consE, ite_eq_right fun e => by rw [e, hk] at a; cases a]; exact a, b⟩
  · rw [assoc_consE] at a
    by_cases q : key = k
    · rw [ite_eq_left q] at a
      cases a
      subst q
      show T (fkW I key) = 0
      refine Decidable.byContradiction fun c => ?_
      obtain ⟨key', p, a, b⟩ := h7 _ c
      rw [← inj key key' hf (hl _ (NM.assoc_mem a)).key b, hk] at a
      cases a
    · rw [ite_eq_right q] at a; exact h8 key p a
end

/-! ### The types -/

def optT (I : IdMap) : Option (T2 × Pend2) → W
  | none => 0
  | some p => tyW I p.1

/-- The node and the frame of a closure or a lazy application. -/
def closOf : VRec → Option (Nat × Nat)
  | .thunk n f => some (n, f)
  | .lam n f => some (n, f)
  | .pi n f => some (n, f)
  | _ => none

/-- `f` is the frame `f0` trimmed for the node `n`. -/
def TrimAt (fs : State) (n f0 f : Nat) : Prop :=
  ∃ e fr, fs.nodes[n]? = some e ∧ fs.frames[f0]? = some fr ∧ fs.frames[f]? = some ⟨if e.lp then fr.inst else 0, trimGoI e.mask 0 fr.slots⟩

/-- **The memo of full inference in memory**; `e` are entries whose origin is stored and whose type is not yet. -/
structure FyRep (C : Ctx) (g : Gh) (m : W → W) (I : IdMap) (fs : State) (e : List (TKey × (T2 × Pend2))) : Prop where
  vz : ∀ v, fs.vals.size ≤ v → g.col 5 v = 0
  nz : ∀ f n, fs.frames.size ≤ f → g.ty f n = 0
  kok : ∀ q ∈ e ++ fs.c.t.tyf, EntOK I fs q
  plain : ∀ v r, 0 < v → fs.vals[v]? = some r → r.isClos = false → g.col 5 v = optT I (NM.assoc (.val v) fs.c.t.tyf)
  clos : ∀ v r n f0, fs.vals[v]? = some r → closOf r = some (n, f0) → g.col 5 v ≠ 0 →
    ∃ f p, TrimAt fs n f0 f ∧ NM.assoc (.node n f) fs.c.t.tyf = some p ∧ g.col 5 v = tyW I p.1
  node : ∀ n f, n < fs.nodes.size → f < fs.frames.size → g.ty f n = optT I (NM.assoc (.node n f) fs.c.t.tyf)
  org : OrgRep C m I (e ++ fs.c.t.tyf)
  /-- no node has the word that marks a value's key -/
  nhi : ∀ n, n < fs.nodes.size → (I.N n).toNat < 2 ^ 32 - 1

section
variable {C : Ctx} {g g' : Gh} {m m' : W → W} {I I' : IdMap} {fs fs' : State} {e : List (TKey × (T2 × Pend2))}

theorem TrimAt.up (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes) {n f0 f : Nat} (h : TrimAt fs n f0 f) : TrimAt fs' n f0 f := by
  obtain ⟨e, fr, h1, h2, h3⟩ := h
  exact ⟨e, fr, by rw [hn]; exact h1, hle.frames _ _ h2, hle.frames _ _ h3⟩

/-- The trimmed frame is the one `fr_for` returns. -/
theorem TrimAt.frFor (hwf : fs.WF) {n f0 f : Nat} (h : TrimAt fs n f0 f) : NM.L2.frFor f0 n fs = .ok (f, fs) := by
  obtain ⟨e, fr, h1, h2, h3⟩ := h
  unfold NM.L2.frFor
  simp only [h1, h2]
  exact NM.L2.internF_stored h3 fun i j => hwf.fnodup i j _

theorem TrimAt.of (hwf : fs.WF) {n f0 f : Nat} {en : NM.L2.NEnt} {fr : NM.L2.FRec} (h1 : fs.nodes[n]? = some en) (h2 : fs.frames[f0]? = some fr) (h : NM.L2.frFor f0 n fs = .ok (f, fs')) :
    TrimAt fs' n f0 f := by
  have hle := (NM.L2.frFor_spec hwf h1 h2 h).1
  have h0 : 0 < fs.vals.size := NM.L2.lt_of_get hwf.v0
  have h' := h
  unfold NM.L2.frFor at h'
  simp only [h1, h2] at h'
  have hin : (if en.lp = true then fr.inst else 0) < fs.atoms.nin := by
    split
    · exact (hwf.frames f0 fr h2).1
    · exact hwf.atoms.nin
  obtain ⟨-, -, q, -⟩ := NM.L2.internF_spec hwf hin (fun x hx => by
    rcases NM.L2.trimGoI_mem hx with rfl | hx
    · exact h0
    · exact (hwf.frames f0 fr h2).2 x hx) (NM.L2.trimGoI_noTrail _ _ _) h'
  exact ⟨en, fr, hle.nodes _ _ h1, hle.frames _ _ h2, q⟩

/-- **The memo stays** when the stores grow and other words are written. -/
theorem FyRep.keep (hD : DomL C) (h : FyRep C g m I fs e) (hx : IdExt I I' fs) (hle : fs.Le fs') (hn : fs'.nodes = fs.nodes) (e1 : fs'.c.t.tyf = fs.c.t.tyf)
    (hg : ∀ v, g'.col 5 v = g.col 5 v) (ht : g'.ty = g.ty) (hm : ∀ q, FyOwn q → m' q = m q) : FyRep C g' m' I' fs' e := by
  have old : ∀ {v r}, fs'.vals[v]? = some r → v < fs.vals.size → fs.vals[v]? = some r := fun {v r} h1 h2 => by
    have q := Array.getElem?_eq_getElem h2
    rw [q, ← h1]; exact (hle.vals v _ q).symm
  have mem : ∀ {k p}, NM.assoc k fs.c.t.tyf = some p → EntOK I fs (k, p) := fun q => h.kok _ (List.mem_append_right _ (NM.assoc_mem q))
  have hO : ∀ k, optT I' (NM.assoc k fs.c.t.tyf) = optT I (NM.assoc k fs.c.t.tyf) := fun k => by
    cases q : NM.assoc k fs.c.t.tyf with
    | none => rfl
    | some p => exact ((mem q).ty.up hx hle).2
  refine ⟨fun v hv => ?_, fun f n hf => ?_, fun q hq => ?_, fun v r v0 hv hr => ?_, fun v r n f0 hv hr hc => ?_, fun n f h1 h2 => ?_, ?_, fun n hn' => by rw [hx.N]; rw [hn] at hn'; exact h.nhi n hn'⟩
  · rw [hg]; exact h.vz v (Nat.le_of_not_lt fun q => absurd (hle.vlt q) (Nat.not_lt.mpr hv))
  · rw [ht]; exact h.nz f n (Nat.le_of_not_lt fun q => absurd (hle.flt q) (Nat.not_lt.mpr hf))
  · rw [e1] at hq; exact (h.kok q hq).up hx hle hn
  · rw [hg, e1, hO]
    by_cases q : v < fs.vals.size
    · exact h.plain v r v0 (old hv q) hr
    · rw [h.vz v (Nat.le_of_not_lt q)]
      cases a : NM.assoc (TKey.val v) fs.c.t.tyf with
      | none => rfl
      | some p => exact absurd (mem a).key.1.2 q
  · rw [hg] at hc
    have q : v < fs.vals.size := Decidable.byContradiction fun q => hc (h.vz v (Nat.le_of_not_lt q))
    obtain ⟨f, p, a1, a2, a3⟩ := h.clos v r n f0 (old hv q) hr hc
    exact ⟨f, p, a1.up hle hn, by rw [e1]; exact a2, by rw [hg, a3]; exact ((mem a2).ty.up hx hle).2.symm⟩
  · rw [ht, e1, hO]
    rw [hn] at h1
    by_cases q : f < fs.frames.size
    · exact h.node n f h1 q
    · rw [h.nz f n (Nat.le_of_not_lt q)]
      cases a : NM.assoc (TKey.node n f) fs.c.t.tyf with
      | none => rfl
      | some p => exact absurd (mem a).key.2 q
  · rw [e1]; exact h.org.keep hD h.kok hx hm

/-- The model's write. -/
def addTf (k : TKey) (p : T2 × Pend2) (tb : Tabs) : Tabs := { tb with tyf := (k, p) :: tb.tyf }

/-- What a new entry `k` does to the lookups. -/
theorem assoc_addK {l : List (TKey × (T2 × Pend2))} {k : TKey} {p : T2 × Pend2} (hk : NM.assoc k l = none ∨ NM.assoc k l = some p) {k' : TKey} {p' : T2 × Pend2}
    (h : NM.assoc k' l = some p') : NM.assoc k' ((k, p) :: l) = some p' := by
  rw [assoc_consE]
  by_cases q : k' = k
  · subst q
    rw [ite_eq_left rfl]
    rcases hk with hk | hk
    · rw [hk] at h; cases h
    · exact hk.symm.trans h
  · rw [ite_eq_right q]; exact h

/-- **The type of a value is stored in its row.** -/
theorem FyRep.putV (h : FyRep C g m I fs e) {v : Nat} {r : VRec} {p : T2 × Pend2} (hv : VOK fs v) (hr : fs.vals[v]? = some r) (hc : r.isClos = false)
    (hk : NM.assoc (.val v) fs.c.t.tyf = none ∨ NM.assoc (.val v) fs.c.t.tyf = some p) (hp : EntOK I fs (.val v, p))
    (ho : OrgRep C m' I ((.val v, p) :: fs.c.t.tyf)) : FyRep C (g.put 5 v (tyW I p.1)) m' I (setT (addTf (.val v) p) fs) [] := by
  have own : (g.put 5 v (tyW I p.1)).col 5 v = tyW I p.1 := ite_eq_left ⟨rfl, rfl⟩
  have oth : ∀ u, u ≠ v → (g.put 5 v (tyW I p.1)).col 5 u = g.col 5 u := fun u q => ite_eq_right fun e => q e.2
  refine ⟨fun u hu => ?_, h.nz, fun q hq => ?_, fun u r' u0 hu hc' => ?_, fun u r' n f0 hu hc' h0 => ?_, fun n f h1 h2 => ?_, ho, h.nhi⟩
  · rw [oth u fun e => absurd hv.2 (by rw [← e]; exact Nat.not_lt.mpr hu)]; exact h.vz u hu
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.setT
    · exact (h.kok q (List.mem_append_right _ hq)).setT
  · show _ = optT I (NM.assoc _ ((_, p) :: _))
    rw [assoc_consE]
    by_cases q : u = v
    · subst q; rw [own, ite_eq_left rfl]; rfl
    · rw [oth u q, ite_eq_right fun e => q (by cases e; rfl)]; exact h.plain u r' u0 hu hc'
  · have q : u ≠ v := fun q => by
      subst q
      obtain rfl := Option.some.inj (hr.symm.trans hu)
      cases r <;> cases hc <;> cases hc'
    rw [oth u q] at h0 ⊢
    obtain ⟨f, p', a1, a2, a3⟩ := h.clos u r' n f0 hu hc' h0
    exact ⟨f, p', a1, assoc_addK hk a2, a3⟩
  · show _ = optT I (NM.assoc _ ((_, p) :: _))
    rw [assoc_consE, ite_eq_right fun e => nomatch e]; exact h.node n f h1 h2

/-- **The type of a node is stored under the node**, in the frame's cell or in the table (`g'.ty`). -/
theorem FyRep.putN (h : FyRep C g m I fs e) {n f : Nat} {p : T2 × Pend2} (hg : ∀ v, g'.col 5 v = g.col 5 v) (ht : g'.ty = Memo.setTy g.ty f n (tyW I p.1))
    (hk : NM.assoc (.node n f) fs.c.t.tyf = none ∨ NM.assoc (.node n f) fs.c.t.tyf = some p) (hp : EntOK I fs (.node n f, p))
    (ho : OrgRep C m' I ((.node n f, p) :: fs.c.t.tyf)) : FyRep C g' m' I (setT (addTf (.node n f) p) fs) [] := by
  refine ⟨fun u hu => (hg u).trans (h.vz u hu), fun f' n' hf => ?_, fun q hq => ?_, fun u r' u0 hu hc' => ?_, fun u r' n' f0 hu hc' h0 => ?_, fun n' f' h1 h2 => ?_, ho, h.nhi⟩
  · rw [ht]; exact (ite_eq_right fun e => absurd hp.key.2 (by rw [← e.1]; exact Nat.not_lt.mpr hf)).trans (h.nz f' n' hf)
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.setT
    · exact (h.kok q (List.mem_append_right _ hq)).setT
  · show _ = optT I (NM.assoc _ ((_, p) :: _))
    rw [hg, assoc_consE, ite_eq_right fun e => nomatch e]; exact h.plain u r' u0 hu hc'
  · rw [hg] at h0 ⊢
    obtain ⟨f', p', a1, a2, a3⟩ := h.clos u r' n' f0 hu hc' h0
    exact ⟨f', p', a1, assoc_addK hk a2, a3⟩
  · show _ = optT I (NM.assoc _ ((_, p) :: _))
    rw [ht, assoc_consE]
    by_cases q : f' = f ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := q
      rw [ite_eq_left rfl]; exact ite_eq_left ⟨rfl, rfl⟩
    · rw [ite_eq_right fun e => q (by cases e; exact ⟨rfl, rfl⟩)]
      exact (ite_eq_right q).trans (h.node n' f' h1 h2)

/-- **The type of a closure row** is that of its node under the trimmed frame. -/
theorem FyRep.putC (hD : DomL C) (h : FyRep C g m I fs e) {v n f0 f : Nat} {r : VRec} {p : T2 × Pend2} (hv : VOK fs v) (hr : fs.vals[v]? = some r) (hc : closOf r = some (n, f0))
    (ht : TrimAt fs n f0 f) (hk : NM.assoc (.node n f) fs.c.t.tyf = some p) (hm : ∀ q, FyOwn q → m' q = m q) : FyRep C (g.put 5 v (tyW I p.1)) m' I fs e := by
  have own : (g.put 5 v (tyW I p.1)).col 5 v = tyW I p.1 := ite_eq_left ⟨rfl, rfl⟩
  have oth : ∀ u, u ≠ v → (g.put 5 v (tyW I p.1)).col 5 u = g.col 5 u := fun u q => ite_eq_right fun e => q e.2
  refine ⟨fun u hu => ?_, h.nz, h.kok, fun u r' u0 hu hc' => ?_, fun u r' n' f0' hu hc' h0 => ?_, h.node, h.org.keep hD h.kok (IdExt.refl _ _) hm, h.nhi⟩
  · rw [oth u fun e => absurd hv.2 (by rw [← e]; exact Nat.not_lt.mpr hu)]; exact h.vz u hu
  · rw [oth u fun q => ?_]; exact h.plain u r' u0 hu hc'
    subst q
    obtain rfl := Option.some.inj (hr.symm.trans hu)
    cases r <;> cases hc <;> cases hc'
  · by_cases q : u = v
    · subst q
      obtain rfl := Option.some.inj (hr.symm.trans hu)
      cases hc.symm.trans hc'
      exact ⟨f, p, ht, hk, own⟩
    · rw [oth u q] at h0 ⊢; exact h.clos u r' n' f0' hu hc' h0

/-- An entry that is there already is written again (in the model only). -/
theorem FyRep.dup (h : FyRep C g m I fs []) {k : TKey} {p : T2 × Pend2} (hk : NM.assoc k fs.c.t.tyf = some p) : FyRep C g m I (setT (addTf k p) fs) [] := by
  have e : ∀ key, NM.assoc key ((k, p) :: fs.c.t.tyf) = NM.assoc key fs.c.t.tyf := fun key => by
    rw [assoc_consE]
    by_cases q : key = k
    · subst q; rw [ite_eq_left rfl, hk]
    · rw [ite_eq_right q]
  refine ⟨h.vz, h.nz, fun q hq => ?_, fun v r v0 hv hr => ?_, fun v r n f0 hv hr h0 => ?_, fun n f h1 h2 => ?_, h.org.dup hk, h.nhi⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact (h.kok _ (NM.assoc_mem hk)).setT
    · exact (h.kok q hq).setT
  · exact (h.plain v r v0 hv hr).trans (congrArg _ (e _).symm)
  · obtain ⟨f, p', a1, a2, a3⟩ := h.clos v r n f0 hv hr h0
    exact ⟨f, p', a1, (e _).trans a2, a3⟩
  · exact (h.node n f h1 h2).trans (congrArg _ (e _).symm)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.FyRep.keep
#print axioms ConPanqueque.Lift.Stores.FyRep.putV
#print axioms ConPanqueque.Lift.Stores.FyRep.putN
#print axioms ConPanqueque.Lift.Stores.FyRep.putC
#print axioms ConPanqueque.Lift.Stores.FyRep.dup
#print axioms ConPanqueque.Lift.Stores.TrimAt.of
#print axioms ConPanqueque.Lift.Stores.OrgRep.none
