import ConPanqueque.Lift.Trial.BasPins
import ConPanqueque.Lift.Trial.SrcBlk

/-!
# Trial: the four blocks of the basis text

The basis text ends with the records of `Eq`, `Nat`, `Empty` and `False`.  **`bas_blk`**: the saved record number `k` of that text is an inductive block, and con-leche's constants of it are those of its own basis block number `k` (`BasisKind.decls`), but for the capabilities of the types, which nothing compares.
-/

namespace ConPanqueque.Lift.EvalJ
open ConLeche ConLeche.Frontend ConLeche.Json ConPanqueque.Lift.Txt ConPanqueque.Lift.Front

/-- The declarations' records of a text. -/
def dcsK : Nat → List UInt8 → (List DeclRec → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, [], k => k []
  | n + 1, c :: l, k =>
    let (a, b) := cutL (c :: l)
    fBs a fun a => match fLine 1000 a with
    | none => false
    | some (.decl d) => dcsK n b fun ds => k (d :: ds)
    | some _ => dcsK n b k

/-- **Nothing that is known gets lost.** -/
theorem le_rec {st st1 : StateD} {r : LineRec} (ha : applyRecord st r = .ok (.inl st1)) : StLe st st1 := by
  cases r with
  | header => cases ha; exact .refl _
  | decl d => obtain ⟨x, -, rfl⟩ := processLineCoreD_ok ha; exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  | name i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨n, a1, h2⟩ := bnd_ok h1
    obtain ⟨u, a2, h3⟩ := bnd_ok h2
    cases h3
    exact ⟨fun _ _ h => get?_insert_fresh (StateD.freshName_ok a2) h, fun _ _ h => h, fun _ _ h => h⟩
  | level i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨u, a2, h2⟩ := bnd_ok h1
    obtain ⟨n, a1, h3⟩ := bnd_ok h2
    cases h3
    have hb : st.levels.bound i = false := by
      unfold StateD.freshLevel at a2
      split at a2
      · cases a2
      · next hb => simpa using hb
    exact ⟨fun _ _ h => h, fun _ _ h => get?_insert_fresh hb h, fun _ _ h => h⟩
  | expr i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨u, a2, h2⟩ := bnd_ok h1
    obtain ⟨n, a1, h3⟩ := bnd_ok h2
    cases h3
    exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => get?_insert_fresh (StateD.freshExpr_ok a2) h⟩

/-- The records `ds` have made the declarations `Ds`. -/
inductive Mde (st' : StateD) : List DeclRec → List Declaration → Prop
  | nil : Mde st' [] []
  | cons {st0 : StateD} {d : DeclRec} {D : Declaration} {ds : List DeclRec} {Ds : List Declaration} (h1 : StLe st0 st') (h2 : declOf st0.lk d = .ok (.inl D)) (h3 : Mde st' ds Ds) : Mde st' (d :: ds) (D :: Ds)

theorem lineOf_cut {c : UInt8} {l ln : List UInt8} (h : LineOf (c :: l) ln) : ln = (cutL (c :: l)).1 ∨ LineOf (cutL (c :: l)).2 ln := by
  obtain ⟨rs, l', h1, h2⟩ := h
  generalize e : c :: l = x at h1 ⊢
  cases h1 with
  | nil => rw [cutL_line _ _ h2]; exact .inl rfl
  | cons a b hs => rw [cutL_line _ _ b]; exact .inr ⟨_, l', hs, h2⟩

/-- **The declarations of a text come from its records, in their order.** -/
theorem dcsK_ok : ∀ (m : Nat) {st st' : StateD} {k : List DeclRec → Bool} {l : List UInt8} {n : Nat}, n ≠ 0 → parseLines st l n = some st' → dcsK m l k = true →
    StLe st st' ∧ ∃ ds Ds, k ds = true ∧ st'.decls.toList = st.decls.toList ++ Ds ∧ Mde st' ds Ds ∧ ∀ ln d, LineOf l ln → lineRecord ln = some (.decl d) → d ∈ ds
  | 0, _, _, _, _, _, _, _, h => nomatch h
  | m + 1, st, st', k, [], n, _, h, h' => by
    rw [parseLines] at h; cases h
    refine ⟨.refl _, [], [], h', by simp, .nil, fun ln d hl _ => ?_⟩
    obtain ⟨rs, l', h1, -⟩ := hl
    generalize e1 : ([] : List UInt8) = x at h1
    generalize e2 : ln ++ 10 :: l' = y at h1
    cases h1 with
    | nil => subst e1; exact absurd e2 (by simp)
    | cons a b hs => exact absurd e1 (by simp)
  | m + 1, st, st', k, c :: l, n, hn, h, h' => by
    obtain ⟨e1, e2⟩ := cutL_ok (c :: l)
    have go : ∀ {st1 : StateD} {k1 : List DeclRec → Bool}, StLe st st1 → (match h : (c :: l).dropWhile (· != 10) with | [] => some st1 | _ :: rest => parseLines st1 rest (n + 1)) = some st' → dcsK m (cutL (c :: l)).2 k1 = true →
        StLe st1 st' ∧ ∃ ds Ds, k1 ds = true ∧ st'.decls.toList = st1.decls.toList ++ Ds ∧ Mde st' ds Ds ∧ ∀ ln d, LineOf (cutL (c :: l)).2 ln → lineRecord ln = some (.decl d) → d ∈ ds := by
      intro st1 k1 _ g g'
      rw [e2] at g' ⊢
      split at g
      · next e =>
        rw [e] at g' ⊢; cases g
        cases m with
        | zero => cases g'
        | succ m => exact dcsK_ok (m + 1) (n := 1) (by decide) (by rw [List.drop_nil, parseLines]; rfl) g'
      · next x rest e => rw [e] at g' ⊢; exact dcsK_ok m (Nat.succ_ne_zero _) g g'
    unfold dcsK at h'
    simp only [fBs_eq] at h'
    split at h'
    · cases h'
    · next d a1 =>
      rw [e1] at a1
      rw [parseLines, ite_eq_right (by simp), fLine_ok a1] at h
      simp only at h
      split at h
      · cases h
      · next st1 a3 =>
        have a3 := applyOk_rec hn a3
        obtain ⟨D, hD, rfl⟩ := processLineCoreD_ok a3
        obtain ⟨g1, ds, Ds, g2, g3, g4, g5⟩ := go (le_rec a3) h h'
        refine ⟨(le_rec a3).trans g1, d :: ds, D :: Ds, g2, by rw [g3]; simp [pushDecl], .cons ((le_rec a3).trans g1) hD g4, fun ln d' hl hr => ?_⟩
        rcases lineOf_cut hl with rfl | hl
        · rw [e1, fLine_ok a1] at hr; cases hr; exact .head _
        · exact .tail _ (g5 ln d' hl hr)
    · next r a0 a1 =>
      rw [e1] at a1
      rw [parseLines, ite_eq_right (by simp), fLine_ok a1] at h
      simp only at h
      split at h
      · cases h
      · next st1 a3 =>
        have a3 := applyOk_rec hn a3
        obtain ⟨g1, ds, Ds, g2, g3, g4, g5⟩ := go (le_rec a3) h h'
        refine ⟨(le_rec a3).trans g1, ds, Ds, g2, by rw [g3, decls_rec a3 a0], g4, fun ln d' hl hr => ?_⟩
        rcases lineOf_cut hl with rfl | hl
        · rw [e1, fLine_ok a1] at hr; exact absurd (Option.some.inj hr) (a0 d')
        · exact g5 ln d' hl hr
end ConPanqueque.Lift.EvalJ

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.EvalJ ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend

/-- The common part. -/
def cvA (T : Tbs) (c : CVRec) (v : ConstantVal) : Bool := nmA T.N c.name v.name && (lkK T.E c.type (fun e => eqE e v.type) && lpA T.N c.levelParams v.levelParams)

/-- A rule. -/
def ruAK (T : Tbs) (u : RuleRec) (v : RecRule) : Bool := nmA T.N u.ctor v.ctor && (decide (u.nfields = v.nfields) && (lkK T.E u.rhs (fun e => eqE e v.rhs) && match v.fire with | .plain => true | _ => false))

/-- Both lists, one by one. -/
def zpA {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && zpA p as bs
  | _, _ => false

/-- A constructor of the type `t`. -/
def ctA (T : Tbs) (t : Nat) (c : IndCtorRec) : ConstantInfo → Bool
  | .ctorInfo v nP nF I => cvA T c.cv v && (decide (c.numParams = nP) && (decide (c.numFields = nF) && nmA T.N t I))
  | _ => false

/-- A recursor. -/
def rcA (T : Tbs) (r : IndRecRec) : ConstantInfo → Bool
  | .recInfo v mI rP isK rules => cvA T r.cv v && (decide (r.numParams + r.numMotives + r.numMinors + r.numIndices = mI) && (decide (r.numParams + r.numMotives + r.numMinors = rP) && (decide (r.k = isK) && zpA (ruAK T) r.rules rules)))
  | _ => false

/-- The constructor named `u` is `c`, whichever record it is. -/
def ccA (T : Tbs) (t : Nat) (cts : List IndCtorRec) (u : Nat) (c : ConstantInfo) : Bool := nmA T.N u c.name && cts.all fun r => lkK T.N r.cv.name fun x => !eqN x c.name || ctA T t r c

/-- The block `d` is `p`. -/
def bkA (T : Tbs) (d : DeclRec) (p : List ConstantInfo) : Bool :=
  match d with
  | .ind [t] cts rcs => match p with
    | .indInfo v _ :: p => cvA T t.cv v && (zpA (ccA T t.cv.name cts) t.ctors (p.take t.ctors.length) && zpA (rcA T) rcs (p.drop t.ctors.length))
    | _ => false
  | _ => false

/-- The four blocks. -/
def bksA (T : Tbs) (ds : List DeclRec) : Bool := zpA (fun d (k : BasisKind) => bkA T d k.decls) ds kinds

set_option maxRecDepth 1000000 in
theorem blkV : evK 300 basT T0 (fun T => dcsK 300 basT (bksA T)) = true := by decide +kernel

theorem eqN_rfl : ∀ a : Name, eqN a a = true
  | .anonymous => rfl
  | .str p s => by simp [eqN, eqN_rfl p]
  | .num p s => by simp [eqN, eqN_rfl p]

section
variable {st : StateD} {T : Tbs}

theorem gn_get {i : Nat} {n : Name} (h : st.names.get? i = some n) : gn st.name i = n := by unfold gn; rw [name_ok h]; rfl
theorem ge_get {i : Nat} {n : Expr} (h : st.exprs.get? i = some n) : ge st.expr i = n := by unfold ge; rw [expr_ok h]; rfl

theorem nmA_gn (h : Cov st T) {i : Nat} {n : Name} (e : nmA T.N i n = true) : gn st.name i = n := gn_get (nmA_ok h.N e)
theorem exA_ge (h : Cov st T) {i : Nat} {t : Expr} (e : lkK T.E i (fun x => eqE x t) = true) : ge st.expr i = t := by
  obtain ⟨x, h1, h2⟩ := lkK_ok e
  rw [← eqE_ok h2]; exact ge_get (h.E _ h1)

theorem lpA_gn (h : Cov st T) : ∀ {is : List Nat} {ns : List Name}, lpA T.N is ns = true → is.map (gn st.name) = ns
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | i :: is, n :: ns, e => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 e; rw [List.map_cons, nmA_gn h h1, lpA_gn h h2]

theorem cvA_ok (h : Cov st T) {c : CVRec} {v : ConstantVal} (e : cvA T c v = true) : (⟨gn st.name c.name, c.levelParams.map (gn st.name), ge st.expr c.type⟩ : ConstantVal) = v := by
  unfold cvA at e; simp only [Bool.and_eq_true] at e
  rw [nmA_gn h e.1, exA_ge h e.2.1, lpA_gn h e.2.2]

theorem zpA_map {α β γ : Type} {p : α → β → Bool} {f : α → γ} {g : β → γ} (H : ∀ a b, p a b = true → f a = g b) : ∀ {as : List α} {bs : List β}, zpA p as bs = true → as.map f = bs.map g
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | a :: as, b :: bs, e => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 e; rw [List.map_cons, List.map_cons, H a b h1, zpA_map H h2]

theorem zpA_get {α β : Type} {p : α → β → Bool} : ∀ {as : List α} {bs : List β}, zpA p as bs = true → as.length = bs.length ∧ ∀ i (h : i < as.length) (h' : i < bs.length), p as[i] bs[i] = true
  | [], [], _ => ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | a :: as, b :: bs, e => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨g1, g2⟩ := zpA_get h2
    refine ⟨congrArg (· + 1) g1, fun i h h' => ?_⟩
    cases i with
    | zero => exact h1
    | succ i => exact g2 i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

/-- **The constants of an accepted record are the pinned ones**, in whatever order `ks` its constructors stand. -/
theorem bkA_ok (h : Cov st T) {d : DeclRec} {p : List ConstantInfo} (e : bkA T d p = true) : ∃ t cts rcs, d = .ind [t] cts rcs ∧
    ∀ ks : List Nat, ks.length = t.ctors.length → (∀ j (h1 : j < ks.length) (h2 : j < t.ctors.length), ∃ hk : ks[j] < cts.length, gn st.name t.ctors[j] = gn st.name cts[ks[j]].cv.name) → ∀ os : List (IndCtorRec × Name),
      os.length = ks.length → (∀ j (h1 : j < os.length) (h2 : j < ks.length), os[j].2 = gn st.name t.cv.name ∧ cts[ks[j]]? = some os[j].1) → (blkC st.name st.expr [t] os rcs).map noCaps = p.map noCaps := by
  unfold bkA at e
  split at e
  · next t cts rcs =>
    split at e
    · next v cp p =>
      simp only [Bool.and_eq_true] at e
      obtain ⟨e1, e2, e3⟩ := e
      refine ⟨t, cts, rcs, rfl, fun ks k1 k2 os o1 o2 => ?_⟩
      obtain ⟨z1, z2⟩ := zpA_get e2
      unfold blkC
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Function.comp_def, noCaps]
      rw [cvA_ok h e1]
      refine congrArg _ ?_
      conv => rhs; rw [← List.take_append_drop t.ctors.length p, List.map_append]
      congr 1
      · refine List.ext_getElem (by rw [List.length_map, List.length_map]; omega) fun j j1 j2 => ?_
        rw [List.length_map] at j1 j2
        rw [List.getElem_map, List.getElem_map]
        have q := z2 j (by omega) j2
        generalize (p.take t.ctors.length)[j] = c at q ⊢
        unfold ccA at q
        obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
        obtain ⟨hk, a1⟩ := k2 j (by omega) (by omega)
        obtain ⟨b1, b2⟩ := o2 j j1 (by omega)
        rw [List.getElem?_eq_getElem hk] at b2
        have b2 := Option.some.inj b2
        obtain ⟨x, x1, x2⟩ := lkK_ok (List.all_eq_true.1 q2 _ (List.getElem_mem hk))
        have xn : x = c.name := (gn_get (h.N _ x1)).symm.trans (a1.symm.trans (nmA_gn h q1))
        rw [xn, eqN_rfl] at x2
        rw [b1, ← b2]
        cases c with
        | ctorInfo v nP nF I =>
          simp only [ctA, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at x2
          obtain ⟨x2, x3, x4, x5⟩ := x2
          rw [cvA_ok h x2, x3, x4, nmA_gn h x5]; rfl
        | _ => cases x2
      · refine zpA_map (fun r c q => ?_) e3
        cases c with
        | recInfo v mI rP isK rules =>
          simp only [rcA, Bool.and_eq_true, decide_eq_true_eq] at q
          obtain ⟨x2, x3, x4, x5, x6⟩ := q
          have ru : r.rules.map (fun u : RuleRec => RecRule.mk (gn st.name u.ctor) u.nfields .plain (ge st.expr u.rhs)) = rules.map id := zpA_map (fun u v q => by
            simp only [ruAK, Bool.and_eq_true, decide_eq_true_eq] at q
            obtain ⟨y1, y2, y3, y4⟩ := q
            rw [nmA_gn h y1, y2, exA_ge h y3]
            split at y4
            · next e => rw [← e]; rfl
            · cases y4) x6
          rw [cvA_ok h x2, x3, x4, x5, ru, List.map_id]; rfl
        | _ => cases q
    · cases e
  · cases e

/-- **The first name of a block's declaration.** -/
theorem decl_hd {nm : Nat → M Name} {lv : Nat → M Level} {ex : Nat → M Expr} {t : IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec} {D : Declaration} (h : declOfF nm lv ex (.ind [t] cts rcs) = .ok (.inl D)) :
    ∃ cis npd n, D = .indDecl cis npd ∧ nm t.cv.name = .ok n ∧ cis.head?.map (·.name) = some n := by
  unfold declOfF at h
  try dsimp only at h
  obtain ⟨v, h1, h⟩ := bnd_ok h
  cases v with
  | inl v => cases h
  | inr v =>
    obtain ⟨cts', npd⟩ := v
    obtain ⟨D', h2, h⟩ := bnd_ok h
    cases h
    unfold indBlockOfF at h2
    obtain ⟨types, a1, h2⟩ := bnd_ok h2
    obtain ⟨ctors, a2, h2⟩ := bnd_ok h2
    obtain ⟨recs, a3, h2⟩ := bnd_ok h2
    cases h2
    rw [List.mapM_cons] at a1
    obtain ⟨c, b1, a1⟩ := bnd_ok a1
    obtain ⟨cs, b2, a1⟩ := bnd_ok a1
    cases a1
    obtain ⟨cv, c1, b1⟩ := bnd_ok b1
    cases b1
    unfold cvOfF at c1
    obtain ⟨n, d1, c1⟩ := bnd_ok c1
    obtain ⟨ty, d2, c1⟩ := bnd_ok c1
    obtain ⟨lps, d3, c1⟩ := bnd_ok c1
    cases c1
    exact ⟨_, _, n, rfl, d1, rfl⟩

theorem mde_get {ds : List DeclRec} {Ds : List Declaration} (h : Mde st ds Ds) : ds.length = Ds.length ∧ ∀ i (h1 : i < ds.length) (h2 : i < Ds.length), ∃ st0, StLe st0 st ∧ declOf st0.lk ds[i] = .ok (.inl Ds[i]) := by
  induction h with
  | nil => exact ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | cons a b _ ih =>
    refine ⟨congrArg (· + 1) ih.1, fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact ⟨_, a, b⟩
    | succ i => exact ih.2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem stLe_gn {st0 : StateD} (h : StLe st0 st) {u : Nat} {n : Name} (e : st0.name u = .ok n) : Txt.gn st.name u = n := by
  unfold StateD.name at e
  split at e
  · next x hx => cases e; exact gn_get (h.names _ _ hx)
  · cases e

theorem kinds_inj : ∀ j, j < 4 → ∀ k, k < 4 → (kinds.map fun k => k.decls.head?.map (·.name))[j]? = (kinds.map fun k => k.decls.head?.map (·.name))[k]? → j = k := by decide +kernel

/-- The head name of a pinned block, from its record. -/
theorem bkA_hd (h : Cov st T) {d : DeclRec} {p : List ConstantInfo} (e : bkA T d p = true) {st0 : StateD} (hs : StLe st0 st) {cis : Declaration} (hd : declOf st0.lk d = .ok (.inl cis)) : ∃ c npd, cis = .indDecl c npd ∧ c.head?.map (·.name) = p.head?.map (·.name) := by
  unfold bkA at e
  split at e
  · next t cts rcs =>
    split at e
    · next v cp p =>
      simp only [Bool.and_eq_true] at e
      obtain ⟨c, npd, n, rfl, e1, e2⟩ := decl_hd hd
      have := stLe_gn hs e1
      have q := congrArg ConstantVal.name (cvA_ok h e.1)
      exact ⟨c, npd, rfl, e2.trans (congrArg some (this.symm.trans q))⟩
    · cases e
  · cases e

/-- **The text's saved record `k` is con-leche's pinned block `k`.** -/
theorem bas_blk (h : parseLines StateD.init basT 1 = some st) : ∃ T, Cov st T ∧ st.decls.size = 4 ∧ ∀ k (h1 : k < st.decls.size) (h2 : k < kinds.length) ln d st0, LineOf basT ln → lineRecord ln = some (.decl d) → StLe st0 st → declOf st0.lk d = .ok (.inl st.decls[k]) → bkA T d kinds[k].decls = true := by
  have c0 : Cov StateD.init T0 := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => nomatch hx⟩ <;> · rcases List.mem_singleton.1 hx with rfl; rfl
  obtain ⟨T, hT, e⟩ := evK_ok 300 (by decide) c0 h blkV
  obtain ⟨-, ds, Ds, e1, e2, e3, e4⟩ := dcsK_ok 300 (by decide) h e
  obtain ⟨z1, z2⟩ := zpA_get e1
  obtain ⟨m1, m2⟩ := mde_get e3
  have e2 : st.decls.toList = Ds := e2
  have k4 : kinds.length = 4 := rfl
  have sz : st.decls.size = 4 := by rw [← Array.length_toList, e2, ← m1, z1]; rfl
  refine ⟨T, hT, sz, fun k h1 h2 ln d st0 l1 l2 l3 l4 => ?_⟩
  obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem (e4 ln d l1 l2)
  have j2 : j < kinds.length := by omega
  have bj := z2 j j1 j2
  have bk := z2 k (by omega) h2
  obtain ⟨st1, s1, s2⟩ := m2 k (by omega) (by omega)
  have eD : Ds[k]'(by omega) = st.decls[k] := by subst e2; rw [Array.getElem_toList]
  rw [eD] at s2
  obtain ⟨c, npd, a1, a2⟩ := bkA_hd hT bj l3 l4
  obtain ⟨c', npd', b1, b2⟩ := bkA_hd hT bk s1 s2
  obtain ⟨rfl, -⟩ := Declaration.indDecl.inj (a1.symm.trans b1)
  have : j = k := kinds_inj j (by omega) k (by omega) (by rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem j2, List.getElem?_eq_getElem h2]; exact congrArg some (a2.symm.trans b2))
  subst this
  exact bj
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.bas_blk
#print axioms ConPanqueque.Lift.EvalJ.dcsK_ok
#print axioms ConPanqueque.Lift.Front.blkV
#print axioms ConPanqueque.Lift.Front.bkA_ok
