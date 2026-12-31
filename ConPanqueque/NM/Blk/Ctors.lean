import ConPanqueque.NM.Blk.Inds
import ConLeche.Model.Inductives.InstTele
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Verify.Inductives.DirectInv

/-!
# The constructors of a block

**`instPis_seq`**: what is under a telescope at given values.  **`resid_open`**: the shape of a constructor's result,
opened.  **`Asked.dom`**: the sort of a variable's type, from a question.  **`fieldSorts_ok`**, **`sumCtor_ok`**,
**`blockCtors_ok`**: stage 2 from the answers.
-/

namespace NM.Blk
open ConLeche ConLeche.Model ConLeche.Semantics ConLeche.Verify

theorem instPis_append : ∀ {as bs : List Expr} {e r r' : Expr} {ds ds' : List Expr}, Expr.instPisAt as e = some (ds, r) → Expr.instPisAt bs r = some (ds', r') → Expr.instPisAt (as ++ bs) e = some (ds ++ ds', r')
  | [], bs, e, r, r', ds, ds', h, h' => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact h'
  | a :: as, bs, e, r, r', ds, ds', h, h' => by
    cases e with
    | forallE dom body =>
      simp only [Expr.instPisAt, Option.map_eq_some_iff] at h
      obtain ⟨⟨d1, r1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      show (Expr.instPisAt (as ++ bs) _).map _ = _
      rw [instPis_append h1 h']; rfl
    | _ => exact nomatch h

/-- **What is under a telescope at given values.** -/
theorem instPis_seq : ∀ {as : List Expr} {e r body : Expr} {ds bs : List Expr}, Expr.instPisAt as e = some (ds, r) → e.stripPis as.length = some (bs, body) → r = Expr.instSeq as (as.length - 1) body
  | [], e, r, body, ds, bs, h, h' => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h'
    rw [← h.2, ← h'.2]; rfl
  | a :: as, e, r, body, ds, bs, h, h' => by
    cases e with
    | forallE dom b =>
      simp only [Expr.instPisAt, Option.map_eq_some_iff] at h
      obtain ⟨⟨d1, r1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at h'
      obtain ⟨⟨b1, body1⟩, h3, h4⟩ := h'
      simp only [Prod.mk.injEq] at h4
      obtain ⟨-, rfl⟩ := h4
      have hs : ∃ q, (b.instantiate1 a).stripPis as.length = some q := Option.isSome_iff_exists.1 (Expr.stripPis_instantiate1_isSome as.length 0 (by rw [h3]; rfl))
      obtain ⟨⟨b2, body2⟩, h5⟩ := hs
      obtain ⟨e1, -⟩ := Expr.stripPis_instantiate1_eq as.length 0 h3 h5
      have := instPis_seq h1 h5
      rw [this, e1, Nat.zero_add]; rfl
    | _ => exact nomatch h

/-! ### Resolved and closed -/

theorem instPis_res {env : Env} : ∀ {as : List Expr} {e r : Expr} {ds : List Expr}, Expr.instPisAt as e = some (ds, r) → (∀ a ∈ as, a.constsResolve env = true) → e.constsResolve env = true → (∀ d ∈ ds, d.constsResolve env = true) ∧ r.constsResolve env = true
  | [], e, r, ds, h, _, he => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ q => (nomatch q), he⟩
  | a :: as, e, r, ds, h, ha, he => by
    cases e with
    | forallE dom b =>
      simp only [Expr.instPisAt, Option.map_eq_some_iff] at h
      obtain ⟨⟨d1, r1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [Expr.constsResolve, Bool.and_eq_true] at he
      obtain ⟨k1, k2⟩ := instPis_res h1 (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (constsResolve_instantiate1_of (ha a List.mem_cons_self) b 0 he.2)
      exact ⟨fun d hd => (List.mem_cons.1 hd).elim (fun q => q ▸ he.1) (k1 d), k2⟩
    | _ => exact nomatch h

theorem openPis_res {env : Env} : ∀ {n : Nat} {e r : Expr} {i : Nat} {fvs : List Expr}, openPisAtFvars n e i = some (fvs, r) → e.constsResolve env = true → (∀ x ∈ fvs, x.constsResolve env = true ∧ x.fvarTypeD.constsResolve env = true) ∧ r.constsResolve env = true
  | 0, e, r, i, fvs, h, he => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ q => (nomatch q), he⟩
  | n + 1, e, r, i, fvs, h, he => by
    cases e with
    | forallE dom b =>
      simp only [openPisAtFvars] at h
      split at h
      · rename_i fvs' e' q
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Expr.constsResolve, Bool.and_eq_true] at he
        have hv : (Expr.fvar i dom).constsResolve env = true := by simp only [Expr.constsResolve]; exact he.1
        obtain ⟨k1, k2⟩ := openPis_res q (constsResolve_instantiate1_of hv b 0 he.2)
        exact ⟨fun x hx => (List.mem_cons.1 hx).elim (fun q => q ▸ ⟨hv, he.1⟩) (k1 x), k2⟩
      · exact nomatch h
    | _ => exact nomatch h

theorem args_res {env : Env} : ∀ {e : Expr}, e.constsResolve env = true → ∀ a ∈ e.getAppArgs, a.constsResolve env = true := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h x hx
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf h.1 x hx
    · exact h.2
  | _ => intro _ x hx; exact nomatch hx

/-! ### The result of a constructor -/

/-- **The result of a constructor, opened**: the family at the parameters' variables and `nIdx` more arguments. -/
theorem resid_open {T : Name} {lps : List Name} {nP nF nIdx : Nat} {cT cbody tr crest xr : Expr} {bs tv ds xv : List Expr} {tT : Expr} (h1 : cT.stripPis (nP + nF) = some (bs, cbody)) (h2 : structCtorResidOk T lps nP nF nIdx cbody = true)
    (h3 : openPisAtFvars nP tT 0 = some (tv, tr)) (h4 : Expr.instPisAt tv cT = some (ds, crest)) (h5 : openPisAtFvars nF crest nP = some (xv, xr)) :
    xr.getAppFn = .const T (lps.map .param) ∧ xr.getAppArgs.take nP = tv ∧ xr.getAppArgs.length = nP + nIdx := by
  obtain ⟨l1, v1⟩ := openPisAtFvars_vars _ h3
  obtain ⟨l2, v2⟩ := openPisAtFvars_vars _ h5
  have hl : (tv ++ xv).length = nP + nF := by rw [List.length_append, l1, l2]
  have e := instPis_seq (instPis_append h4 (instPis_self h5)) (by rw [hl]; exact h1)
  rw [hl] at e
  simp only [structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨es, he, hes⟩ := residual_shape h2.1.1 h2.2 h2.1.2
  have cl : ∀ a ∈ tv ++ xv, a.looseBVarsBounded 0 = true := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    · obtain ⟨_, rfl⟩ := v1 j a hj; rfl
    · obtain ⟨_, rfl⟩ := v2 j a hj; rfl
  have hps : (structPsAt nF nP).map (Expr.instSeq (tv ++ xv) (nP + nF - 1) ·) = tv := by
    refine List.ext_getElem (by simp [structPsAt, l1]) fun k k1 k2 => ?_
    have hk : k < nP := by omega
    simp only [structPsAt, List.getElem_map, List.getElem_range]
    have := Expr.instSeq_bvar (tv ++ xv) (nP + nF - 1) (nF + nP - 1 - k) cl (by omega) (by omega)
    rw [show nP + nF - 1 - (nF + nP - 1 - k) = k by omega, List.getElem?_append_left (by omega), List.getElem?_eq_getElem k2] at this
    exact (Option.some.inj this).symm
  have e' : xr = Expr.mkAppN (.const T (lps.map .param)) (tv ++ es.map (Expr.instSeq (tv ++ xv) (nP + nF - 1) ·)) := by
    rw [e, he, Expr.instSeq_mkAppN, Expr.instSeq_eq_self _ _ (by rfl), List.map_append, hps]
  have ha : xr.getAppArgs = tv ++ es.map (Expr.instSeq (tv ++ xv) (nP + nF - 1) ·) := by rw [e', Expr.getAppArgs_mkAppN]; rfl
  refine ⟨by rw [e', Expr.getAppFn_mkAppN]; rfl, ?_, ?_⟩
  · rw [ha, ← l1, List.take_left]
  · rw [ha, List.length_append, List.length_map, l1, hes]

/-- Under enough binders the instance exists. -/
theorem instPis_ex : ∀ {as : List Expr} {k : Nat} {e : Expr}, (e.stripPis (as.length + k)).isSome = true → ∃ ds r, Expr.instPisAt as e = some (ds, r)
  | [], k, e, _ => ⟨[], e, rfl⟩
  | a :: as, k, e, h => by
    rw [List.length_cons, show as.length + 1 + k = as.length + k + 1 by omega] at h
    cases e with
    | forallE dom b =>
      have h1 : (b.stripPis (as.length + k)).isSome = true := by
        simp only [Expr.stripPis, Option.isSome_map] at h; exact h
      obtain ⟨ds, r, h2⟩ := instPis_ex (as := as) (k := k) (Expr.stripPis_instantiate1_isSome (v := a) _ 0 h1)
      exact ⟨dom :: ds, r, by simp only [Expr.instPisAt, h2]; rfl⟩
    | _ => exact nomatch h

/-- **The residual test, argument by argument.** -/
theorem resid_ok {T : Name} {lps : List Name} {nP nF nIdx : Nat} {c : Expr} (h1 : c.getAppFn = .const T (lps.map .param)) (h2 : c.getAppArgs.length = nP + nIdx) (h3 : ∀ k, k < nP → c.getAppArgs[k]? = some (.bvar (nF + nP - 1 - k))) :
    structCtorResidOk T lps nP nF nIdx c = true := by
  simp only [structCtorResidOk, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨h1, h2⟩, List.ext_getElem? fun k => ?_⟩
  by_cases hk : k < nP
  · rw [List.getElem?_take_of_lt hk, h3 k hk]
    simp [structPsAt, hk]
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by simp [structPsAt]; omega)]

/-! ### Sorts of fields -/

universe w
variable {V : Type w} [SetTheory V]

/-- **The sort of a variable's type**, from a question about anything. -/
theorem Asked.dom {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d mode : Nat} {us : List Level} {a b : Expr} (h : Asked env M Q T cx d mode us a b) (hQ : QHasT Q T env')
    (hd : ∀ i, d ≤ i → cx i = none) {i : Nat} {U : Expr} (hi : cx i = some U) (hr : Res env' U) (hb : U.looseBVarsBounded 0 = true) (d' : Nat) : InfRow V env M env' d' U (.sort (us.getD (Q.nq + i) .zero)) := by
  have hid : i < d := Nat.lt_of_not_le fun q => by rw [hd i q] at hi; exact nomatch hi
  refine ⟨⟨hr, hb⟩, fun env'' hx m hM _ φ => ?_⟩
  have := (h.says m hM (hQ.ext hx) φ).doms (Q.nq + i) (by omega) d'
  rw [domQ_cx, hi] at this
  exact this

/-- **A checked type resolves** wherever the constants of the telescope are. -/
theorem CvQ.res {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {ps : List Name} {t : Expr} (h : CvQ env M Q T ps t) (hQ : Stg Q T env env' ps) : t.constsResolve env' = true := by
  obtain ⟨cx, d, us, h1, -⟩ := h
  exact (h1.says (hQ.qin (some ps) fun _ e => (Option.some.inj e).symm)).1

theorem fieldSorts_ok {ops : CheckerOps CheckM} {env : Env} {isProp large : Bool} {s : Level} {nP : Nat} {fvs idx : List Expr} : ∀ {n : Nat}, (∀ j, j < n → ∃ fv ty u, fvs[j]? = some fv ∧ ops.inferType env (nP + j) fv.fvarTypeD = .ok ty ∧ ops.ensureSort env (nP + j) ty = .ok u ∧
      (isProp = false → Level.leq u s = true) ∧ (isProp = true → large = true → Level.isEquiv u .zero = true ∨ idx.contains fv = true)) → checkStructFieldSortsI ops env isProp large s nP fvs idx n = .ok ()
  | 0, _ => rfl
  | n + 1, h => by
    obtain ⟨fv, ty, u, h1, h2, h3, h4, h5⟩ := h n (Nat.lt_succ_self n)
    have ih := fieldSorts_ok (ops := ops) (env := env) (isProp := isProp) (large := large) (s := s) (nP := nP) (fvs := fvs) (idx := idx) (n := n) fun j hj => h j (Nat.lt_succ_of_lt hj)
    unfold checkStructFieldSortsI
    cases isProp with
    | false => simp only [h1, h2, h3, h4 rfl, ih, unwrapOr, bind, Except.bind, pure, Except.pure, Bool.not_false, if_true, ite_true]
    | true =>
      cases large with
      | false => simp only [h1, h2, h3, ih, unwrapOr, bind, Except.bind, pure, Except.pure, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
      | true =>
        have h5 : (Level.isEquiv u .zero || idx.contains fv) = true := by rw [Bool.or_eq_true]; exact h5 rfl rfl
        simp only [h1, h2, h3, h5, ih, unwrapOr, bind, Except.bind, pure, Except.pure, Bool.not_true, Bool.false_eq_true, if_false, ite_false, if_true, ite_true]

/-- **The answer of the record at a sort**, under the bounds that the program tests. -/
theorem sortTest {env env' : Env} {M : Name → List Nat → V} {s u : Level} {d : Nat} {e fv : Expr} {idx : List Expr} {isProp large : Bool} (h : InfRow V env M env' d e (.sort u)) (h1 : isProp = false → Level.leq u s = true)
    (h2 : isProp = true → large = true → Level.isEquiv u .zero = true ∨ idx.contains fv = true) :
    ∃ ty v, (semOps V env M s).inferType env' d e = .ok ty ∧ (semOps V env M s).ensureSort env' d ty = .ok v ∧ (isProp = false → Level.leq v s = true) ∧ (isProp = true → large = true → Level.isEquiv v .zero = true ∨ idx.contains fv = true) := by
  obtain ⟨t, v, a1, a2, a3, a4⟩ := semSort_ok (s := s) h
  refine ⟨t, v, a1, a2, fun p => ?_, fun p l => (h2 p l).imp a3 id⟩
  rcases a4 (h1 p) with q | q
  · rw [Level.leq_iff]
    intro φ
    rw [Level.isEquiv_iff.1 q φ]; exact Nat.zero_le _
  · exact q

/-! ### Stage 2 -/

/-- The parameters of a constructor agree when every comparison says yes. -/
theorem sdomsAt_ok {ops : CheckerOps CheckM} {env : Env} {off : Nat} {ds doms : List Expr} : ∀ {n : Nat}, (∀ j, j < n → ∃ a b, ds[j]? = some a ∧ doms[j]? = some b ∧ ops.isDefEq env (off + j) a b = .ok true) → checkStructDomsAt ops env off ds doms n = .ok ()
  | 0, _ => rfl
  | n + 1, h => by
    obtain ⟨a, b, h1, h2, h3⟩ := h n (Nat.lt_succ_self n)
    unfold checkStructDomsAt
    simp only [h1, h2, h3, unwrapOr, bind, Except.bind, pure, Except.pure, if_true, ite_true]
    exact sdomsAt_ok fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- **One constructor.** -/
theorem sumCtor_ok {ops : CheckerOps CheckM} {env : Env} {T : Name} {lps : List Name} {nP nIdx nF : Nat} {s : Level} {isProp large : Bool} {cvC cvT : ConstantVal} {bs tv ds xv : List Expr} {cbody tr crest xr : Expr}
    (h1 : checkConstantVal ops env cvC = .ok ()) (h2 : cvC.type.stripPis (nP + nF) = some (bs, cbody)) (h3 : structCtorResidOk T lps nP nF nIdx cbody = true) (h4 : openPisAtFvars nP cvT.type 0 = some (tv, tr))
    (h5 : Expr.instPisAt tv cvC.type = some (ds, crest)) (h6 : checkStructDomsAt ops env 0 ds (tv.map Expr.fvarTypeD) nP = .ok ()) (h7 : openPisAtFvars nF crest nP = some (xv, xr)) (hrC : cvC.type.constsResolve env = true) (hrT : cvT.type.constsResolve env = true)
    (h8 : checkStructFieldSortsI ops env isProp large s nP xv (xr.getAppArgs.drop nP) nF = .ok ()) : checkSumCtor ops env env T lps nP nIdx s isProp large cvC nF cvT = .ok () := by
  obtain ⟨r1, r2, r3⟩ := resid_open h2 h3 h4 h5 h7
  have t1 := (openPis_res h4 hrT).1
  have t2 := (instPis_res h5 (fun a ha => (t1 a ha).1) hrC).2
  obtain ⟨t3, t4⟩ := openPis_res h7 t2
  have g1 : (xr.getAppFn == Expr.const T (lps.map .param) && xr.getAppArgs.take nP == tv && xr.getAppArgs.length == nP + nIdx) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨r1, r2⟩, r3⟩
  have g2 : (xv.all fun x => x.fvarTypeD.constsResolve env) = true := List.all_eq_true.2 fun x hx => (t3 x hx).2
  have g3 : ((xr.getAppArgs.drop nP).all fun e => e.constsResolve env) = true := List.all_eq_true.2 fun x hx => args_res t4 x (List.mem_of_mem_drop hx)
  unfold checkSumCtor
  simp only [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, h8, unwrapOr, bind, Except.bind, pure, Except.pure, if_true, ite_true]

theorem sumCtors_ok {ops : CheckerOps CheckM} {env : Env} {T : Name} {lps : List Name} {nP nIdx : Nat} {s : Level} {isProp large : Bool} {cvT : ConstantVal} : ∀ {l : List (ConstantVal × Nat)},
    (∀ c ∈ l, checkSumCtor ops env env T lps nP nIdx s isProp large c.1 c.2 cvT = .ok ()) → checkSumCtors ops env env T lps nP nIdx s isProp large cvT l = .ok ()
  | [], _ => rfl
  | c :: l, h => by
    have ih := sumCtors_ok (l := l) fun c hc => h c (List.mem_cons_of_mem _ hc)
    unfold checkSumCtors
    simp only [h c List.mem_cons_self, ih, bind, Except.bind]

/-- **Stage 2.** -/
theorem blockCtors_ok {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} : ∀ {l : List MemberShape},
    (∀ ms ∈ l, ∀ c ∈ ms.ctors, checkSumCtor ops env env ms.cvT.name p.lps p.nP ms.nIdx p.resSort p.isProp p.large c.1 c.2 ms.cvT = .ok ()) → checkBlockCtors ops env env p l = .ok ()
  | [], _ => rfl
  | ms :: l, h => by
    have ih := blockCtors_ok (l := l) fun c hc => h c (List.mem_cons_of_mem _ hc)
    unfold checkBlockCtors
    simp only [sumCtors_ok (h ms List.mem_cons_self), ih, bind, Except.bind]
end NM.Blk
#print axioms NM.Blk.resid_open
#print axioms NM.Blk.sumCtor_ok
#print axioms NM.Blk.blockCtors_ok
#print axioms NM.Blk.sortTest
#print axioms NM.Blk.Asked.dom
