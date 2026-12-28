import ConPanqueque.Lift.Trial.BkHy

/-!
# Trial: matching the classes against the table, the pure side

A class matches a recorded instantiation by plain comparisons, so **`targetClassMatch`** (`clB`), **`targetMajorNfs`** and **`classesNfs`** are total functions, whatever the operations are.
**`k53_of`**, **`nodes_of`**, **`fields_of`**, **`kds_of`**, **`ctorOf_of`**: what a run of `classCtorOf` asks for, point by point.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

/-! ### A class against an instantiation -/

/-- The parameters are the same terms at `tv`. -/
def parB (tv : List Expr) : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ tv.length) && decide (b.fvarB ≤ tv.length)) && (targetCanonParams tv a == targetCanonParams tv b && parB tv as bs)
  | _, _ => false

theorem parB_eq {ops : CheckerOps CheckM} {env : Env} {d : Nat} {absM : Expr → Expr} {tv : List Expr} : ∀ as bs : List Expr, targetParamsDefEq ops env d absM tv as bs = .ok (parB tv as bs)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold targetParamsDefEq parB
    rw [parB_eq as bs]
    split
    · rename_i h
      rw [h, Bool.true_and]
      split
      · rename_i h2; rw [h2, Bool.true_and]
      · rename_i h2; rw [Bool.eq_false_iff.2 h2]; rfl
    · rename_i h; rw [Bool.eq_false_iff.2 h]; rfl

theorem parB_len {tv : List Expr} : ∀ {as bs : List Expr}, as.length ≠ bs.length → parB tv as bs = false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by unfold parB; rw [parB_len (as := as) (bs := bs) fun e => h (by simp [e]), Bool.and_false, Bool.and_false]

/-- `targetClassMatch` at the openers `tv`. -/
def clB (tv : List Expr) (us : List Level) (ds : List Expr) (lvls : List Level) (eds : List Expr) : Bool := Level.isEquivList us lvls && parB tv ds eds

theorem clB_eq {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts tv : List Expr} {us lvls : List Level} {ds eds : List Expr} : targetClassMatch ops env p fts tv us ds lvls eds = .ok (clB tv us ds lvls eds) := by
  unfold targetClassMatch clB
  rw [parB_eq]
  cases h : Level.isEquivList us lvls <;> rfl

/-- An entry of the table is one of the class's. -/
def nfE (tv : List Expr) (M : TargetMajor) (e : NestCtorNf) : Bool := M.ctors.any (·.1.name == e.ctor) && clB tv M.lvls M.ds e.lvls e.ds

theorem nfE_eq {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts tv : List Expr} (M : TargetMajor) : ∀ tbl : List NestCtorNf, targetMajorNfs ops env p fts tv M.lvls M.ds M.ctors tbl = .ok (tbl.filter (nfE tv M))
  | [] => rfl
  | e :: es => by
    unfold targetMajorNfs
    rw [nfE_eq M es, clB_eq, List.filter_cons]
    unfold nfE
    cases h : M.ctors.any (·.1.name == e.ctor) with
    | false => rfl
    | true => cases h2 : clB tv M.lvls M.ds e.lvls e.ds <;> rfl

/-- A class with its entries. -/
def clN (tv : List Expr) (tbl : List NestCtorNf) (M : TargetMajor) : TargetMajor := { M with nfs := tbl.filter (nfE tv M) }

theorem clN_eq {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts tv : List Expr} {tbl : List NestCtorNf} : ∀ Ms : List TargetMajor, (∀ M ∈ Ms, M.pfvs = tv) → classesNfs ops env p fts tbl Ms = .ok (Ms.map (clN tv tbl))
  | [], _ => rfl
  | M :: Ms, h => by
    unfold classesNfs
    obtain rfl := h M (.head _)
    rw [clN_eq Ms fun N hN => h N (.tail _ hN), nfE_eq]; rfl

/-! ### One field at one node -/

theorem k53_of {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {Mc : TargetMajor} {tele teleW : List Expr} {maj f leafW : Expr} {I : Name} {us us' : List Level}
    (h1 : f.stripPis tele.length = some (teleW, leafW)) (h2 : teleW.map Expr.eraseFVarTys = tele.map Expr.eraseFVarTys) (h3 : leafW.getAppFn = .const I us') (h4 : maj.getAppFn = .const I us)
    (h5 : leafW.getAppArgs.length = maj.getAppArgs.length) (h6 : (leafW.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys = (maj.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys)
    (h7 : (Expr.mkAppN (.const I us') (leafW.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 = true) (h8 : clB Mc.pfvs Mc.lvls Mc.ds us' (leafW.getAppArgs.take Mc.nPc) = true) :
    targetK53 ops env p fts Mc tele maj f = .ok true := by
  unfold targetK53
  rw [h1]
  dsimp only
  rw [ite_eq_right (by rw [h2]; simp), h3, h4]
  dsimp only
  rw [ite_eq_left (by rw [h6, h7, h5]; simp), clB_eq, h8]

theorem nodes_of {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {Mc : TargetMajor} {tele : List Expr} {leaf : Expr} {fvs : List Expr} {i : Nat} {c : Name} :
    ∀ {E : List NestCtorNf}, (∀ e ∈ E, ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧ targetK53 ops env p fts Mc tele leaf f = .ok true) → classNodesAgree ops env p fts Mc tele leaf fvs i c E = .ok ()
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨f, h1, h2⟩ := h e (.head _)
    unfold classNodesAgree
    simp only [h1]
    rw [h2]
    exact nodes_of fun e' h' => h e' (.tail _ h')

/-- A recursive field lands at its class at every node. -/
def FldOk (ops : CheckerOps CheckM) (env : Env) (p : BlockShape) (fts : List Expr) (Ms : List TargetMajor) (fvs : List Expr) (E : List NestCtorNf) (i : Nat) : ClassField → Prop
  | .ordinary => True
  | .recursive t tele => ∃ tb leaf, (fvs.getD i default).fvarTypeD.stripPis tele = some (tb, leaf) ∧ classLeafAt (Ms.getD t default) leaf = true ∧
      ∀ e ∈ E, ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧ targetK53 ops env p fts (Ms.getD t default) tb leaf f = .ok true

theorem fields_of {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {Ms : List TargetMajor} {fvs : List Expr} {c : Name} {E : List NestCtorNf} :
    ∀ {ks : List ClassField} {i : Nat}, (∀ j (h : j < ks.length), FldOk ops env p fts Ms fvs E (i + j) ks[j]) → classFieldsAgree ops env p fts Ms fvs c E i ks = .ok ()
  | [], _, _ => rfl
  | k :: ks, i, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    have ht : ∀ j (hj : j < ks.length), FldOk ops env p fts Ms fvs E (i + 1 + j) ks[j] := fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    cases k with
    | ordinary => unfold classFieldsAgree; exact fields_of ht
    | recursive t tele =>
      obtain ⟨tb, leaf, h1, h2, h3⟩ := h0
      unfold classFieldsAgree
      rw [show i + 0 = i from rfl] at h1 h3
      rw [h1]
      simp only [unwrapOr, bind, Except.bind, pure, Except.pure, h2, ite_true]
      rw [nodes_of h3]
      exact fields_of ht

/-! ### The kinds -/

/-- The kind of the field `f` at place `i`, if its inductive hypotheses fit. -/
def fkOf (names : List Name) (ihs : List (Nat × Nat)) (i : Nat) (f : Expr) : Option ClassField :=
  match f.fvarTypeD.nestOcc names 0 0, ihs.filter (·.1 == i) with
  | false, [] => some .ordinary
  | true, [(_, t)] => some (.recursive t f.fvarTypeD.piBinders.1.length)
  | _, _ => none

theorem kds_of {p : BlockShape} {c : Name} {ihs : List (Nat × Nat)} : ∀ {fs : List Expr} {ks : List ClassField} {i : Nat}, ks.length = fs.length → (∀ j (h : j < fs.length) (h' : j < ks.length), fkOf p.memberNames ihs (i + j) fs[j] = some ks[j]) →
    classFieldsOf (m := CheckM) p c ihs i fs = .ok ks
  | [], [], _, _, _ => rfl
  | f :: fs, k :: ks, i, hl, h => by
    have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have ht := kds_of (p := p) (c := c) (ihs := ihs) (i := i + 1) (fs := fs) (ks := ks) (by simpa using hl) fun j hj hj' => by
      have := h (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    unfold classFieldsOf
    unfold fkOf at h0
    dsimp only
    revert h0
    generalize f.fvarTypeD.nestOcc p.memberNames 0 0 = o
    generalize ihs.filter (·.1 == i) = L
    intro h0
    match o, L, h0 with
    | false, [], h0 => obtain rfl := Option.some.inj h0; simp only [ht]; rfl
    | true, [(_, t)], h0 => obtain rfl := Option.some.inj h0; simp only [ht]; rfl
    | false, _ :: _, h0 => exact absurd h0 (by simp)
    | true, [], h0 => exact absurd h0 (by simp)
    | true, _ :: _ :: _, h0 => exact absurd h0 (by simp)

/-! ### One constructor -/

/-- The slots of the minor premises for the constructor `n` of class `c`. -/
def minHits (sl : List ClassSlot) (c : Nat) (n : Name) : List (Nat × List (Nat × Nat)) :=
  (List.range sl.length).filterMap fun s =>
    match (sl[s]? : Option ClassSlot) with
    | some (.minor c' C' ihs) => if c' == c && C' == n then some (s, ihs) else none
    | _ => none

theorem minSlot_of {rd : ClassRead} {c : Nat} {n : Name} {h : Nat × List (Nat × Nat)} (e : minHits rd.slots c n = [h]) : classMinorSlot (m := CheckM) rd c n = .ok h := by
  unfold classMinorSlot
  show (match minHits rd.slots c n with | [x] => pure x | _ => _) = _
  rw [e]; rfl

theorem ctorOf_of {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {rd : ClassRead} {Ms : List TargetMajor} {c : Nat} {ct : ConstantVal × Nat} {e0 : NestCtorNf} {es : List NestCtorNf} {s : Nat} {ihs : List (Nat × Nat)} {fvs : List Expr} {R tyD : Expr} {ks : List ClassField}
    (h1 : (Ms.getD c default).nfs.filter (·.ctor == ct.1.name) = e0 :: es) (h2 : minHits rd.slots c ct.1.name = [(s, ihs)]) (h3 : openPisAtFvars ct.2 e0.ty (p.nP + p.k) = some (fvs, R))
    (h4 : ks.length = fvs.length) (h5 : ∀ j (h : j < fvs.length) (h' : j < ks.length), fkOf p.memberNames ihs j fvs[j] = some ks[j]) (h6 : ∀ j (h : j < ks.length), FldOk ops env p fts Ms fvs (e0 :: es) j ks[j])
    (h7 : instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) ct.1) = some tyD) : classCtorOf ops env p fts rd Ms c ct = .ok ⟨ct.1, ct.2, ks, tyD, e0.ty⟩ := by
  unfold classCtorOf
  simp only [h1, List.head?_cons, unwrapOr, bind, Except.bind, pure, Except.pure, minSlot_of h2, h3]
  rw [kds_of (i := 0) h4 fun j h h' => by rw [Nat.zero_add]; exact h5 j h h']
  dsimp only
  rw [fields_of (i := 0) fun j h => by rw [Nat.zero_add]; exact h6 j h]
  dsimp only
  rw [h7]

/-- Every constructor of a class. -/
theorem ctorsOf_of {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {rd : ClassRead} {Ms : List TargetMajor} {c : Nat} : ∀ {cs : List (ConstantVal × Nat)} {xs : List ClassCtor}, xs.length = cs.length →
    (∀ j (h : j < cs.length) (h' : j < xs.length), classCtorOf ops env p fts rd Ms c cs[j] = .ok xs[j]) → classCtorsOf ops env p fts rd Ms c cs = .ok xs
  | [], [], _, _ => rfl
  | ct :: cs, y :: ys, hl, h => by
    unfold classCtorsOf
    rw [show classCtorOf ops env p fts rd Ms c ct = .ok y from h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)]
    simp only [bind, Except.bind]
    rw [ctorsOf_of (cs := cs) (xs := ys) (by simpa using hl) fun j hj hj' => h (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')]; rfl

theorem classesOf_of {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {rd : ClassRead} {Ms : List TargetMajor} : ∀ {Ns : List TargetMajor} {xss : List (List ClassCtor)} {c : Nat}, xss.length = Ns.length →
    (∀ j (h : j < Ns.length) (h' : j < xss.length), classCtorsOf ops env p fts rd Ms (c + j) Ns[j].ctors = .ok xss[j]) → classesCtors ops env p fts rd Ms c Ns = .ok xss
  | [], [], _, _, _ => rfl
  | N :: Ns, y :: ys, c, hl, h => by
    unfold classesCtors
    rw [show classCtorsOf ops env p fts rd Ms c N.ctors = .ok y from h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)]
    simp only [bind, Except.bind]
    rw [classesOf_of (Ns := Ns) (xss := ys) (c := c + 1) (by simpa using hl) fun j hj hj' => by
      have := h (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')
      rwa [show c + (j + 1) = c + 1 + j by omega] at this]; rfl

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.classesOf_of
#print axioms ConPanqueque.Lift.Front.clN_eq
#print axioms ConPanqueque.Lift.Front.ctorOf_of
