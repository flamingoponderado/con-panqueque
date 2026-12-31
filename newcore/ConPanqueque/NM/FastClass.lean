import ConPanqueque.NM.NodeRead
import ConLeche.Verify.PropReadInst

/-!
# NM/FastClass: the reader of `is_proof` as the program computes it (`fast_class`)

`readProof2` (`NM/Reader`) is con-leche's `proofPW` on the readback.  The Pancake reader
(`13_tc.pk:771-921` at nm-pancake 093467d: `fast_class`, `term_class_node`, `const_class`,
`type_class_node`, `head_type_class`, `applied_type_class`, `var_applied_class`, `proj_class`)
answers on FEWER values (no identity-wrapper unfolding, a stored result sort only at the full
arity, …), and where it does not answer `is_proof` goes on to the memo and the rows.  For the
flat layer to simulate L1 call for call, L1's `isProofS` uses the reader below, which is the
Pancake text on values and terms:

* `headTC`, `typeLeaf`, `leafTC`, `typeNodeC`, `constTC`, `varTC`, `atc`: the TYPE side
  ("is the sort of this type `Prop`?"): `some true` = always, `some false` = not always (no
  claim), `none` = unknown.
* `termLeaf`, `mleafTC`, `projTC`, `fastV`: the TERM side (`fast_class`).
* **`fastV_sound`**: where `fastV` answers "proof", con-leche's `proofPW` of the readback is
  known and always zero; so the value is the point wherever it is graded (`fastV_pt`).  "Not a
  proof" has no claim.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## Definitions -/

/-- The number of leading `∀` of a term (`CARITY`). -/
def piCount : Expr → Nat
  | .forallE _ b => piCount b + 1
  | _ => 0

/-- An application node. -/
def isAppE : Expr → Bool
  | .app _ _ => true
  | _ => false

/-- `ZCLASS(linst(u, inst))`: the level under the instance is always zero. -/
def zcl (i : Inst) (u : Level) : Option Bool := some (u.subst i.ps i.us).isAlwaysZero

/-- **`head_type_class`**: a constant applied to `n` arguments is a type whose sort is the
residual of the constant's stored type after `n` syntactic `∀`. -/
def headTC (env : Env) (c : Name) (us : List Level) (n : Nat) : Option Bool :=
  match env.find? c with
  | none => none
  | some ci =>
    if us.length = ci.toConstantVal.levelParams.length then
      match Expr.peelPis n ci.toConstantVal.type with
      | some (.sort u) => zcl (Inst.mk' ci.toConstantVal.levelParams us) u
      | _ => none
    else none

/-- What the walk of a type node ends at. -/
inductive TLeaf where
  | never
  | const (c : Name) (us : List Level) (n : Nat)
  | bound (D : Expr) (n : Nat)
  | slot (j n : Nat)
  | unk

/-- The leaf at the head `H` of a residual with `n` arguments, in the telescope `root`, `d`
binders deep. -/
def headLeafH (root : Expr) (d : Nat) (H : Expr) (n : Nat) : TLeaf :=
  match H with
  | .const c us => .const c us n
  | .bvar i =>
    if i < d then
      match root.binderDom (d - 1 - i) with
      | some D => .bound D n
      | none => .unk
    else .slot (i - d) n
  | _ => .unk

/-- The head of the residual `R` of the telescope `root`, `d` binders deep. -/
def headLeaf (root : Expr) (d : Nat) (R : Expr) : TLeaf :=
  headLeafH root d R.getAppFn R.numArgs

/-- **The walk of `type_class_node`**: the `∀` telescope peeled, then the head of the residual:
a sort; a constant; a variable of the telescope (its binder's domain); a variable of the frame;
with the number of arguments. -/
def typeLeaf (e : Expr) : TLeaf :=
  match e.piResult with
  | .sort _ => .never
  | R => headLeaf e (piCount e) R

/-- The answer at a leaf that is not a slot of the frame. -/
def leafTC (env : Env) (i : Inst) : TLeaf → Option Bool
  | .never => some false
  | .const c us n => headTC env c (us.map (Level.subst i.ps i.us)) n
  | .bound D n =>
    match D.peelPis n with
    | some (.sort u) => zcl i u
    | _ => none
  | .slot _ _ => none
  | .unk => none

/-- **`type_class_node`**; `slotf j n`: the answer at slot `j` of the frame with `n` arguments. -/
def typeNodeC (env : Env) (slotf : Nat → Nat → Option Bool) (e : Expr) (i : Inst) :
    Option Bool :=
  match typeLeaf e with
  | .slot j n => slotf j n
  | l => leafTC env i l

/-- **`const_class`**: the stored type of the constant, read without a frame. -/
def constTC (env : Env) (c : Name) (us : List Level) : Option Bool :=
  match env.find? c with
  | none => none
  | some ci =>
    if us.length = ci.toConstantVal.levelParams.length then
      typeNodeC env (fun _ _ => none) ci.toConstantVal.type
        (Inst.mk' ci.toConstantVal.levelParams us)
    else none

/-- **`var_applied_class`**: a variable of type `ty` applied to `n` arguments. -/
def varTC (ty : Val) (n : Nat) : Option Bool :=
  match ty with
  | .sort u => if n = 0 then some u.isAlwaysZero else none
  | .pi t b i _ =>
    match (Expr.forallE t b).peelPis n with
    | some (.sort u) => zcl i u
    | _ => none
  | _ => none

/-- A family at its full arity whose result sort is never zero (`CARITY`, `CRESSORT`,
`lv_never_zero`). -/
def famTC (env : Env) (c : Name) (n : Nat) : Option Bool :=
  match env.find? c with
  | none => none
  | some ci =>
    if n = piCount ci.toConstantVal.type then
      match formerResSort ci.toConstantVal.type with
      | some u => if u.isNeverZero then some false else none
      | none => none
    else none

/-- At the head of a field body's residual. -/
def headFamTC (env : Env) (H : Expr) (n : Nat) : Option Bool :=
  match H with
  | .const c _ => famTC env c n
  | _ => none

/-- At a field body's residual. -/
def bodyTC (env : Env) (R : Expr) : Option Bool :=
  match R with
  | .sort _ => some false
  | R => headFamTC env R.getAppFn R.numArgs

/-- **`proj_class`**: only "not a proof", where the field's stored type ends in a sort or in a
family at its full arity whose result sort is never zero. -/
def projTC (env : Env) (S : Name) (i : Nat) : Option Bool :=
  match env.findTable? S with
  | none => none
  | some tbl =>
    if i < tbl.numFields ∧ i < tbl.bodies.size then bodyTC env (tbl.entry i).body.piResult
    else none

/-- What the walk of a term node ends at. -/
inductive MLeaf where
  | slot (j : Nat)
  | const (c : Name) (us : List Level)
  | proj (S : Name) (i : Nat)
  | never
  | unk

/-- **The walk of `term_class_node`**, `k` binders deep. -/
def termLeaf : Expr → Nat → MLeaf
  | .lam _ b, k => termLeaf b (k + 1)
  | .letE _ _ b, k => termLeaf b (k + 1)
  | .app f _, k => termLeaf f k
  | .bvar j, k => if j < k then .unk else .slot (j - k)
  | .const c us, _ => .const c us
  | .proj S j _, _ => .proj S j
  | .fvar _ _, _ => .unk
  | .sort _, _ => .never
  | .forallE _ _, _ => .never
  | .lit _, _ => .never

/-- The answer at a leaf of a term node that is not a slot of the frame. -/
def mleafTC (env : Env) (i : Inst) : MLeaf → Option Bool
  | .slot _ => none
  | .const c us => constTC env c (us.map (Level.subst i.ps i.us))
  | .proj S j => projTC env S j
  | .never => some false
  | .unk => none

/-- **`term_class_node`**; `slotf j`: the answer at slot `j` of the frame. -/
def termNodeC (env : Env) (slotf : Nat → Option Bool) (e : Expr) (i : Inst) : Option Bool :=
  match termLeaf e 0 with
  | .slot j => slotf j
  | l => mleafTC env i l

mutual
/-- **`applied_type_class`**: the type value `v` applied to `n` arguments. -/
def atc (env : Env) : Val → Nat → Option Bool
  | .const c us, n => headTC env c us n
  | .app h args, n =>
    match h with
    | .const c us => headTC env c us (n + args.length)
    | .var _ ty => varTC ty (n + args.length)
    | _ => none
  | .var _ ty, n => varTC ty n
  | .sort _, n => if n = 0 then some false else none
  | .pi ty b i s, n =>
    if n = 0 then
      match typeLeaf (.forallE ty b) with
      | .slot j m => atcSlot env s j m
      | l => leafTC env i l
    else none
  | .thunk e i s, n =>
    if n = 0 ∧ isAppE e = true then
      match typeLeaf e with
      | .slot j m => atcSlot env s j m
      | l => leafTC env i l
    else none
  | _, _ => none
/-- `applied_type_class` of slot `j`. -/
def atcSlot (env : Env) : List Val → Nat → Nat → Option Bool
  | [], _, _ => none
  | v :: _, 0, n => atc env v n
  | _ :: vs, j + 1, n => atcSlot env vs j n
end

mutual
/-- **`fast_class`**: `some true` a proof, `some false` not a proof, `none` unknown. -/
def fastV (env : Env) : Val → Option Bool
  | .dummy => none
  | .sort _ => some false
  | .lit _ => some false
  | .const c us => constTC env c us
  | .var _ ty => atc env ty 0
  | .lam ty b i s =>
    match termLeaf (.lam ty b) 0 with
    | .slot j => fastSlot env s j
    | l => mleafTC env i l
  | .pi _ _ _ _ => some false
  | .app h _ => fastV env h
  | .proj S j _ => projTC env S j
  | .thunk e i s =>
    match termLeaf e 0 with
    | .slot j => fastSlot env s j
    | l => mleafTC env i l
/-- `fast_class` of slot `j`. -/
def fastSlot (env : Env) : List Val → Nat → Option Bool
  | [], _ => none
  | v :: _, 0 => fastV env v
  | _ :: vs, j + 1 => fastSlot env vs j
end

/-! ## The equations the flat layer reads the definitions by -/

section Eqs
variable {env : Env}

theorem atc_pi (ty b : Expr) (i : Inst) (s : List Val) :
    atc env (.pi ty b i s) 0 = typeNodeC env (atcSlot env s) (.forallE ty b) i := by
  rw [atc]; exact ite_eq_left rfl

theorem atc_pi_ne (ty b : Expr) (i : Inst) (s : List Val) {n : Nat} (h : n ≠ 0) :
    atc env (.pi ty b i s) n = none := by
  rw [atc]; exact ite_eq_right h

theorem atc_thunk {e : Expr} (i : Inst) (s : List Val) (h : isAppE e = true) :
    atc env (.thunk e i s) 0 = typeNodeC env (atcSlot env s) e i := by
  rw [atc]; exact ite_eq_left ⟨rfl, h⟩

theorem atc_thunk_ne {e : Expr} (i : Inst) (s : List Val) {n : Nat}
    (h : ¬(n = 0 ∧ isAppE e = true)) : atc env (.thunk e i s) n = none := by
  rw [atc]; exact ite_eq_right h

theorem fastV_lam (ty b : Expr) (i : Inst) (s : List Val) :
    fastV env (.lam ty b i s) = termNodeC env (fastSlot env s) (.lam ty b) i := by
  rw [fastV]; rfl

theorem fastV_thunk (e : Expr) (i : Inst) (s : List Val) :
    fastV env (.thunk e i s) = termNodeC env (fastSlot env s) e i := by
  rw [fastV]; rfl

theorem atcSlot_get : ∀ (s : List Val) (j n : Nat),
    atcSlot env s j n = match s[j]? with
      | some v => atc env v n
      | none => none
  | [], _, _ => by rw [atcSlot]; rfl
  | _ :: _, 0, _ => by rw [atcSlot]; rfl
  | _ :: vs, j + 1, n => by rw [atcSlot, atcSlot_get vs j n]; rfl

theorem fastSlot_get : ∀ (s : List Val) (j : Nat),
    fastSlot env s j = match s[j]? with
      | some v => fastV env v
      | none => none
  | [], _ => by rw [fastSlot]; rfl
  | _ :: _, 0 => by rw [fastSlot]; rfl
  | _ :: vs, j + 1 => by rw [fastSlot, fastSlot_get vs j]; rfl

theorem headTC_none {c : Name} (us : List Level) (n : Nat) (h : env.find? c = none) :
    headTC env c us n = none := by
  unfold headTC; rw [h]

theorem headTC_len {c : Name} {ci : ConstantInfo} {us : List Level} (n : Nat)
    (h : env.find? c = some ci) (hl : us.length ≠ ci.toConstantVal.levelParams.length) :
    headTC env c us n = none := by
  unfold headTC; rw [h]; exact ite_eq_right hl

theorem headTC_eq {c : Name} {ci : ConstantInfo} {us : List Level} {n : Nat} {u : Level}
    (h : env.find? c = some ci) (hl : us.length = ci.toConstantVal.levelParams.length)
    (hp : Expr.peelPis n ci.toConstantVal.type = some (.sort u)) :
    headTC env c us n = zcl (Inst.mk' ci.toConstantVal.levelParams us) u := by
  unfold headTC; rw [h]; dsimp only; rw [ite_eq_left hl, hp]

theorem headTC_peel {c : Name} {ci : ConstantInfo} {us : List Level} {n : Nat}
    (h : env.find? c = some ci)
    (hp : ∀ u, Expr.peelPis n ci.toConstantVal.type ≠ some (.sort u)) :
    headTC env c us n = none := by
  unfold headTC; rw [h]; dsimp only
  split
  · split
    · rename_i u hu; exact absurd hu (hp u)
    · rfl
  · rfl

theorem constTC_none {c : Name} (us : List Level) (h : env.find? c = none) :
    constTC env c us = none := by
  unfold constTC; rw [h]

theorem constTC_len {c : Name} {ci : ConstantInfo} {us : List Level}
    (h : env.find? c = some ci) (hl : us.length ≠ ci.toConstantVal.levelParams.length) :
    constTC env c us = none := by
  unfold constTC; rw [h]; exact ite_eq_right hl

theorem constTC_eq {c : Name} {ci : ConstantInfo} {us : List Level}
    (h : env.find? c = some ci) (hl : us.length = ci.toConstantVal.levelParams.length) :
    constTC env c us = typeNodeC env (fun _ _ => none) ci.toConstantVal.type
      (Inst.mk' ci.toConstantVal.levelParams us) := by
  unfold constTC; rw [h]; exact ite_eq_left hl

theorem varTC_pi_eq {t b : Expr} (i : Inst) (s : List Val) {n : Nat} {u : Level}
    (hp : (Expr.forallE t b).peelPis n = some (.sort u)) : varTC (.pi t b i s) n = zcl i u := by
  unfold varTC; dsimp only; rw [hp]

theorem varTC_pi_none {t b : Expr} (i : Inst) (s : List Val) {n : Nat}
    (hp : ∀ u, (Expr.forallE t b).peelPis n ≠ some (.sort u)) : varTC (.pi t b i s) n = none := by
  unfold varTC; dsimp only
  split
  · rename_i u hu; exact absurd hu (hp u)
  · rfl

theorem leafTC_bound_eq (i : Inst) {D : Expr} {n : Nat} {u : Level}
    (hp : D.peelPis n = some (.sort u)) : leafTC env i (.bound D n) = zcl i u := by
  unfold leafTC; dsimp only; rw [hp]

theorem leafTC_bound_none (i : Inst) {D : Expr} {n : Nat}
    (hp : ∀ u, D.peelPis n ≠ some (.sort u)) : leafTC env i (.bound D n) = none := by
  unfold leafTC; dsimp only
  split
  · rename_i u hu; exact absurd hu (hp u)
  · rfl

theorem bodyTC_of_ne {R : Expr} (h : ∀ u, R ≠ .sort u) :
    bodyTC env R = headFamTC env R.getAppFn R.numArgs := by
  cases R <;> first | rfl | exact absurd rfl (h _)

theorem peelPis_piCount : ∀ e : Expr, Expr.peelPis (piCount e) e = some e.piResult := by
  intro e
  induction e with
  | forallE a b _ ihb => simpa only [piCount, Expr.peelPis, Expr.piResult] using ihb
  | _ => rfl

theorem peelPis_gt : ∀ (e : Expr) (n : Nat), piCount e < n → Expr.peelPis n e = none := by
  intro e
  induction e with
  | forallE a b _ ihb =>
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      simp only [Expr.peelPis]
      exact ihb n (by simp only [piCount] at hn; omega)
  | _ =>
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n => rfl

end Eqs

/-! ## Soundness of the answer "proof" -/

section Sound
variable {env : Env}

theorem isProp_zeronessOf (u : Level) : (Level.zeronessOf u).isProp = u.isAlwaysZero := by
  unfold Level.isAlwaysZero PropWhen.isProp
  cases Level.zeronessOf u with
  | never => rfl
  | ifAllZero ps => cases ps <;> rfl

theorem subst_nil (us : List Level) : ∀ l : Level, l.subst [] us = l
  | .zero => rfl
  | .succ l => by rw [Level.subst, subst_nil us l]
  | .max l r => by rw [Level.subst, subst_nil us l, subst_nil us r]
  | .imax l r => by rw [Level.subst, subst_nil us l, subst_nil us r]
  | .param n => by rw [Level.subst]; rfl

theorem subst_mk' (ps : List Name) (us : List Level) (l : Level) :
    l.subst (Inst.mk' ps us).ps (Inst.mk' ps us).us = l.subst ps us := by
  cases ps with
  | nil => show l.subst [] [] = l.subst [] us; rw [subst_nil, subst_nil]
  | cons _ _ => rfl

theorem peelPisW_of_peelPis (f : Name → Option ConstantInfo) : ∀ (n : Nat) (e r : Expr),
    Expr.peelPis n e = some r → peelPisW f n e = some (unwrapIdDefs f 4 r)
  | 0, e, r, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h
    subst h; rfl
  | n + 1, .forallE _ b, r, h => by
    simp only [Expr.peelPis] at h
    simp only [peelPisW]
    exact peelPisW_of_peelPis f n b r h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => nomatch h

theorem residual_sort (f : Name → Option ConstantInfo) {n : Nat} {e : Expr} {u : Level}
    (h : Expr.peelPis n e = some (.sort u)) :
    residualPW (peelPisW f n e) = some (Level.zeronessOf u) := by
  rw [peelPisW_of_peelPis f n e _ h]
  simp [unwrapIdDefs, Expr.getAppFn, residualPW]

/-- The walk at a residual whose head is `H`. -/
theorem tsGo_head (f : Name → Option ConstantInfo) (root : Expr) (d : Nat) {X H : Expr}
    (hfn : X.getAppFn = H) (h1 : ∀ a b, H ≠ .forallE a b) (h2 : ∀ u, H ≠ .sort u) :
    typeSortPWGo f root X d = headTypePW f root d H X.numArgs := by
  rw [typeSortPWGo_eq_head f root d (X := X) ?_ ?_, hfn]
  · intro a b he; subst he; exact h1 a b hfn.symm
  · intro u he; subst he; exact h2 u hfn.symm

/-- **`head_type_class` is sound.** -/
theorem headTC_sound {c : Name} {us : List Level} {n : Nat} (h : headTC env c us n = some true)
    (root : Expr) (d : Nat) (args : List Expr) (hl : args.length = n) :
    ∃ pw, typeSortPWGo env.find? root (Expr.mkAppN (.const c us) args) d = some pw ∧
      pw.isProp = true := by
  unfold headTC at h
  split at h
  · exact nomatch h
  · rename_i ci hci
    split at h
    · rename_i hlen
      split at h
      · rename_i u hp
        rw [tsGo_head env.find? root d (getAppFn_const_spine c us args) (fun _ _ h => nomatch h)
          (fun _ h => nomatch h), numArgs_mkAppN]
        refine ⟨Level.substPW ci.toConstantVal.levelParams us (Level.zeronessOf u), ?_, ?_⟩
        · simp only [headTypePW, hci, hlen, ite_true, Expr.numArgs, Nat.zero_add, hl,
            residual_sort _ hp, Option.map_some]
        · rw [← Level.zeronessOf_subst, isProp_zeronessOf, ← subst_mk']
          exact Option.some.inj h
      · exact nomatch h
    · exact nomatch h

/-- A node under a level instance and a list of terms for its loose indices from `k` on. -/
def ins (ps : List Name) (us : List Level) (vs : List Expr) (k : Nat) (e : Expr) : Expr :=
  (e.instantiateLevelParams ps us).instantiateList vs k

section Ins
variable {ps : List Name} {us : List Level} {vs : List Expr}

theorem ins_forallE (k : Nat) (a b : Expr) :
    ins ps us vs k (.forallE a b) = .forallE (ins ps us vs k a) (ins ps us vs (k + 1) b) := by
  simp [ins, Expr.instantiateLevelParams, Expr.instantiateList]

theorem ins_sort (k : Nat) (u : Level) : ins ps us vs k (.sort u) = .sort (u.subst ps us) := by
  simp [ins, Expr.instantiateLevelParams, Expr.instantiateList]

theorem ins_mkAppN (k : Nat) (h : Expr) (xs : List Expr) :
    ins ps us vs k (Expr.mkAppN h xs) =
      Expr.mkAppN (ins ps us vs k h) (xs.map (ins ps us vs k)) := by
  unfold ins
  rw [instantiateLevelParams_mkAppN, Expr.instantiateList_mkAppN, List.map_map]
  rfl

theorem peelPis_instantiateList (vs : List Expr) : ∀ (n : Nat) {e r : Expr} (c : Nat),
    Expr.peelPis n e = some r →
      Expr.peelPis n (e.instantiateList vs c) = some (r.instantiateList vs (c + n))
  | 0, _, _, c, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h ⊢; rw [h]; rfl
  | n + 1, .forallE X Y, r, c, h => by
    have := peelPis_instantiateList vs n (c + 1) h
    simpa [Expr.instantiateList, Expr.peelPis, Nat.add_assoc, Nat.add_comm 1 n] using this
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h
  | _ + 1, .proj _ _ _, _, _, h => nomatch h

theorem peelPis_instLP (ks : List Name) (us : List Level) :
    ∀ (k : Nat) {e r : Expr}, Expr.peelPis k e = some r →
      Expr.peelPis k (e.instantiateLevelParams ks us) = some (r.instantiateLevelParams ks us)
  | 0, _, _, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h ⊢; rw [h]
  | k + 1, .forallE _ b, r, h => by
    simp only [Expr.instantiateLevelParams, Expr.peelPis] at h ⊢
    exact peelPis_instLP ks us k h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => nomatch h

theorem peelPis_ins {n : Nat} {e : Expr} {u : Level} (k : Nat)
    (h : Expr.peelPis n e = some (.sort u)) :
    Expr.peelPis n (ins ps us vs k e) = some (.sort (u.subst ps us)) := by
  unfold ins
  rw [peelPis_instantiateList vs n k (peelPis_instLP ps us n h)]
  simp [Expr.instantiateLevelParams, Expr.instantiateList]

theorem tsGo_ins (f : Name → Option ConstantInfo) (root : Expr) : ∀ (e : Expr) (k d : Nat),
    typeSortPWGo f root (ins ps us vs k e) d =
      typeSortPWGo f root (ins ps us vs (k + piCount e) e.piResult) (d + piCount e) := by
  intro e
  induction e with
  | forallE a b _ ihb =>
    intro k d
    rw [ins_forallE]
    simp only [typeSortPWGo, Expr.piResult, piCount]
    rw [ihb, show k + 1 + piCount b = k + (piCount b + 1) by omega,
      show d + 1 + piCount b = d + (piCount b + 1) by omega]
  | _ => intro k d; rfl

theorem binderDom_ins_lt : ∀ (e : Expr) (k m : Nat), m < piCount e →
    (ins ps us vs k e).binderDom m = (e.binderDom m).map (ins ps us vs (k + m)) := by
  intro e
  induction e with
  | forallE a b _ ihb =>
    intro k m hm
    rw [ins_forallE]
    cases m with
    | zero => rfl
    | succ m =>
      simp only [Expr.binderDom]
      rw [ihb (k + 1) m (by simp only [piCount] at hm; omega),
        show k + 1 + m = k + (m + 1) by omega]
  | _ => intro k m hm; exact absurd hm (Nat.not_lt_zero _)

theorem binderDom_ins_ge : ∀ (e : Expr) (k m : Nat),
    (ins ps us vs k e).binderDom (piCount e + m) =
      (ins ps us vs (k + piCount e) e.piResult).binderDom m := by
  intro e
  induction e with
  | forallE a b _ ihb =>
    intro k m
    rw [ins_forallE]
    simp only [piCount, Expr.piResult]
    rw [show piCount b + 1 + m = (piCount b + m) + 1 by omega]
    simp only [Expr.binderDom]
    rw [ihb, show k + 1 + piCount b = k + (piCount b + 1) by omega]
  | _ => intro k m; simp only [piCount, Expr.piResult, Nat.zero_add, Nat.add_zero]

end Ins

theorem piResult_ne_forallE : ∀ (e : Expr) (a b : Expr), e.piResult ≠ .forallE a b := by
  intro e
  induction e with
  | forallE a b _ ihb => intro a' b'; simp only [Expr.piResult]; exact ihb a' b'
  | _ => intro a b h; exact nomatch h

theorem numArgs_eq_length : ∀ e : Expr, e.numArgs = e.getAppArgs.length := by
  intro e
  induction e with
  | app f a ihf _ => simp [Expr.numArgs, Expr.getAppArgs, ihf]
  | _ => rfl

theorem typeLeaf_of_ne {e : Expr} (h : ∀ u, e.piResult ≠ .sort u) :
    typeLeaf e = headLeaf e (piCount e) e.piResult := by
  unfold typeLeaf
  split
  · rename_i u hu; exact absurd hu (h u)
  · rfl

/-- What the reader on a type says of a term applied to `n` arguments, inside any telescope
that shows the term's own binders. -/
def TSound (env : Env) (X : Expr) (n : Nat) : Prop :=
  ∀ (root : Expr) (d : Nat) (args : List Expr), args.length = n →
    (∀ m D0, (Expr.mkAppN X args).binderDom m = some D0 → root.binderDom (d + m) = some D0) →
    ∃ pw, typeSortPWGo env.find? root (Expr.mkAppN X args) d = some pw ∧ pw.isProp = true

/-- **`type_class_node` is sound** at a closure whose slots are closed terms. -/
theorem typeNode_sound {slotf : Nat → Nat → Option Bool} {e : Expr} {i : Inst} {s : List Val}
    (hs : WFs s)
    (hslot : ∀ j n, slotf j n = some true → ∃ v, s[j]? = some v ∧ TSound env v.rb n)
    (h : typeNodeC env slotf e i = some true) : TSound env (clos e i (rbs s)) 0 := by
  intro root d args hl hroot
  obtain rfl := List.length_eq_zero_iff.mp hl
  simp only [Expr.mkAppN] at hroot ⊢
  show ∃ pw, typeSortPWGo env.find? root (ins i.ps i.us (rbs s) 0 e) d = some pw ∧ _
  have hroot' : ∀ m D0, (ins i.ps i.us (rbs s) 0 e).binderDom m = some D0 →
      root.binderDom (d + m) = some D0 := hroot
  rw [tsGo_ins, Nat.zero_add]
  unfold typeNodeC at h
  by_cases hsort : ∃ u, e.piResult = .sort u
  · obtain ⟨u, hu⟩ := hsort
    have : typeLeaf e = .never := by unfold typeLeaf; rw [hu]
    rw [this] at h
    exact nomatch h
  · have hns : ∀ u, e.piResult ≠ .sort u := fun u hu => hsort ⟨u, hu⟩
    rw [typeLeaf_of_ne hns] at h
    have hR := Expr.mkAppN_getApp e.piResult
    unfold headLeaf headLeafH at h
    cases hf : e.piResult.getAppFn with
    | const c cs =>
      rw [hf] at h hR
      rw [← hR, ins_mkAppN]
      have e1 : ins i.ps i.us (rbs s) (piCount e) (.const c cs) =
          .const c (cs.map (Level.subst i.ps i.us)) := by
        simp [ins, Expr.instantiateLevelParams, Expr.instantiateList]
      rw [e1]
      exact headTC_sound h root _ _ (by rw [List.length_map, ← numArgs_eq_length])
    | bvar j =>
      rw [hf] at h hR
      dsimp only at h
      by_cases hj : j < piCount e
      · rw [ite_eq_left hj] at h
        cases hD : e.binderDom (piCount e - 1 - j) with
        | none => rw [hD] at h; exact nomatch h
        | some D =>
          rw [hD] at h
          dsimp only [leafTC] at h
          split at h
          · rename_i u hp
            have hb : (ins i.ps i.us (rbs s) (piCount e) (.bvar j) : Expr) = .bvar j := by
              simp [ins, Expr.instantiateLevelParams, Expr.instantiateList, hj]
            have hfn : (ins i.ps i.us (rbs s) (piCount e) e.piResult).getAppFn = .bvar j := by
              rw [← hR, ins_mkAppN, Expr.getAppFn_mkAppN, hb]; rfl
            have hna : (ins i.ps i.us (rbs s) (piCount e) e.piResult).numArgs =
                e.piResult.numArgs := by
              conv => lhs; rw [← hR]
              rw [ins_mkAppN, numArgs_mkAppN, hb, List.length_map, ← numArgs_eq_length]
              simp [Expr.numArgs]
            rw [tsGo_head env.find? root _ hfn (fun _ _ h => nomatch h) (fun _ h => nomatch h),
              hna]
            have hdom := hroot' (piCount e - 1 - j) _ (by
              rw [binderDom_ins_lt e 0 _ (by omega), hD]; rfl)
            refine ⟨Level.zeronessOf (u.subst i.ps i.us), ?_, ?_⟩
            · simp only [headTypePW, show j < d + piCount e by omega, ite_true,
                show d + piCount e - 1 - j = d + (piCount e - 1 - j) by omega, hdom]
              exact residual_sort _ (peelPis_ins _ hp)
            · rw [isProp_zeronessOf]; exact Option.some.inj h
          · exact nomatch h
      · rw [ite_eq_right hj] at h
        dsimp only at h
        obtain ⟨v, hv, hT⟩ := hslot _ _ h
        have hg : (rbs s)[j - piCount e]? = some v.rb := by rw [rbs_getElem?, hv]; rfl
        have hb : (ins i.ps i.us (rbs s) (piCount e) (.bvar j) : Expr) = v.rb := by
          unfold ins
          simp only [Expr.instantiateLevelParams]
          exact instantiateList_bvar_of_get (Nat.le_of_not_lt hj) hg
            (rbs_closed _ hs _ (List.mem_of_getElem? hg))
        have hE : ins i.ps i.us (rbs s) (piCount e) e.piResult =
            Expr.mkAppN v.rb (e.piResult.getAppArgs.map (ins i.ps i.us (rbs s) (piCount e))) := by
          conv => lhs; rw [← hR]
          rw [ins_mkAppN, hb]
        rw [hE]
        refine hT root (d + piCount e) _ (by rw [List.length_map, ← numArgs_eq_length])
          fun m D0 hm => ?_
        rw [Nat.add_assoc]
        refine hroot' _ _ ?_
        rw [binderDom_ins_ge, Nat.zero_add, hE]
        exact hm
    | _ => rw [hf] at h; exact nomatch h

/-- **`var_applied_class` is sound.** -/
theorem varTC_sound {ty : Val} {n : Nat} (l : Nat) (h : varTC ty n = some true) (root : Expr)
    (d : Nat) (args : List Expr) (hl : args.length = n) :
    ∃ pw, typeSortPWGo env.find? root (Expr.mkAppN (.fvar l ty.rb) args) d = some pw ∧
      pw.isProp = true := by
  rw [tsGo_head env.find? root d (X := Expr.mkAppN (.fvar l ty.rb) args) (H := .fvar l ty.rb)
    (by rw [Expr.getAppFn_mkAppN]; rfl) (fun _ _ h => nomatch h) (fun _ h => nomatch h),
    numArgs_mkAppN]
  simp only [headTypePW, Expr.numArgs, Nat.zero_add, hl]
  unfold varTC at h
  split at h
  · rename_i u
    split at h
    · rename_i hn
      subst hn
      refine ⟨Level.zeronessOf u, ?_, ?_⟩
      · rw [Val.rb]; exact residual_sort _ (n := 0) rfl
      · rw [isProp_zeronessOf]; exact Option.some.inj h
    · exact nomatch h
  · rename_i t b i s
    split at h
    · rename_i u hp
      refine ⟨Level.zeronessOf (u.subst i.ps i.us), ?_, ?_⟩
      · rw [Val.rb]
        exact residual_sort _ (peelPis_ins (ps := i.ps) (us := i.us) (vs := rbs s) 0 hp)
      · rw [isProp_zeronessOf]; exact Option.some.inj h
    · exact nomatch h
  · exact nomatch h

theorem leafTC_slot (env : Env) (i : Inst) {l : TLeaf} {slotf : Nat → Nat → Option Bool} :
    (match l with
      | .slot j m => slotf j m
      | l => leafTC env i l) =
    (match l with
      | .slot j n => slotf j n
      | l => leafTC env i l) := rfl

mutual
/-- **`applied_type_class` is sound.** -/
theorem atc_sound : ∀ (v : Val) (n : Nat), v.WF → atc env v n = some true → TSound env v.rb n
  | .const c us, n, _, h => fun root d args hl _ => by
    rw [atc] at h; rw [Val.rb]; exact headTC_sound h root d args hl
  | .app hd as, n, _, h => fun root d args hl _ => by
    rw [Val.rb, ← mkAppN_append]
    cases hd with
    | const c us =>
      simp only [atc] at h
      rw [Val.rb]
      exact headTC_sound h root d _ (by rw [List.length_append, rbs_length, hl, Nat.add_comm])
    | var l ty =>
      simp only [atc] at h
      rw [Val.rb]
      exact varTC_sound l h root d _ (by rw [List.length_append, rbs_length, hl, Nat.add_comm])
    | _ => simp [atc] at h
  | .var l ty, n, _, h => fun root d args hl _ => by
    rw [atc] at h; rw [Val.rb]; exact varTC_sound l h root d args hl
  | .sort _, n, _, h => by
    rw [atc] at h
    split at h <;> exact nomatch h
  | .pi ty b i s, n, hwf, h => by
    rw [atc] at h
    rw [Val.WF] at hwf
    split at h
    · rename_i hn
      subst hn
      rw [Val.rb]
      exact typeNode_sound hwf.2 (fun j m hj => atcSlot_sound s j m hwf.2 hj) h
    · exact nomatch h
  | .thunk e i s, n, hwf, h => by
    rw [atc] at h
    rw [Val.WF] at hwf
    split at h
    · rename_i hn
      obtain ⟨rfl, -⟩ := hn
      rw [Val.rb]
      exact typeNode_sound hwf.2 (fun j m hj => atcSlot_sound s j m hwf.2 hj) h
    · exact nomatch h
  | .dummy, _, _, h => by simp [atc] at h
  | .lit _, _, _, h => by simp [atc] at h
  | .lam _ _ _ _, _, _, h => by simp [atc] at h
  | .proj _ _ _, _, _, h => by simp [atc] at h
theorem atcSlot_sound : ∀ (s : List Val) (j n : Nat), WFs s → atcSlot env s j n = some true →
    ∃ v, s[j]? = some v ∧ TSound env v.rb n
  | [], _, _, _, h => by rw [atcSlot] at h; exact nomatch h
  | v :: _, 0, n, hs, h => by
    rw [atcSlot] at h
    rw [WFs] at hs
    exact ⟨v, rfl, atc_sound v n hs.1 h⟩
  | _ :: vs, j + 1, n, hs, h => by
    rw [atcSlot] at h
    rw [WFs] at hs
    obtain ⟨v, hv, hT⟩ := atcSlot_sound vs j n hs.2 h
    exact ⟨v, by simpa using hv, hT⟩
end

/-- The walk on a term without an instantiation. -/
theorem tsGo_piResult (f : Name → Option ConstantInfo) (root : Expr) : ∀ (e : Expr) (d : Nat),
    typeSortPWGo f root e d = typeSortPWGo f root e.piResult (d + piCount e) := by
  intro e
  induction e with
  | forallE a b _ ihb =>
    intro d
    simp only [typeSortPWGo, Expr.piResult, piCount]
    rw [ihb, show d + 1 + piCount b = d + (piCount b + 1) by omega]
  | _ => intro d; rfl

/-- **`const_class` is sound**: the stored type of the constant, at the constant's levels. -/
theorem constTC_sound (hwf : EnvWF env) {c : Name} {us : List Level}
    (h : constTC env c us = some true) :
    ∃ pw, headProofPW env.find? env.findTable? (.const c us) = some pw ∧ pw.isProp = true := by
  unfold constTC at h
  split at h
  · exact nomatch h
  · rename_i ci hci
    split at h
    · rename_i hlen
      simp only [headProofPW, hci, hlen, ite_true]
      generalize ci.toConstantVal.type = ty at h
      generalize ci.toConstantVal.levelParams = lps at h hlen
      suffices hs : ∃ pw0, typeSortPW env.find? ty = some pw0 ∧
          (Level.substPW lps us pw0).isProp = true by
        obtain ⟨pw0, h0, hp⟩ := hs
        exact ⟨_, by rw [h0]; rfl, hp⟩
      unfold typeSortPW
      rw [tsGo_piResult, Nat.zero_add]
      unfold typeNodeC at h
      by_cases hsort : ∃ u, ty.piResult = .sort u
      · obtain ⟨u, hu⟩ := hsort
        have : typeLeaf ty = .never := by unfold typeLeaf; rw [hu]
        rw [this] at h
        exact nomatch h
      · have hns : ∀ u, ty.piResult ≠ .sort u := fun u hu => hsort ⟨u, hu⟩
        rw [typeLeaf_of_ne hns] at h
        unfold headLeaf headLeafH at h
        cases hf : ty.piResult.getAppFn with
        | const c' cs =>
          rw [hf] at h
          dsimp only [leafTC] at h
          rw [tsGo_head env.find? ty _ hf (fun _ _ h => nomatch h) (fun _ h => nomatch h)]
          obtain ⟨pw, hpw, hp⟩ := headTC_sound h (ty.instantiateLevelParams (Inst.mk' lps us).ps
            (Inst.mk' lps us).us) (piCount ty) (List.replicate ty.piResult.numArgs (.sort .zero))
            List.length_replicate
          rw [tsGo_head env.find? _ _ (getAppFn_const_spine _ _ _) (fun _ _ h => nomatch h)
            (fun _ h => nomatch h), numArgs_mkAppN] at hpw
          simp only [Expr.numArgs, Nat.zero_add, List.length_replicate] at hpw
          cases h0 : headTypePW env.find? ty (piCount ty) (.const c' cs) ty.piResult.numArgs with
          | none =>
            simp only [headTypePW] at h0 hpw
            simp only [List.length_map] at hpw
            split at h0
            · split at h0
              · rename_i ci' hci' hl'
                simp only [hci', hl', ite_true] at hpw
                cases hr : residualPW (peelPisW env.find? ty.piResult.numArgs
                    ci'.toConstantVal.type) with
                | none => rw [hr] at hpw; exact nomatch hpw
                | some _ => rw [hr] at h0; exact nomatch h0
              · rename_i ci' hci' hl'
                simp only [hci', hl', ite_false] at hpw
                exact nomatch hpw
            · rename_i hci'
              simp only [hci'] at hpw
              exact nomatch hpw
          | some pw0 =>
            have h2 := headTypePW_instantiateLevelParams hwf (Inst.mk' lps us).ps
              (Inst.mk' lps us).us ty (piCount ty) _ _ h0
            simp only [Expr.instantiateLevelParams] at h2
            rw [hpw] at h2
            obtain rfl := Option.some.inj h2
            refine ⟨pw0, rfl, ?_⟩
            cases lps with
            | nil => exact hp
            | cons _ _ => exact hp
        | bvar j =>
          rw [hf] at h
          dsimp only at h
          by_cases hj : j < piCount ty
          · rw [ite_eq_left hj] at h
            cases hD : ty.binderDom (piCount ty - 1 - j) with
            | none => rw [hD] at h; exact nomatch h
            | some D =>
              rw [hD] at h
              dsimp only [leafTC] at h
              split at h
              · rename_i u hp
                rw [tsGo_head env.find? ty _ hf (fun _ _ h => nomatch h) (fun _ h => nomatch h)]
                refine ⟨Level.zeronessOf u, ?_, ?_⟩
                · simp only [headTypePW, hj, ite_true, hD]
                  exact residual_sort _ hp
                · rw [← Level.zeronessOf_subst, isProp_zeronessOf, ← subst_mk']
                  exact Option.some.inj h
              · exact nomatch h
          · rw [ite_eq_right hj] at h
            exact nomatch h
        | _ => rw [hf] at h; exact nomatch h
    · exact nomatch h

theorem projTC_ne_true (env : Env) (S : Name) (i : Nat) : projTC env S i ≠ some true := by
  intro h
  unfold projTC bodyTC headFamTC famTC at h
  repeat' split at h
  all_goals first | exact nomatch h | exact Bool.noConfusion (Option.some.inj h)

/-- **`term_class_node` is sound**: where the walk of the node answers "proof", so does the
walk `nodePW` with con-leche's reader on the slots. -/
theorem termLeaf_sound (hwf : EnvWF env) {i : Inst} {s : List Val}
    (hslot : ∀ j, fastSlot env s j = some true → ∃ v, s[j]? = some v ∧
      ∃ pw, proofPW env.find? env.findTable? v.rb = some pw ∧ pw.isProp = true) :
    ∀ (e : Expr) (k : Nat),
      (match termLeaf e k with
        | .slot j => fastSlot env s j
        | l => mleafTC env i l) = some true →
      ∃ pw, nodePW env (fun v => proofPW env.find? env.findTable? v.rb) e i s k = some pw ∧
        pw.isProp = true := by
  intro e
  induction e with
  | lam ty b _ ihb => intro k h; rw [termLeaf] at h; rw [nodePW]; exact ihb (k + 1) h
  | letE ty v b _ _ ihb => intro k h; rw [termLeaf] at h; rw [nodePW]; exact ihb (k + 1) h
  | app f a ihf _ => intro k h; rw [termLeaf] at h; rw [nodePW]; exact ihf k h
  | bvar j =>
    intro k h
    rw [termLeaf] at h
    rw [nodePW]
    by_cases hjk : j < k
    · rw [ite_eq_left hjk] at h; exact nomatch h
    · rw [ite_eq_right hjk] at h
      rw [ite_eq_right hjk]
      obtain ⟨v, hv, hpw⟩ := hslot _ h
      rw [hv]
      exact hpw
  | const c us =>
    intro k h
    rw [termLeaf] at h
    rw [nodePW]
    simp only [Expr.instantiateLevelParams]
    exact constTC_sound hwf h
  | proj S j e _ =>
    intro k h
    rw [termLeaf] at h
    exact absurd h (projTC_ne_true env S j)
  | sort u => intro k h; rw [termLeaf] at h; exact nomatch h
  | forallE ty b _ _ => intro k h; rw [termLeaf] at h; exact nomatch h
  | lit l => intro k h; rw [termLeaf] at h; exact nomatch h
  | fvar l ty _ => intro k h; rw [termLeaf] at h; exact nomatch h

mutual
/-- **`fast_class` is sound**: where it answers "proof", con-leche's reader on the readback
answers a datum that is always zero. -/
theorem fastV_sound (hwf : EnvWF env) : ∀ (v : Val), v.WF → fastV env v = some true →
    ∃ pw, proofPW env.find? env.findTable? v.rb = some pw ∧ pw.isProp = true
  | .dummy, _, h => by rw [fastV] at h; exact nomatch h
  | .sort _, _, h => by rw [fastV] at h; exact nomatch h
  | .lit _, _, h => by rw [fastV] at h; exact nomatch h
  | .pi _ _ _ _, _, h => by rw [fastV] at h; exact nomatch h
  | .const c us, _, h => by
    rw [fastV] at h
    rw [Val.rb]
    simpa only [proofPW] using constTC_sound hwf h
  | .var l ty, hv, h => by
    rw [fastV] at h
    rw [Val.WF] at hv
    obtain ⟨pw, hpw, hp⟩ := atc_sound ty 0 hv.1 h ty.rb 0 [] rfl (fun m D0 hm => by
      rw [Nat.zero_add]; exact hm)
    refine ⟨pw, ?_, hp⟩
    rw [Val.rb]
    simp only [proofPW, headProofPW]
    exact hpw
  | .app hd as, hv, h => by
    rw [fastV] at h
    rw [Val.WF] at hv
    rw [Val.rb, proofPW_mkAppN]
    exact fastV_sound hwf hd hv.1.1 h
  | .proj S j _, _, h => by
    rw [fastV] at h
    exact absurd h (projTC_ne_true env S j)
  | .lam ty b i s, hv, h => by
    rw [fastV] at h
    rw [Val.WF] at hv
    obtain ⟨pw, hpw, hp⟩ := termLeaf_sound hwf (i := i)
      (fun j hj => fastSlot_sound hwf s j hv.2 hj) (.lam ty b) 0 h
    refine ⟨pw, ?_, hp⟩
    rw [Val.rb, clos]
    exact nodePW_rb hv.2 (fun _ _ _ h' => h') (.lam ty b) i 0 pw hpw
  | .thunk e i s, hv, h => by
    rw [fastV] at h
    rw [Val.WF] at hv
    obtain ⟨pw, hpw, hp⟩ := termLeaf_sound hwf (i := i)
      (fun j hj => fastSlot_sound hwf s j hv.2 hj) e 0 h
    refine ⟨pw, ?_, hp⟩
    rw [Val.rb, clos]
    exact nodePW_rb hv.2 (fun _ _ _ h' => h') e i 0 pw hpw
theorem fastSlot_sound (hwf : EnvWF env) : ∀ (s : List Val) (j : Nat), WFs s →
    fastSlot env s j = some true →
    ∃ v, s[j]? = some v ∧ ∃ pw, proofPW env.find? env.findTable? v.rb = some pw ∧
      pw.isProp = true
  | [], _, _, h => by rw [fastSlot] at h; exact nomatch h
  | v :: _, 0, hs, h => by
    rw [fastSlot] at h
    rw [WFs] at hs
    exact ⟨v, rfl, fastV_sound hwf v hs.1 h⟩
  | _ :: vs, j + 1, hs, h => by
    rw [fastSlot] at h
    rw [WFs] at hs
    obtain ⟨v, hv, hT⟩ := fastSlot_sound hwf vs j hs.2 h
    exact ⟨v, by simpa using hv, hT⟩
end

/-- **The reader's answer "proof" is sound**: the value is the point wherever it is graded. -/
theorem fastV_pt (m : EnvModel V env) {v : Val} (hv : v.GoodAt env d)
    (h : fastV env v = some true) : PtAt m.M d v.rb := by
  obtain ⟨pw, hpw, hp⟩ := fastV_sound m.wf v hv.wf h
  intro φ hf σ hσ hw
  exact prf_core m _ v.rb (Nat.lt_succ_self _) hf hσ hw hpw hp

end Sound

end NM

#print axioms NM.fastV_sound
#print axioms NM.fastV_pt
