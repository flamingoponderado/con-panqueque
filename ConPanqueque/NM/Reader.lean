import ConPanqueque.NM.InferIO
import ConLeche.Model.Rules.ProofFastSound

/-!
# NM/Reader: the stored-data readers of `is_proof` (the prototype's `fast_class`)

`readProof env k v` answers "is `v` a proof?" without inference, from the head of `v`'s spine:

* a constant head `c.{us}` at ANY arity: con-leche's `headProofPW` of the constant, i.e. the
  zero-ness datum of the sort of `c`'s STORED type (its `∀` telescope peeled, the residual's
  head read), instantiated at `us`;
* a variable head: the same datum of the variable's type value (`typeSortV`: a sort, a
  constant-headed type former application, a variable of type `Sort u`);
* a projection head: con-leche's reader of the field's stored type, which only ever answers
  "not a proof";
* a sort, a `∀`-closure, a literal: not a proof;
* a head that is itself a spine (a bound head): the reader on the head, `k` times at most.

`some true` has a claim: the value is the point wherever it is graded (`readProof_sound`,
from con-leche's `prf_core`: `proofPW` of the readback is known and always zero).
`some false` ("not a proof") has no claim: refusing proof irrelevance is always sound.
Nothing is stored at install time: the datum is a function of the constant's stored type,
which `EnvModel` already relates to the model (`EnvModel.const_at`); the prototype's
per-constant field is a cache of that function.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

theorem proofPW_mkAppN (find? : Name → Option ConstantInfo)
    (ft : Name → Option ProjTable) : ∀ (xs : List Expr) (f : Expr),
    proofPW find? ft (Expr.mkAppN f xs) = proofPW find? ft f
  | [], _ => rfl
  | x :: xs, f => by
    rw [Expr.mkAppN, proofPW_mkAppN find? ft xs]; simp only [proofPW]

theorem numArgs_mkAppN : ∀ (xs : List Expr) (f : Expr),
    (Expr.mkAppN f xs).numArgs = f.numArgs + xs.length
  | [], _ => rfl
  | x :: xs, f => by
    rw [Expr.mkAppN, numArgs_mkAppN xs]; simp only [Expr.numArgs, List.length_cons]; omega

theorem typeSortPWGo_other (find? : Name → Option ConstantInfo) (root R : Expr) (k : Nat)
    (h1 : ∀ a b, R ≠ .forallE a b) (h2 : ∀ u, R ≠ .sort u) :
    typeSortPWGo find? root R k = headTypePW find? root k R.getAppFn R.numArgs := by
  cases R with
  | forallE a b => exact absurd rfl (h1 a b)
  | sort u => exact absurd rfl (h2 u)
  | _ => rfl

/-- The type reader at a constant-headed type former application: the constant's datum at
the number of arguments. -/
theorem typeSortPW_const_spine (find? : Name → Option ConstantInfo) (k : Name)
    (us : List Level) (xs : List Expr) :
    typeSortPW find? (Expr.mkAppN (.const k us) xs) =
      headTypePW find? (.sort .zero) 0 (.const k us) xs.length := by
  have hfn := getAppFn_const_spine k us xs
  have h1 : ∀ a b, Expr.mkAppN (.const k us) xs ≠ .forallE a b := by
    intro a b h; rw [h] at hfn; exact nomatch hfn
  have h2 : ∀ u, Expr.mkAppN (.const k us) xs ≠ .sort u := by
    intro u h; rw [h] at hfn; exact nomatch hfn
  rw [typeSortPW, typeSortPWGo_other find? _ _ 0 h1 h2, hfn, numArgs_mkAppN]
  simp only [headTypePW, Expr.numArgs, Nat.zero_add]

/-- The datum of the sort of a type VALUE, where the value shows it. -/
def typeSortV (env : Env) (ty : Val) : Option PropWhen :=
  match ty with
  | .sort _ => some .never
  | .var _ (.sort u) => some (Level.zeronessOf u)
  | _ =>
    match ty.spine? with
    | some (.const k us, args) =>
      headTypePW env.find? (.sort .zero) 0 (.const k us) args.length
    | _ => none

theorem typeSortV_sound {env : Env} {ty : Val} {pw : PropWhen} (hty : ty.GoodAt env d)
    (h : typeSortV env ty = some pw) : typeSortPW env.find? ty.rb = some pw := by
  unfold typeSortV at h
  split at h
  · rw [Val.rb]; exact h
  · rw [Val.rb, Val.rb, ← h]
    simp [typeSortPW, typeSortPWGo, headTypePW, Expr.getAppFn, Expr.numArgs, peelPisW,
      unwrapIdDefs, residualPW]
  · split at h
    · rename_i k us args hs
      obtain ⟨hrb, -, -⟩ := Val.spine?_good hty hs
      rw [hrb, Val.rb, typeSortPW_const_spine, rbs_length]; exact h
    · exact nomatch h

/-- The verdict of a datum. -/
def pwAns : Option PropWhen → Option Bool
  | some pw => some pw.isProp
  | none => none

theorem pwAns_true {x : Option PropWhen} (h : pwAns x = some true) :
    ∃ pw, x = some pw ∧ pw.isProp = true := by
  cases x with
  | none => exact nomatch h
  | some pw => exact ⟨pw, rfl, Option.some.inj h⟩

/-- **The reader** (`fast_class`): `some true` a proof, `some false` not a proof, `none`
unknown. -/
def readProof (env : Env) : Nat → Val → Option Bool
  | 0, _ => none
  | n + 1, v =>
    match v.spine? with
    | some (h, _) =>
      match h with
      | .const c us => pwAns (headProofPW env.find? env.findTable? (.const c us))
      | .var _ ty => pwAns (typeSortV env ty)
      | .proj s i _ => pwAns (headProofPW env.find? env.findTable? (.proj s i (.sort .zero)))
      | .sort _ => some false
      | .pi .. => some false
      | .lit _ => some false
      | .app .. => readProof env n h
      | .thunk .. => readProof env n h
      | _ => none
    | none => none

/-- The reader's depth bound through bound heads (any value is sound). -/
def readFuel : Nat := 8

theorem readProof_pw {env : Env} : ∀ (n : Nat) (v : Val), v.GoodAt env d →
    readProof env n v = some true →
    ∃ pw, proofPW env.find? env.findTable? v.rb = some pw ∧ pw.isProp = true
  | 0, _, _, h => by rw [readProof] at h; exact nomatch h
  | n + 1, v, hv, h => by
    rw [readProof] at h
    split at h
    · rename_i hd args hs
      obtain ⟨hrb, hh, -⟩ := Val.spine?_good hv hs
      rw [hrb, proofPW_mkAppN]
      split at h
      · obtain ⟨pw, h1, h2⟩ := pwAns_true h
        exact ⟨pw, by rw [Val.rb]; simpa only [proofPW] using h1, h2⟩
      · rename_i l ty
        obtain ⟨pw, h1, h2⟩ := pwAns_true h
        have hwf := hh.wf
        have hres := hh.res
        have hbl := hh.below
        rw [Val.WF] at hwf
        rw [Val.Res] at hres
        rw [Val.Below] at hbl
        have hty : ty.GoodAt env d :=
          ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩
        refine ⟨pw, ?_, h2⟩
        rw [Val.rb]
        simpa only [proofPW, headProofPW] using typeSortV_sound hty h1
      · obtain ⟨pw, h1, h2⟩ := pwAns_true h
        refine ⟨pw, ?_, h2⟩
        rw [Val.rb]
        simp only [proofPW, headProofPW] at h1 ⊢
        exact h1
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact readProof_pw n _ hh h
      · exact readProof_pw n _ hh h
      · exact nomatch h
    · exact nomatch h

/-- **The reader's "proof" answer is sound**: the value is the point wherever it is graded. -/
theorem readProof_sound {env : Env} (m : EnvModel V env) {n : Nat} {v : Val}
    (hv : v.GoodAt env d) (h : readProof env n v = some true) : PtAt m.M d v.rb := by
  obtain ⟨pw, hpw, hp⟩ := readProof_pw n v hv h
  intro φ hf σ hσ hw
  exact prf_core m _ v.rb (Nat.lt_succ_self _) hf hσ hw hpw hp

/-! ## The reader on the readback (PROOF-ARCH §20.3): λ/`let` descent, `∀`-typed variables -/

/-- **con-leche's reader on the readback of the value**: everything `proofPW` reads, i.e. also
THROUGH a λ or `let` node (`proofPW (λ _. b) = proofPW b`, `proofPW (let _ := _; b) = proofPW b`),
at a head bound in a frame (the readback has the slot's value there) and at a variable whose
type is a `∀` (`typeSortPW` peels it), whatever value the type is. -/
def readProofRb (env : Env) (v : Val) : Option Bool :=
  pwAns (proofPW env.find? env.findTable? v.rb)

theorem readProofRb_sound {env : Env} (m : EnvModel V env) {v : Val}
    (h : readProofRb env v = some true) : PtAt m.M d v.rb := by
  obtain ⟨pw, hpw, hp⟩ := pwAns_true h
  intro φ hf σ hσ hw
  exact prf_core m _ v.rb (Nat.lt_succ_self _) hf hσ hw hpw hp

/-- **The readers of `is_proof`**: the head reader, and where it does not know, the reader on
the readback. -/
def readProof2 (env : Env) (v : Val) : Option Bool :=
  match readProof env readFuel v with
  | some r => some r
  | none => readProofRb env v

theorem readProof2_sound {env : Env} (m : EnvModel V env) {v : Val} (hv : v.GoodAt env d)
    (h : readProof2 env v = some true) : PtAt m.M d v.rb := by
  unfold readProof2 at h
  split at h
  · rename_i r hr
    obtain rfl := Option.some.inj h
    exact readProof_sound m hv hr
  · exact readProofRb_sound m h

end NM

#print axioms NM.readProof_sound
#print axioms NM.readProof2_sound
