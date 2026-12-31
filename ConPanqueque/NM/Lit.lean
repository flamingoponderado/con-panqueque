import ConPanqueque.NM.Iota
import ConLeche.Model.Rules.RedSoundLit
import ConLeche.Verify.EnvExt.Reads

/-!
# NM/Lit: literal steps

* `litToCtor` — a `Nat` literal major in constructor form, one layer (`lit_to_ctor`, §3.7);
  row `Red.natLit_soundU`.
* `reduceNat` — `Nat.succ` packing and the binary operations on two arguments that weak-head
  reduce to literal readings (`reduce_nat`, §3.8); rows `Red.natSucc_sound`,
  `Red.natOp_sound`.  Both are gated on `natLitStored env` (the prototype's `nat_lit`); the
  model lemmas read `RulesInputs` (from `OffBase`, `rulesInputsS_of`).
* `projLit` — field 0 of `String` at a string literal (`reduce_proj_core`, §3.6); row
  `Red.strProj_sound`.

* `reduceByte` — `ByteArray.size` and get-as-`Nat` on a byte array literal (rows
  `Red.byteSize_sound`, `Red.byteGet_sound`); `projLit` also covers field 0 of `ByteArray`
  (`Red.byteProj_sound`); `reduceLit` is `reduceNat` then `reduceByte`.
* `strOfListVal` — a string literal's old constructor form, for conversion
  (`Red.strOfList_soundU`).

Not here (PROOF-ARCH §9): the size limits (errors of the flat layer), the budgeted probe
`reduce_nat_probe`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## A `Nat` literal in constructor form -/

/-- `lit_to_ctor`: one layer of a `Nat` literal; anything else unchanged. -/
def litToCtor : Val → Val
  | .lit (.natVal 0) => .const natZeroName []
  | .lit (.natVal (n + 1)) => .app (.const natSuccName []) [.lit (.natVal n)]
  | v => v

theorem litToCtor_sound {env : Env} (M : Name → List Nat → V) {v : Val} (hv : v.GoodAt env d) :
    RedAt M d v.rb (litToCtor v).rb ∧ (litToCtor v).GoodAt env d := by
  have refl : RedAt M d v.rb v.rb ∧ v.GoodAt env d := ⟨fun _ => Red.refl_sound, hv⟩
  unfold litToCtor
  split
  · have hres := hv.res
    simp only [Val.Res, Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hres
    exact ⟨fun φ => (Red.natLit_soundU (n := 0)).cond, ⟨trivial, rfl, hres.1.2⟩, trivial⟩
  · rename_i n
    have hres := hv.res
    have hres' := hres
    simp only [Val.Res, Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hres'
    refine ⟨fun φ => (Red.natLit_soundU (n := n + 1)).cond, ⟨?_, rfl, ?_⟩, ?_⟩
    · simp [Val.WF, WFs, Val.isDummy]
    · simp only [Val.Res, Ress, and_true]
      exact ⟨hres'.2, hres⟩
    · simp [Val.Below, Belows]
  · exact refl

/-! ## `Nat` acceleration -/

/-- `raw_nat`: a literal reading of a weak-head normal value. -/
def Val.rawNat? : Val → Option Nat
  | .lit (.natVal n) => some n
  | .const c [] => if c = natZeroName then some 0 else none
  | _ => none

theorem Val.rawNat?_rb {v : Val} {n : Nat} (h : v.rawNat? = some n) : rawNatLit? v.rb = some n := by
  unfold Val.rawNat? at h
  split at h
  · exact h
  · exact h
  · exact nomatch h

/-- The value of an operation's result (`natOpResult` returns a literal or a `Bool`
constructor); a constructor that is not stored is no result. -/
def natResult (env : Env) : Option Expr → Option Val
  | some (.lit l) => some (.lit l)
  | some (.const k []) => if (env.find? k).isSome then some (.const k []) else none
  | _ => none

/-- **`reduce_nat`**: `none` is an error of an operand's reduction, `some none` "not
applicable".  `wh` is `whnf`. -/
def reduceNat (env : Env) (wh : Val → Option Val) (v : Val) : Option (Option Val) :=
  match v with
  | .app (.const c []) [a] =>
    if c = natSuccName ∧ natLitStored env = true then
      match wh a with
      | none => none
      | some w =>
        match w.rawNat? with
        | some n => some (some (.lit (.natVal (n + 1))))
        | none => some none
    else some none
  | .app (.const c []) [a, b] =>
    if c ∈ natBinOpNames ∧ natLitStored env = true then
      match wh a with
      | none => none
      | some wa =>
        match wa.rawNat? with
        | none => some none
        | some n₁ =>
          match wh b with
          | none => none
          | some wb =>
            match wb.rawNat? with
            | none => some none
            | some n₂ => some (natResult env (natOpResult c n₁ n₂))
    else some none
  | _ => some none

theorem natLit_good {env : Env} (h : natLitStored env = true) (n : Nat) :
    (Val.lit (.natVal n)).GoodAt env d := by
  refine ⟨⟨trivial, rfl, ?_⟩, trivial⟩
  simp only [natLitStored, Bool.and_eq_true] at h
  simp only [Val.Res, Verify.Res, Expr.constsResolve, Bool.and_eq_true]
  exact h

theorem reduceNat_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {wh : Val → Option Val} {v r : Val} (hv : v.GoodAt env d)
    (hwh : ∀ x y, x.GoodAt env d → wh x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : reduceNat env wh v = some (some r)) : RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold reduceNat at h
  split at h
  · rename_i c a
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a]) hv rfl
    have ha := hargs a List.mem_cons_self
    split at h
    · rename_i hc
      obtain ⟨rfl, hst⟩ := hc
      split at h
      · exact nomatch h
      · rename_i w hw
        obtain ⟨hrow, -⟩ := hwh a w ha hw
        split at h
        · rename_i n hn
          obtain rfl := Option.some.inj (Option.some.inj h)
          exact ⟨fun φ => Red.natSucc_sound m (hin φ) hst (hrow φ) (Val.rawNat?_rb hn),
            natLit_good hst _⟩
        · exact nomatch h
    · exact nomatch h
  · rename_i c a b
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a, b]) hv rfl
    have ha := hargs a List.mem_cons_self
    have hb := hargs b (List.mem_cons_of_mem _ List.mem_cons_self)
    split at h
    · rename_i hc
      obtain ⟨hc, hst⟩ := hc
      split at h
      · exact nomatch h
      · rename_i wa hwa
        obtain ⟨hrowa, -⟩ := hwh a wa ha hwa
        split at h
        · exact nomatch h
        · rename_i n₁ hn₁
          split at h
          · exact nomatch h
          · rename_i wb hwb
            obtain ⟨hrowb, -⟩ := hwh b wb hb hwb
            split at h
            · exact nomatch h
            · rename_i n₂ hn₂
              have h' := Option.some.inj h
              have key : ∀ e : Expr, natOpResult c n₁ n₂ = some e → r.rb = e →
                  RedAt m.M d (Val.app (.const c []) [a, b]).rb r.rb := by
                intro e he hre φ
                rw [hre]
                exact Red.natOp_sound m (hin φ) hc (hrowa φ) (Val.rawNat?_rb hn₁) (hrowb φ)
                  (Val.rawNat?_rb hn₂) he
              unfold natResult at h'
              split at h'
              · rename_i l hres
                obtain rfl := Option.some.inj h'
                refine ⟨key _ hres rfl, ?_⟩
                rcases natOpResult_shape hres with ⟨k, hk⟩ | ⟨bn, hk⟩
                · cases hk; exact natLit_good hst _
                · exact nomatch hk
              · rename_i k hres
                split at h'
                · rename_i hk
                  obtain rfl := Option.some.inj h'
                  exact ⟨key _ hres rfl, ⟨trivial, rfl, hk⟩, trivial⟩
                · exact nomatch h'
              · exact nomatch h'
    · exact nomatch h
  · exact nomatch h

/-! ## Closed nodes as values -/

/-- A closed, resolving node under the root frame of the identity instance reads back as
itself. -/
theorem evalClosed_good {env : Env} {e : Expr} {v : Val} (hcl : e.looseBVarsBounded 0 = true)
    (hr : Verify.Res env e) (hF : e.hasFvar = false)
    (h : eval e (Frame.root Inst.id) = some v) :
    v.rb = e ∧ v.GoodAt env d := by
  obtain ⟨h1, h2⟩ := eval_good (fr := Frame.root Inst.id) ⟨trivial, Covers.of_closed hcl _⟩ hr hF
    trivial trivial h
  refine ⟨?_, h2⟩
  rw [h1]
  show clos e Inst.id (rbs []) = e
  rw [clos, rbs, Expr.instantiateList_nil]
  exact Expr.instantiateLevelParams_nil e

theorem natLitStored_of_byte {env : Env} (h : byteLitStored env = true) :
    natLitStored env = true := by
  simp only [byteLitStored, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact h

/-! ## Byte array acceleration -/

/-- A byte array literal reading. -/
def Val.rawBytes? : Val → Option ByteArray
  | .lit (.byteArrayVal b) => some b
  | _ => none

theorem Val.rawBytes?_rb {v : Val} {b : ByteArray} (h : v.rawBytes? = some b) :
    rawByteLit? v.rb = some b := by
  unfold Val.rawBytes? at h
  split at h
  · exact h
  · exact nomatch h

/-- `reduce_nat`'s byte array cases: `ByteArray.size` and get-as-`Nat`. -/
def reduceByte (env : Env) (wh : Val → Option Val) (v : Val) : Option (Option Val) :=
  match v with
  | .app (.const c []) [a] =>
    if c = byteArraySizeName ∧ byteLitStored env = true then
      match wh a with
      | none => none
      | some w =>
        match w.rawBytes? with
        | some b => some (some (.lit (.natVal b.size)))
        | none => some none
    else some none
  | .app (.const c []) [a, i] =>
    if c = byteArrayGetAsNatName ∧ byteLitStored env = true then
      match wh a with
      | none => none
      | some wa =>
        match wa.rawBytes? with
        | none => some none
        | some b =>
          match wh i with
          | none => none
          | some wi =>
            match wi.rawNat? with
            | none => some none
            | some n => some (some (.lit (.natVal (byteGetAsNat b n))))
    else some none
  | _ => some none

theorem reduceByte_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {wh : Val → Option Val} {v r : Val} (hv : v.GoodAt env d)
    (hwh : ∀ x y, x.GoodAt env d → wh x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : reduceByte env wh v = some (some r)) : RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold reduceByte at h
  split at h
  · rename_i c a
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a]) hv rfl
    have ha := hargs a List.mem_cons_self
    split at h
    · rename_i hc
      obtain ⟨rfl, hst⟩ := hc
      split at h
      · exact nomatch h
      · rename_i w hw
        obtain ⟨hrow, -⟩ := hwh a w ha hw
        split at h
        · rename_i b hb
          obtain rfl := Option.some.inj (Option.some.inj h)
          exact ⟨fun φ => Red.byteSize_sound m (hin φ) hst (hrow φ) (Val.rawBytes?_rb hb),
            natLit_good (natLitStored_of_byte hst) _⟩
        · exact nomatch h
    · exact nomatch h
  · rename_i c a i
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a, i]) hv rfl
    have ha := hargs a List.mem_cons_self
    have hi := hargs i (List.mem_cons_of_mem _ List.mem_cons_self)
    split at h
    · rename_i hc
      obtain ⟨rfl, hst⟩ := hc
      split at h
      · exact nomatch h
      · rename_i wa hwa
        obtain ⟨hrowa, -⟩ := hwh a wa ha hwa
        split at h
        · exact nomatch h
        · rename_i b hb
          split at h
          · exact nomatch h
          · rename_i wi hwi
            obtain ⟨hrowi, -⟩ := hwh i wi hi hwi
            split at h
            · exact nomatch h
            · rename_i n hn
              obtain rfl := Option.some.inj (Option.some.inj h)
              exact ⟨fun φ => Red.byteGet_sound m (hin φ) hst (hrowa φ)
                  (Val.rawBytes?_rb hb) (hrowi φ) (Val.rawNat?_rb hn),
                natLit_good (natLitStored_of_byte hst) _⟩
    · exact nomatch h
  · exact nomatch h

/-- **Literal acceleration**: `reduce_nat` with its byte array cases. -/
def reduceLit (env : Env) (wh : Val → Option Val) (v : Val) : Option (Option Val) :=
  match reduceNat env wh v with
  | some none => reduceByte env wh v
  | r => r

theorem reduceLit_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {wh : Val → Option Val} {v r : Val} (hv : v.GoodAt env d)
    (hwh : ∀ x y, x.GoodAt env d → wh x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : reduceLit env wh v = some (some r)) : RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold reduceLit at h
  split at h
  · exact reduceByte_sound m hin hv hwh h
  · exact reduceNat_sound m hin hv hwh h

/-! ## Projection of a literal -/

/-- `reduce_proj_core` at a literal: field 0 of `String` at a string literal is the byte array
literal of the UTF-8 bytes; field 0 of `ByteArray` at a byte array literal is its data, as a
value. -/
def projLit (env : Env) (s : Name) (i : Nat) (c : Val) : Option Val :=
  match c with
  | .lit (.strVal str) =>
    if s = stringName ∧ i = 0 ∧ strLitStored env = true ∧ strTableOk env = true then
      some (.lit (.byteArrayVal str.toUTF8))
    else none
  | .lit (.byteArrayVal b) =>
    if s = byteArrayName ∧ i = 0 ∧ byteLitStored env = true ∧ byteTableOk env = true then
      eval (byteLitData b) (Frame.root Inst.id)
    else none
  | _ => none

theorem projLit_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {s : Name}
    {i : Nat} {c r : Val} (h : projLit env s i c = some r) :
    RedAt m.M d (Val.proj s i c).rb r.rb ∧ r.GoodAt env d := by
  unfold projLit at h
  split at h
  · rename_i str
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, hst, ht⟩ := hc
      obtain rfl := Option.some.inj h
      refine ⟨fun φ => Red.strProj_sound m (hin φ) hst ht, ⟨trivial, rfl, ?_⟩, trivial⟩
      simp only [strLitStored, Bool.and_eq_true] at hst
      simp only [Val.Res, Verify.Res, Expr.constsResolve]
      exact hst.1.1
    · exact nomatch h
  · rename_i b
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, hst, ht⟩ := hc
      obtain ⟨h1, h2⟩ := evalClosed_good (byteLitData_looseBVars b 0) (Verify.res_byteLitData hst)
        (byteLitData_hasFvar b) h
      refine ⟨fun φ => ?_, h2⟩
      rw [h1]
      exact Red.byteProj_sound m (hin φ) hst ht
    · exact nomatch h
  · exact nomatch h

/-! ## A string literal's old constructor form (for conversion) -/

/-- `String.ofList [Char.ofNat c₁, …]` as a value, where `ofListOn` holds. -/
def strOfListVal (env : Env) (s : String) : Option Val :=
  if ofListOn env = true then eval (strLitOfList s) (Frame.root Inst.id) else none

theorem strOfListVal_sound {env : Env} (m : EnvModel V env) {s : String} {r : Val}
    (hl : (Val.lit (.strVal s)).GoodAt env d) (h : strOfListVal env s = some r) :
    RedAtU m.M d (Val.lit (.strVal s)).rb r.rb ∧ r.GoodAt env d := by
  unfold strOfListVal at h
  split at h
  · rename_i ho
    have hres := hl.res
    rw [Val.Res] at hres
    obtain ⟨h1, h2⟩ := evalClosed_good (strLitOfList_looseBVars s 0)
      (Verify.res_strLitOfList hres ho) (strLitOfList_hasFvar s) h
    refine ⟨fun φ => ?_, h2⟩
    rw [h1]
    exact Red.strOfList_soundU m ho
  · exact nomatch h

end NM

#print axioms NM.reduceNat_sound
#print axioms NM.projLit_sound
#print axioms NM.litToCtor_sound
#print axioms NM.reduceLit_sound
#print axioms NM.strOfListVal_sound
