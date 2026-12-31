import ConPanqueque.NM.S.Kit

/-!
# NM/S/Lit: the literal steps of the stateful machine

`reduceNat`, `reduceByte`, `reduceLit` of `NM/Lit.lean` with their `whnf` argument stateful.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-- `beq` and `ble` are reduced only where both constants of `Bool` are stored; the program tests that before it
reduces an operand (`nat_bool_ok`). -/
def boolsOk (env : Env) (c : Name) : Bool :=
  if c = natBeqName ∨ c = natBleName then (env.find? boolTrueName).isSome && (env.find? boolFalseName).isSome else true

/-- **`reduce_nat`** (`reduceNat`), stateful: `none` is "not applicable". -/
def reduceNatS (env : Env) (wh : Val → M σ Val) (v : Val) : M σ (Option Val) :=
  match v with
  | .app (.const c []) [a] =>
    if c = natSuccName ∧ natLitStored env = true then do
      let w ← wh a
      match w.rawNat? with
      | some n => pure (some (.lit (.natVal (n + 1))))
      | none => pure none
    else pure none
  | .app (.const c []) [a, b] =>
    if c ∈ natBinOpNames ∧ natLitStored env = true ∧ boolsOk env c = true then do
      let wa ← wh a
      match wa.rawNat? with
      | none => pure none
      | some n₁ =>
        let wb ← wh b
        match wb.rawNat? with
        | none => pure none
        | some n₂ => pure (natResult env (natOpResult c n₁ n₂))
    else pure none
  | _ => pure none

theorem reduceNatS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {wh : Val → M σ Val} {v : Val} (hv : v.GoodAt env d)
    (hwh : RedFnS m d I wh) :
    Triple I (reduceNatS env wh v) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold reduceNatS
  split
  · rename_i c a
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a]) hv rfl
    have ha := hargs a List.mem_cons_self
    split
    · rename_i hc
      obtain ⟨rfl, hst⟩ := hc
      refine Triple.bind (hwh a ha) fun w ⟨hrow, _⟩ => ?_
      split
      · rename_i n hn
        refine Triple.pure fun r h => ?_
        obtain rfl := Option.some.inj h
        exact ⟨fun φ => Red.natSucc_sound m (hin φ) hst (hrow φ) (Val.rawNat?_rb hn),
          natLit_good hst _⟩
      · exact Triple.pure fun _ h => nomatch h
    · exact Triple.pure fun _ h => nomatch h
  · rename_i c a b
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a, b]) hv rfl
    have ha := hargs a List.mem_cons_self
    have hb := hargs b (List.mem_cons_of_mem _ List.mem_cons_self)
    split
    · rename_i hc
      obtain ⟨hc, hst, -⟩ := hc
      refine Triple.bind (hwh a ha) fun wa ⟨hrowa, _⟩ => ?_
      split
      · exact Triple.pure fun _ h => nomatch h
      · rename_i n₁ hn₁
        refine Triple.bind (hwh b hb) fun wb ⟨hrowb, _⟩ => ?_
        split
        · exact Triple.pure fun _ h => nomatch h
        · rename_i n₂ hn₂
          refine Triple.pure fun r h' => ?_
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
    · exact Triple.pure fun _ h => nomatch h
  · exact Triple.pure fun _ h => nomatch h

/-- `reduce_nat`'s byte array cases (`reduceByte`), stateful. -/
def reduceByteS (env : Env) (wh : Val → M σ Val) (v : Val) : M σ (Option Val) :=
  match v with
  | .app (.const c []) [a] =>
    if c = byteArraySizeName ∧ byteLitStored env = true then do
      let w ← wh a
      match w.rawBytes? with
      | some b => pure (some (.lit (.natVal b.size)))
      | none => pure none
    else pure none
  | .app (.const c []) [a, i] =>
    if c = byteArrayGetAsNatName ∧ byteLitStored env = true then do
      let wa ← wh a
      match wa.rawBytes? with
      | none => pure none
      | some b =>
        let wi ← wh i
        match wi.rawNat? with
        | none => pure none
        | some n => pure (some (.lit (.natVal (byteGetAsNat b n))))
    else pure none
  | _ => pure none

theorem reduceByteS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {wh : Val → M σ Val} {v : Val} (hv : v.GoodAt env d)
    (hwh : RedFnS m d I wh) :
    Triple I (reduceByteS env wh v) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold reduceByteS
  split
  · rename_i c a
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a]) hv rfl
    have ha := hargs a List.mem_cons_self
    split
    · rename_i hc
      obtain ⟨rfl, hst⟩ := hc
      refine Triple.bind (hwh a ha) fun w ⟨hrow, _⟩ => ?_
      split
      · rename_i b hb
        refine Triple.pure fun r h => ?_
        obtain rfl := Option.some.inj h
        exact ⟨fun φ => Red.byteSize_sound m (hin φ) hst (hrow φ) (Val.rawBytes?_rb hb),
          natLit_good (natLitStored_of_byte hst) _⟩
      · exact Triple.pure fun _ h => nomatch h
    · exact Triple.pure fun _ h => nomatch h
  · rename_i c a i
    obtain ⟨-, hargs⟩ := Val.headArgs_good (v := .app (.const c []) [a, i]) hv rfl
    have ha := hargs a List.mem_cons_self
    have hi := hargs i (List.mem_cons_of_mem _ List.mem_cons_self)
    split
    · rename_i hc
      obtain ⟨rfl, hst⟩ := hc
      refine Triple.bind (hwh a ha) fun wa ⟨hrowa, _⟩ => ?_
      split
      · exact Triple.pure fun _ h => nomatch h
      · rename_i b hb
        refine Triple.bind (hwh i hi) fun wi ⟨hrowi, _⟩ => ?_
        split
        · exact Triple.pure fun _ h => nomatch h
        · rename_i n hn
          refine Triple.pure fun r h => ?_
          obtain rfl := Option.some.inj h
          exact ⟨fun φ => Red.byteGet_sound m (hin φ) hst (hrowa φ)
              (Val.rawBytes?_rb hb) (hrowi φ) (Val.rawNat?_rb hn),
            natLit_good (natLitStored_of_byte hst) _⟩
    · exact Triple.pure fun _ h => nomatch h
  · exact Triple.pure fun _ h => nomatch h

/-- **Literal acceleration** (`reduceLit`), stateful: `reduce_nat` with its byte array
cases. -/
def reduceLitS (env : Env) (wh : Val → M σ Val) (v : Val) : M σ (Option Val) := do
  let o ← reduceNatS env wh v
  match o with
  | none => reduceByteS env wh v
  | some r => pure (some r)

theorem reduceLitS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {wh : Val → M σ Val} {v : Val} (hv : v.GoodAt env d)
    (hwh : RedFnS m d I wh) :
    Triple I (reduceLitS env wh v) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold reduceLitS
  refine Triple.bind (reduceNatS_sound m hin hv hwh) fun o ho => ?_
  split
  · exact reduceByteS_sound m hin hv hwh
  · rename_i r
    exact Triple.pure fun r' h => by obtain rfl := Option.some.inj h; exact ho r rfl

end NM

#print axioms NM.reduceNatS_sound
#print axioms NM.reduceLitS_sound
