import ConPanqueque.T.Decl.Gen
import ConRon.Arena.DeclCheck
open ConRon.Arena ConRon.Bridge

/-!
# The string and byte certificate statements, as register programs

One generator per twin builder (`utf8Ranges`, `strCertStmts`, `ofListCertStmts`, `charOfNatCertStmts`,
`byteOpEquations`, …), and its `Sim`.
-/

namespace ConPanqueque.T.Decl.Gen

open ConPanqueque.T

set_option autoImplicit false

/-! ## Applications and small terms -/

def gAp1 (p x : Nat) : G Nat := do let c ← emit (.cst p); emit (.app c x)
def gAp2 (p x y : Nat) : G Nat := do let d ← gAp1 p x; emit (.app d y)
/-- `Eq.{1} τ a b`. -/
def gEq (t a b : Nat) : G Nat := do
  let e ← emit (.cst1 PIN_EQ); let e1 ← emit (.app e t); let e2 ← emit (.app e1 a); emit (.app e2 b)

/-- One twin `do` line against one generator line. -/
macro "sim_step " t:term : tactic => `(tactic| (refine sim_bind $t ?_; intro _ _ _ _ _))

section
variable {P : Pins} {rg : List EIdx}

theorem sim_ap1 (hP : PinsFull P) (p : Nat) {x : Nat} {ex : EIdx} (hx : At rg x ex) :
    Sim P rg (gAp1 p x) (natAp1 P.names[p]! ex) At := by
  unfold gAp1 natAp1
  sim_step (sim_cst hP p)
  exact sim_app (by at_tac) (by at_tac)

theorem sim_ap2 (hP : PinsFull P) (p : Nat) {x y : Nat} {ex ey : EIdx} (hx : At rg x ex) (hy : At rg y ey) :
    Sim P rg (gAp2 p x y) (natAp2 P.names[p]! ex ey) At := by
  unfold gAp2 natAp2
  sim_step (sim_ap1 hP p hx)
  exact sim_app (by at_tac) (by at_tac)

theorem sim_eq (hP : PinsFull P) {t a b : Nat} {et ea eb : EIdx} (ht : At rg t et) (ha : At rg a ea) (hb : At rg b eb) :
    Sim P rg (gEq t a b) (eqAt1 et ea eb) At := by
  unfold gEq
  have hc : Sim P rg (emit (.cst1 PIN_EQ)) (do
      let z ← zeroLevel
      let one ← internLNode (.succ z)
      let us ← internLsNode [one]
      let en ← pinEq
      internE (.const en us)) At := by
    refine sim_emit fun s hp a s' h => ?_
    simp only [runOp] at h
    rw [zeroLevel, bind_run (zeroLevel_ok hP s hp)]
    obtain ⟨one, s1, h1, h2⟩ := bind_ok h
    obtain ⟨us, s2, h3, h4⟩ := bind_ok h2
    have hp2 := (keeps_internLsNode _ _ _ _ h3).trans ((keeps_internLNode _ _ _ _ h1).trans hp)
    rw [bind_run h1, bind_run h3, pinEq, bind_run (pinAt_ok hP PIN_EQ (by decide) s2 hp2)]
    exact h4
  have e : eqAt1 et ea eb = ((do
      let z ← zeroLevel
      let one ← internLNode (.succ z)
      let us ← internLsNode [one]
      let en ← pinEq
      internE (.const en us)) >>= fun e => do
        let e1 ← internE (.app e et)
        let e2 ← internE (.app e1 ea)
        internE (.app e2 eb)) := by simp only [eqAt1, bind_assoc]
  rw [e]
  sim_step hc
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  exact sim_app (by at_tac) (by at_tac)

end

/-- A pinned name the twin reads. -/
macro "sim_name " i:term : tactic => `(tactic| refine sim_pin ‹PinsFull _› $i (by decide) ?_)

/-! ## `Nat` comparisons and bytes -/

/-- `Nat.ble a b = Bool.true`. -/
def gBle (a b : Nat) : G Nat := do
  let x ← gAp2 PIN_NAT_BLE a b; let t ← emit (.cst PIN_BOOL); let bt ← emit (.cst PIN_BOOL_TRUE); gEq t x bt
def gGeq (n k : Nat) : G Nat := do let l ← emit (.lit k); gBle l n
def gLeq (n k : Nat) : G Nat := do let l ← emit (.lit k); gBle n l
def gByte (n d m k : Nat) : G Nat := do
  let q ← if d == 1 then pure n else do { let l ← emit (.lit d); gAp2 PIN_NAT_DIV n l }
  let lm ← emit (.lit m); let r ← gAp2 PIN_NAT_MOD q lm
  let lk ← emit (.lit k); let s ← gAp2 PIN_NAT_ADD r lk
  gAp1 PIN_UINT8_OF_NAT s
def gHypsGo (n : Nat) (first : Bool) : List (Nat × Nat) → G (List (List Nat))
  | [] => pure []
  | (lo, hi) :: rest => do
    let hs ← if first then pure [] else do { let g ← gGeq n lo; pure [g] }
    let l ← gLeq n hi
    let out ← gHypsGo n false rest
    pure ((hs ++ [l]) :: out)
def gBytes (n : Nat) : G (List (List Nat)) := do
  let un ← gAp1 PIN_UINT8_OF_NAT n
  let tail ← gByte n 1 64 128
  let mid64 ← gByte n 64 64 128
  let mid4096 ← gByte n 4096 64 128
  let lead2 ← gByte n 64 32 192
  let lead3 ← gByte n 4096 16 224
  let lead4 ← gByte n 262144 8 240
  pure [[un], [lead2, tail], [lead3, mid64, tail], [lead3, mid64, tail], [lead4, mid4096, mid64, tail]]
def gRanges (n : Nat) : G (List (List Nat × List Nat)) := do
  let hs ← gHypsGo n true utf8Bounds; let bs ← gBytes n; pure (hs.zip bs)

/-- One or two hypotheses. -/
def OneTwo (es : List EIdx) : Prop := es.length = 1 ∨ es.length = 2

/-- The registers of a range's hypotheses. -/
def RelH (rg : List EIdx) (xs : List Nat) (es : List EIdx) : Prop := Ats rg xs es ∧ OneTwo es

/-- The registers of a range. -/
def RelR (rg : List EIdx) (x : List Nat × List Nat) (e : List EIdx × List EIdx) : Prop :=
  RelH rg x.1 e.1 ∧ Ats rg x.2 e.2

theorem RelR.mono {rg rg' : List EIdx} {x : List Nat × List Nat} {e : List EIdx × List EIdx} (h : RelR rg x e)
    (hp : rg <+: rg') : RelR rg' x e := ⟨⟨h.1.1.mono hp, h.1.2⟩, h.2.mono hp⟩

theorem Rel2.zip {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} : ∀ {as : List α} {bs : List β} {cs : List γ}
    {ds : List δ}, Rel2 R as bs → Rel2 S cs ds → Rel2 (fun x y => R x.1 y.1 ∧ S x.2 y.2) (as.zip cs) (bs.zip ds)
  | [], [], _, _, _, _ => trivial
  | _ :: _, _ :: _, [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨⟨h1, h3⟩, h2.zip h4⟩

section
variable {P : Pins} {rg : List EIdx}

theorem sim_ble (hP : PinsFull P) {a b : Nat} {ea eb : EIdx} (ha : At rg a ea) (hb : At rg b eb) :
    Sim P rg (gBle a b) (bleTrue ea eb) At := by
  unfold gBle bleTrue
  sim_name PIN_NAT_BLE
  sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
  sim_name PIN_BOOL
  sim_step (sim_cst hP _)
  sim_name PIN_BOOL_TRUE
  sim_step (sim_cst hP _)
  exact sim_eq hP (by at_tac) (by at_tac) (by at_tac)

theorem sim_geq (hP : PinsFull P) {n : Nat} {en : EIdx} (hn : At rg n en) (k : Nat) :
    Sim P rg (gGeq n k) (utf8Geq en k) At := by
  unfold gGeq utf8Geq litK
  sim_step (sim_lit k)
  exact sim_ble hP (by at_tac) (by at_tac)

theorem sim_leq (hP : PinsFull P) {n : Nat} {en : EIdx} (hn : At rg n en) (k : Nat) :
    Sim P rg (gLeq n k) (utf8Leq en k) At := by
  unfold gLeq utf8Leq litK
  sim_step (sim_lit k)
  exact sim_ble hP (by at_tac) (by at_tac)

theorem sim_u8 (hP : PinsFull P) {n : Nat} {en : EIdx} (hn : At rg n en) :
    Sim P rg (gAp1 PIN_UINT8_OF_NAT n) (utf8U en) At := by
  unfold utf8U
  sim_name PIN_UINT8_OF_NAT
  exact sim_ap1 hP _ hn

theorem sim_byte (hP : PinsFull P) {n : Nat} {en : EIdx} (hn : At rg n en) (d m k : Nat) :
    Sim P rg (gByte n d m k) (utf8Byte en d m k) At := by
  have tail : ∀ (rg : List EIdx) (q : Nat) (eq : EIdx), At rg q eq → Sim P rg (do
      let lm ← emit (.lit m); let r ← gAp2 PIN_NAT_MOD q lm
      let lk ← emit (.lit k); let s ← gAp2 PIN_NAT_ADD r lk
      gAp1 PIN_UINT8_OF_NAT s) (do
      let lm ← litK m
      let mo ← natModName
      let r ← natAp2 mo eq lm
      let lk ← litK k
      let ad ← natAddName
      let s ← natAp2 ad r lk
      utf8U s) At := by
    intro rg q eq hq
    sim_step (sim_lit m)
    sim_name PIN_NAT_MOD
    sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
    sim_step (sim_lit k)
    sim_name PIN_NAT_ADD
    sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
    exact sim_u8 hP (by at_tac)
  unfold gByte utf8Byte
  dsimp only
  by_cases hd : (d == 1) = true
  · rw [ite_eq_left hd, ite_eq_left hd]
    sim_step (sim_pure (Q := At) hn)
    exact tail _ _ _ (by at_tac)
  · rw [ite_eq_right hd, ite_eq_right hd]
    sim_step (sim_lit d)
    sim_name PIN_NAT_DIV
    sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
    exact tail _ _ _ (by at_tac)

theorem sim_hypsGo (hP : PinsFull P) {n : Nat} {en : EIdx} : ∀ (L : List (Nat × Nat)) (first : Bool) (rg : List EIdx),
    At rg n en → Sim P rg (gHypsGo n first L) (utf8RangeHypsGo en first L) (fun rg => Rel2 (RelH rg))
  | [], _, _, _ => by unfold gHypsGo utf8RangeHypsGo; exact sim_pure trivial
  | (lo, hi) :: L, first, rg, hn => by
    have tail : ∀ (rg1 : List EIdx) (a1 : List Nat) (b1 : List EIdx), At rg1 n en → Ats rg1 a1 b1 →
        (b1.length = 0 ∨ b1.length = 1) → Sim P rg1 (do
          let l ← gLeq n hi
          let out ← gHypsGo n false L
          pure ((a1 ++ [l]) :: out)) (do
          let l ← utf8Leq en hi
          let out ← utf8RangeHypsGo en false L
          pure ((b1 ++ [l]) :: out)) (fun rg => Rel2 (RelH rg)) := by
      intro rg1 a1 b1 hn h1 hl
      refine sim_bind (sim_leq hP hn hi) (fun rg2 a2 b2 hp2 h2 => ?_)
      refine sim_bind (sim_hypsGo hP L false rg2 (hn.mono hp2)) (fun rg3 a3 b3 hp3 h3 => ?_)
      refine sim_pure ⟨⟨((h1.mono hp2).mono hp3).append ⟨h2.mono hp3, trivial⟩, ?_⟩, h3⟩
      rcases hl with h | h <;> simp [OneTwo, h]
    unfold gHypsGo utf8RangeHypsGo
    dsimp only
    cases first
    · simp only [Bool.false_eq_true, ite_false]
      refine sim_bind (sim_geq hP hn lo) (fun rg1 a1 b1 hp1 h1 => ?_)
      refine sim_bind (sim_pure (Q := fun rg a b => Ats rg a b ∧ b.length = 1) ⟨⟨h1, trivial⟩, rfl⟩)
        (fun rg2 a2 b2 hp2 h2 => ?_)
      exact tail _ _ _ ((hn.mono hp1).mono hp2) h2.1 (Or.inr h2.2)
    · simp only [ite_true]
      refine sim_bind (sim_pure (Q := fun rg a b => Ats rg a b ∧ b.length = 0) ⟨trivial, rfl⟩)
        (fun rg2 a2 b2 hp2 h2 => ?_)
      exact tail _ _ _ (hn.mono hp2) h2.1 (Or.inl h2.2)

theorem sim_bytes (hP : PinsFull P) {n : Nat} {en : EIdx} (hn : At rg n en) :
    Sim P rg (gBytes n) (utf8RangeBytes en) (fun rg => Rel2 (Ats rg)) := by
  unfold gBytes utf8RangeBytes
  sim_step (sim_u8 hP (by at_tac))
  sim_step (sim_byte hP (by at_tac) 1 64 128)
  sim_step (sim_byte hP (by at_tac) 64 64 128)
  sim_step (sim_byte hP (by at_tac) 4096 64 128)
  sim_step (sim_byte hP (by at_tac) 64 32 192)
  sim_step (sim_byte hP (by at_tac) 4096 16 224)
  sim_step (sim_byte hP (by at_tac) 262144 8 240)
  refine sim_pure ⟨⟨?_, trivial⟩, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, ?_, trivial⟩, trivial⟩ <;>
    at_tac

theorem sim_ranges (hP : PinsFull P) {n : Nat} {en : EIdx} (hn : At rg n en) :
    Sim P rg (gRanges n) (utf8Ranges en) (fun rg => Rel2 (RelR rg)) := by
  unfold gRanges utf8Ranges utf8RangeHyps
  refine sim_bind (sim_hypsGo hP _ _ _ hn) (fun rg1 a1 b1 hp1 h1 => ?_)
  refine sim_bind (sim_bytes hP (hn.mono hp1)) (fun rg2 a2 b2 hp2 h2 => ?_)
  exact sim_pure (Rel2.zip (h1.imp fun _ _ h => ⟨h.1.mono hp2, h.2⟩) h2)

end

/-! ## Byte lists, byte arrays, validity -/

def gNilU8 : G Nat := do let c ← emit (.cst0 PIN_LIST_NIL); let u ← emit (.cst PIN_UINT8); emit (.app c u)
def gConsU8 (x l : Nat) : G Nat := do
  let c ← emit (.cst0 PIN_LIST_CONS); let u ← emit (.cst PIN_UINT8)
  let f1 ← emit (.app c u); let f2 ← emit (.app f1 x); emit (.app f2 l)
def gListU8 : G Nat := do let c ← emit (.cst0 PIN_LIST); let u ← emit (.cst PIN_UINT8); emit (.app c u)
def gListCh : G Nat := do let c ← emit (.cst0 PIN_LIST); let u ← emit (.cst PIN_CHAR); emit (.app c u)
def gOnto : List Nat → Nat → G Nat
  | [], t => pure t
  | b :: bs, t => do let r ← gOnto bs t; gConsU8 b r
def gBA (l : Nat) : G Nat := do
  let c ← emit (.cst0 PIN_ARRAY_MK); let u ← emit (.cst PIN_UINT8)
  let m ← emit (.app c u); let a ← emit (.app m l)
  let b ← emit (.cst PIN_BYTE_ARRAY_MK); emit (.app b a)
def gValid (l : Nat) : G Nat := do let b ← gBA l; gAp1 PIN_BYTE_ARRAY_IS_VALID_UTF8 b
def gNatVar (i : Nat) : G Nat := do let t ← emit (.cst PIN_NAT); emit (.fv i t)

section
variable {P : Pins} {rg : List EIdx}

theorem sim_nilU8 (hP : PinsFull P) : Sim P rg gNilU8 byteListNil At := by
  unfold gNilU8 byteListNil
  sim_name PIN_LIST_NIL
  sim_step (sim_cst0 hP _)
  sim_name PIN_UINT8
  sim_step (sim_cst hP _)
  exact sim_app (by at_tac) (by at_tac)

theorem sim_consU8 (hP : PinsFull P) {x l : Nat} {ex el : EIdx} (hx : At rg x ex) (hl : At rg l el) :
    Sim P rg (gConsU8 x l) (byteListCons ex el) At := by
  unfold gConsU8 byteListCons
  sim_name PIN_LIST_CONS
  sim_step (sim_cst0 hP _)
  sim_name PIN_UINT8
  sim_step (sim_cst hP _)
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  exact sim_app (by at_tac) (by at_tac)

theorem sim_listU8 (hP : PinsFull P) : Sim P rg gListU8 listU8Ty At := by
  unfold gListU8 listU8Ty
  sim_name PIN_LIST
  sim_step (sim_cst0 hP _)
  sim_name PIN_UINT8
  sim_step (sim_cst hP _)
  exact sim_app (by at_tac) (by at_tac)

theorem sim_listCh (hP : PinsFull P) : Sim P rg gListCh listCharTy At := by
  unfold gListCh listCharTy
  sim_name PIN_LIST
  sim_step (sim_cst0 hP _)
  sim_name PIN_CHAR
  sim_step (sim_cst hP _)
  exact sim_app (by at_tac) (by at_tac)

theorem sim_onto (hP : PinsFull P) {t : Nat} {et : EIdx} : ∀ (bs : List Nat) (es : List EIdx) (rg : List EIdx),
    Ats rg bs es → At rg t et → Sim P rg (gOnto bs t) (bytesOnto es et) At
  | [], [], _, _, ht => by unfold gOnto bytesOnto; exact sim_pure ht
  | b :: bs, e :: es, rg, ⟨hb, hbs⟩, ht => by
    unfold gOnto bytesOnto
    refine sim_bind (sim_onto hP bs es rg hbs ht) (fun rg1 a1 b1 hp1 h1 => ?_)
    exact sim_consU8 hP (hb.mono hp1) h1

theorem sim_BA (hP : PinsFull P) {l : Nat} {el : EIdx} (hl : At rg l el) :
    Sim P rg (gBA l) (byteArrayOfList el) At := by
  unfold gBA byteArrayOfList
  sim_name PIN_ARRAY_MK
  sim_step (sim_cst0 hP _)
  sim_name PIN_UINT8
  sim_step (sim_cst hP _)
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_name PIN_BYTE_ARRAY_MK
  sim_step (sim_cst hP _)
  exact sim_app (by at_tac) (by at_tac)

theorem sim_valid (hP : PinsFull P) {l : Nat} {el : EIdx} (hl : At rg l el) :
    Sim P rg (gValid l) (utf8Valid el) At := by
  unfold gValid utf8Valid
  sim_name PIN_BYTE_ARRAY_IS_VALID_UTF8
  sim_step (sim_BA hP hl)
  exact sim_ap1 hP _ (by at_tac)

theorem sim_natVar (hP : PinsFull P) (i : Nat) : Sim P rg (gNatVar i) (natVar i) At := by
  unfold gNatVar natVar
  sim_name PIN_NAT
  sim_step (sim_cst hP _)
  exact sim_fv (by at_tac)

end

/-! ## The string certificates -/

/-- A statement's registers: the hypotheses' and the conclusion's. -/
abbrev StR := List Nat × Nat

def gStrSteps (l vl : Nat) (out : List StR) : List (List Nat × List Nat) → G (List StR)
  | [] => pure out
  | (hs, bs) :: rest => do
    let bl ← gOnto bs l; let vb ← gValid bl; let stp ← emit (.all vl vb)
    gStrSteps l vl (out ++ [(hs, stp)]) rest
def gStrStmts : G (List StR) := do
  let n ← gNatVar 0; let lty ← gListU8; let l ← emit (.fv 1 lty)
  let nilE ← gNilU8; let vnil ← gValid nilE; let vl ← gValid l
  let rs ← gRanges n
  gStrSteps l vl [([], vnil)] rs

/-- The variable count a string certificate's statement carries is read off its hypotheses. -/
def StrVars (e : Nat × List EIdx × EIdx) : Prop := (e.1 = 0 ∧ e.2.1 = []) ∨ (e.1 = 2 ∧ OneTwo e.2.1)

def RelStr (rg : List EIdx) (x : StR) (e : Nat × List EIdx × EIdx) : Prop :=
  (Ats rg x.1 e.2.1 ∧ At rg x.2 e.2.2) ∧ StrVars e

theorem RelStr.mono {rg rg' : List EIdx} {x : StR} {e : Nat × List EIdx × EIdx} (h : RelStr rg x e)
    (hp : rg <+: rg') : RelStr rg' x e := ⟨⟨h.1.1.mono hp, h.1.2.mono hp⟩, h.2⟩

section
variable {P : Pins} {rg : List EIdx}

theorem sim_strSteps (hP : PinsFull P) {l vl : Nat} {el evl : EIdx} :
    ∀ (rs : List (List Nat × List Nat)) (ers : List (List EIdx × List EIdx)) (out : List StR)
      (eout : List (Nat × List EIdx × EIdx)) (rg : List EIdx), Rel2 (RelR rg) rs ers → Rel2 (RelStr rg) out eout →
      At rg l el → At rg vl evl →
      Sim P rg (gStrSteps l vl out rs) (strCertSteps el evl eout ers) (fun rg => Rel2 (RelStr rg))
  | [], [], out, eout, rg, _, ho, _, _ => by unfold gStrSteps strCertSteps; exact sim_pure ho
  | (hs, bs) :: rs, (ehs, ebs) :: ers, out, eout, rg, ⟨⟨h1, h2⟩, hr⟩, ho, hl, hv => by
    unfold gStrSteps strCertSteps
    refine sim_bind (sim_onto hP bs ebs rg h2 hl) (fun rg1 a1 b1 hp1 q1 => ?_)
    refine sim_bind (sim_valid hP q1) (fun rg2 a2 b2 hp2 q2 => ?_)
    refine sim_bind (sim_all (hv.mono (hp1.trans hp2)) q2) (fun rg3 a3 b3 hp3 q3 => ?_)
    have hp := (hp1.trans hp2).trans hp3
    exact sim_strSteps hP rs ers _ _ rg3 (hr.imp fun _ _ h => h.mono hp)
      ((ho.imp fun _ _ h => h.mono hp).append ⟨⟨⟨h1.1.mono hp, q3⟩, Or.inr ⟨rfl, h1.2⟩⟩, trivial⟩)
      (hl.mono hp) (hv.mono hp)

theorem sim_strStmts (hP : PinsFull P) :
    Sim P rg gStrStmts strCertStmts (fun rg => Rel2 (RelStr rg)) := by
  unfold gStrStmts strCertStmts
  sim_step (sim_natVar hP 0)
  sim_step (sim_listU8 hP)
  sim_step (sim_fv (by at_tac))
  sim_step (sim_nilU8 hP)
  sim_step (sim_valid hP (by at_tac))
  sim_step (sim_valid hP (by at_tac))
  sim_step (sim_ranges hP (by at_tac))
  exact sim_strSteps hP _ _ _ _ _ (by assumption) ⟨⟨⟨trivial, by at_tac⟩, Or.inl ⟨rfl, rfl⟩⟩, trivial⟩ (by at_tac) (by at_tac)

end

/-! ## The `String.ofList` and `Char.ofNat` certificates -/

def RelS (rg : List EIdx) (x : StR) (e : List EIdx × EIdx) : Prop := Ats rg x.1 e.1 ∧ At rg x.2 e.2

theorem RelS.mono {rg rg' : List EIdx} {x : StR} {e : List EIdx × EIdx} (h : RelS rg x e) (hp : rg <+: rg') :
    RelS rg' x e := ⟨h.1.mono hp, h.2.mono hp⟩

def gCode (c : Nat) : G Nat := do
  let p1 ← emit (.proj PIN_CHAR c); let p2 ← emit (.proj PIN_UINT32 p1)
  let p3 ← emit (.proj PIN_BIT_VEC p2); emit (.proj PIN_FIN p3)
def gOfBA (bs h : Nat) : G Nat := do let b ← gBA bs; gAp2 PIN_STRING_OF_BYTE_ARRAY b h
def gEqStr (a b : Nat) : G Nat := do let t ← emit (.cst PIN_STRING); gEq t a b

structure OflR where
  charTy : Nat
  listChar : Nat
  listU8 : Nat
  c : Nat
  n : Nat
  l : Nat
  t : Nat
  validT : Nat
  heq : Nat

def gOflCtx (ofl : Nat) : G OflR := do
  let charTy ← emit (.cst PIN_CHAR); let c ← emit (.fv 0 charTy); let n ← gCode c
  let listChar ← gListCh; let l ← emit (.fv 1 listChar)
  let listU8 ← gListU8; let t ← emit (.fv 2 listU8)
  let validT ← gValid t; let h1 ← emit (.fv 3 validT)
  let ol ← emit (.app ofl l); let rhs ← gOfBA t h1; let heq ← gEqStr ol rhs
  pure ⟨charTy, listChar, listU8, c, n, l, t, validT, heq⟩
def gOflStep (ofl : Nat) (cx : OflR) (hyps bs : List Nat) : G StR := do
  let bt ← gOnto bs cx.t; let vbt ← gValid bt
  let h ← emit (.fv (5 + hyps.length) vbt); let rhs ← gOfBA bt h
  let lcc ← emit (.cst0 PIN_LIST_CONS); let f1 ← emit (.app lcc cx.charTy)
  let f2 ← emit (.app f1 cx.c); let cl ← emit (.app f2 cx.l); let lhs ← emit (.app ofl cl)
  let concl ← gEqStr lhs rhs
  pure ([cx.charTy, cx.listChar, cx.listU8, cx.validT, cx.heq] ++ hyps ++ [vbt], concl)
def gOflStepsGo (ofl : Nat) (cx : OflR) (out : List StR) : List (List Nat × List Nat) → G (List StR)
  | [] => pure out
  | (hs, bs) :: rest => do let s ← gOflStep ofl cx hs bs; gOflStepsGo ofl cx (out ++ [s]) rest
def gOflStmts (ofl : Nat) : G (List StR) := do
  let cx ← gOflCtx ofl
  let nilE ← gNilU8; let vnil ← gValid nilE; let h0 ← emit (.fv 0 vnil); let rhs ← gOfBA nilE h0
  let lnc ← emit (.cst0 PIN_LIST_NIL); let nilC ← emit (.app lnc cx.charTy); let lhs ← emit (.app ofl nilC)
  let c0 ← gEqStr lhs rhs
  let rs ← gRanges cx.n
  gOflStepsGo ofl cx [([vnil], c0)] rs
def gConStmts (ofn : Nat) : G (List StR) := do
  let natTy ← emit (.cst PIN_NAT); let n ← emit (.fv 0 natTy); let on ← emit (.app ofn n)
  let cc ← gCode on; let concl ← gEq natTy cc n
  let h1 ← gLeq n 55295; let h2 ← gGeq n 57344; let h3 ← gLeq n 1114111
  pure [([natTy, h1], concl), ([natTy, h2, h3], concl)]

structure RelOfl (rg : List EIdx) (x : OflR) (e : OfListCtxA) : Prop where
  charTy : At rg x.charTy e.charTy
  listChar : At rg x.listChar e.listChar
  listU8 : At rg x.listU8 e.listU8
  c : At rg x.c e.c
  n : At rg x.n e.n
  l : At rg x.l e.l
  t : At rg x.t e.t
  validT : At rg x.validT e.validT
  heq : At rg x.heq e.heq

theorem RelOfl.mono {rg rg' : List EIdx} {x : OflR} {e : OfListCtxA} (h : RelOfl rg x e) (hp : rg <+: rg') :
    RelOfl rg' x e :=
  ⟨h.charTy.mono hp, h.listChar.mono hp, h.listU8.mono hp, h.c.mono hp, h.n.mono hp, h.l.mono hp, h.t.mono hp,
    h.validT.mono hp, h.heq.mono hp⟩

section
variable {P : Pins} {rg : List EIdx}

theorem sim_code (hP : PinsFull P) {c : Nat} {ec : EIdx} (hc : At rg c ec) :
    Sim P rg (gCode c) (charCode ec) At := by
  unfold gCode charCode
  sim_name PIN_CHAR
  sim_step (sim_proj (by at_tac))
  sim_name PIN_UINT32
  sim_step (sim_proj (by at_tac))
  sim_name PIN_BIT_VEC
  sim_step (sim_proj (by at_tac))
  sim_name PIN_FIN
  exact sim_proj (by at_tac)

theorem sim_ofBA (hP : PinsFull P) {b h : Nat} {eb eh : EIdx} (hb : At rg b eb) (hh : At rg h eh) :
    Sim P rg (gOfBA b h) (ofBA eb eh) At := by
  unfold gOfBA ofBA
  sim_name PIN_STRING_OF_BYTE_ARRAY
  sim_step (sim_BA hP hb)
  exact sim_ap2 hP _ (by at_tac) (by at_tac)

theorem sim_eqStr (hP : PinsFull P) {a b : Nat} {ea eb : EIdx} (ha : At rg a ea) (hb : At rg b eb) :
    Sim P rg (gEqStr a b) (eqStr ea eb) At := by
  unfold gEqStr eqStr
  sim_name PIN_STRING
  sim_step (sim_cst hP _)
  exact sim_eq hP (by at_tac) (by at_tac) (by at_tac)

theorem sim_oflCtx (hP : PinsFull P) {ofl : Nat} {eo : EIdx} (ho : At rg ofl eo) :
    Sim P rg (gOflCtx ofl) (ofListCtx eo) RelOfl := by
  unfold gOflCtx ofListCtx
  sim_name PIN_CHAR
  sim_step (sim_cst hP _)
  sim_step (sim_fv (by at_tac))
  sim_step (sim_code hP (by at_tac))
  sim_step (sim_listCh hP)
  sim_step (sim_fv (by at_tac))
  sim_step (sim_listU8 hP)
  sim_step (sim_fv (by at_tac))
  sim_step (sim_valid hP (by at_tac))
  sim_step (sim_fv (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_ofBA hP (by at_tac) (by at_tac))
  sim_step (sim_eqStr hP (by at_tac) (by at_tac))
  exact sim_pure ⟨by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac⟩

theorem sim_oflStep (hP : PinsFull P) {ofl : Nat} {eo : EIdx} (ho : At rg ofl eo) {cx : OflR} {ecx : OfListCtxA}
    (hc : RelOfl rg cx ecx) {hs bs : List Nat} {ehs ebs : List EIdx} (hh : Ats rg hs ehs) (hb : Ats rg bs ebs) :
    Sim P rg (gOflStep ofl cx hs bs) (ofListStep eo ecx ehs ebs) RelS := by
  unfold gOflStep ofListStep
  rw [hh.length]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hc
  sim_step (sim_onto hP bs ebs rg hb (by at_tac))
  sim_step (sim_valid hP (by at_tac))
  sim_step (sim_fv (by at_tac))
  sim_step (sim_ofBA hP (by at_tac) (by at_tac))
  sim_name PIN_LIST_CONS
  sim_step (sim_cst0 hP _)
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_eqStr hP (by at_tac) (by at_tac))
  refine sim_pure ⟨Rel2.append (Rel2.append ⟨by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, trivial⟩ ?_)
    ⟨by at_tac, trivial⟩, by at_tac⟩
  at_tac

theorem sim_oflStepsGo (hP : PinsFull P) {ofl : Nat} {eo : EIdx} {cx : OflR} {ecx : OfListCtxA} :
    ∀ (rs : List (List Nat × List Nat)) (ers : List (List EIdx × List EIdx)) (out : List StR)
      (eout : List (List EIdx × EIdx)) (rg : List EIdx), Rel2 (RelR rg) rs ers → Rel2 (RelS rg) out eout →
      At rg ofl eo → RelOfl rg cx ecx →
      Sim P rg (gOflStepsGo ofl cx out rs) (ofListStepsGo eo ecx eout ers) (fun rg => Rel2 (RelS rg))
  | [], [], out, eout, rg, _, ho, _, _ => by unfold gOflStepsGo ofListStepsGo; exact sim_pure ho
  | (hs, bs) :: rs, (ehs, ebs) :: ers, out, eout, rg, ⟨⟨h1, h2⟩, hr⟩, ho, hl, hv => by
    unfold gOflStepsGo ofListStepsGo
    refine sim_bind (sim_oflStep hP hl hv h1.1 h2) (fun rg1 a1 b1 hp q1 => ?_)
    exact sim_oflStepsGo hP rs ers _ _ rg1 (hr.imp fun _ _ h => h.mono hp)
      ((ho.imp fun _ _ h => h.mono hp).append ⟨q1, trivial⟩) (hl.mono hp) (hv.mono hp)

theorem sim_oflStmts (hP : PinsFull P) {ofl : Nat} {eo : EIdx} (ho : At rg ofl eo) :
    Sim P rg (gOflStmts ofl) (ofListCertStmts eo) (fun rg => Rel2 (RelS rg)) := by
  unfold gOflStmts ofListCertStmts ofListSteps
  refine sim_bind (sim_oflCtx hP ho) (fun rg1 cx ecx hp1 hc => ?_)
  have hc' := hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hc'
  sim_step (sim_nilU8 hP)
  sim_step (sim_valid hP (by at_tac))
  sim_step (sim_fv (by at_tac))
  sim_step (sim_ofBA hP (by at_tac) (by at_tac))
  sim_name PIN_LIST_NIL
  sim_step (sim_cst0 hP _)
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_eqStr hP (by at_tac) (by at_tac))
  sim_step (sim_ranges hP (by at_tac))
  exact sim_oflStepsGo hP _ _ _ _ _ (by assumption) ⟨⟨⟨by at_tac, trivial⟩, by at_tac⟩, trivial⟩ (by at_tac)
    ⟨by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac, by at_tac⟩

theorem sim_conStmts (hP : PinsFull P) {ofn : Nat} {eo : EIdx} (ho : At rg ofn eo) :
    Sim P rg (gConStmts ofn) (charOfNatCertStmts eo) (fun rg => Rel2 (RelS rg)) := by
  unfold gConStmts charOfNatCertStmts
  sim_name PIN_NAT
  sim_step (sim_cst hP _)
  sim_step (sim_fv (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_code hP (by at_tac))
  sim_step (sim_eq hP (by at_tac) (by at_tac) (by at_tac))
  sim_step (sim_leq hP (by at_tac) _)
  sim_step (sim_geq hP (by at_tac) _)
  sim_step (sim_leq hP (by at_tac) _)
  exact sim_pure ⟨⟨⟨by at_tac, by at_tac, trivial⟩, by at_tac⟩, ⟨⟨by at_tac, by at_tac, by at_tac, trivial⟩, by at_tac⟩, trivial⟩

end

/-! ## Pairs: `ofListBytesEq` and the byte operations' equations -/

/-- The registers of an equation. -/
def RelP (rg : List EIdx) (x : Nat × Nat) (e : EIdx × EIdx) : Prop := At rg x.1 e.1 ∧ At rg x.2 e.2

def gBytesEq (v : Nat) : G (Nat × Nat) := do
  let lct ← gListCh; let l ← emit (.fv 0 lct); let vl ← emit (.app v l)
  let lhs ← emit (.proj PIN_STRING vl); let rhs ← gAp1 PIN_LIST_UTF8_ENCODE l
  pure (lhs, rhs)
def gByteNat (x : Nat) : G Nat := do
  let p1 ← emit (.proj PIN_UINT8 x); let p2 ← emit (.proj PIN_BIT_VEC p1); emit (.proj PIN_FIN p2)

/-- The terms every byte operation's equations are over. -/
structure ByR where
  x : Nat
  i : Nat
  z : Nat
  baNil : Nat
  baCons : Nat
  baL : Nat

def gByCtx : G ByR := do
  let uc ← emit (.cst PIN_UINT8); let x ← emit (.fv 0 uc)
  let lc ← emit (.cst0 PIN_LIST); let lty ← emit (.app lc uc); let l ← emit (.fv 1 lty)
  let natTy ← emit (.cst PIN_NAT); let i ← emit (.fv 2 natTy); let z ← emit (.cst PIN_NAT_ZERO)
  let nilE ← gNilU8; let baNil ← gBA nilE; let consE ← gConsU8 x l; let baCons ← gBA consE; let baL ← gBA l
  pure ⟨x, i, z, baNil, baCons, baL⟩
def gSizeEqs : G (List (Nat × Nat)) := do
  let y ← gByCtx
  let l1 ← gAp1 PIN_BYTE_ARRAY_SIZE y.baNil; let l2 ← gAp1 PIN_BYTE_ARRAY_SIZE y.baCons
  let inner ← gAp1 PIN_BYTE_ARRAY_SIZE y.baL; let r2 ← gAp1 PIN_NAT_SUCC inner
  pure [(l1, y.z), (l2, r2)]
def gGetEqs : G (List (Nat × Nat)) := do
  let y ← gByCtx
  let l1 ← gAp2 PIN_BYTE_ARRAY_GET_AS_NAT y.baNil y.i; let si ← gAp1 PIN_NAT_SUCC y.i
  let l2 ← gAp2 PIN_BYTE_ARRAY_GET_AS_NAT y.baCons si; let r2 ← gAp2 PIN_BYTE_ARRAY_GET_AS_NAT y.baL y.i
  let l3 ← gAp2 PIN_BYTE_ARRAY_GET_AS_NAT y.baCons y.z; let r3 ← gByteNat y.x
  pure [(l1, y.z), (l2, r2), (l3, r3)]
def gOnEqs : G (List (Nat × Nat)) := do
  let y ← gByCtx
  let oi ← gAp1 PIN_UINT8_OF_NAT y.i; let l1 ← gByteNat oi; let k ← emit (.lit 256)
  let r1 ← gAp2 PIN_NAT_MOD y.i k
  pure [(l1, r1)]

section
variable {P : Pins} {rg : List EIdx}

theorem sim_bytesEq (hP : PinsFull P) {v : Nat} {ev : EIdx} (hv : At rg v ev) :
    Sim P rg (gBytesEq v) (ofListBytesEq ev) RelP := by
  unfold gBytesEq ofListBytesEq
  sim_step (sim_listCh hP)
  sim_step (sim_fv (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_name PIN_STRING
  sim_step (sim_proj (by at_tac))
  sim_name PIN_LIST_UTF8_ENCODE
  sim_step (sim_ap1 hP _ (by at_tac))
  exact sim_pure ⟨by at_tac, by at_tac⟩

theorem sim_byteNat (hP : PinsFull P) {x : Nat} {ex : EIdx} (hx : At rg x ex) :
    Sim P rg (gByteNat x) (byteNat ex) At := by
  unfold gByteNat byteNat
  sim_name PIN_UINT8
  sim_step (sim_proj (by at_tac))
  sim_name PIN_BIT_VEC
  sim_step (sim_proj (by at_tac))
  sim_name PIN_FIN
  exact sim_proj (by at_tac)

/-- `byteOpEquations 0 c`, the shared terms built, the case on `c` in `tail`. -/
theorem sim_byEqs (hP : PinsFull P) (c : NIdx) (h : ByR → G (List (Nat × Nat)))
    (hk : ∀ rg' (y : ByR) (ex ei ez en ec el : EIdx), At rg' y.x ex → At rg' y.i ei → At rg' y.z ez →
      At rg' y.baNil en → At rg' y.baCons ec → At rg' y.baL el →
      Sim P rg' (h y)
        (if c == P.names[PIN_BYTE_ARRAY_SIZE]! then do
          let l1 ← natAp1 c en
          let l2 ← natAp1 c ec
          let inner ← natAp1 c el
          let r2 ← natAp1 P.names[PIN_NAT_SUCC]! inner
          pure [(l1, ez), (l2, r2)]
        else if c == P.names[PIN_BYTE_ARRAY_GET_AS_NAT]! then do
          let l1 ← natAp2 c en ei
          let si ← natAp1 P.names[PIN_NAT_SUCC]! ei
          let l2 ← natAp2 c ec si
          let r2 ← natAp2 c el ei
          let l3 ← natAp2 c ec ez
          let r3 ← byteNat ex
          pure [(l1, ez), (l2, r2), (l3, r3)]
        else if c == P.names[PIN_UINT8_OF_NAT]! then do
          let oi ← natAp1 c ei
          let l1 ← byteNat oi
          let k ← internE (.lit (.natVal 256))
          let mo ← natModName
          let r1 ← natAp2 mo ei k
          pure [(l1, r1)]
        else pure []) (fun rg => Rel2 (RelP rg))) :
    Sim P rg (do let y ← gByCtx; h y) (byteOpEquations 0 c) (fun rg => Rel2 (RelP rg)) := by
  have e : (do let y ← gByCtx; h y) = (do
      let uc ← emit (.cst PIN_UINT8); let x ← emit (.fv 0 uc)
      let lc ← emit (.cst0 PIN_LIST); let lty ← emit (.app lc uc); let l ← emit (.fv 1 lty)
      let natTy ← emit (.cst PIN_NAT); let i ← emit (.fv 2 natTy); let z ← emit (.cst PIN_NAT_ZERO)
      let nilE ← gNilU8; let baNil ← gBA nilE; let consE ← gConsU8 x l; let baCons ← gBA consE; let baL ← gBA l
      h ⟨x, i, z, baNil, baCons, baL⟩) := by
    funext n; simp only [gByCtx, bind, pure, List.append_assoc, List.append_nil, List.length_append, Nat.add_assoc]
  rw [e]
  unfold byteOpEquations
  sim_name PIN_UINT8
  sim_step (sim_cst hP _)
  sim_step (sim_fv (by at_tac))
  sim_name PIN_LIST
  sim_step (sim_cst0 hP _)
  sim_step (sim_app (by at_tac) (by at_tac))
  sim_step (sim_fv (by at_tac))
  sim_name PIN_NAT
  sim_step (sim_cst hP _)
  sim_step (sim_fv (by at_tac))
  sim_name PIN_NAT_ZERO
  sim_step (sim_cst hP _)
  sim_name PIN_NAT_SUCC
  sim_step (sim_nilU8 hP)
  sim_step (sim_BA hP (by at_tac))
  sim_step (sim_consU8 hP (by at_tac) (by at_tac))
  sim_step (sim_BA hP (by at_tac))
  sim_step (sim_BA hP (by at_tac))
  sim_name PIN_BYTE_ARRAY_SIZE
  sim_name PIN_BYTE_ARRAY_GET_AS_NAT
  sim_name PIN_UINT8_OF_NAT
  exact hk _ ⟨_, _, _, _, _, _⟩ _ _ _ _ _ _ (by at_tac) (by at_tac) (by at_tac) (by at_tac) (by at_tac) (by at_tac)

theorem sim_sizeEqs (hP : PinsFull P) (c : NIdx) (hc : c = P.names[PIN_BYTE_ARRAY_SIZE]!) :
    Sim P rg gSizeEqs (byteOpEquations 0 c) (fun rg => Rel2 (RelP rg)) := by
  refine sim_byEqs hP c _ (fun rg' y ex ei ez en ec el h1 h2 h3 h4 h5 h6 => ?_)
  rw [ite_eq_left (by simp [hc])]; subst hc
  sim_step (sim_ap1 hP _ (by at_tac))
  sim_step (sim_ap1 hP _ (by at_tac))
  sim_step (sim_ap1 hP _ (by at_tac))
  sim_step (sim_ap1 hP _ (by at_tac))
  exact sim_pure ⟨⟨by at_tac, by at_tac⟩, ⟨by at_tac, by at_tac⟩, trivial⟩

theorem sim_getEqs (hP : PinsFull P) (c : NIdx) (h0 : (c == P.names[PIN_BYTE_ARRAY_SIZE]!) = false)
    (hc : c = P.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) :
    Sim P rg gGetEqs (byteOpEquations 0 c) (fun rg => Rel2 (RelP rg)) := by
  refine sim_byEqs hP c _ (fun rg' y ex ei ez en ec el h1 h2 h3 h4 h5 h6 => ?_)
  rw [ite_eq_right (by simp [h0]), ite_eq_left (by simp [hc])]; subst hc
  sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
  sim_step (sim_ap1 hP _ (by at_tac))
  sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
  sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
  sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
  sim_step (sim_byteNat hP (by at_tac))
  exact sim_pure ⟨⟨by at_tac, by at_tac⟩, ⟨by at_tac, by at_tac⟩, ⟨by at_tac, by at_tac⟩, trivial⟩

theorem sim_onEqs (hP : PinsFull P) (c : NIdx) (h0 : (c == P.names[PIN_BYTE_ARRAY_SIZE]!) = false)
    (h1 : (c == P.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) = false) (hc : c = P.names[PIN_UINT8_OF_NAT]!) :
    Sim P rg gOnEqs (byteOpEquations 0 c) (fun rg => Rel2 (RelP rg)) := by
  refine sim_byEqs hP c _ (fun rg' y ex ei ez en ec el h1' h2 h3 h4 h5 h6 => ?_)
  rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1]), ite_eq_left (by simp [hc])]; subst hc
  sim_step (sim_ap1 hP _ (by at_tac))
  sim_step (sim_byteNat hP (by at_tac))
  sim_step (sim_lit 256)
  sim_name PIN_NAT_MOD
  sim_step (sim_ap2 hP _ (by at_tac) (by at_tac))
  exact sim_pure ⟨⟨by at_tac, by at_tac⟩, trivial⟩

end

/-! ## Types the stored constants are compared with -/

def gArrow (p q : Nat) : G Nat := do let a ← emit (.cst p); let b ← emit (.cst q); emit (.all a b)
/-- `ByteArray → Nat → Nat`. -/
def gGetTy : G Nat := do let b ← emit (.cst PIN_BYTE_ARRAY); let n ← gArrow PIN_NAT PIN_NAT; emit (.all b n)
/-- `List Char → String`. -/
def gOflTy : G Nat := do let l ← gListCh; let s ← emit (.cst PIN_STRING); emit (.all l s)

section
variable {P : Pins} {rg : List EIdx}

theorem sim_arrow (hP : PinsFull P) (p q : Nat) :
    Sim P rg (gArrow p q) (arrowConsts P.names[p]! P.names[q]!) At := by
  unfold gArrow arrowConsts
  sim_step (sim_cst hP _)
  sim_step (sim_cst hP _)
  exact sim_all (by at_tac) (by at_tac)

theorem sim_oflTy (hP : PinsFull P) : Sim P rg gOflTy (do
    let lct ← listCharTy
    let sn ← pinString
    let sc ← constE sn
    internE (.forallE lct sc)) At := by
  unfold gOflTy
  sim_step (sim_listCh hP)
  sim_name PIN_STRING
  sim_step (sim_cst hP _)
  exact sim_all (by at_tac) (by at_tac)

theorem sim_sizeTy (hP : PinsFull P) (c : NIdx) (hc : c = P.names[PIN_BYTE_ARRAY_SIZE]!) :
    Sim P rg (gArrow PIN_BYTE_ARRAY PIN_NAT) (byteOpTy c) At := by
  unfold byteOpTy
  sim_name PIN_BYTE_ARRAY_SIZE
  sim_name PIN_BYTE_ARRAY_GET_AS_NAT
  sim_name PIN_BYTE_ARRAY
  sim_name PIN_NAT
  rw [ite_eq_left (by simp [hc])]
  exact sim_arrow hP _ _

theorem sim_getTy (hP : PinsFull P) (c : NIdx) (h0 : (c == P.names[PIN_BYTE_ARRAY_SIZE]!) = false)
    (hc : c = P.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) : Sim P rg gGetTy (byteOpTy c) At := by
  unfold byteOpTy gGetTy
  sim_name PIN_BYTE_ARRAY_SIZE
  sim_name PIN_BYTE_ARRAY_GET_AS_NAT
  sim_name PIN_BYTE_ARRAY
  sim_name PIN_NAT
  rw [ite_eq_right (by simp [h0]), ite_eq_left (by simp [hc])]
  sim_step (sim_cst hP _)
  sim_step (sim_arrow hP _ _)
  exact sim_all (by at_tac) (by at_tac)

theorem sim_onTy (hP : PinsFull P) (c : NIdx) (h0 : (c == P.names[PIN_BYTE_ARRAY_SIZE]!) = false)
    (h1 : (c == P.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) = false) :
    Sim P rg (gArrow PIN_NAT PIN_UINT8) (byteOpTy c) At := by
  unfold byteOpTy
  sim_name PIN_BYTE_ARRAY_SIZE
  sim_name PIN_BYTE_ARRAY_GET_AS_NAT
  sim_name PIN_BYTE_ARRAY
  sim_name PIN_NAT
  rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1])]
  sim_name PIN_UINT8
  exact sim_arrow hP _ _

end

/-! ## Sizes -/

theorem strStmts_ok : opsOK 0 (gStrStmts 0).2 = true := by decide +kernel
theorem oflStmts_ok : opsOK 1 (gOflStmts 0 1).2 = true := by decide +kernel
theorem conStmts_ok : opsOK 1 (gConStmts 0 1).2 = true := by decide +kernel
theorem bytesEq_ok : opsOK 1 (gBytesEq 0 1).2 = true := by decide +kernel
theorem sizeEqs_ok : opsOK 0 (gSizeEqs 0).2 = true := by decide +kernel
theorem getEqs_ok : opsOK 0 (gGetEqs 0).2 = true := by decide +kernel
theorem onEqs_ok : opsOK 0 (gOnEqs 0).2 = true := by decide +kernel

end ConPanqueque.T.Decl.Gen
