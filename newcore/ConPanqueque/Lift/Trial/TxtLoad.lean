import ConPanqueque.Lift.Trial.AuxRead

/-!
# Trial: the program's own texts are written

The built-in records and the basis pins are texts in the program: functions that do nothing but store words (`chL` reads the words off the syntax).  **`pre_load_wp`**, **`bas_load_wp`**: after them the text (`preT`, `basT`) is in memory, with a zero byte behind it.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend

variable {σ : Type}

/-- The stores of a function that does nothing else. -/
def chL : ProgHOL 64 → Option (List (W × W))
  | .return (.const w) => if w = 0 then some [] else none
  | .seq (.store (.op .add [.const a, .const b]) (.const w)) q => (chL q).map ((a + b, w) :: ·)
  | _ => none

/-- Where the texts are. -/
def TxW (x : W × W) : Bool := decide (69793218560 ≤ x.1.toNat ∧ x.1.toNat < 86973087744 ∧ x.1.toNat % 8 = 0)

variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem chain_wp (hA : DomAll C) {Φ : MlS → List W → Option (PM σ W)} : ∀ {p : ProgHOL 64} {L : List (W × W)} {m : PM σ W}, PM.retS (den C Φ [] p []) = m → chL p = some L → L.all TxW = true →
    ∀ {s : St σ} {Q : W → St σ → Prop}, Q 0 { s with mem := mset s.mem L } → wp m Q X s := by
  suffices H : ∀ (p : ProgHOL 64) (L : List (W × W)), chL p = some L → L.all TxW = true → ∀ {s : St σ} {Q : W → St σ → Prop}, Q 0 { s with mem := mset s.mem L } → wp (den C Φ [] p []) (retQ Q) X s by
    intro p L m hm h1 h2 s Q hQ; subst hm; exact wp_retS (H p L h1 h2 hQ)
  intro p
  fun_induction chL p with
  | case1 => rintro L ⟨⟩ _ s Q hQ; exact wp_ev (a := 0) rfl (wp_pure hQ)
  | case2 => intro L h; cases h
  | case3 a b w q ih =>
    intro L h h2 s Q hQ
    obtain ⟨L', h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.1 (show (TxW (a + b, w) && L'.all TxW) = true from h2)
    have t1 : 69793218560 ≤ (a + b).toNat ∧ (a + b).toNat < 86973087744 ∧ (a + b).toNat % 8 = 0 := of_decide_eq_true t1
    show wp (PM.seqS (PM.ev _ fun x => PM.ev _ fun v => PM.upd _ _) _) _ _ _
    refine wp_seqS (wp_ev (a := a + b) ?_ (wp_ev (a := w) rfl (wp_st64 (hA _ t1.2.2 (by omega) (by omega)) (wp_pure ?_))))
    · show some (a + (b + (0 : W))) = _; rw [show b + (0 : W) = b from BitVec.add_zero b]
    · exact ih L' h' t2 hQ
  | case4 => intro L h; cases h

/-- One of the functions after the others. -/
theorem ldstep {m : PM σ W} {L A : List (W × W)} {k : List W → PM σ SR} {vs : List W} {Q : SR → St σ → Prop} {s0 s : St σ} (hm : ∀ (s : St σ) (Q : W → St σ → Prop), Q 0 { s with mem := mset s.mem L } → wp m Q X s)
    (e : s.mem = mset s0.mem A) (f : s.ffi = s0.ffi) (h : ∀ s', s'.mem = mset s0.mem (A ++ L) → s'.ffi = s0.ffi → wp (k vs) Q X s') : wp ((m.call (fun _ => PM.pure (SR.norm vs)) PM.throw).seqS k) Q X s :=
  wp_seqS (wp_call ((hm s.dec (fun w s' => w = 0 ∧ s' = { s.dec with mem := mset s.mem L }) ⟨rfl, rfl⟩).imp
    (fun _ s' p => wp_pure (h s' (by rw [p.2]; show mset s.mem L = _; rw [e]; exact (List.foldl_append ..).symm) (by rw [p.2]; exact f))) (fun _ _ _ x => wp_throw x)))

/-- The words that the functions `ps` store. -/
def ldL (ps : List (ProgHOL 64)) : List (W × W) := ps.foldl (fun A p => A ++ (chL p).getD []) []

/-- The bytes of a word. -/
def byW (w : W) : List UInt8 := (List.range 8).map fun j => UInt8.ofNat (w.toNat / 256 ^ j % 256)

/-- The text that the words are, `n` bytes of it. -/
def txL (L : List (W × W)) (n : Nat) : List UInt8 := (L.flatMap fun x => byW x.2).take n

theorem byW_len (w : W) : (byW w).length = 8 := rfl

theorem flat_len : ∀ L : List (W × W), (L.flatMap fun x => byW x.2).length = 8 * L.length
  | [] => rfl
  | x :: t => by rw [List.flatMap_cons, List.length_append, flat_len t, byW_len, List.length_cons]; omega

theorem flat_get : ∀ (L : List (W × W)) (k : Nat) (h : k < (L.flatMap fun x => byW x.2).length) (h' : k / 8 < L.length), ((L.flatMap fun x => byW x.2)[k]).toNat = (L[k / 8]).2.toNat / 256 ^ (k % 8) % 256
  | x :: t, k, h, h' => by
    by_cases c : k < 8
    · have e0 : k / 8 = 0 := by omega
      have e1 : k % 8 = k := by omega
      simp only [List.flatMap_cons, List.getElem_append_left (show k < (byW x.2).length from c), e0, e1, List.getElem_cons_zero]
      simp only [byW, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    · have e0 : k / 8 = (k - 8) / 8 + 1 := by omega
      have e1 : k % 8 = (k - 8) % 8 := by omega
      have hl : (byW x.2).length ≤ k := Nat.not_lt.mp c
      have h2 : k - 8 < (t.flatMap fun x => byW x.2).length := by rw [flat_len] at h ⊢; rw [List.length_cons] at h; omega
      have := flat_get t (k - 8) h2 (by rw [List.length_cons] at h'; omega)
      simp only [List.flatMap_cons, List.getElem_append_right hl, e0, e1, List.getElem_cons_succ, byW_len]
      exact this

/-- The words lie one after the other from `b`. -/
def Cons (b : W) (L : List (W × W)) : Prop := L.map Prod.fst = (List.range L.length).map fun i => b + BitVec.ofNat 64 (8 * i)

theorem Cons.get {b : W} {L : List (W × W)} (h : Cons b L) (hb : b.toNat + 8 * L.length < 2 ^ 64) (m : W → W) {i : Nat} (hi : i < L.length) : mset m L (b + nw (8 * i)) = L[i].2 := by
  have fst : ∀ j (hj : j < L.length), L[j].1 = b + nw (8 * j) := fun j hj => by
    have e := congrArg (fun l => l[j]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range hj, Option.map_some] at e
    exact Option.some.inj e
  have hs : L = L.take i ++ L[i] :: L.drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  have e1 : mset m L = mset (upd1 (mset m (L.take i)) L[i].1 L[i].2) (L.drop (i + 1)) := by
    conv => lhs; rw [hs]
    unfold mset; rw [List.foldl_append]; rfl
  rw [e1, mset_out, fst i hi]
  · exact upd1_self _ _ _
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_drop] at hj
    rw [List.getElem_drop, fst _ (by omega)]
    exact ne_of_toNat (by rw [off_nat (by omega), off_nat (by omega)]; omega)

/-- **The text is in memory.** -/
theorem Cons.txt {b : W} {L : List (W × W)} (h : Cons b L) (hb : b.toNat + 8 * L.length < 2 ^ 64) (b8 : b.toNat % 8 = 0) (m : W → W) {k : Nat} (hk : k < 8 * L.length) :
    Bt (mset m L) b k = ((L.flatMap fun x => byW x.2)[k]'(by rw [flat_len]; exact hk)).toNat := by
  rw [flat_get L k _ (by omega)]
  have e : align8 (b + nw k) = b + nw (8 * (k / 8)) := BitVec.eq_of_toNat_eq (by
    have := align8_toNat (b + nw k)
    rw [off_nat (by omega)] at this
    rw [this, off_nat (by omega)]; omega)
  unfold Bt byt
  rw [e, h.get hb m (by omega), off_nat (by omega)]
  congr 3; omega

theorem Cons.ats {b : W} {L : List (W × W)} (h : Cons b L) (hb : b.toNat + 8 * L.length < 2 ^ 64) (b8 : b.toNat % 8 = 0) (m : W → W) {n : Nat} (hn : n ≤ 8 * L.length) : Ats (Bt (mset m L) b) 0 (txL L n) ∧ (txL L n).length = n := by
  have l1 : (txL L n).length = n := by unfold txL; rw [List.length_take, flat_len]; omega
  refine ⟨fun i hi => ?_, l1⟩
  rw [Nat.zero_add, h.txt hb b8 m (by omega)]
  simp only [txL, List.getElem_take]

/-- The functions of the two texts, and the texts. -/
def preB : List (ProgHOL 64) := [Nm.«b_pre_load_0», Nm.«b_pre_load_1», Nm.«b_pre_load_2», Nm.«b_pre_load_3», Nm.«b_pre_load_4», Nm.«b_pre_load_5», Nm.«b_pre_load_6», Nm.«b_pre_load_7», Nm.«b_pre_load_8», Nm.«b_pre_load_9», Nm.«b_pre_load_10», Nm.«b_pre_load_11», Nm.«b_pre_load_12», Nm.«b_pre_load_13», Nm.«b_pre_load_14», Nm.«b_pre_load_15», Nm.«b_pre_load_16», Nm.«b_pre_load_17», Nm.«b_pre_load_18», Nm.«b_pre_load_19», Nm.«b_pre_load_20», Nm.«b_pre_load_21»]
def basB : List (ProgHOL 64) := [Nm.«b_bas_load_0», Nm.«b_bas_load_1», Nm.«b_bas_load_2», Nm.«b_bas_load_3», Nm.«b_bas_load_4», Nm.«b_bas_load_5», Nm.«b_bas_load_6», Nm.«b_bas_load_7», Nm.«b_bas_load_8», Nm.«b_bas_load_9», Nm.«b_bas_load_10», Nm.«b_bas_load_11», Nm.«b_bas_load_12», Nm.«b_bas_load_13», Nm.«b_bas_load_14», Nm.«b_bas_load_15», Nm.«b_bas_load_16», Nm.«b_bas_load_17», Nm.«b_bas_load_18», Nm.«b_bas_load_19», Nm.«b_bas_load_20», Nm.«b_bas_load_21», Nm.«b_bas_load_22», Nm.«b_bas_load_23», Nm.«b_bas_load_24», Nm.«b_bas_load_25», Nm.«b_bas_load_26», Nm.«b_bas_load_27», Nm.«b_bas_load_28», Nm.«b_bas_load_29», Nm.«b_bas_load_30», Nm.«b_bas_load_31»]
def preL : List (W × W) := ldL preB
def basL : List (W × W) := ldL basB
def preT : List UInt8 := txL preL 10780
def basT : List UInt8 := txL basL 15878

instance (b : W) (L : List (W × W)) : Decidable (Cons b L) := by unfold Cons; infer_instance

theorem preL_ok : Cons 86956310528 preL ∧ preL.length = 1348 ∧ (preL.all fun x => TxW x) = true := by decide +kernel
theorem basL_ok : Cons 86964699136 basL ∧ basL.length = 1985 ∧ (basL.all fun x => TxW x) = true := by decide +kernel
theorem preZ : (preL.flatMap fun x => byW x.2)[10780]? = some 0 := by decide +kernel
theorem basZ : (basL.flatMap fun x => byW x.2)[15878]? = some 0 := by decide +kernel

/-- What a text's loader leaves. -/
structure LdP (b : W) (l : List UInt8) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  out : ∀ q : W, ¬ (b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + l.length + 8) → s'.mem q = s.mem q
  txt : Ats (Bt s'.mem b) 0 l
  z : Bt s'.mem b l.length = 0

theorem LdP.of {b : W} {L : List (W × W)} {n : Nat} {s s' : St σ} (h : Cons b L) (hb : b.toNat + 8 * L.length < 2 ^ 64) (b8 : b.toNat % 8 = 0) (hn : n < 8 * L.length) (hn' : 8 * L.length ≤ n + 8) (hz : (L.flatMap fun x => byW x.2)[n]? = some 0)
    (e : s'.mem = mset s.mem L) (f : s'.ffi = s.ffi) : LdP b (txL L n) s s' := by
  obtain ⟨a1, a2⟩ := h.ats hb b8 s.mem (Nat.le_of_lt hn)
  refine ⟨f, fun q hq => ?_, by rw [e]; exact a1, ?_⟩
  · rw [e]
    refine mset_out fun x hx c => ?_
    have : x.1 ∈ L.map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [h] at this
    obtain ⟨i, i1, i2⟩ := List.mem_map.1 this
    have i1 := List.mem_range.1 i1
    have : q.toNat = b.toNat + 8 * i := by rw [c, ← i2]; exact off_nat (by omega)
    rw [a2] at hq; omega
  · rw [a2, e, h.txt hb b8 s.mem hn]
    rw [List.getElem?_eq_getElem (by rw [flat_len]; exact hn)] at hz
    rw [Option.some.inj hz]; rfl

set_option maxRecDepth 8000 in
/-- **`pre_load`** -/
theorem pre_load_wp (hA : DomAll C) {s : St σ} {Q : W → St σ → Prop} (hK : ∀ s', LdP 86956310528 preT s s' → Q 10780 s') : wp (Nm.l_pre_load C) Q X s := by
  dsimp only [Nm.l_pre_load, Nm.s_pre_load]
  refine wp_retS ?_
  have e0 : s.mem = mset s.mem [] := rfl
  have f0 : s.ffi = s.ffi := rfl
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_0» C).2 fun _ _ => none) rfl (by decide +kernel)) e0 f0 fun s1 e1 f1 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_1» C).2 fun _ _ => none) rfl (by decide +kernel)) e1 f1 fun s2 e2 f2 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_2» C).2 fun _ _ => none) rfl (by decide +kernel)) e2 f2 fun s3 e3 f3 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_3» C).2 fun _ _ => none) rfl (by decide +kernel)) e3 f3 fun s4 e4 f4 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_4» C).2 fun _ _ => none) rfl (by decide +kernel)) e4 f4 fun s5 e5 f5 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_5» C).2 fun _ _ => none) rfl (by decide +kernel)) e5 f5 fun s6 e6 f6 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_6» C).2 fun _ _ => none) rfl (by decide +kernel)) e6 f6 fun s7 e7 f7 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_7» C).2 fun _ _ => none) rfl (by decide +kernel)) e7 f7 fun s8 e8 f8 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_8» C).2 fun _ _ => none) rfl (by decide +kernel)) e8 f8 fun s9 e9 f9 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_9» C).2 fun _ _ => none) rfl (by decide +kernel)) e9 f9 fun s10 e10 f10 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_10» C).2 fun _ _ => none) rfl (by decide +kernel)) e10 f10 fun s11 e11 f11 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_11» C).2 fun _ _ => none) rfl (by decide +kernel)) e11 f11 fun s12 e12 f12 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_12» C).2 fun _ _ => none) rfl (by decide +kernel)) e12 f12 fun s13 e13 f13 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_13» C).2 fun _ _ => none) rfl (by decide +kernel)) e13 f13 fun s14 e14 f14 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_14» C).2 fun _ _ => none) rfl (by decide +kernel)) e14 f14 fun s15 e15 f15 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_15» C).2 fun _ _ => none) rfl (by decide +kernel)) e15 f15 fun s16 e16 f16 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_16» C).2 fun _ _ => none) rfl (by decide +kernel)) e16 f16 fun s17 e17 f17 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_17» C).2 fun _ _ => none) rfl (by decide +kernel)) e17 f17 fun s18 e18 f18 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_18» C).2 fun _ _ => none) rfl (by decide +kernel)) e18 f18 fun s19 e19 f19 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_19» C).2 fun _ _ => none) rfl (by decide +kernel)) e19 f19 fun s20 e20 f20 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_20» C).2 fun _ _ => none) rfl (by decide +kernel)) e20 f20 fun s21 e21 f21 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_pre_load_21» C).2 fun _ _ => none) rfl (by decide +kernel)) e21 f21 fun s22 e22 f22 => ?_
  obtain ⟨h1, h2, -⟩ := preL_ok
  exact wp_pure (hK _ (.of h1 (by rw [h2]; decide) (by decide) (by rw [h2]; decide) (by rw [h2]; decide) preZ e22 f22))

set_option maxRecDepth 8000 in
/-- **`bas_load`** -/
theorem bas_load_wp (hA : DomAll C) {s : St σ} {Q : W → St σ → Prop} (hK : ∀ s', LdP 86964699136 basT s s' → Q 15878 s') : wp (Nm.l_bas_load C) Q X s := by
  dsimp only [Nm.l_bas_load, Nm.s_bas_load]
  refine wp_retS ?_
  have e0 : s.mem = mset s.mem [] := rfl
  have f0 : s.ffi = s.ffi := rfl
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_0» C).2 fun _ _ => none) rfl (by decide +kernel)) e0 f0 fun s1 e1 f1 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_1» C).2 fun _ _ => none) rfl (by decide +kernel)) e1 f1 fun s2 e2 f2 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_2» C).2 fun _ _ => none) rfl (by decide +kernel)) e2 f2 fun s3 e3 f3 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_3» C).2 fun _ _ => none) rfl (by decide +kernel)) e3 f3 fun s4 e4 f4 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_4» C).2 fun _ _ => none) rfl (by decide +kernel)) e4 f4 fun s5 e5 f5 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_5» C).2 fun _ _ => none) rfl (by decide +kernel)) e5 f5 fun s6 e6 f6 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_6» C).2 fun _ _ => none) rfl (by decide +kernel)) e6 f6 fun s7 e7 f7 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_7» C).2 fun _ _ => none) rfl (by decide +kernel)) e7 f7 fun s8 e8 f8 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_8» C).2 fun _ _ => none) rfl (by decide +kernel)) e8 f8 fun s9 e9 f9 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_9» C).2 fun _ _ => none) rfl (by decide +kernel)) e9 f9 fun s10 e10 f10 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_10» C).2 fun _ _ => none) rfl (by decide +kernel)) e10 f10 fun s11 e11 f11 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_11» C).2 fun _ _ => none) rfl (by decide +kernel)) e11 f11 fun s12 e12 f12 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_12» C).2 fun _ _ => none) rfl (by decide +kernel)) e12 f12 fun s13 e13 f13 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_13» C).2 fun _ _ => none) rfl (by decide +kernel)) e13 f13 fun s14 e14 f14 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_14» C).2 fun _ _ => none) rfl (by decide +kernel)) e14 f14 fun s15 e15 f15 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_15» C).2 fun _ _ => none) rfl (by decide +kernel)) e15 f15 fun s16 e16 f16 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_16» C).2 fun _ _ => none) rfl (by decide +kernel)) e16 f16 fun s17 e17 f17 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_17» C).2 fun _ _ => none) rfl (by decide +kernel)) e17 f17 fun s18 e18 f18 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_18» C).2 fun _ _ => none) rfl (by decide +kernel)) e18 f18 fun s19 e19 f19 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_19» C).2 fun _ _ => none) rfl (by decide +kernel)) e19 f19 fun s20 e20 f20 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_20» C).2 fun _ _ => none) rfl (by decide +kernel)) e20 f20 fun s21 e21 f21 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_21» C).2 fun _ _ => none) rfl (by decide +kernel)) e21 f21 fun s22 e22 f22 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_22» C).2 fun _ _ => none) rfl (by decide +kernel)) e22 f22 fun s23 e23 f23 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_23» C).2 fun _ _ => none) rfl (by decide +kernel)) e23 f23 fun s24 e24 f24 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_24» C).2 fun _ _ => none) rfl (by decide +kernel)) e24 f24 fun s25 e25 f25 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_25» C).2 fun _ _ => none) rfl (by decide +kernel)) e25 f25 fun s26 e26 f26 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_26» C).2 fun _ _ => none) rfl (by decide +kernel)) e26 f26 fun s27 e27 f27 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_27» C).2 fun _ _ => none) rfl (by decide +kernel)) e27 f27 fun s28 e28 f28 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_28» C).2 fun _ _ => none) rfl (by decide +kernel)) e28 f28 fun s29 e29 f29 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_29» C).2 fun _ _ => none) rfl (by decide +kernel)) e29 f29 fun s30 e30 f30 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_30» C).2 fun _ _ => none) rfl (by decide +kernel)) e30 f30 fun s31 e31 f31 => ?_
  refine ldstep (fun s Q => chain_wp hA ((Nm.«s_bas_load_31» C).2 fun _ _ => none) rfl (by decide +kernel)) e31 f31 fun s32 e32 f32 => ?_
  obtain ⟨h1, h2, -⟩ := basL_ok
  exact wp_pure (hK _ (.of h1 (by rw [h2]; decide) (by decide) (by rw [h2]; decide) (by rw [h2]; decide) basZ e32 f32))
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.pre_load_wp
#print axioms ConPanqueque.Lift.Front.bas_load_wp
