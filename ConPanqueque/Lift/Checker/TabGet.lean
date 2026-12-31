import ConPanqueque.Lift.Probe
import ConPanqueque.Lift.Mem32
import ConPanqueque.Lift.Checker.TabLift

/-!
# `tab_get` against the open-addressing table

The first proof about a lifted function: under `TabAt` (the memory holds the array) and `TabRep`
(the array holds an association list) the lifted `tab_get` does not fault, ends within as many
clock units as the table has slots, changes nothing else, and returns `assoc`.  The statement
about the Pancake evaluator is `tab_get_pancake`.

Keep the lifted body behind a named definition (`getBody`) and prove one lemma per iteration:
with the whole term unfolded inside the loop rule the kernel needed six minutes and failed with
"deep recursion"; split as here the file takes under two seconds.
-/

namespace ConPanqueque.Lift.Checker
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model

variable {σ : Type}

def GOLD : W := 11400714819323198485

/-- The home slot of a key in an area of `2 ^ bits` slots. -/
def home (bits : Nat) (k : W) : Nat := ((k * GOLD) >>> (64 - bits)).toNat

/-- Address of slot `j` of the area at `b`. -/
def slotA (b : W) (j : Nat) : W := b + BitVec.ofNat 64 (16 * j)

structure TabAt (C : Ctx) (m : W → W) (d : W) (bits : Nat) (slots : List (Option (W × W))) :
    Prop where
  bits_pos : 0 < bits
  bits_le : bits ≤ 64
  len : slots.length = 2 ^ bits
  al : (m d).toNat % 8 = 0
  fits : (m d).toNat + 16 * 2 ^ bits < 2 ^ 64
  sh : m (d + 8) = BitVec.ofNat 64 (64 - bits)
  lim : m (d + 16) = slotA (m d) (2 ^ bits)
  dom_d : C.dom d = true
  dom_d8 : C.dom (d + 8) = true
  dom_d16 : C.dom (d + 16) = true
  dom_k : ∀ j, j < 2 ^ bits → C.dom (slotA (m d) j) = true
  dom_v : ∀ j, j < 2 ^ bits → C.dom (slotA (m d) j + 8) = true
  empty : ∀ j, slots[j]? = some none → m (slotA (m d) j) = 0
  full : ∀ j k v, slots[j]? = some (some (k, v)) →
    m (slotA (m d) j) = k ∧ k ≠ 0 ∧ lo32 (m (slotA (m d) j + 8)) = v

theorem home_lt (bits : Nat) (k : W) (h0 : 0 < bits) (h1 : bits ≤ 64) : home bits k < 2 ^ bits := by
  simp only [home, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add]
  have : 64 - bits + bits = 64 := by omega
  rw [this]; exact (k * GOLD).isLt

theorem slotA_zero (b : W) : slotA b 0 = b := by simp [slotA]

theorem slotA_succ (b : W) (j : Nat) : slotA b j + 16 = slotA b (j + 1) := by
  have h16 : (16 : W).toNat = 16 := rfl
  simp only [slotA]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h16]
  omega

theorem slotA_toNat (b : W) (j : Nat) (h : b.toNat + 16 * j < 2 ^ 64) :
    (slotA b j).toNat = b.toNat + 16 * j := by
  simp only [slotA, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem slotA_shift (b x : W) : b + x <<< (4 : Nat) = slotA b x.toNat := by
  simp only [slotA]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The word `tab_get` returns for what the probe found. -/
def got (r : Option (W × W)) : W := (r.map Prod.snd).getD 0

theorem l_tab_get_eq (C : Ctx) (a0 a1 : W) : l_tab_get (σ := σ) C a0 a1 = (s_tab_get C a0 a1).1 := rfl

theorem slotA_inj {b : W} {i j n : Nat} (hf : b.toNat + 16 * n < 2 ^ 64) (hi : i ≤ n) (hj : j ≤ n)
    (h : slotA b i = slotA b j) : i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [slotA_toNat b i (by omega), slotA_toNat b j (by omega)] at h1
  omega

theorem slotA8_al {b : W} {j n : Nat} (ha : b.toNat % 8 = 0) (hf : b.toNat + 16 * n < 2 ^ 64)
    (hj : j < n) : (slotA b j + 8).toNat % 8 = 0 := by
  have h8 : (8 : W).toNat = 8 := rfl
  rw [BitVec.toNat_add, slotA_toNat b j (by omega), h8]
  omega

theorem retS_seqS_retv {m : PM σ SR} {k : List W → PM σ SR} {s s' : St σ} {w : W}
    (h : m s = .ret (.retv w) s') : PM.retS (PM.seqS m k) s = .ret w s' := by
  simp only [PM.retS, PM.seqS, h]

/-- The body of the probe loop, as `lift_norm` leaves it (locals `p, d, k`). -/
noncomputable def getBody (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem (x.getD 0 0)) fun v =>
    if v = x.getD 2 0 then
      PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + 8)) fun w => PM.pure (SR.retv w)
    else if v = 0 then PM.pure (SR.retv 0)
    else PM.ev (fun s => ld64 C s.mem (x.getD 1 0 + 16)) fun v =>
      if (x.set 0 (x.getD 0 0 + 16)).getD 0 0 = v then
        PM.ev (fun s => ld64 C s.mem (x.getD 1 0)) fun v =>
          PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + 16)).set 0 v))
      else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 16)))

theorem l_tab_get_unf (C : Ctx) (d k : W) : l_tab_get (σ := σ) C d k =
    PM.ev (fun s => ld64 C s.mem d) fun b => PM.ev (fun s => ld64 C s.mem (d + 8)) fun sh =>
      if sh.toNat < 64 then
        PM.retS (PM.seqS (PM.while (fun _ _ => some 1) (getBody C)
          [b + ((k * GOLD) >>> sh.toNat) <<< (4 : Nat), d, k]) fun _ => PM.pure (SR.retv 0))
      else PM.fault := rfl

/-- What one iteration does at slot `i`, which holds `o`. -/
theorem getBody_at {C : Ctx} {s : St σ} {d k : W} {bits i : Nat} {slots : List (Option (W × W))}
    {o : Option (W × W)}
    (hT : TabAt C s.mem d bits slots) (hk : k ≠ 0) (hi : i < slots.length)
    (ho : slots[i]? = some o) :
    getBody C [slotA (s.mem d) i, d, k] s = match o with
      | none => .ret (.retv 0) s
      | some (k', v) => if k' = k then .ret (.retv v) s else
          .ret (.norm [slotA (s.mem d) (if i + 1 = slots.length then 0 else i + 1), d, k]) s := by
  have hi' : i < 2 ^ bits := hT.len ▸ hi
  simp only [getBody, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, PM.ev,
    ld64, hT.dom_k _ hi', hT.dom_d, hT.dom_d16, ite_true]
  cases o with
  | none => simp only [hT.empty _ ho, Ne.symm hk, ite_false, ite_true, PM.pure]
  | some x =>
    obtain ⟨k', v⟩ := x
    obtain ⟨h1, h2, h3⟩ := hT.full _ _ _ ho
    have hal := slotA8_al hT.al hT.fits hi'
    by_cases hkk : k' = k
    · simp only [h1, hkk, ite_true, PM.ev, ld32_lo C _ _ hal, hT.dom_v _ hi', h3, PM.pure]
    · simp only [h1, hkk, h2, ite_false, PM.ev, hT.lim, slotA_succ]
      by_cases hw : i + 1 = slots.length
      · rw [ite_eq_left (by rw [hw, hT.len]), ite_eq_left hw, slotA_zero]; rfl
      · have hw' : slotA (s.mem d) (i + 1) ≠ slotA (s.mem d) (2 ^ bits) := fun h =>
          hw (hT.len ▸ slotA_inj hT.fits (by omega) (Nat.le_refl _) h)
        rw [ite_eq_right hw', ite_eq_right hw]; rfl

theorem getLoop_spec {C : Ctx} {s : St σ} {d k : W} {bits : Nat} {slots : List (Option (W × W))}
    (hT : TabAt C s.mem d bits slots) (hI : OA.Inv Prod.fst (home bits) slots) (hk : k ≠ 0)
    (hc : slots.length ≤ s.clock) :
    ∃ c, 0 < c ∧ c ≤ slots.length ∧
      PM.while (fun _ _ => some 1) (getBody C) [slotA (s.mem d) (home bits k), d, k] s =
        .ret (.retv (got (OA.get Prod.fst (home bits) slots k)))
          { s with clock := s.clock - c } := by
  have at_ (i : Nat) (o : Option (W × W)) (c : Nat) (h : slots[i]? = some o) :=
    getBody_at (s := { s with clock := c }) hT hk (List.getElem?_eq_some_iff.mp h).1 h
  obtain ⟨c, j, r, h1, h2, hp, hj, hr, hw⟩ := probe_loop hI k (body := getBody C)
    (fun i => [slotA (s.mem d) i, d, k]) s hc
    (fun i x c hx hne => by rw [at_ i _ c hx]; simp only [hne, ite_false])
    (fun i r c hx hr => by
      rw [at_ i _ c hx]
      cases r with
      | none => trivial
      | some x => simp only [hr x rfl, ite_true, Exits])
  refine ⟨c, h1, h2, ?_⟩
  rw [hw, OA.get, hp]
  refine (at_ j _ _ hj).trans ?_
  cases r with
  | none => rfl
  | some x => simp only [hr x rfl, ite_true]; rfl

theorem tab_get_spec {C : Ctx} {s : St σ} {d k : W} {bits : Nat} {slots : List (Option (W × W))}
    (hT : TabAt C s.mem d bits slots) (hI : OA.Inv Prod.fst (home bits) slots) (hk : k ≠ 0)
    (hc : slots.length ≤ s.clock) :
    ∃ c, 0 < c ∧ c ≤ slots.length ∧
      l_tab_get C d k s =
        .ret (got (OA.get Prod.fst (home bits) slots k)) { s with clock := s.clock - c } := by
  have h0 := hT.bits_pos
  have hshn : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨c, h1, h2, h3⟩ := getLoop_spec hT hI hk hc
  refine ⟨c, h1, h2, ?_⟩
  rw [l_tab_get_unf]
  simp only [PM.ev, ld64, hT.dom_d, hT.dom_d8, hT.sh, hshn, ite_true]
  rw [ite_eq_left (by omega), slotA_shift]
  exact retS_seqS_retv h3

/-- **`tab_get` against the table**: under `TabAt` (the memory holds the array `slots` for the
descriptor `d`) and `TabRep` (the array holds the association list `l`), with the clock at
least the number of slots, the lifted `tab_get` does not fault, changes nothing but the clock
(by at most the number of slots), and returns the value `l` has for the key, 0 if none. -/
theorem tab_get_assoc {C : Ctx} {s : St σ} {d k : W} {bits : Nat} {slots : List (Option (W × W))}
    {l : List (W × W)} (hT : TabAt C s.mem d bits slots) (hR : TabRep (home bits) slots l)
    (hk : k ≠ 0) (hc : slots.length ≤ s.clock) :
    ∃ c, 0 < c ∧ c ≤ slots.length ∧
      l_tab_get C d k s = .ret ((assoc k l).getD 0) { s with clock := s.clock - c } := by
  have := tab_get_spec hT hR.1 hk hc
  rw [got, hR.2 k] at this
  exact this

/-- **`tab_get` in the Pancake semantics**: the evaluator runs the body to a `return` of the
value the table has for the key (0 if none); memory and FFI state are unchanged. -/
theorem tab_get_pancake {C : Ctx} (h : CtxOK C prog exns) {s : St σ} {d k : W} {bits : Nat}
    {slots : List (Option (W × W))} {l : List (W × W)} (hT : TabAt C s.mem d bits slots)
    (hR : TabRep (home bits) slots l) (hk : k ≠ 0) (hc : slots.length ≤ s.clock) :
    ∃ c locals, 0 < c ∧ c ≤ slots.length ∧
      evaluateHOLFiniteState (mk C (envOf [nm [100], nm [107]] [d, k]) s) b_tab_get =
        (some (.returned (wv ((assoc k l).getD 0))),
          mk C locals { s with clock := s.clock - c }) := by
  obtain ⟨c, h1, h2, h3⟩ := tab_get_assoc hT hR hk hc
  have h4 := lifts_tab_get h d k s
  rw [h3] at h4
  obtain ⟨locals, h5⟩ := h4
  exact ⟨c, locals, h1, h2, h5⟩

end ConPanqueque.Lift.Checker
