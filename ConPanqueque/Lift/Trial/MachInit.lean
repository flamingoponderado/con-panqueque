import ConPanqueque.Lift.Trial.Mach
import ConPanqueque.Lift.Trial.RegionReset

/-!
# Trial: the machine at the start of a region

After `region_reset` both stores are the empty ones and the memo has no entries: `Mach` holds of the empty flat state.
-/

namespace ConPanqueque.Lift.Region
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (TYT EVn MemoSt MemoRep Memo MemoFlat Area Slack home4 Fld ZeroFrom Two)
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames

/-- An emptied entry table with the rows at `rb` is the memo without values. -/
theorem memo_empty {C : Ctx} {A : W → Prop} {m : W → W} {b nb rb : W} {bits cap : Nat}
    (h2 : Two C m Memo.EV b nb bits cap) (hz : ZeroFrom m b 0 cap) (hc : m (Memo.EV + 24) = 0) (hr : m TYT = rb)
    (hA : Area C A rb b nb cap) : Memo C A m fun _ _ => 0 := by
  have hb := h2.lo
  have e0 : Memo.EV.toNat = 68719481344 := rfl
  have eT : TYT.toNat = 68719481408 := rfl
  have e24 : (Memo.EV + 24).toNat = 68719481368 := rfl
  have e32 : (Memo.EV + 32).toNat = 68719481376 := rfl
  have eE : EVn = 68719481344 := rfl
  have hl : ∀ k : Nat, OA.load (List.replicate k (none : Option W)) = 0 := OA.load_replicate
  have hsz : 2 ^ 15 ≤ 2 ^ (bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  let S : MemoSt := ⟨b, rb, bits, 0, List.replicate (2 ^ bits) none, fun _ => 0, fun _ _ => 0⟩
  have inv : OA.Inv S.key (home4 bits) S.slots :=
    OA.Inv.empty (Nat.two_pow_pos _) fun k => T64.home4_lt (by have := h2.le; have := h2.cap_le; omega) k
  have none' : ∀ k, OA.get S.key (home4 bits) S.slots k = none := fun k => by
    cases h : OA.get S.key (home4 bits) S.slots k with
    | none => rfl
    | some x =>
      obtain ⟨⟨j, hj⟩, -⟩ := (OA.get_some_iff inv).mp h
      exact absurd hj OA.replicate_get
  refine ⟨S, nb, cap, {
    lay := hA.lay h2.le
    idx := h2.empty hz _
    inv := inv
    rows := by rw [ld64, ite_eq_left (hA.dom_d _ (by omega) (by omega) (by omega)), hr]
    cnt := by rw [ld64, ite_eq_left (hA.dom_d _ (by omega) (by omega) (by omega)), hc]; rfl
    lim := by rw [ld64, ite_eq_left (hA.dom_d _ (by omega) (by omega) (by omega)), h2.p4]
    n_lt := by show 0 < 2 ^ 27; decide
    room := Nat.le_of_eq (hl _)
    ids := fun i => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun h => by
      have : i.toNat ≤ 0 := h.2
      omega⟩
    rkey := fun i i1 i2 => by have : i.toNat ≤ 0 := i2; omega
    rfld := fun i i1 i2 => by have : i.toNat ≤ 0 := i2; omega }, ?_, h2, hA, ?_⟩
  · show 0 < 2 ^ (bits - 1); omega
  · funext o k; simp only [MemoSt.val]; rw [show S.bits = bits from rfl, none']

/-- **The machine after `region_reset`**: no values, no frames, no entries. -/
theorem Post.mach {C : Ctx} {m0 m : W → W} (h : Post C m0 m) (hC : Dom C) (dv : DomV C) (df : DomF C)
    (hT : m TYT = 188175351808) (I : IdMap) (h0 : I.V 0 = 0) (hT0 : ∀ n f, I.T n f = 0) (fs : NM.L2.State) (hvals : fs.vals = #[.none])
    (hframes : fs.frames = #[]) (hev : fs.c.ev = []) (hor : fs.c.org = []) {nn : Nat}
    (hN : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32) (hNi : ∀ n n', n < nn → n' < nn → I.N n = I.N n' → n = n') (hN0 : ∀ n, n < nn → I.N n ≠ 0) :
    ∃ S F, Mach C m I S F noCells nn fs ⟨fun _ _ => 0, fun _ _ => 0, 0, ⟨fun _ => 0, ⟨fun _ => none, false⟩⟩, fun _ _ => 0⟩ := by
  obtain ⟨bv, nv, x, bf, nf, y, hs, inV, inF⟩ := h.stores dv df I fs hvals hframes hN hNi hT0
  obtain ⟨b, nb, bits, h1, h2, -, h3, h4⟩ := h.ev
  have e0 : pEV.toNat = 186027868160 := rfl
  have eR : (188175351808 : W).toNat = 188175351808 := rfl
  have eE : EVn = 68719481344 := rfl
  rw [e0] at h4
  have hA : Area C AreaM 188175351808 b nb 28 := {
    rb_al := by decide
    rb_fits := by decide
    rd := by simp only [Memo.Apart]; omega
    bd := by simp only [Memo.Apart]; omega
    nd := by simp only [Memo.Apart]; omega
    br := by simp only [Memo.Apart]; omega
    nr := by simp only [Memo.Apart]; omega
    dom_d := fun a a1 a2 a3 => hC.glob a a1 (by omega) (by omega)
    dom_r := fun a a1 a2 a3 => hC.misc a a1 (by omega) (by omega)
    inA := fun a ha => by unfold AreaM; omega
    win := ⟨rfl, rfl, by omega, by omega⟩ }
  have hsz : fs.frames.size = 0 := by rw [hframes]; rfl
  refine ⟨_, _, hs, ⟨fun _ _ => 0, memo_empty h1 (h3 rfl) h2 hT hA, fun _ _ _ hk => absurd rfl hk, fun f hf => ?_⟩,
    inV, inF, fun p hp => ?_, fun _ _ _ => rfl, fun n hn => ?_, h0,
    ⟨fun v h0 h1 => absurd h1 (by rw [hvals]; show ¬ v < 1; omega), fun p hp => by rw [hor] at hp; exact nomatch hp⟩,
    ⟨fun v h0 h1 => absurd h1 (by rw [hvals]; show ¬ v < 1; omega), fun _ _ _ => rfl, fun n f q => absurd (hT0 n f) q⟩, ⟨Nat.zero_le _, fun a _ a2 a3 => absurd a3 (by show ¬ a.toNat < 4 * 0; omega)⟩,
    fun _ => 0, fun _ => 0, ⟨rfl, fun v v0 v1 => absurd v1 (by rw [hvals]; show ¬ v < 1; omega), fun f hf => absurd hf (by omega), fun _ _ => Nat.zero_le _,
      fun v r v0 h1 => absurd (Array.getElem?_eq_some_iff.mp h1).1 (by rw [hvals]; show ¬ v < 1; omega), fun f r h1 => absurd (Array.getElem?_eq_some_iff.mp h1).1 (by omega), fun n f q => absurd (hT0 n f) q⟩,
    ⟨by decide, fun c hc x hx => ?_, fun c c0 hc => absurd hc (by show ¬ c < 1; omega)⟩⟩
  rotate_right
  · have hc : c < 1 := hc
    obtain rfl : c = 0 := by omega
    exact nomatch hx
  · omega
  · rw [hev] at hp; exact nomatch hp
  · exact hN0 n hn

end ConPanqueque.Lift.Region

#print axioms ConPanqueque.Lift.Region.Post.mach
