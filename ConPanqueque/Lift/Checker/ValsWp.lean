import ConPanqueque.Lift.Checker.MemoPut
import ConPanqueque.Lift.Checker.ValsLift

/-!
# the value rows (`intern`, `intern_new`, `vt_grow_ret`) through the `wp` calculus

`VKey` is what a row is hash-consed on: the words of a plain row, or the head and the arguments of
a spine.  `RowAt C m i k`: the memory holds a row with key `k` at the id `i`.  The memo columns of
a row (`unf`, `wcc`, `w`, the aux words, the inferred type) are not part of it.
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (M IdxAt Two Buf Apart ZeroFrom slot4 cell tag_eq tag_lt low_and_not
  slot4_next slot4_shift addK align8_toNat ne_of_toNat)

variable {σ : Type}

/-- The descriptor of the index, the next id, the first id. -/
def VT : W := 68719481216
def VN : W := 68719477768
def V0 : W := 268435456

inductive VKey where
  | row (tag a b k : W)
  | app (head : W) (args : List W)
deriving DecidableEq

def hrow (tag a b k : W) : W :=
  let h := (a <<< (32 : Nat) ||| b) * 11400714819323198485
  (h ^^^ h >>> (32 : Nat) ^^^ tag ^^^ k <<< (8 : Nat)) * 14029467366897019727

def happ (head : W) (args : List W) : W :=
  let h := args.foldl (fun h x => (h ^^^ x) * 14029467366897019727)
    ((head ^^^ BitVec.ofNat 64 args.length <<< (40 : Nat) ^^^ 181) * 11400714819323198485)
  (h ^^^ h >>> (29 : Nat)) * 1609587929392839161

def VKey.hash : VKey → W
  | .row t a b k => hrow t a b k
  | .app h as => happ h as

/-- The word of a slot that holds the id `i`, and the home slot of a key. -/
def encV (key : W → VKey) (i : W) : W := ((key i).hash &&& M) ||| (i - V0)
def homeV (bits : Nat) (k : VKey) : Nat := (k.hash >>> (64 - bits)).toNat

/-- The words of a plain row fit their fields; `k` is the index of a projection. -/
def Plain (tag a b k : W) : Prop :=
  tag.toNat < 256 ∧ tag ≠ 11 ∧ a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 ∧ k.toNat < 2 ^ 32 ∧
    (tag ≠ 12 → k = 0)

def rowV (i : W) : W := i <<< (5 : Nat)

/-- The row; the arguments of a spine lie in the pool below its fill pointer `sp`.  Byte 21 (the
flags) is not fixed: it is written later. -/
def RowAt (C : Ctx) (m : W → W) (sp : Nat) (i : W) : VKey → Prop
  | .row t a b k => Plain t a b k ∧ ld64 C m (rowV i) = some (b <<< (32 : Nat) ||| a) ∧
      ld8 C m (rowV i + 20) = some t ∧ (t = 12 → ld32 C m (rowV i + 8) = some k)
  | .app h as => ∃ p : W, 1610612736 ≤ p.toNat ∧ p.toNat + as.length ≤ sp ∧ ld32 C m (rowV i) = some p ∧ C.dom (rowV i) = true ∧
      ld8 C m (rowV i + 20) = some 11 ∧ ld32 C m (rowV i + 8) = some h ∧
      as.length < 2 ^ 16 ∧ (∃ w, ld32 C m (rowV i + 20) = some w ∧
        w >>> (16 : Nat) = BitVec.ofNat 64 as.length) ∧
      (∀ (j : Nat) x, as[j]? = some x → ld32 C m (slot4 (p <<< (2 : Nat)) j) = some x) ∧
      ∀ x, as.getLast? = some x → ld32 C m (rowV i + 4) = some x

/-- What the probe loop of `intern` needs of the store. -/
structure ValIdx (C : Ctx) (m : W → W) (sp : Nat) (b : W) (bits : Nat) (slots : List (Option W))
    (key : W → VKey) : Prop where
  idx : IdxAt C m VT b bits (encV key) slots
  inv : OA.Inv key (homeV bits) slots
  ids : ∀ (j : Nat) i, slots[j]? = some (some i) → i ≠ V0 ∧ V0.toNat ≤ i.toNat ∧ i.toNat < 402653184
  rows : ∀ (j : Nat) i, slots[j]? = some (some i) → RowAt C m sp i (key i)

theorem sub_V0 {i : W} (h1 : V0.toNat ≤ i.toNat) (h2 : i.toNat < 402653184) :
    (i - V0).toNat = i.toNat - V0.toNat ∧ (i - V0).toNat < 2 ^ 27 := by
  have h0 : V0.toNat = 268435456 := rfl
  rw [BitVec.toNat_sub]; omega

theorem shl_shr {i : W} (h : i.toNat < 402653184) : rowV i >>> (5 : Nat) = i := by
  apply BitVec.eq_of_toNat_eq
  simp only [rowV, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The two halves of a word are determined by it. -/
theorem halves {a b a' b' : W} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32)
    (ha' : a'.toNat < 2 ^ 32) (hb' : b'.toNat < 2 ^ 32)
    (h : b <<< (32 : Nat) ||| a = b' <<< (32 : Nat) ||| a') : a = a' ∧ b = b' := by
  have key : ∀ {x y : W}, x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 →
      (y <<< (32 : Nat) ||| x).toNat = y.toNat * 2 ^ 32 + x.toNat := fun {x y} hx hy => by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by
      rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hx]
  have e := congrArg BitVec.toNat h
  rw [key ha hb, key ha' hb'] at e
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- What a slot tells: the id is read back from the word, and equal keys have equal tags. -/
theorem encV_xor {key : W → VKey} {i u : W} (h1 : V0.toNat ≤ i.toNat) (h2 : i.toNat < 402653184)
    (hh : (key i).hash &&& M = u &&& M) : (encV key i ^^^ (u &&& M)) + V0 = i := by
  rw [encV, hh, tag_eq, low_and_not (sub_V0 h1 h2).2, BitVec.sub_add_cancel]

theorem encV_ne {key : W → VKey} {i : W} (h0 : i ≠ V0) (h1 : V0.toNat ≤ i.toNat)
    (h2 : i.toNat < 402653184) : encV key i ≠ 0 := by
  intro e
  have h3 := sub_V0 h1 h2
  have h4 : i - V0 = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro n hn
    have := congrArg (BitVec.getLsbD · n) e
    simp only [encV, BitVec.getLsbD_or] at this
    rw [show (0 : W).getLsbD n = false from BitVec.getLsbD_zero] at this ⊢
    exact (Bool.or_eq_false_iff.mp this).2
  refine h0 (BitVec.eq_of_toNat_eq ?_)
  have h5 := congrArg BitVec.toNat h4
  rw [h3.1] at h5
  have h6 : (0 : W).toNat = 0 := rfl
  omega

/-- **The lookup of `intern`**: the id of the row with these words, or `intern_new` at the free
slot of the key. -/
theorem intern_wp {C : Ctx} {s : St σ} {bs : W} {bits : Nat} {slots : List (Option W)}
    {key : W → VKey} {tag a b k : W} {sp : Nat} (h : ValIdx C s.mem sp bs bits slots key)
    (hp : Plain tag a b k) {Q : W → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hit : ∀ i c, OA.get key (homeV bits) slots (.row tag a b k) = some i → Q i ⟨s.mem, c, s.ffi⟩)
    (miss : ∀ (j c : Nat), slots[j]? = some none →
      OA.probe key slots (homeV bits (.row tag a b k)) (.row tag a b k) slots.length 0 =
        some (j, none) →
      wp (l_intern_new C tag a b k (slot4 bs j) (hrow tag a b k &&& M)) Q X ⟨s.mem, c, s.ffi⟩) :
    wp (l_intern C tag a b k) Q X s := by
  have h0 := h.idx.bits_pos; have h28 := h.idx.bits_le
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine wp_ev (a := bs) h.idx.base (wp_ev (a := BitVec.ofNat 64 (64 - bits)) h.idx.sh
    (wp_ite (fun _ => ?_) (fun hn => absurd (by rw [hsh]; omega) hn)))
  rw [hsh, slot4_shift]
  refine wp_retS (wp_seqS ?_)
  refine wp_probeC h.inv (.row tag a b k)
    (fun j => [b <<< (32 : Nat) ||| a, slot4 bs j, hrow tag a b k &&& M, hrow tag a b k,
      68719476736, tag, a, b, k])
    (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m', c', f'⟩ ⟨hm, hf⟩ ho hg
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hf
  have hi : i < 2 ^ bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp ho).1
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => wp_ev (h.idx.rd i o ho) (wp_popS ?_)⟩
  cases o with
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
    exact wp_call ((miss i _ ho (hg fun _ e => nomatch e)).imp (fun _ _ q => wp_pure q)
      fun _ _ _ q => wp_throw q)
  | some x =>
    obtain ⟨x0, x1, x2⟩ := h.ids i x ho
    have hr := h.rows i x ho
    refine wp_seqS (wp_ite (fun e => absurd e (encV_ne x0 x1 x2)) fun _ => wp_pure ?_)
    refine wp_seqI (fun vs s' => ∃ y, vs = [y, b <<< (32 : Nat) ||| a, slot4 bs i,
      hrow tag a b k &&& M, hrow tag a b k, 68719476736, tag, a, b, k] ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ key x ≠ .row tag a b k)
      (wp_ite (fun hlt => ?_) (fun hge => ?_)) ?_
    · have ht : (key x).hash &&& M = hrow tag a b k &&& M := tag_lt (sub_V0 x1 x2).2 hlt
      have hy : (encV key x ^^^ (hrow tag a b k &&& M)) + V0 = x := encV_xor x1 x2 ht
      have hq : ∀ z : W, ((encV key x ^^^ (hrow tag a b k &&& M)) + V0) <<< (5 : Nat) + z =
          rowV x + z := fun z => by rw [hy]; rfl
      have hq0 : ((encV key x ^^^ (hrow tag a b k &&& M)) + V0) <<< (5 : Nat) = rowV x := by
        rw [hy]; rfl
      have hres : ((encV key x ^^^ (hrow tag a b k &&& M)) + V0) <<< (5 : Nat) >>> (5 : Nat) = x := by
        rw [hq0]; exact shl_shr x2
      have yes : key x = .row tag a b k → ∀ c, Q
          (((encV key x ^^^ (hrow tag a b k &&& M)) + V0) <<< (5 : Nat) >>> (5 : Nat))
          ⟨s.mem, c, s.ffi⟩ := fun hk c => by
        rw [hres]
        exact hit x c (by rw [OA.get, hg fun y e => Option.some.inj e ▸ hk])
      cases hkx : key x with
      | row t' a' b' k' =>
        rw [hkx] at hr
        obtain ⟨⟨r1, r2, r3, r4, r5, r6⟩, w0, w1, w2⟩ := hr
        refine wp_ev (a := b' <<< (32 : Nat) ||| a') ((congrArg (ld64 C s.mem) hq0).trans w0)
          (wp_ite (fun e0 => ?_) fun e0 => ?_)
        · obtain ⟨rfl, rfl⟩ := halves r3 r4 p3 p4 e0
          refine wp_ev (a := t') ((congrArg _ (hq 20)).trans w1) (wp_ite (fun e1 => ?_) fun e1 => ?_)
          · obtain rfl : t' = tag := e1
            refine wp_ite (fun e2 => ?_) fun e2 => ?_
            · exact wp_pure (yes (by rw [hkx, r6 e2, p6 e2]) _)
            · have e2 : t' = 12 := Decidable.byContradiction e2
              refine wp_ev (a := k') ((congrArg _ (hq 8)).trans (w2 e2))
                (wp_ite (fun e3 => ?_) fun e3 => ?_)
              · obtain rfl : k' = k := e3
                exact wp_pure (yes hkx _)
              · exact wp_pure ⟨_, rfl, rfl, rfl, (by intro e; injection e with _ _ _ e; exact e3 e)⟩
          · exact wp_pure ⟨_, rfl, rfl, rfl, (by intro e; injection e with e; exact e1 e)⟩
        · exact wp_pure ⟨_, rfl, rfl, rfl, (by intro e; injection e with _ e2 e3; exact e0 (by rw [e2, e3]; rfl))⟩
      | app hd as =>
        have hk : VKey.app hd as ≠ .row tag a b k := nofun
        rw [hkx] at hr
        obtain ⟨p, -, -, -, hd0, w1, -⟩ := hr
        have w0 : ld64 C s.mem (rowV x) = some (s.mem (rowV x)) := by rw [ld64, ite_eq_left hd0]
        refine wp_ev (a := s.mem (rowV x)) ((congrArg (ld64 C s.mem) hq0).trans w0)
          (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨_, rfl, rfl, rfl, hk⟩)
        exact wp_ev (a := 11) ((congrArg _ (hq 20)).trans w1)
          (wp_ite (fun e1 => absurd e1.symm p2) fun _ => wp_pure ⟨_, rfl, rfl, rfl, hk⟩)
    · refine wp_pure ⟨_, rfl, rfl, rfl, fun hk => hge ?_⟩
      show (encV key x ^^^ (hrow tag a b k &&& M)).toNat < _
      rw [encV, hk, show (VKey.row tag a b k).hash = hrow tag a b k from rfl, tag_eq,
        low_and_not (sub_V0 x1 x2).2]
      exact (sub_V0 x1 x2).2
    · rintro _ ⟨m', c2, f'⟩ ⟨y, rfl, hm, hf, hk⟩
      obtain rfl : m' = s.mem := hm
      obtain rfl : f' = s.ffi := hf
      obtain ⟨n1, n2⟩ := slot4_next h.idx hi
      refine wp_ev (a := slot4 bs (2 ^ bits)) h.idx.lim (wp_ite (fun he =>
        wp_ev (a := bs) h.idx.base (wp_pure ?_)) fun he => wp_pure ?_)
      · exact ⟨congrArg (fun z => [b <<< (32 : Nat) ||| a, z, hrow tag a b k &&& M, hrow tag a b k,
          68719476736, tag, a, b, k]) (n1 he), ⟨rfl, rfl⟩, x, rfl, hk⟩
      · exact ⟨congrArg (fun z => [b <<< (32 : Nat) ||| a, z, hrow tag a b k &&& M, hrow tag a b k,
          68719476736, tag, a, b, k]) (n2 he), ⟨rfl, rfl⟩, x, rfl, hk⟩

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.intern_wp
