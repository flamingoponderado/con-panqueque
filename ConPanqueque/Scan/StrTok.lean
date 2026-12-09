import ConPanqueque.Scan.Str

/-! # One token of a string body

`strTok(b, n, j)` reads the token at `j` (`tokP`, `Scan/EscLoop.lean`) and returns its numbers packed in
one word: its decoded bytes, its decoded length and its length in the buffer (`tokW`).  Filling a key
with an escaped string's decoded bytes walks the string with it once, token by token
(`Front/StrDec.lean`), where `strDecode` walks it from the start for every byte.

`wpos bs j k`: the token holding decoded byte `k` of the walk from `j`, and the byte's place in it.
Along a walk (`wpos_walk`) it names the right token and byte; one byte on (`wpos_succ`) it moves to
the next byte of the token or to the next token. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan

def fTok := ofString "strTok"

/-- The token's numbers packed: decoded bytes, decoded length `<< 32`, length `<< 36`. -/
def packE : ExpHOL 64 := addE (vv sDw) (addE (shlC (vv sDl) 32) (shlC (vv sUK) 36))

def tokFun : ProgHOL 64 :=
  strDecs (.seq (.assign .local sE2 (vv sI)) (.seq tokP (.seq (.assign .local sXv packE) (.return (vv sXv)))))

def TokCode {σ : Type} (t : PanSemStateFiniteExact 64 σ) : Prop :=
  t.code.lookup fTok = some ([(sB, .one), (sN, .one), (sI, .one)], tokFun, .one)

/-- What `strTok` returns for the token at `j`. -/
def tokW (bs : List UInt8) (j : Nat) : Nat :=
  (tokL bs j).2.2 + (2 ^ 32 * (tokL bs j).2.1 + 2 ^ 36 * (tokL bs j).1)

theorem tokW_lt (bs : List UInt8) (j : Nat) : tokW bs j < 2 ^ 64 := by
  have hk := tokN_uk (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4))
    (bAtL bs (j + 5))
  have hd := tokN_dl (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4))
    (bAtL bs (j + 5))
  have hw := tokN_dw (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4))
    (bAtL bs (j + 5)) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  unfold tokW tokL; omega

section
variable {σ : Type}

theorem tokFun_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (hj : j ≤ bs.length) (hroom : bs.length + 8 < 2 ^ 64)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 j)))) :
    RetP t tokFun (fun w => w = BitVec.ofNat 64 (tokW bs j)) := by
  unfold tokFun
  refine decls_ok ?_
  have ha := ConsLoop.assign_local (declState t) sE2 (vv sI) (BitVec.ofNat 64 j) (BitVec.ofNat 64 0)
    (eval_vv _ sI _ (by lk [declState]; exact li)) (by lk [declState])
  refine retP_seq ha ?_ rfl rfl rfl rfl rfl
  let u1 := setVarHOLFinite sE2 (.val (.word (BitVec.ofNat 64 j))) (declState t)
  have hw : ∀ x ∈ tokXs, ∃ w, u1.locals.lookup x = some (.val (.word w)) := by
    intro x hx
    simp only [tokXs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, by lk [u1, declState] <;> rfl⟩
  obtain ⟨u2, e2, m2, d2, c2, g2, b2, -, w2, tk, tl, tw⟩ :=
    tokP_spec u1 A bs j (bytesAt_congr hb rfl rfl rfl) hroom hj (by lk [u1, declState]; exact lb)
      (by lk [u1, declState]; exact ln) (by lk [u1]) hw
  refine retP_seq e2 ?_ m2 d2 g2 c2 b2
  have hk := tokN_uk (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4))
    (bAtL bs (j + 5))
  have hd := tokN_dl (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4))
    (bAtL bs (j + 5))
  have hdw := tokN_dw (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4))
    (bAtL bs (j + 5)) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  have E : EVN u2 packE (tokW bs j) := by
    unfold tokL at tk tl tw
    unfold packE tokW tokL
    exact evn_add u2 (evn_var u2 sDw _ (by omega) tw)
      (evn_add u2 (evn_shl u2 32 (by decide) (evn_var u2 sDl _ (by omega) tl) (by omega))
        (evn_shl u2 36 (by decide) (evn_var u2 sUK _ (by omega) tk) (by omega)) (by omega)) (by omega)
  obtain ⟨wx, lx⟩ := w2 sXv ⟨_, by lk [u1, declState] <;> rfl⟩
  have ha2 := ConsLoop.assign_local u2 sXv packE _ wx (evn_word u2 E) lx
  refine retP_seq ha2 ?_ rfl rfl rfl rfl rfl
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := return_vv (setVarHOLFinite sXv (.val (.word (BitVec.ofNat 64 (tokW bs j)))) u2)
    sXv (BitVec.ofNat 64 (tokW bs j)) (by lk)
  exact Or.inr ⟨_, r1, rfl, r2, r3, r4, r5, r6⟩

end

/-! ## Tokens, read back -/

theorem stepL_92 {bs : List UInt8} {j : Nat} (h : bAtL bs j = 92) : stepL bs j = 0 := by
  unfold stepL stepN; simp only [bAtL] at h; rw [h]; simp

theorem Tok.unique {bs : List UInt8} {j k k' : Nat} {o o' : List UInt8} (h : Tok bs j k o) (h' : Tok bs j k' o') :
    k = k' ∧ o = o' := by
  cases h with
  | ch k hk h0 =>
    cases h' with
    | ch k' hk' h0' => subst hk; subst hk'; exact ⟨rfl, rfl⟩
    | esc h92 _ => have := stepL_92 h92; omega
    | uni h92 _ _ _ => have := stepL_92 h92; omega
  | esc h92 hs =>
    cases h' with
    | ch k' hk' h0' => have := stepL_92 h92; omega
    | esc _ _ => exact ⟨rfl, rfl⟩
    | uni _ hu _ _ => exact absurd (by rw [hu]; decide) hs
  | uni h92 hu hx hs =>
    cases h' with
    | ch k' hk' h0' => have := stepL_92 h92; omega
    | esc _ hs' => exact absurd (by rw [hu]; decide) hs'
    | uni _ _ _ _ => exact ⟨rfl, rfl⟩

theorem Tok.tokL_ne {bs : List UInt8} {j k : Nat} {o : List UInt8} (h : Tok bs j k o) : (tokL bs j).1 ≠ 0 := by
  cases h with
  | ch k hk h0 =>
    have c92 : bAtL bs j ≠ 92 := fun e => by have := stepL_92 e; omega
    unfold tokL tokN; rw [if_neg c92]; show stepL bs j ≠ 0; omega
  | esc h92 hs => unfold tokL tokN; rw [if_pos h92, if_pos hs]; simp
  | uni h92 hu hx hs =>
    have hv : hex4N bs (j + 2) = hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 +
        hexN (bAtL bs (j + 4)) * 16 + hexN (bAtL bs (j + 5)) := rfl
    have hs1 : ¬ simpN (bAtL bs (j + 1)) ≠ 0 := by rw [hu]; decide
    unfold tokL tokN
    rw [if_pos h92, if_neg hs1, if_pos ⟨hu, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩, ← hv, if_pos hs]; simp

theorem Tok.tokL {bs : List UInt8} {j k : Nat} {o : List UInt8} (h : Tok bs j k o) :
    (tokL bs j).1 = k ∧ (tokL bs j).2.1 = o.length ∧
      ∀ m (hm : m < o.length), (o[m]'hm).toNat = (tokL bs j).2.2 / 256 ^ m % 256 := by
  obtain ⟨o', h', hl, hb⟩ := tokL_ok bs j h.tokL_ne
  obtain ⟨e1, e2⟩ := Tok.unique h' h
  subst e2
  exact ⟨e1, hl.symm, hb⟩

theorem Tok.out_pos {bs : List UInt8} {j k : Nat} {o : List UInt8} (h : Tok bs j k o) : 0 < o.length := by
  have F := h.facts
  cases h with
  | ch k hk h0 => simp only [List.length_take, List.length_drop]; omega
  | esc _ _ => simp
  | uni _ _ _ _ => unfold encN; split <;> (try split) <;> simp

/-! ## Where a decoded byte sits -/

/-- The token holding decoded byte `k` of the walk from `j`, and the byte's place in it. -/
def wpos (bs : List UInt8) (j k : Nat) : Nat × Nat :=
  if _h : (tokL bs j).1 ≠ 0 ∧ 0 < (tokL bs j).2.1 ∧ (tokL bs j).2.1 ≤ k then
    wpos bs (j + (tokL bs j).1) (k - (tokL bs j).2.1)
  else (j, k)
termination_by k
decreasing_by omega

theorem wpos_zero (bs : List UInt8) (j : Nat) : wpos bs j 0 = (j, 0) := by
  rw [wpos.eq_def, dif_neg (by omega)]

theorem wpos_succ (bs : List UInt8) : ∀ k j, (tokL bs (wpos bs j k).1).1 ≠ 0 →
    (wpos bs j k).2 < (tokL bs (wpos bs j k).1).2.1 →
    wpos bs j (k + 1) = if (wpos bs j k).2 + 1 = (tokL bs (wpos bs j k).1).2.1
      then ((wpos bs j k).1 + (tokL bs (wpos bs j k).1).1, 0) else ((wpos bs j k).1, (wpos bs j k).2 + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro j h1 h2
    by_cases hc : (tokL bs j).1 ≠ 0 ∧ 0 < (tokL bs j).2.1 ∧ (tokL bs j).2.1 ≤ k
    · have e1 : wpos bs j k = wpos bs (j + (tokL bs j).1) (k - (tokL bs j).2.1) := by
        rw [wpos.eq_def, dif_pos hc]
      have e2 : wpos bs j (k + 1) = wpos bs (j + (tokL bs j).1) (k + 1 - (tokL bs j).2.1) := by
        rw [wpos.eq_def, dif_pos ⟨hc.1, hc.2.1, by omega⟩]
      rw [e1] at h1 h2 ⊢
      rw [e2, show k + 1 - (tokL bs j).2.1 = k - (tokL bs j).2.1 + 1 by omega]
      exact ih _ (by omega) _ h1 h2
    · have e1 : wpos bs j k = (j, k) := by rw [wpos.eq_def, dif_neg hc]
      rw [e1] at h1 h2 ⊢
      simp only at h1 h2 ⊢
      by_cases he : k + 1 = (tokL bs j).2.1
      · rw [if_pos he, wpos.eq_def, dif_pos ⟨h1, by omega, by omega⟩, show k + 1 - (tokL bs j).2.1 = 0 by omega,
          wpos_zero]
      · rw [if_neg he, wpos.eq_def, dif_neg (by omega)]

/-- Along a walk, `wpos` names the token and the byte. -/
theorem wpos_walk {bs : List UInt8} {a e : Nat} {out : List UInt8} (hw : Walk bs a e out) :
    ∀ k (hk : k < out.length), (tokL bs (wpos bs a k).1).1 ≠ 0 ∧
      (wpos bs a k).2 < (tokL bs (wpos bs a k).1).2.1 ∧
      (wpos bs a k).1 + (tokL bs (wpos bs a k).1).1 ≤ e ∧
      (out[k]'hk).toNat = (tokL bs (wpos bs a k).1).2.2 / 256 ^ (wpos bs a k).2 % 256 := by
  induction hw with
  | nil a => intro k hk; simp at hk
  | @cons a k0 e o out ht hw ih =>
    intro k hk
    obtain ⟨t1, t2, t3⟩ := ht.tokL
    have hpos := ht.out_pos
    have F := ht.facts
    have hle := hw.le
    simp only [List.length_append] at hk
    by_cases hc : k < o.length
    · have e1 : wpos bs a k = (a, k) := by rw [wpos.eq_def, dif_neg (by omega)]
      rw [e1]; dsimp only
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [List.getElem_append_left hc]; exact t3 k hc
    · have e1 : wpos bs a k = wpos bs (a + k0) (k - o.length) := by
        rw [wpos.eq_def, dif_pos ⟨by omega, by omega, by omega⟩, t1, t2]
      obtain ⟨i1, i2, i3, i4⟩ := ih (k - o.length) (by omega)
      rw [e1]
      refine ⟨i1, i2, i3, ?_⟩
      rw [List.getElem_append_right (by omega)]; exact i4

end ConPanqueque.Scan
