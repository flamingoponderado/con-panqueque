import ConPanqueque.Scan.KeyFun

/-! # `keyEnd` in Pancake: skip the key's plain bytes, then the closing quote.

Without the quote the function stops: con-leche either has no key there, which every caller rejects,
or goes on past a backslash, and no exporter escapes a character of a key. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan

/-- `c != 34 && c >= 32 && c != 92`. -/
def keyTest : ExpHOL 64 :=
  .op .and [.cmp .notEqual (vv sC) (.const 34),
    .op .and [.cmp .notLower (vv sC) (.const 32), .cmp .notEqual (vv sC) (.const 92)]]

def fSkipKey := ofString "skipKey"
def sK := ofString "k"

def SkipKeyCode {σ : Type} (t : PanSemStateFiniteExact 64 σ) : Prop :=
  t.code.lookup fSkipKey = some ([(sB, .one), (sN, .one), (sI, .one)], skFun keyTest, .one)

/-- `c - 97 < 26` unsigned: a lowercase ASCII letter, which is always a key byte. -/
def lowerTest : ExpHOL 64 := .cmp .lower (.op .sub [vv sC, .const 97]) (.const 26)

def isLowerN (c : Nat) : Bool := decide (97 ≤ c) && decide (c ≤ 122)

/-- The general path: `skipKey` from `i`, then the closing quote. -/
def keTail : ProgHOL 64 :=
  .seq (.call (some (some (.local, sK), none)) fSkipKey [vv sB, vv sN, vv sI])
    (.seq (bAt sY (vv sK))
      (.ite (.cmp .equal (vv sY) (.const 34)) (.return (vv sK)) hang))

/-- `keyEnd(b, n, i)`: an inline loop over lowercase letters first; if a quote stops it, that is
the answer, otherwise `skipKey` goes on from there. -/
def keFun : ProgHOL 64 :=
  .dec sG .one (.const 1) (.dec sC .one (.const 0)
    (.seq (skLoop lowerTest) (.dec sY .one (.const 0)
      (.seq (bAt sY (vv sI))
        (.ite (.cmp .equal (vv sY) (.const 34)) (.return (vv sI))
          (.dec sK .one (.const 0) keTail))))))

section
variable {σ : Type}

theorem keyTest_ok : TestOK isKeyN keyTest := by
  intro σ u c hc h
  have f : ∀ k : Nat, k < 256 → (BitVec.ofNat 64 c = BitVec.ofNat 64 k ↔ c = k) := fun k hk =>
    ofNat_inj c k (by omega) (by omega)
  have f34 : (BitVec.ofNat 64 c = 34#64) ↔ c = 34 := f 34 (by decide)
  have f92 : (BitVec.ofNat 64 c = 92#64) ↔ c = 92 := f 92 (by decide)
  have l32 : (BitVec.ofNat 64 c < 32#64) ↔ c < 32 := ofNat_lt_iff c 32 (by omega) (by decide)
  simp only [keyTest, evalHOLExact, evalListHOLExact, vv, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  by_cases h34 : c = 34 <;> by_cases h92 : c = 92 <;> by_cases h32 : c < 32 <;>
    simp [h34, h92, h32, f34, f92, l32, isKeyN, bw, wordOpHOL, wordOp, valueIsWord, valueWord] <;>
    first | decide | omega

theorem lowerTest_ok : TestOK isLowerN lowerTest := by
  intro σ u c hc h
  unfold lowerTest
  rw [ConsLoop.eval_cmp_of u .lower _ _ (BitVec.ofNat 64 c - 97) 26 (eval_sub_c u sC _ _ h)
    (by simp [evalHOLExact])]
  have : (BitVec.ofNat 64 c - 97 < 26) ↔ (97 ≤ c ∧ c ≤ 122) := by
    have e97 : (97 : BitVec 64).toNat = 97 := rfl
    have e26 : (26 : BitVec 64).toNat = 26 := rfl
    rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat, e97, e26]
    constructor <;> intro h' <;> omega
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, isLowerN]
  by_cases hd : 97 ≤ c ∧ c ≤ 122
  · simp [hd.1, hd.2]; exact this.mpr hd
  · have hn : ¬ (BitVec.ofNat 64 c - 97 < 26) := fun h' => hd (this.mp h')
    have : ¬ (decide (97 ≤ c) && decide (c ≤ 122)) = true := by simp; omega
    simp [this]; exact BitVec.not_lt.mp hn

theorem lower_key (c : Nat) (h : isLowerN c = true) : isKeyN c = true := by
  simp only [isLowerN, Bool.and_eq_true, decide_eq_true_eq] at h
  have h34 : ¬ c = 34 := by omega
  have h92 : ¬ c = 92 := by omega
  have h32 : ¬ c < 32 := by omega
  simp [isKeyN, h34, h92, h32]

/-- Skipping with a narrower test first changes nothing. -/
theorem skipL_absorb (p q : Nat → Bool) (hq : ∀ c, q c = true → p c = true) (bs : List UInt8) :
    ∀ n i, bs.length - i = n → skipL p bs (skipL q bs i) = skipL p bs i := by
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [skipL_end q bs i (by omega)]
  | succ m ih =>
    intro i hn
    have hi : i < bs.length := by omega
    rw [skipL_step q bs i hi]
    by_cases hqi : q bs[i].toNat = true
    · rw [ite_eq_left hqi, ih (i + 1) (by omega), skipL_step p bs i hi, ite_eq_left (hq _ hqi)]
    · rw [ite_eq_right hqi]

theorem keyEndL_lower (bs : List UInt8) (i : Nat) :
    keyEndL bs (skipL isLowerN bs i) = keyEndL bs i := by
  simp only [keyEndL]
  rw [skipL_absorb isKeyN isLowerN lower_key bs _ i rfl]

theorem skipL_le_self (p : Nat → Bool) (bs : List UInt8) :
    ∀ n i, bs.length - i = n → i ≤ skipL p bs i := by
  intro n
  induction n with
  | zero => intro i hn; rw [skipL_end p bs i (by omega)]; exact Nat.le_refl _
  | succ m ih =>
    intro i hn
    have hi : i < bs.length := by omega
    rw [skipL_step p bs i hi]
    split
    · exact Nat.le_trans (Nat.le_succ i) (ih (i + 1) (by omega))
    · exact Nat.le_refl _

theorem keTail_spec (u : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 : Nat)
    (v : BitVec 64)
    (hv : (byteL bs (skipL isKeyN bs i0)).toNat = 34 → v = BitVec.ofNat 64 (keyEndL bs i0)) (hb : BytesAt u A bs) (hi : i0 ≤ bs.length) (hc : SkipKeyCode u) (wk wy : BitVec 64)
    (lb : u.locals.lookup sB = some (.val (.word A)))
    (ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : u.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i0))))
    (lk0 : u.locals.lookup sK = some (.val (.word wk)))
    (ly0 : u.locals.lookup sY = some (.val (.word wy))) :
    RetSpec u keTail v := by
  have hL : bs.length < 2 ^ 64 := by have := hb.2.2.1; omega
  have hle := skipL_le_length isKeyN bs _ i0 rfl hi
  unfold keTail
  let t2 := u
  have hcall := call3_ret t2 sK fSkipKey sB sN sI (skFun keyTest) (vv sB) (vv sN) (vv sI) A
    (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 i0) (BitVec.ofNat 64 (skipL isKeyN bs i0)) wk
    (by decide) (by decide) (by decide) hc (eval_vv t2 sB _ lb)
    (eval_vv t2 sN _ ln) (eval_vv t2 sI _ li) lk0
    (fun callee h1 h2 h3 => skFun_spec isKeyN keyTest keyTest_ok _ A bs i0
      (bytesAt_congr hb rfl rfl rfl) hi h1 h2 h3)
  rcases hcall with hs | ⟨u', hu, m1, d1, g1, c1, b1, lk1, lo1⟩
  · left; exact seq_stop t2 _ _ hs
  refine retSpec_seq hu ?_ m1 d1 g1 c1 b1
  have lb1 : u'.locals.lookup sB = some (.val (.word A)) := by rw [lo1 sB (by decide)]; exact lb
  have ln1 : u'.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) := by
    rw [lo1 sN (by decide)]; exact ln
  have ly1 : u'.locals.lookup sY = some (.val (.word wy)) := by rw [lo1 sY (by decide)]; exact ly0
  have e := bAt_spec u' A bs sY (vv sK) (skipL isKeyN bs i0) (bytesAt_congr hb m1 d1 b1) (by omega) wy ly1 lb1 ln1
    (eval_vv u' sK _ lk1)
  refine retSpec_seq e ?_ rfl rfl rfl rfl rfl
  let u2 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs (skipL isKeyN bs i0)).toNat))) u'
  have hcmp := ConsLoop.eval_cmp_of u2 .equal (vv sY) (.const 34)
    (BitVec.ofNat 64 (byteL bs (skipL isKeyN bs i0)).toNat) (BitVec.ofNat 64 34)
    (eval_vv u2 sY _ (by lk [u2])) (by simp [evalHOLExact])
  rw [bw_eq _ _ (by have := UInt8.toNat_lt (byteL bs (skipL isKeyN bs i0)); omega) (by decide)] at hcmp
  refine retSpec_ite hcmp (fun hw => ?_) (fun hw => ?_)
  · have h34 : (byteL bs (skipL isKeyN bs i0)).toNat = 34 := by
      cases hh : decide ((byteL bs (skipL isKeyN bs i0)).toNat = 34) <;> simp_all [bw]
    have hk : keyEndL bs i0 = skipL isKeyN bs i0 := by
      simp only [keyEndL]; rw [ite_eq_left (by simpa [byteL] using h34)]
    rw [hv h34, hk]
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := return_vv u2 sK _ (by lk [u2]; exact lk1)
    exact Or.inr ⟨r1, r2, r3, r4, r5, r6⟩
  · exact Or.inl (hang_stop u2)

theorem keFun_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 : Nat)
    (v : BitVec 64)
    (hv : (byteL bs (skipL isKeyN bs i0)).toNat = 34 → v = BitVec.ofNat 64 (keyEndL bs i0)) (hb : BytesAt t A bs) (hi : i0 ≤ bs.length) (hc : SkipKeyCode t)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i0)))) :
    RetSpec t keFun v := by
  have hL : bs.length < 2 ^ 64 := by have := hb.2.2.1; omega
  unfold keFun
  refine retSpec_dec (w := 1) (by simp [evalHOLExact]) ?_
  refine retSpec_dec (w := 0) (by simp [evalHOLExact]) ?_
  let t4 := setVarHOLFinite sC (.val (.word 0)) (setVarHOLFinite sG (.val (.word 1)) t)
  have hb4 : BytesAt t4 A bs := bytesAt_congr hb rfl rfl rfl
  have h0 : SkI isLowerN t4 A bs i0 t4 := ⟨rfl, rfl, rfl, rfl, rfl, by lk [t4]; exact lb, by lk [t4]; exact ln,
    ⟨0, by lk [t4]⟩, i0, hi, by lk [t4]; exact li, Or.inl ⟨by lk [t4], rfl⟩⟩
  rcases skLoop_spec isLowerN lowerTest lowerTest_ok t4 A bs i0 hb4 t4 h0 with hs | ⟨hn, hI, hres⟩
  · left; exact seq_stop t4 _ _ hs
  generalize hu : evaluateHOLFiniteState t4 (skLoop lowerTest) = r at hn hI hres
  obtain ⟨r1, u0⟩ := r
  simp only at hn hI hres
  subst hn
  obtain ⟨m0, d0, c0, g0, b0, lb0, ln0, -, -, -, -, -⟩ := hI
  have hi1 := skipL_le_length isLowerN bs _ i0 rfl hi
  rw [← keyEndL_lower bs i0, ← skipL_absorb isKeyN isLowerN lower_key bs _ i0 rfl] at hv
  generalize skipL isLowerN bs i0 = i1 at hres hi1 hv
  refine retSpec_seq hu ?_ m0 d0 g0 c0 b0
  refine retSpec_dec (w := 0) (by simp [evalHOLExact]) ?_
  let u := setVarHOLFinite sY (.val (.word 0)) u0
  have hbu : BytesAt u A bs := bytesAt_congr hb m0 d0 b0
  have lb1 : u.locals.lookup sB = some (.val (.word A)) := by lk [u]; exact lb0
  have ln1 : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) := by lk [u]; exact ln0
  have hres1 : u.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i1))) := by lk [u]; exact hres
  have ly1 : u.locals.lookup sY = some (.val (.word 0)) := by lk [u]
  have c1 : u.code = t.code := c0
  have e := bAt_spec u A bs sY (vv sI) i1 hbu (by omega) 0 ly1 lb1 ln1 (eval_vv u sI _ hres1)
  refine retSpec_seq e ?_ rfl rfl rfl rfl rfl
  let u2 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs i1).toNat))) u
  have hcmp := ConsLoop.eval_cmp_of u2 .equal (vv sY) (.const 34)
    (BitVec.ofNat 64 (byteL bs i1).toNat) (BitVec.ofNat 64 34)
    (eval_vv u2 sY _ (by lk [u2])) (by simp [evalHOLExact])
  rw [bw_eq _ _ (by have := UInt8.toNat_lt (byteL bs i1); omega) (by decide)] at hcmp
  refine retSpec_ite hcmp (fun hw => ?_) (fun hw => ?_)
  · have h34 : (byteL bs i1).toNat = 34 := by
      cases hh : decide ((byteL bs i1).toNat = 34) <;> simp_all [bw]
    have hlt : i1 < bs.length := by
      refine Nat.lt_of_not_le (fun hge => ?_)
      have : byteL bs i1 = 0 := by simp [byteL, List.getElem?_eq_none hge]
      rw [this] at h34; simp at h34
    have hk : skipL isKeyN bs i1 = i1 := by
      rw [skipL_step isKeyN bs i1 hlt]
      have : bs[i1].toNat = 34 := by simpa [byteL, List.getElem?_eq_getElem hlt] using h34
      simp [this, isKeyN]
    have hv' : keyEndL bs i1 = i1 := by
      simp only [keyEndL, hk]
      rw [ite_eq_left (by simpa [byteL] using h34)]
    rw [hv (by rw [hk]; exact h34), hv']
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := return_vv u2 sI _ (by lk [u2]; exact hres1)
    exact Or.inr ⟨r1, r2, r3, r4, r5, r6⟩
  · refine retSpec_dec (w := 0) (by simp [evalHOLExact]) ?_
    let u3 := setVarHOLFinite sK (.val (.word 0)) u2
    exact keTail_spec u3 A bs i1 v hv (bytesAt_congr hbu rfl rfl rfl) hi1
      (by unfold SkipKeyCode at hc ⊢; rw [show u3.code = t.code from c1]; exact hc) 0 (BitVec.ofNat 64 (byteL bs i1).toNat)
      (by lk [u3, u2]; exact lb1) (by lk [u3, u2]; exact ln1) (by lk [u3, u2]; exact hres1) (by lk [u3])
      (by lk [u3, u2])

/-- **`keyEnd` in Pancake is con-leche's `keyEnd`**. -/
theorem keyEnd_refines (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (j : USize) (hj : j.toNat ≤ b.size) (hc : SkipKeyCode t)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 j.toNat)))) :
    RetSpec t keFun (BitVec.ofNat 64 (ConLeche.Frontend.keyEnd b j).toNat) := by
  exact keFun_spec t A b.data.toList j.toNat _ (fun h => by rw [keyEnd_eq hp _ j rfl (by simpa [byteL] using h)])
    hb (by simpa using hj) hc lb (by simpa using ln) li

/-- **`keyEnd` in Pancake is `keyEndU`**, which is con-leche's `keyEnd` where the key has no backslash. -/
theorem keyEndU_refines (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (j : USize) (hj : j.toNat ≤ b.size) (hc : SkipKeyCode t)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 j.toNat)))) :
    RetSpec t keFun (BitVec.ofNat 64 (keyEndU b j).toNat) :=
  keFun_spec t A b.data.toList j.toNat _ (fun _ => by rw [keyEndU_eq hp j]) hb (by simpa using hj) hc lb
    (by simpa using ln) li

end

end ConPanqueque.Scan
