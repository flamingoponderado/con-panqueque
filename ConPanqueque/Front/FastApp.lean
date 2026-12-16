import ConPanqueque.Front.ScanKB
import ConPanqueque.Scan.KeyFun
import ConPanqueque.Scan.FastAppL

/-! # The app line's fast scanner

`fastApp(b, n, i)` matches `{"app":{"arg":A,"fn":F},"ie":E}` and a newline at `i` in one pass: it returns
the position after the newline with `E F A` in the key buffer, or `0` (take the general path).
`fastFun_spec` refines `fastAppL`, which `fastAppL_sound` ties to `scanLineFwd`. -/


open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Front
open ConPanqueque.Scan ConPanqueque.T ConPanqueque.Scan.FA

variable {σ : Type}

/-- Store three words in the key buffer and return a fourth. -/
theorem kb3_ret (u : PanSemStateFiniteExact 64 σ) (KB : BitVec 64) (e0 e1 e2 er : ExpHOL 64) (w0 w1 w2 wr : BitVec 64)
    (hKB : u.globals.lookup gKb = some (.val (.word KB)))
    (hdom : ∀ j, j < 3 → u.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (h0 : ∀ v : PanSemStateFiniteExact 64 σ, v.locals = u.locals →
      @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a)) e0 = some (.val (.word w0)))
    (h1 : ∀ v : PanSemStateFiniteExact 64 σ, v.locals = u.locals →
      @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a)) e1 = some (.val (.word w1)))
    (h2 : ∀ v : PanSemStateFiniteExact 64 σ, v.locals = u.locals →
      @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a)) e2 = some (.val (.word w2)))
    (hr : ∀ v : PanSemStateFiniteExact 64 σ, v.locals = u.locals →
      (evaluateHOLFiniteState v (.return er)).1 = some (.returned (.val (.word wr))) ∧
      (evaluateHOLFiniteState v (.return er)).2.memory = v.memory ∧
      (evaluateHOLFiniteState v (.return er)).2.memaddrs = v.memaddrs ∧
      (evaluateHOLFiniteState v (.return er)).2.globals = v.globals ∧
      (evaluateHOLFiniteState v (.return er)).2.code = v.code ∧
      (evaluateHOLFiniteState v (.return er)).2.be = v.be) :
    let c := ProgHOL.seq (kbStore 0 e0) (.seq (kbStore 1 e1) (.seq (kbStore 2 e2) (.return er)))
    (evaluateHOLFiniteState u c).1 = some (.returned (.val (.word wr))) ∧
      (evaluateHOLFiniteState u c).2.memory = (kbSt KB u w0 w1 w2).memory ∧
      (evaluateHOLFiniteState u c).2.memaddrs = u.memaddrs ∧
      (evaluateHOLFiniteState u c).2.globals = u.globals ∧
      (evaluateHOLFiniteState u c).2.code = u.code ∧
      (evaluateHOLFiniteState u c).2.be = u.be := by
  intro c
  simp only [c, kbStore]
  rw [seq_normal _ (store_word u _ _ _ w0 (eval_kbAddr u KB 0 hKB) (h0 u rfl) (hdom 0 (by decide)))]
  let u2 : PanSemStateFiniteExact 64 σ :=
    { u with memory := fun c => if c = KB + BitVec.ofNat 64 (8 * 0) then .word w0 else u.memory c }
  rw [seq_normal _ (store_word u2 _ _ _ w1 (eval_kbAddr u2 KB 1 hKB) (h1 u2 rfl) (hdom 1 (by decide)))]
  let u3 : PanSemStateFiniteExact 64 σ :=
    { u2 with memory := fun c => if c = KB + BitVec.ofNat 64 (8 * 1) then .word w1 else u2.memory c }
  rw [seq_normal _ (store_word u3 _ _ _ w2 (eval_kbAddr u3 KB 2 hKB) (h2 u3 rfl) (hdom 2 (by decide)))]
  let u4 : PanSemStateFiniteExact 64 σ :=
    { u3 with memory := fun c => if c = KB + BitVec.ofNat 64 (8 * 2) then .word w2 else u3.memory c }
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr u4 rfl
  refine ⟨r1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r2]; funext c; simp only [u4, u3, u2, kbSt]
  · rw [r3]
  · rw [r4]
  · rw [r5]
  · rw [r6]


/-- `genLit_spec` with the other locals kept. -/
theorem genLit_frame (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j kl : Nat)
    (hb : BytesAt t A bs) :
    ∀ (cs : List UInt8) (k : Nat) (ok : Bool) (u : PanSemStateFiniteExact 64 σ), KF t A bs j kl u →
      j + k + cs.length < 2 ^ 64 →
      u.locals.lookup sOk = some (.val (.word (bw (ok = true)))) →
      ∃ u', evaluateHOLFiniteState u (genLit cs k) = (none, u') ∧ KF t A bs j kl u' ∧
        u'.locals.lookup sOk = some (.val (.word (bw ((ok && litsL bs j cs k) = true)))) ∧
        ∀ x, x ≠ sY → x ≠ sOk → u'.locals.lookup x = u.locals.lookup x := by
  intro cs
  induction cs with
  | nil =>
    intro k ok u hu _ lo
    refine ⟨u, by rw [genLit, skip_eval], hu, by simp [litsL]; exact lo, fun _ _ _ => rfl⟩
  | cons c cs ih =>
    intro k ok u hu hk lo
    obtain ⟨m, d, cc, g, bb, lb, ln, lj, ll, _, ⟨wy, ly⟩, _⟩ := id hu
    have hbu : BytesAt u A bs := bytesAt_congr hb m d bb
    have hpos : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (posE k) = some (.val (.word (BitVec.ofNat 64 (j + k)))) := by
      unfold posE; rw [eval_add_c u sJ _ _ lj]; congr 3; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; try omega
    rw [genLit, seq_normal _ (bAt_spec u A bs sY _ (j + k) hbu (by simp at hk; omega) wy ly lb ln hpos)]
    let u1 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs (j + k)).toNat))) u
    have lo1 : u1.locals.lookup sOk = some (.val (.word (bw (ok = true)))) := by lk [u1]; exact lo
    have ly1 : u1.locals.lookup sY = some (.val (.word (BitVec.ofNat 64 (byteL bs (j + k)).toNat))) := by lk [u1]
    have hand : @evalHOLExact 64 σ _ u1.toExact (fun a => Classical.propDecidable (u1.memaddrs a))
        (.op .and [vv sOk, .cmp .equal (vv sY) (.const (BitVec.ofNat 64 c.toNat))]) =
        some (.val (.word (bw ((ok && (byteL bs (j + k) == c)) = true)))) := by
      have h1 := ConsLoop.eval_cmp_of u1 .equal (vv sY) (.const (BitVec.ofNat 64 c.toNat)) _ (BitVec.ofNat 64 c.toNat)
        (eval_vv u1 sY _ ly1) (by simp [evalHOLExact])
      rw [bw_eq _ _ (by have := UInt8.toNat_lt (byteL bs (j + k)); omega)
        (by have := UInt8.toNat_lt c; omega)] at h1
      rw [evalHOLExact]
      simp only [evalListHOLExact, eval_vv u1 sOk _ lo1, h1]
      have e : (byteL bs (j + k) == c) = decide ((byteL bs (j + k)).toNat = c.toNat) := by
        by_cases h : byteL bs (j + k) = c
        · simp [h]
        · have : ¬ (byteL bs (j + k)).toNat = c.toNat := fun h' => h (UInt8.toNat_inj.mp h')
          simp [h, this]
      rw [e]
      cases ok <;> by_cases h : (byteL bs (j + k)).toNat = c.toNat <;>
        simp [h, bw, wordOpHOL, wordOp, valueIsWord, valueWord] <;> decide
    rw [seq_normal _ (ConsLoop.assign_local u1 sOk _ _ _ hand lo1)]
    let u2 := setVarHOLFinite sOk (.val (.word (bw ((ok && (byteL bs (j + k) == c)) = true)))) u1
    have hu2 : KF t A bs j kl u2 := kf_set t u1 A bs j kl (kf_set t u A bs j kl hu sY _ (Or.inr (Or.inl rfl)))
      sOk _ (Or.inr (Or.inr rfl))
    obtain ⟨u', e', hu', lo', lx'⟩ := ih (k + 1) (ok && (byteL bs (j + k) == c)) u2 hu2 (by simp at hk; omega) (by lk [u2])
    refine ⟨u', e', hu', ?_, fun x h1 h2 => by rw [lx' x h1 h2]; lk [u2, u1]⟩
    rw [lo']; simp only [litsL, Bool.and_assoc]; rfl


theorem retK_ite {KB : BitVec 64} {u : PanSemStateFiniteExact 64 σ} {e : ExpHOL 64} {p q : ProgHOL 64} {w : BitVec 64}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    (he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e = some (.val (.word w)))
    (hp : w ≠ 0 → RetK KB u p P) (hq : w = 0 → RetK KB u q P) : RetK KB u (.ite e p q) P := by
  unfold RetK at hp hq ⊢
  rw [ite_word u _ _ _ _ he]
  by_cases hw : w = 0
  · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte]; exact hq hw
  · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]; exact hp hw

/-! ## The program -/

def sQf := ofString "fq"
def sAf := ofString "fa"
def sFf := ofString "ff"
def sEf := ofString "fe"
def fFastAll : MlS := ofString "fastAll"
def fFastLam : MlS := ofString "fastLam"
def fFastApp := ofString "fastApp"

/-- No match: the key buffer cleared, `0` returned. -/
def retZ : ProgHOL 64 :=
  .seq (kbStore 0 (.const 0)) (.seq (kbStore 1 (.const 0)) (.seq (kbStore 2 (.const 0)) (.return (.const 0))))

/-- The literal `cs` at `j`, or no match. -/
def litSeg (cs : List UInt8) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local sOk (.const 1)) (.seq (genLit cs 0) (.ite (vv sOk) rest retZ))

/-- `litSeg cs rest` behind a one-byte guard: when the byte at `j + k` is not `c` there is no match, so the
key buffer is cleared and `0` returned at once instead of comparing the whole literal. -/
def litSegG (k c : Nat) (cs : List UInt8) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (bAt sY (posE k)) (.ite (cEq sY c) (litSeg cs rest) retZ)

def advSeg (k : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local sJ (.op .add [vv sJ, .const (BitVec.ofNat 64 k)])) rest

/-- A digit run of 1 to 18 digits with no leading zero at `j`, read into `x`; `j` moves past it. -/
def numSeg (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, sQf), none)) fSkipDigits [vv sB, vv sN, vv sJ])
    (.seq (bAt sY (vv sJ))
      (.ite (eAnd (.cmp .lower (vv sJ) (vv sQf)) (.cmp .lower (vv sQf) (addE (vv sJ) (kc 19))))
        (.ite (eAnd (cEq sY 48) (.cmp .lower (addE (vv sJ) (kc 1)) (vv sQf))) retZ
          (.seq (.call (some (some (.local, x), none)) fReadNat [vv sB, vv sJ, vv sQf])
            (.seq (.assign .local sJ (vv sQf)) rest)))
        retZ))

def fastLocals : List (MlS × BitVec 64) :=
  [(sJ, 0), (sOk, 0), (sX, 0), (sY, 0), (sL, 0), (sQf, 0), (sAf, 0), (sFf, 0), (sEf, 0)]

/-- The match: the three numbers to the key buffer, the position after the newline returned. -/
def finSeg : ProgHOL 64 :=
  .seq (kbStore 0 (vv sAf)) (.seq (kbStore 1 (vv sFf)) (.seq (kbStore 2 (vv sEf))
    (.return (.op .add [vv sJ, .const 2]))))

def fastBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 2 97 fL1 (advSeg 14 (numSeg sAf (litSeg fL2 (advSeg 6 (numSeg sFf (litSeg fL3 (advSeg 7 (numSeg sEf
      (litSeg fL4 finSeg)))))))))) 

/-- `fastApp(b, n, i)`: the app line's fast match. -/
def fastFun : ProgHOL 64 := decsOf fastLocals fastBody


/-! ## The proof -/

/-- The frame: `KF` at `j` (key length `0`), the other locals words, the key buffer's global. -/
def FAI (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (u : PanSemStateFiniteExact 64 σ) : Prop :=
  KF t A bs j 0 u ∧ (∃ w, u.locals.lookup sQf = some (.val (.word w))) ∧
    (∃ w, u.locals.lookup sAf = some (.val (.word w))) ∧ (∃ w, u.locals.lookup sFf = some (.val (.word w))) ∧
    (∃ w, u.locals.lookup sEf = some (.val (.word w))) ∧
    t.globals.lookup gKb = some (.val (.word KB)) ∧ (∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))

theorem retZ_spec {KB : BitVec 64} {u : PanSemStateFiniteExact 64 σ} {P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    (hKB : u.globals.lookup gKb = some (.val (.word KB)))
    (hdom : ∀ j, j < 3 → u.memaddrs (KB + BitVec.ofNat 64 (8 * j))) (hP : P 0 0 0 0) : RetK KB u retZ P := by
  have hc : ∀ v : PanSemStateFiniteExact 64 σ, v.locals = u.locals →
      @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a)) (.const 0) =
        some (.val (.word 0)) := fun v _ => by simp [evalHOLExact]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := kb3_ret u KB (.const 0) (.const 0) (.const 0) (.const 0) 0 0 0 0 hKB hdom hc hc hc
    (fun v _ => by
      rw [evaluateHOLFiniteState_eq_evaluate_def v (.return _)]
      simp [evalHOLExact, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL, emptyLocalsHOLFinite])
  exact Or.inr ⟨0, 0, 0, 0, r1, hP, r2, r3, r4, r5, r6⟩

theorem FAI.kb {t u : PanSemStateFiniteExact 64 σ} {A KB : BitVec 64} {bs : List UInt8} {j : Nat}
    (h : FAI t A KB bs j u) : u.globals.lookup gKb = some (.val (.word KB)) ∧
      ∀ j, j < 3 → u.memaddrs (KB + BitVec.ofNat 64 (8 * j)) := by
  obtain ⟨⟨m, d, c, g, b, -⟩, -, -, -, -, hk, hd⟩ := h
  exact ⟨by rw [g]; exact hk, fun j hj => by rw [d]; exact hd j hj⟩

theorem litSeg_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (cs : List UInt8) (rest : ProgHOL 64)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop) (hz : P 0 0 0 0)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u) (hroom : j + cs.length < 2 ^ 64)
    (hk : ∀ u', FAI t A KB bs j u' → (∀ x, x ≠ sY → x ≠ sOk → u'.locals.lookup x = u.locals.lookup x) →
      litsL bs j cs 0 = true → RetK KB u' rest P) :
    RetK KB u (litSeg cs rest) P := by
  obtain ⟨hkf, hq, ha, hf, he, hKB, hdom⟩ := hu
  obtain ⟨m, d, c, g, b, lb, ln, lj, ll, hx, hy, ⟨wo, lo⟩⟩ := hkf
  unfold litSeg
  have e1 := ConsLoop.assign_local u sOk (.const 1) 1 wo (by simp [evalHOLExact]) lo
  let u1 := setVarHOLFinite sOk (.val (.word 1)) u
  have hkf1 : KF t A bs j 0 u1 := kf_set t u A bs j 0 ⟨m, d, c, g, b, lb, ln, lj, ll, hx, hy, ⟨wo, lo⟩⟩ sOk 1
    (Or.inr (Or.inr rfl))
  refine retK_seq e1 ?_ rfl rfl rfl rfl rfl
  obtain ⟨u2, e2, hkf2, lo2, fr2⟩ := genLit_frame t A bs j 0 hb cs 0 true u1 hkf1 (by omega)
    (by lk [u1]; rfl)
  obtain ⟨m2, d2, c2, g2, b2, -⟩ := id hkf2
  obtain ⟨m1, d1, c1, g1, b1, -⟩ := id hkf1
  refine retK_seq e2 ?_ (m2.trans m1.symm) (d2.trans d1.symm) (g2.trans g1.symm) (c2.trans c1.symm) (b2.trans b1.symm)
  have hfr : ∀ x, x ≠ sY → x ≠ sOk → u2.locals.lookup x = u.locals.lookup x := fun x h1 h2 => by
    rw [fr2 x h1 h2]; lk [u1]
  refine retK_ite (eval_vv u2 sOk _ lo2) (fun hw => ?_) (fun _ => ?_)
  · have hl : litsL bs j cs 0 = true := by
      cases h : litsL bs j cs 0
      · simp [h, bw] at hw
      · rfl
    refine hk u2 ⟨hkf2, ?_, ?_, ?_, ?_, hKB, hdom⟩ hfr hl
    · obtain ⟨w, l⟩ := hq; exact ⟨w, by rw [hfr _ (by decide) (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := ha; exact ⟨w, by rw [hfr _ (by decide) (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := hf; exact ⟨w, by rw [hfr _ (by decide) (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := he; exact ⟨w, by rw [hfr _ (by decide) (by decide)]; exact l⟩
  · exact retZ_spec (by rw [g2]; exact hKB) (fun j hj => by rw [d2]; exact hdom j hj) hz

/-- `litSegG` meets `litSeg`'s contract: the guard only short-cuts a mismatch to the `0` answer. -/
theorem litSegG_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (k c : Nat) (cs : List UInt8) (rest : ProgHOL 64)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop) (hz : P 0 0 0 0)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u) (hroom : j + cs.length < 2 ^ 64)
    (hjk : j + k < 2 ^ 64)
    (hk : ∀ u', FAI t A KB bs j u' → (∀ x, x ≠ sY → x ≠ sOk → u'.locals.lookup x = u.locals.lookup x) →
      litsL bs j cs 0 = true → RetK KB u' rest P) :
    RetK KB u (litSegG k c cs rest) P := by
  obtain ⟨hkf, hq, ha, hf, he, hKB, hdom⟩ := hu
  obtain ⟨m, d, cc, g, b, lb, ln, lj, ll, hx, ⟨wy, ly⟩, ho⟩ := id hkf
  have hbu : BytesAt u A bs := bytesAt_congr hb m d b
  have hpos : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
      (posE k) = some (.val (.word (BitVec.ofNat 64 (j + k)))) := by
    unfold posE; rw [eval_add_c u sJ _ _ lj]; congr 3; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]; try omega
  unfold litSegG
  have e1 := bAt_spec u A bs sY (posE k) (j + k) hbu hjk wy ly lb ln hpos
  let u1 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs (j + k)).toNat))) u
  have hkf1 : KF t A bs j 0 u1 := kf_set t u A bs j 0 hkf sY _ (Or.inr (Or.inl rfl))
  have fr1 : ∀ x, x ≠ sY → u1.locals.lookup x = u.locals.lookup x := fun x h1 => by lk [u1, h1]
  have hu1 : FAI t A KB bs j u1 := by
    refine ⟨hkf1, ?_, ?_, ?_, ?_, hKB, hdom⟩
    · obtain ⟨w, l⟩ := hq; exact ⟨w, by rw [fr1 _ (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := ha; exact ⟨w, by rw [fr1 _ (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := hf; exact ⟨w, by rw [fr1 _ (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := he; exact ⟨w, by rw [fr1 _ (by decide)]; exact l⟩
  refine retK_seq e1 ?_ rfl rfl rfl rfl rfl
  have ly1 : u1.locals.lookup sY = some (.val (.word (BitVec.ofNat 64 (byteL bs (j + k)).toNat))) := by lk [u1]
  have hc := ConsLoop.eval_cmp_of u1 .equal (vv sY) (.const (BitVec.ofNat 64 c)) _ (BitVec.ofNat 64 c)
    (eval_vv u1 sY _ ly1) (by simp [evalHOLExact])
  refine retK_ite (e := cEq sY c) hc (fun _ => ?_) (fun _ => ?_)
  · exact litSeg_spec t A KB bs j hb cs rest P hz u1 hu1 hroom (fun u' hu' hfr hl =>
      hk u' hu' (fun x h1 h2 => by rw [hfr x h1 h2]; exact fr1 x h1) hl)
  · exact retZ_spec (FAI.kb hu1).1 (FAI.kb hu1).2 hz


theorem readL_ltF (bs : List UInt8) (e : Nat) :
    ∀ n i acc, e - i = n → (∀ k (hk : k < bs.length), i ≤ k → k < e → isDigitN bs[k].toNat = true) → e ≤ bs.length →
      readL bs i e acc < (acc + 1) * 10 ^ (e - i) := by
  intro n
  induction n with
  | zero =>
    intro i acc hn _ _
    rw [readL_end bs i e acc (by omega), show e - i = 0 by omega]; simp
  | succ n ih =>
    intro i acc hn hd he
    rw [readL_step bs i e acc (by omega) (by omega)]
    have hdi := hd i (by omega) (Nat.le_refl _) (by omega)
    simp only [isDigitN, Bool.and_eq_true, decide_eq_true_eq] at hdi
    have := ih (i + 1) (acc * 10 + (bs[i].toNat - 48)) (by omega) (fun k hk h1 h2 => hd k hk (by omega) h2) he
    rw [show e - i = (e - (i + 1)) + 1 by omega, Nat.pow_succ]
    have h10 : acc * 10 + (bs[i].toNat - 48) + 1 ≤ (acc + 1) * 10 := by omega
    calc _ < _ := this
      _ ≤ (acc + 1) * 10 * 10 ^ (e - (i + 1)) := Nat.mul_le_mul_right _ h10
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm 10 (10 ^ _)]


theorem numSeg_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (hj : j ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (x : MlS) (hx : x = sAf ∨ x = sFf ∨ x = sEf) (rest : ProgHOL 64)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop) (hz : P 0 0 0 0)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u)
    (hk : ∀ u' v e, digL bs j = some (v, e) → v < natCap → FAI t A KB bs e u' →
      u'.locals.lookup x = some (.val (.word (BitVec.ofNat 64 v))) →
      (∀ y, y ≠ sQf → y ≠ sY → y ≠ x → y ≠ sJ → u'.locals.lookup y = u.locals.lookup y) → RetK KB u' rest P) :
    RetK KB u (numSeg x rest) P := by
  obtain ⟨hkf, ⟨wq, lq⟩, ha, hf, he, hKB, hdom⟩ := hu
  obtain ⟨m, d, c, g, b, lb, ln, lj, ll, hxx, ⟨wy, ly⟩, ho⟩ := hkf
  have hL : bs.length < 2 ^ 64 := by omega
  have hle := skipL_le_length isDigitN bs _ j rfl hj
  have hge := skipL_ge isDigitN bs _ j rfl
  generalize hq : skipDigitsL bs j = q at hle hge
  simp only [skipDigitsL] at hq
  rw [hq] at hle hge
  unfold numSeg
  have hcall := call3_ret u sQf fSkipDigits sB sN sI (skFun digitTest) (vv sB) (vv sN) (vv sJ) A
    (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 j) (BitVec.ofNat 64 q) wq
    (by decide) (by decide) (by decide) (by rw [c]; exact hsd) (eval_vv u sB _ lb) (eval_vv u sN _ ln) (eval_vv u sJ _ lj) lq
    (fun callee h1 h2 h3 => by
      have := skFun_spec isDigitN digitTest digitTest_ok (callEntryStateHOLFinite u callee) A bs j
        (bytesAt_congr (bytesAt_congr hb m d b) rfl rfl rfl) hj h1 h2 h3
      rw [hq] at this; exact this)
  rcases hcall with hs | ⟨u1, hu1, m1, d1, g1, c1, b1, lq1, lo1⟩
  · exact Or.inl (seq_stop u _ _ hs)
  refine retK_seq hu1 ?_ m1 d1 g1 c1 b1
  have L1 : ∀ y, y ≠ sQf → u1.locals.lookup y = u.locals.lookup y := lo1
  have hbu1 : BytesAt u1 A bs := bytesAt_congr hb (m1.trans m) (d1.trans d) (b1.trans b)
  have lj1 : u1.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j))) := by rw [L1 _ (by decide)]; exact lj
  have hby := bAt_spec u1 A bs sY (vv sJ) j hbu1 (by omega) wy (by rw [L1 _ (by decide)]; exact ly)
    (by rw [L1 _ (by decide)]; exact lb) (by rw [L1 _ (by decide)]; exact ln) (eval_vv u1 sJ _ lj1)
  let u2 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) u1
  refine retK_seq hby ?_ rfl rfl rfl rfl rfl
  have L2 : ∀ y, y ≠ sQf → y ≠ sY → u2.locals.lookup y = u.locals.lookup y := fun y h1 h2 => by
    show (setVarHOLFinite sY _ u1).locals.lookup y = _; rw [lookup_setVar_other _ _ h2, L1 y h1]
  have lj2 : u2.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j))) := by rw [L2 _ (by decide) (by decide)]; exact lj
  have lq2 : u2.locals.lookup sQf = some (.val (.word (BitVec.ofNat 64 q))) := by
    show (setVarHOLFinite sY _ u1).locals.lookup sQf = _; rw [lookup_setVar_other _ _ (by decide)]; exact lq1
  have ly2 : u2.locals.lookup sY = some (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) := lookup_setVar_same _ _ _
  have ej : EVN u2 (vv sJ) j := evn_var u2 sJ j (by omega) lj2
  have eq : EVN u2 (vv sQf) q := evn_var u2 sQf q (by omega) lq2
  have c1e := ev_and u2 (ev_ltE u2 _ _ j q ej eq) (ev_ltE u2 _ _ q (j + 19) eq (evn_add u2 ej (evn_const u2 19 (by decide)) (by omega)))
  have hKB2 : u2.globals.lookup gKb = some (.val (.word KB)) := by
    show u1.globals.lookup gKb = _; rw [g1, g]; exact hKB
  have hdom2 : ∀ j, j < 3 → u2.memaddrs (KB + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    show u1.memaddrs _; rw [d1, d]; exact hdom j hj
  refine retK_ite c1e (fun hw1 => ?_) (fun _ => retZ_spec hKB2 hdom2 hz)
  have hc1 : j < q ∧ q < j + 19 := by
    by_cases h : j < q ∧ q < j + 19
    · exact h
    · simp [bw, h] at hw1
  have c2e := ev_and u2 (ev_eq u2 sY (byteL bs j).toNat 48 (by have := UInt8.toNat_lt (byteL bs j); omega) (by decide) ly2)
    (ev_ltE u2 _ _ (j + 1) q (evn_add u2 ej (evn_const u2 1 (by decide)) (by omega)) eq)
  refine retK_ite c2e (fun _ => retZ_spec hKB2 hdom2 hz) (fun hw2 => ?_)
  have hc2 : ¬ ((byteL bs j).toNat = 48 ∧ j + 1 < q) := by
    intro h; simp [bw, h] at hw2
  -- the value
  have hdig : DigitsIn bs j q := fun k hk h1 h2 => by
    have := skipL_all isDigitN bs _ j rfl k hk h1 (by rw [hq]; exact h2); exact this
  have hlt := readL_ltF bs q (q - j) j 0 rfl hdig hle
  have hv18 : readL bs j q 0 < natCap := by
    have hp : 10 ^ (q - j) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (10 : Nat) ^ 18 < natCap := by unfold natCap; decide
    omega
  obtain ⟨wx, lx⟩ : ∃ w, u2.locals.lookup x = some (.val (.word w)) := by
    rcases hx with rfl | rfl | rfl
    · obtain ⟨w, l⟩ := ha; exact ⟨w, by rw [L2 _ (by decide) (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := hf; exact ⟨w, by rw [L2 _ (by decide) (by decide)]; exact l⟩
    · obtain ⟨w, l⟩ := he; exact ⟨w, by rw [L2 _ (by decide) (by decide)]; exact l⟩
  have hcall2 := call3_ret u2 x fReadNat sB sI sE rnFun (vv sB) (vv sJ) (vv sQf) A (BitVec.ofNat 64 j)
    (BitVec.ofNat 64 q) (BitVec.ofNat 64 (min (readL bs j q 0) natCap)) wx (by decide) (by decide) (by decide)
    (by show u1.code.lookup _ = _; rw [c1, c]; exact hrn)
    (eval_vv u2 sB _ (by rw [L2 _ (by decide) (by decide)]; exact lb)) (eval_vv u2 sJ _ lj2) (eval_vv u2 sQf _ lq2) lx
    (fun callee h1 h2 h3 => rnFun_spec (callEntryStateHOLFinite u2 callee) A bs j q
      (bytesAt_congr hbu1 rfl rfl rfl) (by omega) hle hdig h1 h3 h2)
  rcases hcall2 with hs | ⟨u3, hu3, m3, d3, g3, c3, b3, lx3, lo3⟩
  · exact Or.inl (seq_stop u2 _ _ hs)
  refine retK_seq hu3 ?_ m3 d3 g3 c3 b3
  have lq3 : u3.locals.lookup sQf = some (.val (.word (BitVec.ofNat 64 q))) := by
    rw [lo3 _ (by rcases hx with rfl | rfl | rfl <;> decide)]; exact lq2
  obtain ⟨wj3, lj3⟩ : ∃ w, u3.locals.lookup sJ = some (.val (.word w)) := ⟨_, by
    rw [lo3 _ (by rcases hx with rfl | rfl | rfl <;> decide)]; exact lj2⟩
  have hxJ : sJ ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  have ha3 := ConsLoop.assign_local u3 sJ (vv sQf) _ wj3 (eval_vv u3 sQf _ lq3) lj3
  refine retK_seq ha3 ?_ rfl rfl rfl rfl rfl
  let u4 := setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 q))) u3
  have L4 : ∀ y, y ≠ sQf → y ≠ sY → y ≠ x → y ≠ sJ → u4.locals.lookup y = u.locals.lookup y := fun y h1 h2 h3 h4 => by
    show (setVarHOLFinite sJ _ u3).locals.lookup y = _
    rw [lookup_setVar_other _ _ h4, lo3 y h3, L2 y h1 h2]
  have lx4 : u4.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (readL bs j q 0)))) := by
    show (setVarHOLFinite sJ _ u3).locals.lookup x = _
    rw [lookup_setVar_other _ _ (Ne.symm hxJ), lx3, Nat.min_eq_left (Nat.le_of_lt hv18)]
  have hxs : ∀ z, z = sAf ∨ z = sFf ∨ z = sEf → (∃ w, u.locals.lookup z = some (.val (.word w))) →
      ∃ w, u4.locals.lookup z = some (.val (.word w)) := by
    intro z hz ⟨w, l⟩
    by_cases hzx : z = x
    · subst hzx; exact ⟨_, lx4⟩
    · exact ⟨w, by rw [L4 z (by rcases hz with rfl | rfl | rfl <;> decide) (by rcases hz with rfl | rfl | rfl <;> decide)
        hzx (by rcases hz with rfl | rfl | rfl <;> decide)]; exact l⟩
  have m4 : u4.memory = t.memory := by show u3.memory = _; rw [m3]; show u1.memory = _; rw [m1, m]
  have d4 : u4.memaddrs = t.memaddrs := by show u3.memaddrs = _; rw [d3]; show u1.memaddrs = _; rw [d1, d]
  have c4 : u4.code = t.code := by show u3.code = _; rw [c3]; show u1.code = _; rw [c1, c]
  have g4 : u4.globals = t.globals := by show u3.globals = _; rw [g3]; show u1.globals = _; rw [g1, g]
  have b4 : u4.be = t.be := by show u3.be = _; rw [b3]; show u1.be = _; rw [b1, b]
  have hxne : ∀ y, y = sB ∨ y = sN ∨ y = sL ∨ y = sX ∨ y = sOk → y ≠ x := by
    intro y hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> decide
  have hkf4 : KF t A bs q 0 u4 :=
    ⟨m4, d4, c4, g4, b4,
      by rw [L4 _ (by decide) (by decide) (hxne _ (by simp)) (by decide)]; exact lb,
      by rw [L4 _ (by decide) (by decide) (hxne _ (by simp)) (by decide)]; exact ln,
      lookup_setVar_same _ _ _,
      by rw [L4 _ (by decide) (by decide) (hxne _ (by simp)) (by decide)]; exact ll,
      by obtain ⟨w, l⟩ := hxx; exact ⟨w, by rw [L4 _ (by decide) (by decide) (hxne _ (by simp)) (by decide)]; exact l⟩,
      ⟨_, by show (setVarHOLFinite sJ _ u3).locals.lookup sY = _
             rw [lookup_setVar_other _ _ (by decide), lo3 _ (by rcases hx with rfl | rfl | rfl <;> decide)]; exact ly2⟩,
      by obtain ⟨w, l⟩ := ho; exact ⟨w, by rw [L4 _ (by decide) (by decide) (hxne _ (by simp)) (by decide)]; exact l⟩⟩
  have hdl : digL bs j = some (readL bs j q 0, q) := by
    unfold digL; simp only [skipDigitsL, hq]
    rw [if_pos ⟨hc1.1, by omega, fun h48 => by
      have : (byteL bs j).toNat = 48 := by rw [h48]; rfl
      have : ¬ j + 1 < q := fun h' => hc2 ⟨this, h'⟩
      omega⟩]
  have lq4 : u4.locals.lookup sQf = some (.val (.word (BitVec.ofNat 64 q))) := by
    show (setVarHOLFinite sJ _ u3).locals.lookup sQf = _
    rw [lookup_setVar_other _ _ (by decide)]; exact lq3
  exact hk u4 _ _ hdl hv18 ⟨hkf4, ⟨_, lq4⟩, hxs _ (Or.inl rfl) ha, hxs _ (Or.inr (Or.inl rfl)) hf,
    hxs _ (Or.inr (Or.inr rfl)) he, hKB, hdom⟩ lx4 L4


theorem advSeg_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j k : Nat)
    (hjk : j + k < 2 ^ 64) (rest : ProgHOL 64) (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u)
    (hk : ∀ u', FAI t A KB bs (j + k) u' → (∀ y, y ≠ sJ → u'.locals.lookup y = u.locals.lookup y) → RetK KB u' rest P) :
    RetK KB u (advSeg k rest) P := by
  obtain ⟨⟨m, d, c, g, b, lb, ln, lj, ll, hx, hy, ho⟩, hq, ha, hf, he, hKB, hdom⟩ := hu
  unfold advSeg
  have e1 := ConsLoop.assign_local u sJ (.op .add [vv sJ, .const (BitVec.ofNat 64 k)]) (BitVec.ofNat 64 (j + k)) _
    (by rw [eval_add_c u sJ _ _ lj]; congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) lj
  refine retK_seq e1 ?_ rfl rfl rfl rfl rfl
  let u1 := setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 (j + k)))) u
  have L : ∀ y, y ≠ sJ → u1.locals.lookup y = u.locals.lookup y := fun y h => lookup_setVar_other _ _ h
  refine hk u1 ⟨⟨m, d, c, g, b, by rw [L _ (by decide)]; exact lb, by rw [L _ (by decide)]; exact ln,
    lookup_setVar_same _ _ _, by rw [L _ (by decide)]; exact ll,
    by obtain ⟨w, l⟩ := hx; exact ⟨w, by rw [L _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := hy; exact ⟨w, by rw [L _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := ho; exact ⟨w, by rw [L _ (by decide)]; exact l⟩⟩,
    by obtain ⟨w, l⟩ := hq; exact ⟨w, by rw [L _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := ha; exact ⟨w, by rw [L _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := hf; exact ⟨w, by rw [L _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := he; exact ⟨w, by rw [L _ (by decide)]; exact l⟩, hKB, hdom⟩ L

theorem lits_end {bs : List UInt8} {j : Nat} (cs : List UInt8) (hpos : 0 < cs.length)
    (hnz : cs[cs.length - 1]! ≠ 0) (h : litsL bs j cs 0 = true) : j + cs.length ≤ bs.length := by
  have := litsL_get cs 0 h (cs.length - 1) (by omega)
  have := byteL_lt this hnz
  omega

theorem digL_le {bs : List UInt8} {p v e : Nat} (hp : p ≤ bs.length) (h : digL bs p = some (v, e)) :
    e ≤ bs.length := by
  unfold digL at h
  simp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact skipL_le_length isDigitN bs _ p rfl hp
  · simp at h

theorem return_addc (u : PanSemStateFiniteExact 64 σ) (x : MlS) (n k : Nat) (hn : n + k < 2 ^ 64)
    (h : u.locals.lookup x = some (.val (.word (BitVec.ofNat 64 n)))) :
    (evaluateHOLFiniteState u (.return (.op .add [vv x, .const (BitVec.ofNat 64 k)]))).1 =
        some (.returned (.val (.word (BitVec.ofNat 64 (n + k))))) ∧
      (evaluateHOLFiniteState u (.return (.op .add [vv x, .const (BitVec.ofNat 64 k)]))).2.memory = u.memory ∧
      (evaluateHOLFiniteState u (.return (.op .add [vv x, .const (BitVec.ofNat 64 k)]))).2.memaddrs = u.memaddrs ∧
      (evaluateHOLFiniteState u (.return (.op .add [vv x, .const (BitVec.ofNat 64 k)]))).2.globals = u.globals ∧
      (evaluateHOLFiniteState u (.return (.op .add [vv x, .const (BitVec.ofNat 64 k)]))).2.code = u.code ∧
      (evaluateHOLFiniteState u (.return (.op .add [vv x, .const (BitVec.ofNat 64 k)]))).2.be = u.be := by
  have he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
      (.op .add [vv x, .const (BitVec.ofNat 64 k)]) = some (.val (.word (BitVec.ofNat 64 (n + k)))) := by
    rw [eval_add_c u x _ _ h]; congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [evaluateHOLFiniteState_eq_evaluate_def u (.return _)]
  simp [he, shapeOfHOLExact, emptyLocalsHOLFinite]

/-- `fastApp`'s result: `0` (no fast match: take the general path), or the match of `fastAppL`. -/
def FastP (bs : List UInt8) (i : Nat) (w w0 w1 w2 : BitVec 64) : Prop :=
  w = 0 ∨ ∃ a f e q, fastAppL bs i = some (a, f, e, q) ∧ a < natCap ∧ f < natCap ∧ e < natCap ∧
    q ≤ bs.length ∧ w = BitVec.ofNat 64 q ∧ w0 = BitVec.ofNat 64 a ∧
    w1 = BitVec.ofNat 64 f ∧ w2 = BitVec.ofNat 64 e


theorem fastFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastFun (FastP bs i) := by
  have hz : FastP bs i 0 0 0 0 := Or.inl rfl
  unfold fastFun
  apply retK_decsOf
  simp only [fastLocals, List.foldl]
  generalize hu0 : (setVarHOLFinite sEf _ (setVarHOLFinite sFf _ (setVarHOLFinite sAf _ (setVarHOLFinite sQf _
    (setVarHOLFinite sL _ (setVarHOLFinite sY _ (setVarHOLFinite sX _ (setVarHOLFinite sOk _
    (setVarHOLFinite sJ _ t))))))))) = u0
  have L0 : ∀ y, y ≠ sJ → y ≠ sOk → y ≠ sX → y ≠ sY → y ≠ sL → y ≠ sQf → y ≠ sAf → y ≠ sFf → y ≠ sEf →
      u0.locals.lookup y = t.locals.lookup y := fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    subst hu0; simp only [lookup_setVar_other _ _ h1, lookup_setVar_other _ _ h2, lookup_setVar_other _ _ h3,
      lookup_setVar_other _ _ h4, lookup_setVar_other _ _ h5, lookup_setVar_other _ _ h6, lookup_setVar_other _ _ h7,
      lookup_setVar_other _ _ h8, lookup_setVar_other _ _ h9]
  have z0 : ∀ y, y = sJ ∨ y = sOk ∨ y = sX ∨ y = sY ∨ y = sL ∨ y = sQf ∨ y = sAf ∨ y = sFf ∨ y = sEf →
      u0.locals.lookup y = some (.val (.word 0)) := by
    intro y hy; subst hu0
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lk
  have li0 : u0.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i))) := by
    rw [L0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact li
  have hm0 : u0.memory = t.memory ∧ u0.memaddrs = t.memaddrs ∧ u0.code = t.code ∧ u0.globals = t.globals ∧
      u0.be = t.be := by subst hu0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold fastBody
  have ea := ConsLoop.assign_local u0 sJ (vv sI) (BitVec.ofNat 64 i) 0 (eval_vv u0 sI _ li0) (z0 _ (by simp))
  refine retK_seq ea ?_ rfl rfl rfl rfl rfl
  generalize hu1 : setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 i))) u0 = u1
  have L1 : ∀ y, y ≠ sJ → u1.locals.lookup y = u0.locals.lookup y := fun y h => by subst hu1; exact lookup_setVar_other _ _ h
  obtain ⟨m0, d0, c0, g0, b0⟩ := hm0
  have hf1 : FAI t A KB bs i u1 := by
    subst hu1
    refine ⟨⟨m0, d0, c0, g0, b0, ?_, ?_, lookup_setVar_same _ _ _, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩,
      ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, hKB, hdom⟩
    · rw [lookup_setVar_other _ _ (by decide), L0 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact lb
    · rw [lookup_setVar_other _ _ (by decide), L0 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact ln
    all_goals (rw [lookup_setVar_other _ _ (by decide), z0 _ (by simp)]; try rfl)
  -- `{"app":{"arg":`
  refine litSegG_spec t A KB bs i hb 2 97 fL1 _ _ hz u1 hf1 (by simp [fL1]; omega) (by omega) (fun v1 hv1 _ hl1 => ?_)
  have e1 := lits_end fL1 (by decide) (by decide) hl1
  simp only [show fL1.length = 14 from rfl] at e1
  refine advSeg_spec t A KB bs i 14 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB bs (i + 14) hb e1 hroom hsd hrn sAf (Or.inl rfl) _ _ hz v2 hv2
    (fun v3 a pa hda ha hv3 la3 _ => ?_)
  have epa := digL_le e1 hda
  -- `,"fn":`
  refine litSeg_spec t A KB bs pa hb fL2 _ _ hz v3 hv3 (by simp [fL2]; omega) (fun v4 hv4 fr4 hl2 => ?_)
  have e2 := lits_end fL2 (by decide) (by decide) hl2
  simp only [show fL2.length = 6 from rfl] at e2
  refine advSeg_spec t A KB bs pa 6 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine numSeg_spec t A KB bs (pa + 6) hb e2 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v5 hv5
    (fun v6 f pf hdf hf hv6 lf6 fr6 => ?_)
  have epf := digL_le e2 hdf
  have la6 : v6.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 a))) := by
    rw [fr6 _ (by decide) (by decide) (by decide) (by decide), fr5 _ (by decide), fr4 _ (by decide) (by decide)]
    exact la3
  -- `},"ie":`
  refine litSeg_spec t A KB bs pf hb fL3 _ _ hz v6 hv6 (by simp [fL3]; omega) (fun v7 hv7 fr7 hl3 => ?_)
  have e3 := lits_end fL3 (by decide) (by decide) hl3
  simp only [show fL3.length = 7 from rfl] at e3
  refine advSeg_spec t A KB bs pf 7 (by omega) _ _ v7 hv7 (fun v8 hv8 fr8 => ?_)
  refine numSeg_spec t A KB bs (pf + 7) hb e3 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v8 hv8
    (fun v9 e pe hde he hv9 le9 fr9 => ?_)
  have epe := digL_le e3 hde
  have la9 : v9.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 a))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact la6
  have lf9 : v9.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 f))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact lf6
  -- `}\n`
  refine litSeg_spec t A KB bs pe hb fL4 _ _ hz v9 hv9 (by simp [fL4]; omega) (fun w hw frw hl4 => ?_)
  have law : w.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 a))) := by
    rw [frw _ (by decide) (by decide)]; exact la9
  have lfw : w.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 f))) := by
    rw [frw _ (by decide) (by decide)]; exact lf9
  have lew : w.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [frw _ (by decide) (by decide)]; exact le9
  obtain ⟨⟨-, -, -, -, -, -, -, ljw, -⟩, -, -, -, -, -, -⟩ := id hw
  have ⟨gk, dk⟩ := FAI.kb hw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := kb3_ret w KB (vv sAf) (vv sFf) (vv sEf) (.op .add [vv sJ, .const 2])
    _ _ _ (BitVec.ofNat 64 (pe + 2)) gk dk
    (fun v hv => eval_vv v sAf _ (by rw [hv]; exact law)) (fun v hv => eval_vv v sFf _ (by rw [hv]; exact lfw))
    (fun v hv => eval_vv v sEf _ (by rw [hv]; exact lew))
    (fun v hv => return_addc v sJ pe 2 (by omega) (by rw [hv]; exact ljw))
  have e4 := lits_end fL4 (by decide) (by decide) hl4
  simp only [show fL4.length = 2 from rfl] at e4
  refine Or.inr ⟨_, _, _, _, r1, Or.inr ⟨a, f, e, pe + 2, ?_, ha, hf, he, e4, rfl, rfl, rfl, rfl⟩, r2, r3, r4, r5, r6⟩
  unfold fastAppL
  simp only [hl1, if_true, hda, hl2, hdf, hl3, hde, hl4]

/-! ## The forallE and lam scanners -/

theorem kf_other (t u : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j kl : Nat)
    (h : KF t A bs j kl u) (x : MlS) (w : BitVec 64)
    (hx : x ≠ sB ∧ x ≠ sN ∧ x ≠ sJ ∧ x ≠ sL ∧ x ≠ sX ∧ x ≠ sY ∧ x ≠ sOk) :
    KF t A bs j kl (setVarHOLFinite x (.val (.word w)) u) := by
  obtain ⟨m, d, c, g, b, lb, ln, lj, ll, ⟨wx, lx⟩, ⟨wy, ly⟩, ⟨wo, lo⟩⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
  exact ⟨m, d, c, g, b, by rw [lookup_setVar_other _ _ (Ne.symm h1)]; exact lb,
    by rw [lookup_setVar_other _ _ (Ne.symm h2)]; exact ln, by rw [lookup_setVar_other _ _ (Ne.symm h3)]; exact lj,
    by rw [lookup_setVar_other _ _ (Ne.symm h4)]; exact ll, ⟨wx, by rw [lookup_setVar_other _ _ (Ne.symm h5)]; exact lx⟩,
    ⟨wy, by rw [lookup_setVar_other _ _ (Ne.symm h6)]; exact ly⟩, ⟨wo, by rw [lookup_setVar_other _ _ (Ne.symm h7)]; exact lo⟩⟩

/-- Unless a literal matched already (`sQf ≠ 0`), try `cs` at `j`, recording `n` on a match. -/
def tryLit (cs : List UInt8) (n : Nat) : ProgHOL 64 :=
  .ite (cEq sQf 0)
    (.seq (.assign .local sOk (.const 1)) (.seq (genLit cs 0) (.ite (vv sOk) (.assign .local sQf (kc n)) .skip)))
    .skip

theorem tryLit_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (cs : List UInt8) (n v : Nat) (hn : n < 2 ^ 64) (hv : v < 2 ^ 64)
    (hroom : j + cs.length < 2 ^ 64)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u)
    (lq : u.locals.lookup sQf = some (.val (.word (BitVec.ofNat 64 v)))) :
    ∃ u', evaluateHOLFiniteState u (tryLit cs n) = (none, u') ∧ FAI t A KB bs j u' ∧
      u'.locals.lookup sQf = some (.val (.word (BitVec.ofNat 64
        (if v = 0 ∧ litsL bs j cs 0 = true then n else v)))) ∧
      ∀ x, x ≠ sY → x ≠ sOk → x ≠ sQf → u'.locals.lookup x = u.locals.lookup x := by
  obtain ⟨hkf, hq, ha, hf, he, hKB, hdom⟩ := hu
  unfold tryLit
  rw [ite_word u _ _ _ _ (ev_eq u sQf v 0 hv (by decide) lq)]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [bw, ne_eq, decide_true, ↓reduceIte, show ¬ ((1 : BitVec 64) = 0) from by decide, not_false_eq_true]
    obtain ⟨m, d, c, g, b, lb, ln, lj, ll, hx, hy, ⟨wo, lo⟩⟩ := id hkf
    rw [seq_normal _ (ConsLoop.assign_local u sOk (.const 1) 1 wo (by simp [evalHOLExact]) lo)]
    let u1 := setVarHOLFinite sOk (.val (.word 1)) u
    have hkf1 : KF t A bs j 0 u1 := kf_set t u A bs j 0 hkf sOk 1 (Or.inr (Or.inr rfl))
    obtain ⟨u2, e2, hkf2, lo2, fr2⟩ := genLit_frame t A bs j 0 hb cs 0 true u1 hkf1 (by omega) (by lk [u1]; rfl)
    rw [seq_normal _ e2]
    have fr : ∀ x, x ≠ sY → x ≠ sOk → u2.locals.lookup x = u.locals.lookup x := fun x h1 h2 => by
      rw [fr2 x h1 h2]; lk [u1]
    have lq2 : u2.locals.lookup sQf = some (.val (.word (BitVec.ofNat 64 0))) := by
      rw [fr _ (by decide) (by decide)]; exact lq
    have keep : ∀ z, (∃ w, u.locals.lookup z = some (.val (.word w))) → z ≠ sY → z ≠ sOk →
        ∃ w, u2.locals.lookup z = some (.val (.word w)) := fun z ⟨w, l⟩ h1 h2 => ⟨w, by rw [fr z h1 h2]; exact l⟩
    rw [ite_word u2 _ _ _ _ (eval_vv u2 sOk _ lo2)]
    cases hl : litsL bs j cs 0
    · simp only [Bool.true_and, hl, bw, decide_false, ne_eq, not_true_eq_false, ↓reduceIte, skip_eval,
        Bool.false_eq_true, and_false]
      refine ⟨u2, rfl, ⟨hkf2, keep _ hq (by decide) (by decide), keep _ ha (by decide) (by decide),
        keep _ hf (by decide) (by decide), keep _ he (by decide) (by decide), hKB, hdom⟩, lq2,
        fun x h1 h2 _ => fr x h1 h2⟩
    · simp only [Bool.true_and, hl, bw, decide_true, ne_eq, show ¬ ((1 : BitVec 64) = 0) from by decide,
        not_false_eq_true, ↓reduceIte, and_self]
      rw [ConsLoop.assign_local u2 sQf (kc n) (BitVec.ofNat 64 n) _ (by simp [kc, evalHOLExact]) lq2]
      have L3 : ∀ z, z ≠ sQf → (setVarHOLFinite sQf (.val (.word (BitVec.ofNat 64 n))) u2).locals.lookup z =
          u2.locals.lookup z := fun z h => lookup_setVar_other _ _ h
      refine ⟨_, rfl, ⟨kf_other t u2 A bs j 0 hkf2 sQf _ (by decide), ⟨_, lookup_setVar_same _ _ _⟩, ?_, ?_, ?_, hKB, hdom⟩,
        lookup_setVar_same _ _ _, fun x h1 h2 h3 => by rw [L3 x h3, fr x h1 h2]⟩
      · obtain ⟨w, l⟩ := keep _ ha (by decide) (by decide); exact ⟨w, by rw [L3 _ (by decide)]; exact l⟩
      · obtain ⟨w, l⟩ := keep _ hf (by decide) (by decide); exact ⟨w, by rw [L3 _ (by decide)]; exact l⟩
      · obtain ⟨w, l⟩ := keep _ he (by decide) (by decide); exact ⟨w, by rw [L3 _ (by decide)]; exact l⟩
  · simp only [bw, hv0, decide_false, ne_eq, not_true_eq_false, ↓reduceIte, skip_eval, false_and]
    exact ⟨u, rfl, ⟨hkf, hq, ha, hf, he, hKB, hdom⟩, lq, fun _ _ _ _ => rfl⟩


theorem FAI.same {t u u' : PanSemStateFiniteExact 64 σ} {A KB : BitVec 64} {bs : List UInt8} {j j' : Nat}
    (h : FAI t A KB bs j u) (h' : FAI t A KB bs j' u') :
    u'.memory = u.memory ∧ u'.memaddrs = u.memaddrs ∧ u'.globals = u.globals ∧ u'.code = u.code ∧ u'.be = u.be := by
  obtain ⟨⟨m, d, c, g, b, -⟩, -⟩ := h
  obtain ⟨⟨m', d', c', g', b', -⟩, -⟩ := h'
  exact ⟨m'.trans m.symm, d'.trans d.symm, g'.trans g.symm, c'.trans c.symm, b'.trans b.symm⟩

theorem retK_seqF {KB : BitVec 64} {t u u1 : PanSemStateFiniteExact 64 σ} {A : BitVec 64} {bs : List UInt8} {j j' : Nat}
    {p q : ProgHOL 64} {P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    (hu : FAI t A KB bs j u) (h : evaluateHOLFiniteState u p = (none, u1)) (hu1 : FAI t A KB bs j' u1)
    (hq : RetK KB u1 q P) : RetK KB u (.seq p q) P :=
  let ⟨m, d, g, c, b⟩ := FAI.same hu hu1
  retK_seq h hq m d g c b

/-- The binder-info value at `j` (after its opening quote): `j` moves past its closing quote. -/
def biSeg (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local sQf (kc 0)) (.seq (tryLit LD 8) (.seq (tryLit LI 9) (.seq (tryLit LN 13)
    (.ite (cEq sQf 0) retZ (.seq (.assign .local sJ (.op .add [vv sJ, vv sQf])) rest)))))

theorem biSeg_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (hroom : j + 64 < 2 ^ 64) (rest : ProgHOL 64)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop) (hz : P 0 0 0 0)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u)
    (hk : ∀ u' pb, biL bs j = some pb → FAI t A KB bs pb u' →
      (∀ x, x ≠ sY → x ≠ sOk → x ≠ sQf → x ≠ sJ → u'.locals.lookup x = u.locals.lookup x) → RetK KB u' rest P) :
    RetK KB u (biSeg rest) P := by
  obtain ⟨hkf, ⟨wq, lq⟩, ha, hf, he, hKB, hdom⟩ := id hu
  unfold biSeg
  have e0 := ConsLoop.assign_local u sQf (kc 0) (BitVec.ofNat 64 0) wq (by simp [kc, evalHOLExact]) lq
  let u0 := setVarHOLFinite sQf (.val (.word (BitVec.ofNat 64 0))) u
  have L0 : ∀ z, z ≠ sQf → u0.locals.lookup z = u.locals.lookup z := fun z h => lookup_setVar_other _ _ h
  have hf0 : FAI t A KB bs j u0 := ⟨kf_other t u A bs j 0 hkf sQf _ (by decide), ⟨_, lookup_setVar_same _ _ _⟩,
    by obtain ⟨w, l⟩ := ha; exact ⟨w, by rw [L0 _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := hf; exact ⟨w, by rw [L0 _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := he; exact ⟨w, by rw [L0 _ (by decide)]; exact l⟩, hKB, hdom⟩
  refine retK_seqF hu e0 hf0 ?_
  obtain ⟨u1, e1, hf1, lq1, fr1⟩ := tryLit_spec t A KB bs j hb LD 8 0 (by decide) (by decide) (by simp [LD]; omega) u0 hf0
    (lookup_setVar_same _ _ _)
  refine retK_seqF hf0 e1 hf1 ?_
  generalize hv1 : (if 0 = 0 ∧ litsL bs j LD 0 = true then 8 else 0) = v1 at lq1
  have hv1b : v1 < 2 ^ 64 := by rw [← hv1]; split <;> decide
  obtain ⟨u2, e2, hf2, lq2, fr2⟩ := tryLit_spec t A KB bs j hb LI 9 v1 (by decide) hv1b (by simp [LI]; omega) u1 hf1 lq1
  refine retK_seqF hf1 e2 hf2 ?_
  generalize hv2 : (if v1 = 0 ∧ litsL bs j LI 0 = true then 9 else v1) = v2 at lq2
  have hv2b : v2 < 2 ^ 64 := by rw [← hv2]; split <;> omega
  obtain ⟨u3, e3, hf3, lq3, fr3⟩ := tryLit_spec t A KB bs j hb LN 13 v2 (by decide) hv2b (by simp [LN]; omega) u2 hf2 lq2
  refine retK_seqF hf2 e3 hf3 ?_
  generalize hv3 : (if v2 = 0 ∧ litsL bs j LN 0 = true then 13 else v2) = v3 at lq3
  have hv3b : v3 < 2 ^ 64 := by rw [← hv3]; split <;> omega
  have fr : ∀ x, x ≠ sY → x ≠ sOk → x ≠ sQf → u3.locals.lookup x = u.locals.lookup x := fun x h1 h2 h3 => by
    rw [fr3 x h1 h2 h3, fr2 x h1 h2 h3, fr1 x h1 h2 h3, L0 x h3]
  -- what the tries found
  have hbi : (v3 = 0 ∧ biL bs j = none) ∨ (v3 ≠ 0 ∧ v3 ≤ 13 ∧ biL bs j = some (j + v3)) := by
    subst hv1 hv2 hv3
    unfold biL
    cases hD : litsL bs j LD 0 <;> cases hI : litsL bs j LI 0 <;> cases hN : litsL bs j LN 0 <;> simp
  obtain ⟨hKB3, hdom3⟩ := FAI.kb hf3
  refine retK_ite (ev_eq u3 sQf v3 0 hv3b (by decide) lq3) (fun _ => ?_) (fun hw => ?_)
  · rcases hbi with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact retZ_spec hKB3 hdom3 hz
    · exfalso; simp [bw, h0] at *
  · rcases hbi with ⟨h0, _⟩ | ⟨h0, h13, hB⟩
    · subst h0; simp [bw] at hw
    obtain ⟨⟨m, d, c, g, b, lb, ln, lj, ll, hx, hy, ho⟩, hq, ha3, hf3', he3, -⟩ := id hf3
    have ea := ConsLoop.assign_local u3 sJ (.op .add [vv sJ, vv sQf]) (BitVec.ofNat 64 (j + v3)) _
      (evn_add u3 (evn_var u3 sJ j (by omega) lj) (evn_var u3 sQf v3 hv3b lq3) (by omega)).1 lj
    let u4 := setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 (j + v3)))) u3
    have L4 : ∀ y, y ≠ sJ → u4.locals.lookup y = u3.locals.lookup y := fun y h => lookup_setVar_other _ _ h
    have hf4 : FAI t A KB bs (j + v3) u4 := ⟨⟨m, d, c, g, b, by rw [L4 _ (by decide)]; exact lb,
        by rw [L4 _ (by decide)]; exact ln, lookup_setVar_same _ _ _, by rw [L4 _ (by decide)]; exact ll,
        by obtain ⟨w, l⟩ := hx; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
        by obtain ⟨w, l⟩ := hy; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
        by obtain ⟨w, l⟩ := ho; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩⟩,
      by obtain ⟨w, l⟩ := hq; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
      by obtain ⟨w, l⟩ := ha3; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
      by obtain ⟨w, l⟩ := hf3'; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
      by obtain ⟨w, l⟩ := he3; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩, hKB, hdom⟩
    refine retK_seqF hf3 ea hf4 ?_
    exact hk u4 (j + v3) hB hf4 (fun x h1 h2 h3 h4 => by rw [L4 x h4, fr x h1 h2 h3])


/-- A fast match's result: `0` (take the general path), or the model's match with its bounds. -/
def FastPM (model : List UInt8 → Nat → Option (Nat × Nat × Nat × Nat)) (bs : List UInt8) (i : Nat)
    (w w0 w1 w2 : BitVec 64) : Prop :=
  w = 0 ∨ ∃ x y e q, model bs i = some (x, y, e, q) ∧ x < natCap ∧ y < natCap ∧ e < natCap ∧
    q ≤ bs.length ∧ w = BitVec.ofNat 64 q ∧ w0 = BitVec.ofNat 64 x ∧ w1 = BitVec.ofNat 64 y ∧ w2 = BitVec.ofNat 64 e

def finSegK (k : Nat) : ProgHOL 64 :=
  .seq (kbStore 0 (vv sAf)) (.seq (kbStore 1 (vv sFf)) (.seq (kbStore 2 (vv sEf))
    (.return (.op .add [vv sJ, .const (BitVec.ofNat 64 k)]))))

theorem finSegK_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j k x y e : Nat)
    (hjk : j + k < 2 ^ 64) (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hP : P (BitVec.ofNat 64 (j + k)) (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) (BitVec.ofNat 64 e))
    (w : PanSemStateFiniteExact 64 σ) (hw : FAI t A KB bs j w)
    (la : w.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 x))))
    (lf : w.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 y))))
    (le : w.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e)))) :
    RetK KB w (finSegK k) P := by
  obtain ⟨⟨-, -, -, -, -, -, -, ljw, -⟩, -, -, -, -, -, -⟩ := id hw
  have ⟨gk, dk⟩ := FAI.kb hw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := kb3_ret w KB (vv sAf) (vv sFf) (vv sEf) (.op .add [vv sJ, .const (BitVec.ofNat 64 k)])
    _ _ _ (BitVec.ofNat 64 (j + k)) gk dk
    (fun v hv => eval_vv v sAf _ (by rw [hv]; exact la)) (fun v hv => eval_vv v sFf _ (by rw [hv]; exact lf))
    (fun v hv => eval_vv v sEf _ (by rw [hv]; exact le))
    (fun v hv => return_addc v sJ j k hjk (by rw [hv]; exact ljw))
  exact Or.inr ⟨_, _, _, _, r1, hP, r2, r3, r4, r5, r6⟩

def fastAllBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 2 102 gAH (advSeg 26 (biSeg (litSeg gBody (advSeg 8 (numSeg sAf (litSeg gName (advSeg 8 (numSeg sEf
      (litSeg gType (advSeg 8 (numSeg sFf (litSeg fL3 (advSeg 7 (numSeg sEf (litSeg fL4 (finSegK 2)))))))))))))))))

/-- `fastAll(b, n, i)`: the forallE line's fast match. -/
def fastAllFun : ProgHOL 64 := decsOf fastLocals fastAllBody


theorem fast_entry (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (rest : ProgHOL 64) (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i))))
    (hk : ∀ u1, FAI t A KB bs i u1 → RetK KB u1 rest P) :
    RetK KB t (decsOf fastLocals (.seq (.assign .local sJ (vv sI)) rest)) P := by
  apply retK_decsOf
  simp only [fastLocals, List.foldl]
  generalize hu0 : (setVarHOLFinite sEf _ (setVarHOLFinite sFf _ (setVarHOLFinite sAf _ (setVarHOLFinite sQf _
    (setVarHOLFinite sL _ (setVarHOLFinite sY _ (setVarHOLFinite sX _ (setVarHOLFinite sOk _
    (setVarHOLFinite sJ _ t))))))))) = u0
  have L0 : ∀ y, y ≠ sJ → y ≠ sOk → y ≠ sX → y ≠ sY → y ≠ sL → y ≠ sQf → y ≠ sAf → y ≠ sFf → y ≠ sEf →
      u0.locals.lookup y = t.locals.lookup y := fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    subst hu0; simp only [lookup_setVar_other _ _ h1, lookup_setVar_other _ _ h2, lookup_setVar_other _ _ h3,
      lookup_setVar_other _ _ h4, lookup_setVar_other _ _ h5, lookup_setVar_other _ _ h6, lookup_setVar_other _ _ h7,
      lookup_setVar_other _ _ h8, lookup_setVar_other _ _ h9]
  have z0 : ∀ y, y = sJ ∨ y = sOk ∨ y = sX ∨ y = sY ∨ y = sL ∨ y = sQf ∨ y = sAf ∨ y = sFf ∨ y = sEf →
      u0.locals.lookup y = some (.val (.word 0)) := by
    intro y hy; subst hu0
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lk
  have li0 : u0.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i))) := by
    rw [L0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact li
  have hm0 : u0.memory = t.memory ∧ u0.memaddrs = t.memaddrs ∧ u0.code = t.code ∧ u0.globals = t.globals ∧
      u0.be = t.be := by subst hu0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ea := ConsLoop.assign_local u0 sJ (vv sI) (BitVec.ofNat 64 i) 0 (eval_vv u0 sI _ li0) (z0 _ (by simp))
  refine retK_seq ea ?_ rfl rfl rfl rfl rfl
  generalize hu1 : setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 i))) u0 = u1
  have L1 : ∀ y, y ≠ sJ → u1.locals.lookup y = u0.locals.lookup y := fun y h => by subst hu1; exact lookup_setVar_other _ _ h
  obtain ⟨m0, d0, c0, g0, b0⟩ := hm0
  have hf1 : FAI t A KB bs i u1 := by
    subst hu1
    refine ⟨⟨m0, d0, c0, g0, b0, ?_, ?_, lookup_setVar_same _ _ _, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩,
      ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, hKB, hdom⟩
    · rw [lookup_setVar_other _ _ (by decide), L0 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact lb
    · rw [lookup_setVar_other _ _ (by decide), L0 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact ln
    all_goals (rw [lookup_setVar_other _ _ (by decide), z0 _ (by simp)]; try rfl)
  exact hk u1 hf1


theorem biL_le {bs : List UInt8} {p pb : Nat} (h : biL bs p = some pb) : p < pb ∧ pb ≤ p + 13 := by
  unfold biL at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  split at h
  · simp only [Option.some.injEq] at h; omega
  split at h
  · simp only [Option.some.injEq] at h; omega
  · cases h

theorem fastAllFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastAllFun (FastPM fastAllL bs i) := by
  have hz : FastPM fastAllL bs i 0 0 0 0 := Or.inl rfl
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB bs i hb 2 102 gAH _ _ hz u1 hf1 (by simp [gAH, gAF, gKBI]; omega) (by omega) (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gAH (by decide) (by decide) hl0
  simp only [show gAH.length = 26 from rfl] at e0
  refine advSeg_spec t A KB bs i 26 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine biSeg_spec t A KB bs (i + 26) hb (by omega) _ _ hz v2 hv2 (fun v3 pb hB hv3 fr3 => ?_)
  have ⟨_, hpb⟩ := biL_le hB
  refine litSeg_spec t A KB bs pb hb gBody _ _ hz v3 hv3 (by simp [gBody]; omega) (fun v4 hv4 fr4 hl1 => ?_)
  have e1 := lits_end gBody (by decide) (by decide) hl1
  simp only [show gBody.length = 8 from rfl] at e1
  refine advSeg_spec t A KB bs pb 8 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine numSeg_spec t A KB bs (pb + 8) hb e1 hroom hsd hrn sAf (Or.inl rfl) _ _ hz v5 hv5
    (fun v6 bd p1 hD1 hbd hv6 la6 fr6 => ?_)
  have ep1 := digL_le e1 hD1
  refine litSeg_spec t A KB bs p1 hb gName _ _ hz v6 hv6 (by simp [gName]; omega) (fun v7 hv7 fr7 hl2 => ?_)
  have e2 := lits_end gName (by decide) (by decide) hl2
  simp only [show gName.length = 8 from rfl] at e2
  refine advSeg_spec t A KB bs p1 8 (by omega) _ _ v7 hv7 (fun v8 hv8 fr8 => ?_)
  refine numSeg_spec t A KB bs (p1 + 8) hb e2 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v8 hv8
    (fun v9 nm p2 hD2 _ hv9 _ fr9 => ?_)
  have ep2 := digL_le e2 hD2
  have la9 : v9.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 bd))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact la6
  refine litSeg_spec t A KB bs p2 hb gType _ _ hz v9 hv9 (by simp [gType]; omega) (fun v10 hv10 fr10 hl3 => ?_)
  have e3 := lits_end gType (by decide) (by decide) hl3
  simp only [show gType.length = 8 from rfl] at e3
  refine advSeg_spec t A KB bs p2 8 (by omega) _ _ v10 hv10 (fun v11 hv11 fr11 => ?_)
  refine numSeg_spec t A KB bs (p2 + 8) hb e3 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v11 hv11
    (fun v12 ty p3 hD3 hty hv12 lf12 fr12 => ?_)
  have ep3 := digL_le e3 hD3
  have la12 : v12.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 bd))) := by
    rw [fr12 _ (by decide) (by decide) (by decide) (by decide), fr11 _ (by decide), fr10 _ (by decide) (by decide)]
    exact la9
  refine litSeg_spec t A KB bs p3 hb fL3 _ _ hz v12 hv12 (by simp [fL3]; omega) (fun v13 hv13 fr13 hl4 => ?_)
  have e4 := lits_end fL3 (by decide) (by decide) hl4
  simp only [show fL3.length = 7 from rfl] at e4
  refine advSeg_spec t A KB bs p3 7 (by omega) _ _ v13 hv13 (fun v14 hv14 fr14 => ?_)
  refine numSeg_spec t A KB bs (p3 + 7) hb e4 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v14 hv14
    (fun v15 e p4 hE he hv15 le15 fr15 => ?_)
  have ep4 := digL_le e4 hE
  have la15 : v15.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 bd))) := by
    rw [fr15 _ (by decide) (by decide) (by decide) (by decide), fr14 _ (by decide), fr13 _ (by decide) (by decide)]
    exact la12
  have lf15 : v15.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 ty))) := by
    rw [fr15 _ (by decide) (by decide) (by decide) (by decide), fr14 _ (by decide), fr13 _ (by decide) (by decide)]
    exact lf12
  refine litSeg_spec t A KB bs p4 hb fL4 _ _ hz v15 hv15 (by simp [fL4]; omega) (fun w hw frw hl5 => ?_)
  have e5 := lits_end fL4 (by decide) (by decide) hl5
  simp only [show fL4.length = 2 from rfl] at e5
  refine finSegK_spec t A KB bs p4 2 bd ty e (by omega) _ ?_ w hw
    (by rw [frw _ (by decide) (by decide)]; exact la15) (by rw [frw _ (by decide) (by decide)]; exact lf15)
    (by rw [frw _ (by decide) (by decide)]; exact le15)
  refine Or.inr ⟨bd, ty, e, p4 + 2, ?_, hbd, hty, he, e5, rfl, rfl, rfl, rfl⟩
  unfold fastAllL
  simp only [hl0, ↓reduceIte, hB, hl1, hD1, hl2, hD2, hl3, hD3, hl4, hE, hl5]


def fastLamBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 3 101 gLH (advSeg 6 (numSeg sEf (litSeg gLM (advSeg 22 (biSeg (litSeg gBody (advSeg 8 (numSeg sAf
      (litSeg gName (advSeg 8 (numSeg sFf (litSeg gType (advSeg 8 (numSeg sFf (litSeg gLE (finSegK 3)))))))))))))))))

/-- `fastLam(b, n, i)`: the lam line's fast match. -/
def fastLamFun : ProgHOL 64 := decsOf fastLocals fastLamBody

theorem fastLamFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastLamFun (FastPM fastLamL bs i) := by
  have hz : FastPM fastLamL bs i 0 0 0 0 := Or.inl rfl
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB bs i hb 3 101 gLH _ _ hz u1 hf1 (by simp [gLH]; omega) (by omega) (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gLH (by decide) (by decide) hl0
  simp only [show gLH.length = 6 from rfl] at e0
  refine advSeg_spec t A KB bs i 6 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB bs (i + 6) hb e0 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v2 hv2
    (fun v3 e p1 hE he hv3 le3 fr3 => ?_)
  have ep1 := digL_le e0 hE
  refine litSeg_spec t A KB bs p1 hb gLM _ _ hz v3 hv3 (by simp [gLM, gLK, gKBI]; omega) (fun v4 hv4 fr4 hlm => ?_)
  have em := lits_end gLM (by decide) (by decide) hlm
  simp only [show gLM.length = 22 from rfl] at em
  refine advSeg_spec t A KB bs p1 22 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine biSeg_spec t A KB bs (p1 + 22) hb (by omega) _ _ hz v5 hv5 (fun v6 pb hB hv6 fr6 => ?_)
  have ⟨_, hpb⟩ := biL_le hB
  have le6 : v6.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr6 _ (by decide) (by decide) (by decide) (by decide), fr5 _ (by decide), fr4 _ (by decide) (by decide)]
    exact le3
  refine litSeg_spec t A KB bs pb hb gBody _ _ hz v6 hv6 (by simp [gBody]; omega) (fun v7 hv7 fr7 hl1 => ?_)
  have e1 := lits_end gBody (by decide) (by decide) hl1
  simp only [show gBody.length = 8 from rfl] at e1
  refine advSeg_spec t A KB bs pb 8 (by omega) _ _ v7 hv7 (fun v8 hv8 fr8 => ?_)
  refine numSeg_spec t A KB bs (pb + 8) hb e1 hroom hsd hrn sAf (Or.inl rfl) _ _ hz v8 hv8
    (fun v9 bd q1 hD1 hbd hv9 la9 fr9 => ?_)
  have eq1 := digL_le e1 hD1
  have le9 : v9.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact le6
  refine litSeg_spec t A KB bs q1 hb gName _ _ hz v9 hv9 (by simp [gName]; omega) (fun v10 hv10 fr10 hl2 => ?_)
  have e2 := lits_end gName (by decide) (by decide) hl2
  simp only [show gName.length = 8 from rfl] at e2
  refine advSeg_spec t A KB bs q1 8 (by omega) _ _ v10 hv10 (fun v11 hv11 fr11 => ?_)
  refine numSeg_spec t A KB bs (q1 + 8) hb e2 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v11 hv11
    (fun v12 nm q2 hD2 _ hv12 _ fr12 => ?_)
  have eq2 := digL_le e2 hD2
  have la12 : v12.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 bd))) := by
    rw [fr12 _ (by decide) (by decide) (by decide) (by decide), fr11 _ (by decide), fr10 _ (by decide) (by decide)]
    exact la9
  have le12 : v12.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr12 _ (by decide) (by decide) (by decide) (by decide), fr11 _ (by decide), fr10 _ (by decide) (by decide)]
    exact le9
  refine litSeg_spec t A KB bs q2 hb gType _ _ hz v12 hv12 (by simp [gType]; omega) (fun v13 hv13 fr13 hl3 => ?_)
  have e3 := lits_end gType (by decide) (by decide) hl3
  simp only [show gType.length = 8 from rfl] at e3
  refine advSeg_spec t A KB bs q2 8 (by omega) _ _ v13 hv13 (fun v14 hv14 fr14 => ?_)
  refine numSeg_spec t A KB bs (q2 + 8) hb e3 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v14 hv14
    (fun v15 ty q3 hD3 hty hv15 lf15 fr15 => ?_)
  have eq3 := digL_le e3 hD3
  have la15 : v15.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 bd))) := by
    rw [fr15 _ (by decide) (by decide) (by decide) (by decide), fr14 _ (by decide), fr13 _ (by decide) (by decide)]
    exact la12
  have le15 : v15.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr15 _ (by decide) (by decide) (by decide) (by decide), fr14 _ (by decide), fr13 _ (by decide) (by decide)]
    exact le12
  refine litSeg_spec t A KB bs q3 hb gLE _ _ hz v15 hv15 (by simp [gLE]; omega) (fun w hw frw hl5 => ?_)
  have e5 := lits_end gLE (by decide) (by decide) hl5
  simp only [show gLE.length = 3 from rfl] at e5
  refine finSegK_spec t A KB bs q3 3 bd ty e (by omega) _ ?_ w hw
    (by rw [frw _ (by decide) (by decide)]; exact la15) (by rw [frw _ (by decide) (by decide)]; exact lf15)
    (by rw [frw _ (by decide) (by decide)]; exact le15)
  refine Or.inr ⟨bd, ty, e, q3 + 3, ?_, hbd, hty, he, e5, rfl, rfl, rfl, rfl⟩
  unfold fastLamL
  simp only [hl0, ↓reduceIte, hE, hlm, hB, hl1, hD1, hl2, hD2, hl3, hD3, hl5]




end ConPanqueque.Front
