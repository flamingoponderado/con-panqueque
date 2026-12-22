import ConPanqueque.Scan.HintVal
import ConPanqueque.Scan.RecFuns
import ConPanqueque.Scan.Line

/-! # `skipValue` in Pancake (the header's value)

con-leche skips the header's value by the JSON grammar.  Two recursive functions do the same:
`skipBraced(b, n, i)`, the end of the value at `i`, and `skipMembers(b, n, i)`, the end of the object
whose next member starts at `i`.  Soundly restricted: a value is a string or an object (an exporter's
header has no other); anything else is rejected. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan

open ConLeche.Frontend

def fBraced := ofString "skipBraced"
def fMembers := ofString "skipMembers"

/-- One past the position in `e2`, returned. -/
def retE : ProgHOL 64 := .return (.op .add [vv sE2, .const 1])

def cIs (k : Nat) : ExpHOL 64 := .cmp .equal (vv sC) (.const (BitVec.ofNat 64 k))

/-- `skipBraced(b, n, i)`: the end of the JSON value at `i`. -/
def jvFun : ProgHOL 64 :=
  .dec sC .one (.const 0) (.dec sE2 .one (.const 0)
    (.seq (bAt sC (vv sI))
      (.ite (cIs 34) (.seq (callTo sE2 fStr [vv sB, vv sN, vv sI]) retE)
        (.ite (cIs 123)
          (.seq (callTo sE2 fSkipWs [vv sB, vv sN, .op .add [vv sI, .const 1]])
            (.seq (bAt sC (vv sE2))
              (.ite (cIs 125) retE
                (.seq (callTo sE2 fMembers [vv sB, vv sN, vv sE2]) (.return (vv sE2))))))
          hang))))

/-- `skipMembers(b, n, i)`: the end of the object whose next member starts at `i`. -/
def jmFun : ProgHOL 64 :=
  .dec sC .one (.const 0) (.dec sE2 .one (.const 0)
    (.seq (bAt sC (vv sI))
      (.ite (cIs 34)
        (.seq (callTo sE2 fBraced [vv sB, vv sN, vv sI])
        (.seq (callTo sE2 fSkipWs [vv sB, vv sN, vv sE2])
        (.seq (bAt sC (vv sE2))
        (.ite (cIs 58)
          (.seq (callTo sE2 fSkipWs [vv sB, vv sN, .op .add [vv sE2, .const 1]])
          (.seq (callTo sE2 fBraced [vv sB, vv sN, vv sE2])
          (.seq (callTo sE2 fSkipWs [vv sB, vv sN, vv sE2])
          (.seq (bAt sC (vv sE2))
          (.ite (cIs 125) retE
          (.ite (cIs 44)
            (.seq (callTo sE2 fSkipWs [vv sB, vv sN, .op .add [vv sE2, .const 1]])
              (.seq (callTo sE2 fMembers [vv sB, vv sN, vv sE2]) (.return (vv sE2))))
            hang))))))
          hang))))
        hang)))

section
variable {σ : Type}

def BracedCode (t : PanSemStateFiniteExact 64 σ) : Prop :=
  t.code.lookup fBraced = some ([(sB, .one), (sN, .one), (sI, .one)], jvFun, .one) ∧
  t.code.lookup fMembers = some ([(sB, .one), (sN, .one), (sI, .one)], jmFun, .one)

/-- The callees. -/
def JCode (t : PanSemStateFiniteExact 64 σ) : Prop :=
  BracedCode t ∧ SkipWsCode t ∧ SkipPlainCode t ∧
    t.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one)

theorem JCode.congr {t u : PanSemStateFiniteExact 64 σ} (h : JCode t) (hc : u.code = t.code) : JCode u := by
  unfold JCode BracedCode SkipWsCode SkipPlainCode at *; rw [hc]; exact h

/-- The state between two statements: the buffer, the code, the arguments, and `e2 = e`. -/
structure JS (A : BitVec 64) (b : ByteArray) (i e : USize) (u : PanSemStateFiniteExact 64 σ) : Prop where
  hb : BytesAt u A b.data.toList
  hc : JCode u
  lb : u.locals.lookup sB = some (.val (.word A))
  ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size)))
  li : u.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))
  lc : ∃ w, u.locals.lookup sC = some (.val (.word w))
  le : u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 e.toNat)))

/-- A position expression's value. -/
def PosE (u : PanSemStateFiniteExact 64 σ) (a : ExpHOL 64) (k : USize) : Prop :=
  @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) a =
    some (.val (.word (BitVec.ofNat 64 k.toNat)))

/-- What a function promises that returns a position `P` holds of. -/
def PosQ (P : USize → Prop) (w : BitVec 64) : Prop := ∃ j : USize, w = BitVec.ofNat 64 j.toNat ∧ P j

theorem js_call {A : BitVec 64} {b : ByteArray} {i e k : USize} {u : PanSemStateFiniteExact 64 σ} {f : MlS}
    {body q : ProgHOL 64} {a : ExpHOL 64} {P : USize → Prop} {Q : BitVec 64 → Prop} (h : JS A b i e u)
    (hcode : u.code.lookup f = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (ha : PosE u a k)
    (hbody : ∀ s : PanSemStateFiniteExact 64 σ, BytesAt s A b.data.toList → JCode s →
      s.locals.lookup sB = some (.val (.word A)) →
      s.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))) →
      s.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 k.toNat))) → RetP s body (PosQ P))
    (kk : ∀ j (u' : PanSemStateFiniteExact 64 σ), P j → JS A b i j u' → RetP u' q Q) :
    RetP u (.seq (callTo sE2 f [vv sB, vv sN, a]) q) Q := by
  refine retP_call3P (P := PosQ P) (by decide) (by decide) (by decide) hcode (eval_vv u sB _ h.lb)
    (eval_vv u sN _ h.ln) ha h.le
    (fun callee h1 h2 h3 => hbody _ (bytesAt_congr h.hb rfl rfl rfl) (h.hc.congr rfl) h1 h2 h3) ?_
  rintro w u' ⟨j, rfl, hj⟩ ⟨m, d, g, c, b', le, lo⟩
  refine kk j u' hj ⟨bytesAt_congr h.hb m d b', h.hc.congr c, ?_, ?_, ?_, ?_, le⟩
  · rw [lo _ (by decide)]; exact h.lb
  · rw [lo _ (by decide)]; exact h.ln
  · rw [lo _ (by decide)]; exact h.li
  · rw [lo _ (by decide)]; exact h.lc

theorem js_ws {A : BitVec 64} {b : ByteArray} (hp : Plat b) {i e k : USize} {u : PanSemStateFiniteExact 64 σ}
    {q : ProgHOL 64} {a : ExpHOL 64} {Q : BitVec 64 → Prop} (h : JS A b i e u) (ha : PosE u a k)
    (hk : k.toNat ≤ b.size)
    (kk : ∀ j (u' : PanSemStateFiniteExact 64 σ), skipWs b k = j → k.toNat ≤ j.toNat → j.toNat ≤ b.size → JS A b i j u' → RetP u' q Q) :
    RetP u (.seq (callTo sE2 fSkipWs [vv sB, vv sN, a]) q) Q := by
  refine js_call (P := fun j => skipWs b k = j ∧ k.toNat ≤ j.toNat ∧ j.toNat ≤ b.size) h h.hc.2.1 ha ?_
    (fun j u' hj hu => kk j u' hj.1 hj.2.1 hj.2.2 hu)
  intro s hb _ h1 h2 h3
  refine retP_of_retSpec (skipWs_refines s A b hp hb k hk h1 h2 h3) ?_
  have e := skipWs_eq hp _ k rfl
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · rw [e]; exact skipL_ge isWsN _ _ _ rfl
  · rw [e]; have := skipL_le_length isWsN b.data.toList _ k.toNat rfl (by simpa using hk); simpa using this

/-- The byte at a position into `c`, then a test of it. -/
theorem js_byte {A : BitVec 64} {b : ByteArray} (hp : Plat b) {i e k : USize} {u : PanSemStateFiniteExact 64 σ}
    {q : ProgHOL 64} {a : ExpHOL 64} {Q : BitVec 64 → Prop} (h : JS A b i e u) (ha : PosE u a k)
    (kk : ∀ u' : PanSemStateFiniteExact 64 σ, JS A b i e u' → u'.locals.lookup sC =
      some (.val (.word (BitVec.ofNat 64 (byteL b.data.toList k.toNat).toNat))) → RetP u' q Q) :
    RetP u (.seq (bAt sC a) q) Q := by
  obtain ⟨w, lw⟩ := h.lc
  refine retP_seq (bAt_spec u A b.data.toList sC a k.toNat h.hb (usz_lt k) w lw h.lb (by simpa using h.ln) ha) ?_
    rfl rfl rfl rfl rfl
  have o : ∀ y, y ≠ sC → (setVarHOLFinite sC (.val (.word (BitVec.ofNat 64
      (byteL b.data.toList k.toNat).toNat))) u).locals.lookup y = u.locals.lookup y :=
    fun y hy => lookup_setVar_other _ _ hy
  refine kk _ ⟨bytesAt_congr h.hb rfl rfl rfl, h.hc.congr rfl, ?_, ?_, ?_, ⟨_, lookup_setVar_same _ _ _⟩, ?_⟩
    (lookup_setVar_same _ _ _)
  · rw [o _ (by decide)]; exact h.lb
  · rw [o _ (by decide)]; exact h.ln
  · rw [o _ (by decide)]; exact h.li
  · rw [o _ (by decide)]; exact h.le

theorem js_ite {A : BitVec 64} {b : ByteArray} (hp : Plat b) {i e k : USize} {u : PanSemStateFiniteExact 64 σ}
    {p q : ProgHOL 64} {Q : BitVec 64 → Prop} (_h : JS A b i e u)
    (lc : u.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 (byteL b.data.toList k.toNat).toNat))))
    (c : Nat) (hc : c < 256) (hc0 : c ≠ 0)
    (hp1 : k.toNat < b.size → (k + 1).toNat = k.toNat + 1 → byteAt b k = UInt8.ofNat c → RetP u p Q)
    (hq : byteAt b k ≠ UInt8.ofNat c → RetP u q Q) : RetP u (.ite (cIs c) p q) Q := by
  have hl := UInt8.toNat_lt (byteL b.data.toList k.toNat)
  refine retP_ite (eval_eq_c u sC _ c (by omega) (by omega) lc) (fun hw => ?_) (fun hw => ?_)
  · have hq' : (byteL b.data.toList k.toNat).toNat = c := by
      by_cases h : (byteL b.data.toList k.toNat).toNat = c
      · exact h
      · simp [bw, h] at hw
    have hkl : k.toNat < b.size := by have := lt_of_byteL hq' hc0; simpa using this
    exact hp1 hkl (ConLeche.Frontend.usizeStep b k ((hp.lt_iff k).mpr hkl)) (byteAt_of_byteL hp k c hc hq')
  · refine hq (fun he => ?_)
    have : (byteL b.data.toList k.toNat).toNat = c := by
      rw [byteAt_eq hp k] at he
      have := congrArg UInt8.toNat he
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      simpa [byteL] using this
    simp [bw, this] at hw

theorem JS.pe {A : BitVec 64} {b : ByteArray} {i e : USize} {u : PanSemStateFiniteExact 64 σ} (h : JS A b i e u) :
    PosE u (vv sE2) e := eval_vv u sE2 _ h.le

theorem JS.pi {A : BitVec 64} {b : ByteArray} {i e : USize} {u : PanSemStateFiniteExact 64 σ} (h : JS A b i e u) :
    PosE u (vv sI) i := eval_vv u sI _ h.li

theorem posE_succ {u : PanSemStateFiniteExact 64 σ} {x : MlS} {k : USize}
    (h : u.locals.lookup x = some (.val (.word (BitVec.ofNat 64 k.toNat)))) (h1 : (k + 1).toNat = k.toNat + 1) :
    PosE u (.op .add [vv x, .const 1]) (k + 1) := by
  unfold PosE
  rw [eval_add_c u x _ _ h, h1]; congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega

theorem retP_pos {u : PanSemStateFiniteExact 64 σ} {a : ExpHOL 64} {k : USize} {Q : BitVec 64 → Prop}
    (h : PosE u a k) (hQ : Q (BitVec.ofNat 64 k.toNat)) : RetP u (.return a) Q := by
  unfold PosE at h
  unfold RetP
  rw [evaluateHOLFiniteState_eq_evaluate_def u (.return _)]
  refine Or.inr ⟨BitVec.ofNat 64 k.toNat, ?_, hQ, ?_⟩
  · simp [h, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL]
  · simp [h, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL, emptyLocalsHOLFinite] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The value at `i` ends at `j`. -/
def JvP (b : ByteArray) (i j : USize) : Prop := skipValue b i = j ∧ i.toNat < j.toNat ∧ j.toNat ≤ b.size

/-- The object whose next member starts at `i` ends at `j`. -/
def JmP (b : ByteArray) (i j : USize) : Prop := skipMembers b i = j ∧ i.toNat < j.toNat ∧ j.toNat ≤ b.size

/-- `body` started on `i` returns a position `P` holds of. -/
def JFn (A : BitVec 64) (b : ByteArray) (i : USize) (body : ProgHOL 64) (P : USize → Prop) : Prop :=
  ∀ s : PanSemStateFiniteExact 64 σ, BytesAt s A b.data.toList → JCode s →
    s.locals.lookup sB = some (.val (.word A)) →
    s.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))) →
    s.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat))) → RetP s body (PosQ P)

theorem usz_ne0 {i j : USize} (h : i.toNat < j.toNat) : (j == 0) = false :=
  beq_eq_false_iff_ne.mpr (fun e => by rw [e] at h; simp at h)

theorem js_start {A : BitVec 64} {b : ByteArray} {i : USize} {s : PanSemStateFiniteExact 64 σ} {q : ProgHOL 64}
    {Q : BitVec 64 → Prop} (hb : BytesAt s A b.data.toList) (hc : JCode s)
    (h1 : s.locals.lookup sB = some (.val (.word A)))
    (h2 : s.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (h3 : s.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat))))
    (k : ∀ u : PanSemStateFiniteExact 64 σ, JS A b i 0 u → RetP u q Q) :
    RetP s (.dec sC .one (.const 0) (.dec sE2 .one (.const 0) q)) Q := by
  refine retP_dec (w := 0) (by simp [evalHOLExact]) (retP_dec (w := 0) (by simp [evalHOLExact]) (k _ ?_))
  exact ⟨bytesAt_congr hb rfl rfl rfl, hc.congr rfl, by lk; exact h1, by lk; exact h2, by lk; exact h3,
    ⟨0, by lk⟩, by lk; rfl⟩

theorem jv_step (A : BitVec 64) (b : ByteArray) (hp : Plat b) (i : USize) (hi : i.toNat ≤ b.size)
    (ih : ∀ j : USize, i.toNat < j.toNat → j.toNat ≤ b.size → JFn (σ := σ) A b j jmFun (JmP b j)) :
    JFn (σ := σ) A b i jvFun (JvP b i) := by
  intro s hb hc h1 h2 h3
  unfold jvFun
  refine js_start hb hc h1 h2 h3 (fun u1 J1 => js_byte hp J1 J1.pi (fun u2 J2 lc => ?_))
  refine js_ite hp J2 lc 34 (by decide) (by decide) (fun hil hi1 h34 => ?_) (fun n34 => ?_)
  · -- a string
    refine js_call (P := fun e => e.toNat < b.size ∧ i.toNat + 1 ≤ e.toNat ∧ ∃ s, scanString b i = .ok s (e + 1))
      J2 J2.hc.2.2.2 J2.pi (fun s hb hc h1 h2 h3 => ssFun_sound2 s A b hp hb i hi hc.2.2.1 h1 h2 h3) ?_
    rintro e u3 ⟨hel, hie, str, hs⟩ J3
    have he1 : (e + 1).toNat = e.toNat + 1 := ConLeche.Frontend.usizeStep b e ((hp.lt_iff e).mpr hel)
    refine retP_pos (posE_succ J3.le he1) ⟨_, rfl, ?_, by omega, by omega⟩
    have hiu := (hp.lt_iff i).mpr hil
    rw [skipValue, dite_eq_left hiu]
    rw [byteAt, dite_eq_left hiu] at h34
    simp only [h34, hs]; rfl
  · refine js_ite hp J2 lc 123 (by decide) (by decide) (fun hil hi1 h123 => ?_) (fun _ => retP_hang _ _)
    have hiu := (hp.lt_iff i).mpr hil
    have hv : skipValue b i = skipObjectRest b (i + 1) := by
      rw [skipValue, dite_eq_left hiu]
      rw [byteAt, dite_eq_left hiu] at h123
      simp only [h123]; rfl
    refine js_ws hp J2 (posE_succ J2.li hi1) (by omega) (fun j u3 hj hij hjl J3 => ?_)
    refine js_byte hp J3 J3.pe (fun u4 J4 lc4 => ?_)
    refine js_ite hp J4 lc4 125 (by decide) (by decide) (fun hjl' hj1 h125 => ?_) (fun n125 => ?_)
    · refine retP_pos (posE_succ J4.le hj1) ⟨_, rfl, ?_, by omega, by omega⟩
      rw [hv, skipObjectRest, hj]; simp only [h125]; rfl
    · refine js_call (P := JmP b j) J4 J4.hc.1.2 J4.pe (ih j (by omega) hjl) ?_
      rintro r u5 ⟨hr, hjr, hrl⟩ J5
      refine retP_pos J5.pe ⟨_, rfl, ?_, by omega, hrl⟩
      rw [hv, skipObjectRest, hj]
      have : (byteAt b j == 125) = false := beq_eq_false_iff_ne.mpr n125
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [dite_eq_left (USize.le_iff_toNat_le.mpr hij)]; exact hr

theorem jm_step (A : BitVec 64) (b : ByteArray) (hp : Plat b) (i : USize) (hi : i.toNat ≤ b.size)
    (ihv : ∀ j : USize, i.toNat ≤ j.toNat → j.toNat ≤ b.size → JFn (σ := σ) A b j jvFun (JvP b j))
    (ihm : ∀ j : USize, i.toNat < j.toNat → j.toNat ≤ b.size → JFn (σ := σ) A b j jmFun (JmP b j)) :
    JFn (σ := σ) A b i jmFun (JmP b i) := by
  intro s hb hc h1 h2 h3
  unfold jmFun
  refine js_start hb hc h1 h2 h3 (fun u1 J1 => js_byte hp J1 J1.pi (fun u2 J2 lc => ?_))
  refine js_ite hp J2 lc 34 (by decide) (by decide) (fun hil hi1 h34 => ?_) (fun _ => retP_hang _ _)
  have hiu := (hp.lt_iff i).mpr hil
  refine js_call (P := JvP b i) J2 J2.hc.1.1 J2.pi (ihv i (Nat.le_refl _) hi) ?_
  rintro e u3 ⟨he, hie, hel⟩ J3
  -- the key's string
  obtain ⟨str, hs⟩ : ∃ str, scanString b i = .ok str e := by
    have h34' := h34
    rw [byteAt, dite_eq_left hiu] at h34'
    rw [skipValue, dite_eq_left hiu] at he
    simp only [h34'] at he
    cases hs : scanString b i with
    | ok s p => rw [hs] at he; exact ⟨s, by rw [← he]; rfl⟩
    | err er => rw [hs] at he; have : (0 : USize) = e := he; rw [← this] at hie; simp at hie
  refine js_ws hp J3 J3.pe hel (fun j u4 hj hej hjl J4 => js_byte hp J4 J4.pe (fun u5 J5 lc5 => ?_))
  refine js_ite hp J5 lc5 58 (by decide) (by decide) (fun hjl' hj1 h58 => ?_) (fun _ => retP_hang _ _)
  refine js_ws hp J5 (posE_succ J5.le hj1) (by omega) (fun k u6 hk hjk hkl J6 => ?_)
  refine js_call (P := JvP b k) J6 J6.hc.1.1 J6.pe (ihv k (by omega) hkl) ?_
  rintro e2 u7 ⟨he2, hke, hel2⟩ J7
  have hm : skipMembers b i = skipAfterMember b e2 := by
    rw [skipMembers]
    simp only [h34, hs, hj, h58, hk]
    rw [show ((UInt8.ofNat 34) != 34) = false from rfl, show ((UInt8.ofNat 58) != 58) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left ⟨USize.lt_iff_toNat_lt.mpr (by omega), hiu⟩, he2]
    simp only [usz_ne0 hke, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left ⟨USize.lt_iff_toNat_lt.mpr (by omega), hiu⟩]
  refine js_ws hp J7 J7.pe hel2 (fun j2 u8 hj2 hej2 hjl2 J8 => js_byte hp J8 J8.pe (fun u9 J9 lc9 => ?_))
  refine js_ite hp J9 lc9 125 (by decide) (by decide) (fun hjl2' hj21 h125 => ?_) (fun n125 => ?_)
  · refine retP_pos (posE_succ J9.le hj21) ⟨_, rfl, ?_, by omega, by omega⟩
    rw [hm, skipAfterMember, hj2]; simp only [h125]; rfl
  · refine js_ite hp J9 lc9 44 (by decide) (by decide) (fun hjl2' hj21 h44 => ?_) (fun _ => retP_hang _ _)
    have he2u : e2 < b.usize := (hp.lt_iff e2).mpr (by omega)
    refine js_ws hp J9 (posE_succ J9.le hj21) (by omega) (fun k2 u10 hk2 hjk2 hkl2 J10 => ?_)
    refine js_call (P := JmP b k2) J10 J10.hc.1.2 J10.pe (ihm k2 (by omega) hkl2) ?_
    rintro r u11 ⟨hr, hkr, hrl⟩ J11
    refine retP_pos J11.pe ⟨_, rfl, ?_, by omega, hrl⟩
    rw [hm, skipAfterMember, hj2]; simp only [h44, hk2]
    rw [show ((UInt8.ofNat 44) == 44) = true from rfl]
    simp only [↓reduceIte]
    rw [dite_eq_left ⟨USize.lt_iff_toNat_lt.mpr (by omega), he2u⟩]; exact hr

theorem j_all (A : BitVec 64) (b : ByteArray) (hp : Plat b) :
    ∀ m (i : USize), i.toNat ≤ b.size → b.size - i.toNat ≤ m →
      JFn (σ := σ) A b i jvFun (JvP b i) ∧ JFn (σ := σ) A b i jmFun (JmP b i) := by
  intro m
  induction m with
  | zero =>
    intro i hi hm
    have hv := jv_step (σ := σ) A b hp i hi (fun j h1 h2 => absurd h1 (by omega))
    refine ⟨hv, jm_step A b hp i hi (fun j h1 h2 => ?_) (fun j h1 h2 => absurd h1 (by omega))⟩
    have : j = i := USize.toNat_inj.mp (by omega)
    rw [this]; exact hv
  | succ m ih =>
    intro i hi hm
    have hv := jv_step (σ := σ) A b hp i hi (fun j h1 h2 => (ih j h2 (by omega)).2)
    refine ⟨hv, jm_step A b hp i hi (fun j h1 h2 => ?_) (fun j h1 h2 => (ih j h2 (by omega)).2)⟩
    by_cases hij : i.toNat < j.toNat
    · exact (ih j h2 (by omega)).1
    · have : j = i := USize.toNat_inj.mp (by omega)
      rw [this]; exact hv

/-! ## The header record's value (`metaHdr`) -/

/-- `metaHdr(b, n, v)`: the end of the header's `{`-object at `v`; anything else is rejected. -/
def hdrFun : ProgHOL 64 :=
  .dec sC .one (.const 0) (.dec sE2 .one (.const 0)
    (.seq (bAt sC (vv sI))
      (.ite (cIs 123)
        (.seq (callTo sE2 fBraced [vv sB, vv sN, vv sI]) (.return (vv sE2)))
        hang)))

theorem metaHdr_ok {b : ByteArray} {v e : USize} {r : LinePayload} (h : metaHdr b v = .ok r e) :
    r = .header := by
  unfold metaHdr at h
  split at h
  · simp at h
  · simp only at h; split at h
    · simp at h
    · simp only [ScanRes.ok.injEq] at h; exact h.1.symm

/-- **The header's value scanner is sound for con-leche's** (the `kMeta` branch). -/
theorem hdrEnd_sound (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (hc : JCode t) (v : USize)
    (hv : v.toNat ≤ b.size)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 v.toNat)))) :
    RetP t hdrFun (fun w => ∃ (j : USize), w = BitVec.ofNat 64 j.toNat ∧ j.toNat ≤ b.size + 64 ∧
      ∃ r, metaHdr b v = .ok r j) := by
  unfold hdrFun
  refine js_start hb hc lb ln li (fun u1 J1 => js_byte hp J1 J1.pi (fun u2 J2 lc => ?_))
  refine js_ite hp J2 lc 123 (by decide) (by decide) (fun hil hi1 h123 => ?_) (fun _ => retP_hang _ _)
  refine js_call (P := JvP b v) J2 J2.hc.1.1 J2.pi (j_all A b hp _ v hv (Nat.le_refl _)).1 ?_
  rintro e u3 ⟨he, hie, hel⟩ J3
  refine retP_pos J3.pe ⟨_, rfl, by omega, .header, ?_⟩
  rw [metaHdr, h123, he, show ((UInt8.ofNat 123) != 123) = false from rfl]
  simp only [usz_ne0 hie, Bool.false_eq_true, ↓reduceIte]

end

end ConPanqueque.Scan
