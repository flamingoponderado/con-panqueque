import ConPanqueque.Scan.EscLoop
import ConPanqueque.Scan.KeyFun
import ConPanqueque.Scan.FastAppL

/-! # Matching a literal a word at a time, and reading a number in one pass

`litW cs` compares the literal `cs` at `j` eight bytes at a time: one bounds check for the whole
literal, then each chunk is put together from two aligned word loads (`chunkE`) and compared with a
constant.  The second load of a chunk before the last is the next word, which holds the next chunk's first byte;
the last chunk's is the word of the literal's last byte (which may be the first word again: the bits it then adds
are masked off).  So every load is of a word that holds a byte of the literal, hence of the buffer, and nothing past
the buffer's end is read.  `litW_run` gives it `genLit`'s specification.

`numW x` reads the digit run at `j` into `x`, its end into `fq` and its first byte into `y`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan.FW
open ConPanqueque.Scan ConPanqueque.Scan.FA

/-! ## Words and bytes -/

/-- The little-endian value of a byte list. -/
def leN : List UInt8 → Nat
  | [] => 0
  | c :: cs => c.toNat + 256 * leN cs

theorem leN_lt : ∀ cs : List UInt8, leN cs < 256 ^ cs.length
  | [] => by simp [leN]
  | c :: cs => by
    have h1 := leN_lt cs; have h2 := UInt8.toNat_lt c
    simp only [leN, List.length_cons, Nat.pow_succ]; omega

/-- A number's low bytes are `cs` when its remainder is `cs`'s value. -/
theorem leN_iff : ∀ (cs : List UInt8) (N : Nat),
    N % 256 ^ cs.length = leN cs ↔ ∀ m (h : m < cs.length), N / 256 ^ m % 256 = cs[m].toNat
  | [], N => by simp [leN, Nat.mod_one]
  | c :: cs, N => by
    have ih := leN_iff cs (N / 256)
    have hc := UInt8.toNat_lt c
    have e : N % 256 ^ (cs.length + 1) = N % 256 + 256 * (N / 256 % 256 ^ cs.length) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    simp only [List.length_cons, leN, e]
    constructor
    · intro h m hm
      have h0 : N % 256 = c.toNat := by omega
      have h1 : N / 256 % 256 ^ cs.length = leN cs := by omega
      cases m with
      | zero => simpa using h0
      | succ m =>
        have := ih.mp h1 m (by omega)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
        simpa using this
    · intro h
      have h0 : N % 256 = c.toNat := by simpa using h 0 (by omega)
      have h1 : N / 256 % 256 ^ cs.length = leN cs := ih.mpr (fun m hm => by
        have := h (m + 1) (by omega)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']; simpa using this)
      omega

/-- The eight bytes at byte `s` of `w0`, running on into `w1`. -/
def chunk (w0 w1 : BitVec 64) (s : Nat) : BitVec 64 := (w0 >>> (8 * s)) ||| ((w1 <<< (1 : Nat)) <<< (63 - 8 * s))

theorem chunk_toNat (w0 w1 : BitVec 64) (s : Nat) (hs : s < 8) :
    (chunk w0 w1 s).toNat = 2 ^ (64 - 8 * s) * (w1.toNat % 2 ^ (8 * s)) + w0.toNat / 2 ^ (8 * s) := by
  have h1 : ((w1 <<< (1 : Nat)) <<< (63 - 8 * s)).toNat = 2 ^ (64 - 8 * s) * (w1.toNat % 2 ^ (8 * s)) := by
    rw [← BitVec.shiftLeft_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 1 + (63 - 8 * s) = 64 - 8 * s by omega,
      Nat.mul_comm, show 2 ^ 64 = 2 ^ (64 - 8 * s) * 2 ^ (8 * s) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_mod_mul_left]
  have h2 : w0.toNat / 2 ^ (8 * s) < 2 ^ (64 - 8 * s) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show 8 * s + (64 - 8 * s) = 64 by omega]; exact w0.isLt
  unfold chunk
  rw [BitVec.toNat_or, h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt h2]

theorem byte_chunk (w0 w1 : BitVec 64) (s m : Nat) (hs : s < 8) (hm : m < 8) :
    (chunk w0 w1 s).toNat / 256 ^ m % 256 = if s + m < 8 then byteW w0 (s + m) else byteW w1 (s + m - 8) := by
  rw [chunk_toNat w0 w1 s hs]
  have h0 := w0.isLt; have h1 := w1.isLt
  unfold byteW
  generalize w0.toNat = x at *
  generalize w1.toNat = y at *
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  all_goals simp <;> omega

theorem litsL_iff {bs : List UInt8} {j : Nat} : ∀ (cs : List UInt8) (k : Nat),
    litsL bs j cs k = true ↔ ∀ m (h : m < cs.length), byteL bs (j + k + m) = cs[m]
  | [], k => by simp [litsL]
  | c :: cs, k => by
    simp only [litsL, Bool.and_eq_true, beq_iff_eq, litsL_iff cs (k + 1), List.length_cons]
    constructor
    · rintro ⟨h0, h1⟩ m hm
      cases m with
      | zero => simpa using h0
      | succ m => rw [show j + k + (m + 1) = j + (k + 1) + m by omega]; simpa using h1 m (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun m hm => ?_⟩
      have := h (m + 1) (by omega)
      rw [show j + (k + 1) + m = j + k + (m + 1) by omega]; simpa using this

theorem litsL_split {bs : List UInt8} {j : Nat} : ∀ (n : Nat) (cs : List UInt8) (k : Nat), n ≤ cs.length →
    litsL bs j cs k = (litsL bs j (cs.take n) k && litsL bs j (cs.drop n) (k + n))
  | 0, cs, k, _ => by simp [litsL]
  | n + 1, [], k, h => by simp at h
  | n + 1, c :: cs, k, h => by
    simp only [List.take_succ_cons, List.drop_succ_cons, litsL, Bool.and_assoc]
    rw [litsL_split n cs (k + 1) (by simpa using h), show k + 1 + n = k + (n + 1) by omega]

/-- Past the end no literal of nonzero bytes matches. -/
theorem litsL_past {bs : List UInt8} {j : Nat} {cs : List UInt8} (hne : cs ≠ []) (hnz : ∀ c ∈ cs, c ≠ 0)
    (h : ¬ j + (cs.length - 1) < bs.length) : litsL bs j cs 0 = false := by
  have hl : 0 < cs.length := List.length_pos_iff.mpr hne
  cases e : litsL bs j cs 0 with
  | false => rfl
  | true =>
    have := (litsL_iff cs 0).mp e (cs.length - 1) (by omega)
    have hlt := byteL_lt this (hnz _ (List.getElem_mem _))
    omega

/-! ## The program -/

def sAp := ofString "ap"
def sSh := ofString "sh"
def sSk := ofString "sk"
def sW0 := ofString "w0"
def sW1 := ofString "w1"
def sCc := ofString "cc"
def sFq := ofString "fq"

/-- The address of the word holding the byte at `e`. -/
def alignE (e : ExpHOL 64) : ExpHOL 64 := .shift .lsl (.shift .lsr e (.const 3)) (.const 3)

def chunkE : ExpHOL 64 :=
  .op .or [.shift .lsr (vv sW0) (vv sSh), .shift .lsl (.shift .lsl (vv sW1) (.const 1)) (vv sSk)]

/-- The chunk's low `r` bytes are `cs`. -/
def chunkEq (cs : List UInt8) : ExpHOL 64 :=
  .cmp .equal (if cs.length < 8 then .op .and [chunkE, .const (BitVec.ofNat 64 (2 ^ (8 * cs.length) - 1))] else chunkE)
    (.const (BitVec.ofNat 64 (leN cs)))

/-- Compare `cs` at `j + k`, a chunk at a time; `w0` holds the word of the byte at `j + k`. -/
def litCh : Nat → List UInt8 → Nat → ProgHOL 64
  | 0, _, _ => .assign .local sOk (.const 0)
  | f + 1, cs, k =>
    if cs.length ≤ 8 then
      .seq (.assign .local sW1 (.load .one (alignE (.op .add [vv sB, posE (k + cs.length - 1)]))))
        (.ite (chunkEq cs) .skip (.assign .local sOk (.const 0)))
    else
      .seq (.assign .local sW1 (.load .one (.op .add [vv sAp, .const (BitVec.ofNat 64 (k + 8))])))
        (.ite (chunkEq (cs.take 8)) (.seq (.assign .local sW0 (vv sW1)) (litCh f (cs.drop 8) (k + 8)))
          (.assign .local sOk (.const 0)))

/-- `ok := 0` unless the literal `cs` is at `j`.  (A literal with a zero byte would match past the end, where bytes
read as `0`; there are none, and `genLit` would take care of one.) -/
def litW (cs : List UInt8) : ProgHOL 64 :=
  if cs ≠ [] ∧ cs.all (· != 0) = true then
    .ite (.cmp .lower (posE (cs.length - 1)) (vv sN))
      (.dec sAp .one (.op .add [vv sB, vv sJ])
        (.dec sSh .one (.shift .lsl (.op .and [vv sAp, .const 7]) (.const 3))
          (.dec sSk .one (.op .sub [.const 63, vv sSh])
            (.seq (.assign .local sAp (alignE (vv sAp)))
              (.dec sW0 .one (.load .one (vv sAp))
                (.dec sW1 .one (.const 0) (litCh cs.length cs 0)))))))
      (.assign .local sOk (.const 0))
  else genLit cs 0

/-- One digit: `x := 10 * x + cc`, the next byte's digit value into `cc` (`10` at the end of the buffer). -/
def numBody (x : MlS) : ProgHOL 64 :=
  .seq (.assign .local x (.op .add [.panop .mul [vv x, .const 10], vv sCc]))
    (.seq (.assign .local sFq (.op .add [vv sFq, .const 1]))
      (.ite (.cmp .lower (vv sFq) (vv sN))
        (.assign .local sCc (.op .sub [byteE (.op .add [vv sB, vv sFq]), .const 48]))
        (.assign .local sCc (.const 10))))

/-- The digit run at `j`: its first byte in `y`, its value in `x`, its end in `fq`. -/
def numW (x : MlS) : ProgHOL 64 :=
  .seq (bAt sY (vv sJ)) (.seq (.assign .local sFq (vv sJ)) (.seq (.assign .local x (.const 0))
    (.dec sCc .one (.op .sub [vv sY, .const 48]) (.while (.cmp .lower (vv sCc) (.const 10)) (numBody x)))))

/-! ## Frames -/

section
variable {σ : Type}

/-- `u'` is `u` with at most the locals `S` changed. -/
def Fr (S : List MlS) (u u' : PanSemStateFiniteExact 64 σ) : Prop :=
  u'.memory = u.memory ∧ u'.memaddrs = u.memaddrs ∧ u'.code = u.code ∧ u'.globals = u.globals ∧ u'.be = u.be ∧
    ∀ y, y ∉ S → u'.locals.lookup y = u.locals.lookup y

theorem Fr.refl (S : List MlS) (u : PanSemStateFiniteExact 64 σ) : Fr S u u := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Fr.trans {S : List MlS} {u v w : PanSemStateFiniteExact 64 σ} (h : Fr S u v) (h' : Fr S v w) : Fr S u w := by
  obtain ⟨a, b, c, d, e, f⟩ := h; obtain ⟨a', b', c', d', e', f'⟩ := h'
  exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, fun y hy => (f' y hy).trans (f y hy)⟩

theorem Fr.mono {S S' : List MlS} {u v : PanSemStateFiniteExact 64 σ} (h : Fr S u v) (hs : ∀ y, y ∈ S → y ∈ S') :
    Fr S' u v := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨a, b, c, d, e, fun y hy => f y (fun h => hy (hs y h))⟩

theorem fr_set {S : List MlS} (u : PanSemStateFiniteExact 64 σ) (x : MlS) (w : BitVec 64) (hx : x ∈ S) :
    Fr S u (setVarHOLFinite x (.val (.word w)) u) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ hy => lookup_setVar_other _ _ (fun e => hy (e ▸ hx))⟩

/-- A run that ends normally, changing at most the locals `S`, with the locals `Qs` at the given words. -/
def Runs (u : PanSemStateFiniteExact 64 σ) (p : ProgHOL 64) (S : List MlS) (Qs : List (MlS × BitVec 64)) : Prop :=
  ∃ u', evaluateHOLFiniteState u p = (none, u') ∧ Fr S u u' ∧
    ∀ q ∈ Qs, u'.locals.lookup q.1 = some (.val (.word q.2))

/-- A declaration around a run: the declared local is restored. -/
theorem runs_dec {u : PanSemStateFiniteExact 64 σ} {x : MlS} {e : ExpHOL 64} {v : BitVec 64} {body : ProgHOL 64}
    {S : List MlS} {Qs : List (MlS × BitVec 64)}
    (he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e = some (.val (.word v)))
    (hx : ∀ q ∈ Qs, q.1 ≠ x) (h : Runs (setVarHOLFinite x (.val (.word v)) u) body (x :: S) Qs) :
    Runs u (.dec x .one e body) S Qs := by
  obtain ⟨u', hr, ⟨m, d, c, g, b, l⟩, hq⟩ := h
  refine ⟨{ u' with locals := HolFiniteMapExact.resVarEq u'.locals (x, u.locals.lookup x) },
    by rw [dec_word_eq u x e v body he, hr], ⟨m, d, c, g, b, fun y hy => ?_⟩, fun q hq' => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; exact lookup_resVar_same _ _ _
    · show (HolFiniteMapExact.resVarEq u'.locals (x, u.locals.lookup x)).lookup y = _
      rw [lookup_resVar_other _ _ _ _ hyx, l y (by simp [hyx, hy]), lookup_setVar_other _ _ hyx]
  · show (HolFiniteMapExact.resVarEq u'.locals (x, u.locals.lookup x)).lookup q.1 = _
    rw [lookup_resVar_other _ _ _ _ (hx q hq')]; exact hq q hq'

theorem runs_seq {u u1 : PanSemStateFiniteExact 64 σ} {p q : ProgHOL 64} {S : List MlS} {Qs : List (MlS × BitVec 64)}
    (h : evaluateHOLFiniteState u p = (none, u1)) (hf : Fr S u u1) (hq : Runs u1 q S Qs) : Runs u (.seq p q) S Qs := by
  obtain ⟨u', hr, hf', hQ⟩ := hq
  exact ⟨u', by rw [seq_normal _ h, hr], hf.trans hf', hQ⟩

/-! ## The literal -/

theorem alignE_eval (u : PanSemStateFiniteExact 64 σ) (e : ExpHOL 64) (A : BitVec 64) (p : Nat) (hA : A.toNat % 8 = 0)
    (hp : A.toNat + p < 2 ^ 64)
    (he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e =
      some (.val (.word (A + BitVec.ofNat 64 p)))) :
    @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (alignE e) =
      some (.val (.word (A + BitVec.ofNat 64 (8 * (p / 8))))) := by
  have hadr := evb_shl u _ _ _ _ (evb_shr u _ _ _ _ he (evb_const u 3) (by decide)) (evb_const u 3) (by decide)
  simp only [show (3 : BitVec 64).toNat = 3 from rfl] at hadr
  unfold alignE; rw [hadr]
  have h1 : A + BitVec.ofNat 64 p = BitVec.ofNat 64 (A.toNat + p) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [h1, shr3shl3 _ hp]; congr 3
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- The word that holds byte `p` of the buffer. -/
theorem word_at {u : PanSemStateFiniteExact 64 σ} {A : BitVec 64} {bs : List UInt8} (hb : BytesAt u A bs) (p : Nat)
    (hp : p < bs.length) : ∃ w, u.memory (A + BitVec.ofNat 64 (8 * (p / 8))) = .word w ∧
      u.memaddrs (A + BitVec.ofNat 64 (8 * (p / 8))) ∧
      ∀ i, i / 8 = p / 8 → i < bs.length → byteW w (i % 8) = (byteL bs i).toNat := by
  obtain ⟨w, hm, hd, _⟩ := hb.2.2.2 p hp
  refine ⟨w, hm, hd, fun i hi hl => ?_⟩
  obtain ⟨w', hm', _, hb'⟩ := hb.2.2.2 i hl
  rw [hi, hm] at hm'; cases hm'
  rw [hb']; simp [byteL, List.getElem?_eq_getElem hl]

theorem eval_orW (u : PanSemStateFiniteExact 64 σ) (e1 e2 : ExpHOL 64) (v1 v2 : BitVec 64)
    (h1 : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e1 = some (.val (.word v1)))
    (h2 : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e2 = some (.val (.word v2))) :
    @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (.op .or [e1, e2]) =
      some (.val (.word (v1 ||| v2))) := by
  rw [evalHOLExact]; simp [evalListHOLExact, h1, h2, wordOpHOL, wordOp, valueIsWord, valueWord]
  show v1 ||| (v2 ||| 0#64) = _; rw [BitVec.or_zero]

theorem chunkEq_eval (u : PanSemStateFiniteExact 64 σ) (w0 w1 : BitVec 64) (s : Nat) (hs : s < 8) (cs : List UInt8)
    (hc : cs.length ≤ 8)
    (l0 : u.locals.lookup sW0 = some (.val (.word w0))) (l1 : u.locals.lookup sW1 = some (.val (.word w1)))
    (lh : u.locals.lookup sSh = some (.val (.word (BitVec.ofNat 64 (8 * s)))))
    (lk : u.locals.lookup sSk = some (.val (.word (BitVec.ofNat 64 (63 - 8 * s))))) :
    @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (chunkEq cs) =
      some (.val (.word (bw (∀ m (h : m < cs.length),
        (if s + m < 8 then byteW w0 (s + m) else byteW w1 (s + m - 8)) = cs[m].toNat)))) := by
  have n1 : (BitVec.ofNat 64 (8 * s)).toNat = 8 * s := by simp; omega
  have n2 : (BitVec.ofNat 64 (63 - 8 * s)).toNat = 63 - 8 * s := by simp; omega
  have hE : EVN u chunkE (chunk w0 w1 s).toNat := by
    refine ⟨?_, (chunk w0 w1 s).isLt⟩
    unfold chunkE
    rw [eval_orW u _ _ _ _ (eval_shrV u _ _ _ _ (eval_vv u sW0 _ l0) (eval_vv u sSh _ lh) (by omega))
      (eval_shlV u _ _ _ _ (eval_shl u _ 1 _ (eval_vv u sW1 _ l1) (by decide)) (eval_vv u sSk _ lk) (by omega)), n1, n2, show (1 : BitVec 64).toNat = 1 from rfl]
    unfold chunk; congr 3; exact (BitVec.ofNat_toNat 64 _ ▸ BitVec.setWidth_eq _).symm
  have hp8 : (256 : Nat) ^ cs.length = 2 ^ (8 * cs.length) := by rw [Nat.pow_mul]
  have hle := leN_lt cs
  have hle2 : 2 ^ (8 * cs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hE2 : EVN u (if cs.length < 8 then .op .and [chunkE, .const (BitVec.ofNat 64 (2 ^ (8 * cs.length) - 1))] else chunkE)
      ((chunk w0 w1 s).toNat % 256 ^ cs.length) := by
    rw [hp8]
    split
    · exact evn_and u (8 * cs.length) (by omega) hE
    · rw [show cs.length = 8 by omega, Nat.mod_eq_of_lt (chunk w0 w1 s).isLt]; exact hE
  unfold chunkEq
  rw [ev_eqE u _ _ _ _ hE2 (evn_const u (leN cs) (by omega))]
  congr 3
  apply bw_congr
  rw [leN_iff]
  exact forall_congr' fun m => forall_congr' fun h => by rw [byte_chunk w0 w1 s m hs (by omega)]

/-- What `litCh` starts from at offset `k`. -/
structure LI (u : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j k : Nat) : Prop where
  buf : BytesAt u A bs
  lb : u.locals.lookup sB = some (.val (.word A))
  lj : u.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j)))
  lo : u.locals.lookup sOk = some (.val (.word 1))
  la : u.locals.lookup sAp = some (.val (.word (A + BitVec.ofNat 64 (8 * (j / 8)))))
  lh : u.locals.lookup sSh = some (.val (.word (BitVec.ofNat 64 (8 * (j % 8)))))
  lk : u.locals.lookup sSk = some (.val (.word (BitVec.ofNat 64 (63 - 8 * (j % 8)))))
  l0 : ∃ w, u.locals.lookup sW0 = some (.val (.word w)) ∧
    ∀ i, i / 8 = (j + k) / 8 → i < bs.length → byteW w (i % 8) = (byteL bs i).toNat
  l1 : ∃ w, u.locals.lookup sW1 = some (.val (.word w))

/-- The chunk comparison decides the match of `cs` at `j + k`. -/
theorem chunk_lits {bs : List UInt8} {j k : Nat} {w0 w1 : BitVec 64} (hk : k % 8 = 0) (cs : List UInt8) (hc : cs.length ≤ 8)
    (hin : j + k + cs.length ≤ bs.length)
    (h0 : ∀ i, i / 8 = (j + k) / 8 → i < bs.length → byteW w0 (i % 8) = (byteL bs i).toNat)
    (h1 : ∀ i, (j + k) / 8 < i / 8 → i < j + k + cs.length → byteW w1 (i % 8) = (byteL bs i).toNat) :
    (∀ m (h : m < cs.length), (if j % 8 + m < 8 then byteW w0 (j % 8 + m) else byteW w1 (j % 8 + m - 8)) = cs[m].toNat) ↔
      litsL bs j cs k = true := by
  rw [litsL_iff]
  refine forall_congr' fun m => forall_congr' fun h => ?_
  rw [← UInt8.toNat_inj]
  by_cases hm : j % 8 + m < 8
  · rw [ite_eq_left hm, ← h0 (j + k + m) (by omega) (by omega), show (j + k + m) % 8 = j % 8 + m by omega]
  · rw [ite_eq_right hm, ← h1 (j + k + m) (by omega) (by omega), show (j + k + m) % 8 = j % 8 + m - 8 by omega]

theorem litCh_run {A : BitVec 64} {bs : List UInt8} {j : Nat} : ∀ (f : Nat) (cs : List UInt8) (k : Nat)
    (u : PanSemStateFiniteExact 64 σ), LI u A bs j k → cs.length ≤ f → 0 < cs.length → k % 8 = 0 →
    j + k + cs.length ≤ bs.length →
    Runs u (litCh f cs k) [sW0, sW1, sOk] [(sOk, bw (litsL bs j cs k = true))]
  | 0, cs, k, u, _, hf, hp, _, _ => by omega
  | f + 1, cs, k, u, hu, hf, hp, hk, hin => by
    obtain ⟨hb, lb, lj, lo, la, lh, lk', ⟨w0, l0, h0⟩, ⟨w1', l1'⟩⟩ := id hu
    have hA := hb.2.1; have hL := hb.2.2.1
    -- `ok := 0`
    have fail : ∀ v : PanSemStateFiniteExact 64 σ, v.locals.lookup sOk = some (.val (.word 1)) →
        Runs v (.assign .local sOk (.const 0)) [sW0, sW1, sOk] [(sOk, 0)] := fun v hv =>
      ⟨_, ConsLoop.assign_local v sOk (.const 0) 0 1 (by simp [evalHOLExact]) hv, fr_set v sOk 0 (by simp), by
        simp only [List.mem_singleton]; rintro q rfl; exact lookup_setVar_same _ _ _⟩
    unfold litCh
    by_cases h8 : cs.length ≤ 8
    · rw [ite_eq_left h8]
      obtain ⟨w1, hm1, hd1, hw1⟩ := word_at hb (j + (k + cs.length - 1)) (by omega)
      have hpos : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
          (.op .add [vv sB, posE (k + cs.length - 1)]) =
          some (.val (.word (A + BitVec.ofNat 64 (j + (k + cs.length - 1))))) := by
        unfold posE
        rw [eval_add2 u _ _ _ _ (eval_vv u sB _ lb) (eval_add2 u _ _ _ _ (eval_vv u sJ _ lj) (eval_const u _)),
          BitVec.ofNat_add]
      have hload := eval_load_word u _ _ (alignE_eval u _ A _ hA (by omega) hpos) hd1
      rw [hm1] at hload
      refine runs_seq (ConsLoop.assign_local u sW1 _ w1 w1' hload l1') (fr_set u sW1 w1 (by simp)) ?_
      have hE := chunkEq_eval (setVarHOLFinite sW1 (.val (.word w1)) u) w0 w1 (j % 8) (by omega) cs h8
        (by lk; exact l0) (by lk) (by lk; exact lh) (by lk; exact lk')
      have hiff := chunk_lits (w1 := w1) hk cs h8 hin h0 (fun i h1 h2 => hw1 i (by omega) (by omega))
      rw [bw_congr hiff] at hE
      unfold Runs
      rw [ite_word _ _ _ _ _ hE]
      cases hl : litsL bs j cs k
      · simp only [bw, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        exact fail _ (by lk; exact lo)
      · simp only [bw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        exact ⟨_, skip_eval _, Fr.refl _ _, by simp only [List.mem_singleton]; rintro q rfl; lk; exact lo⟩
    · rw [ite_eq_right h8]
      obtain ⟨w1, hm1, hd1, hw1⟩ := word_at hb (j + (k + 8)) (by omega)
      have hadr : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
          (.op .add [vv sAp, .const (BitVec.ofNat 64 (k + 8))]) =
          some (.val (.word (A + BitVec.ofNat 64 (8 * ((j + (k + 8)) / 8))))) := by
        rw [eval_add2 u _ _ _ _ (eval_vv u sAp _ la) (eval_const u _), BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 * (j / 8) + (k + 8) = 8 * ((j + (k + 8)) / 8) by omega]
      have hload := eval_load_word u _ _ hadr hd1
      rw [hm1] at hload
      refine runs_seq (ConsLoop.assign_local u sW1 _ w1 w1' hload l1') (fr_set u sW1 w1 (by simp)) ?_
      let v := setVarHOLFinite sW1 (.val (.word w1)) u
      have ht : (cs.take 8).length = 8 := by simp; omega
      have hE := chunkEq_eval v w0 w1 (j % 8) (by omega) (cs.take 8) (by omega)
        (by lk [v]; exact l0) (by lk [v]) (by lk [v]; exact lh) (by lk [v]; exact lk')
      have hiff := chunk_lits (w1 := w1) hk (cs.take 8) (by omega) (by omega) h0
        (fun i h1 h2 => hw1 i (by omega) (by omega))
      rw [bw_congr hiff] at hE
      unfold Runs
      rw [ite_word _ _ _ _ _ hE, litsL_split 8 cs k (by omega)]
      cases hl : litsL bs j (cs.take 8) k
      · simp only [bw, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, Bool.false_and]
        exact fail v (by lk [v]; exact lo)
      · simp only [bw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true, Bool.true_and]
        have l0v : v.locals.lookup sW0 = some (.val (.word w0)) := by lk [v]; exact l0
        refine runs_seq (ConsLoop.assign_local v sW0 (vv sW1) w1 w0 (eval_vv v sW1 _ (by lk [v])) l0v)
          (fr_set v sW0 w1 (by simp)) ?_
        exact litCh_run f (cs.drop 8) (k + 8) _
          ⟨bytesAt_congr hb rfl rfl rfl, by lk [v]; exact lb, by lk [v]; exact lj, by lk [v]; exact lo, by lk [v]; exact la,
            by lk [v]; exact lh, by lk [v]; exact lk',
            ⟨w1, by lk, fun i h1 h2 => hw1 i (by omega) h2⟩, ⟨w1, by lk [v]⟩⟩
          (by simp; omega) (by simp; omega) (by omega) (by simp; omega)

/-- **`litW` has `genLit`'s specification.** -/
theorem litW_run (u : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j : Nat) (hb : BytesAt u A bs)
    (cs : List UInt8) (hne : cs ≠ []) (hnz : cs.all (· != 0) = true) (hj : j + cs.length < 2 ^ 64)
    (lb : u.locals.lookup sB = some (.val (.word A)))
    (ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (lj : u.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j))))
    (lo : u.locals.lookup sOk = some (.val (.word 1))) :
    Runs u (litW cs) [sOk] [(sOk, bw (litsL bs j cs 0 = true))] := by
  have hA := hb.2.1; have hL := hb.2.2.1
  have hl : 0 < cs.length := List.length_pos_iff.mpr hne
  have hpos : EVN u (posE (cs.length - 1)) (j + (cs.length - 1)) :=
    evn_add u (evn_var u sJ j (by omega) lj) (evn_const u _ (by omega)) (by omega)
  unfold litW
  rw [ite_eq_left ⟨hne, hnz⟩]
  unfold Runs
  rw [ite_word u _ _ _ _ (ev_ltE u _ _ _ _ hpos (evn_var u sN bs.length (by omega) ln))]
  by_cases hin : j + (cs.length - 1) < bs.length
  · simp only [bw, hin, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have hs : A + BitVec.ofNat 64 j = BitVec.ofNat 64 (A.toNat + j) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hsh := and7shl3 (A.toNat + j) (by omega)
    rw [show (A.toNat + j) % 8 = j % 8 by omega] at hsh
    have hq : ∀ (x : MlS) (V : BitVec 64), x ≠ sOk → ∀ q ∈ [(sOk, V)], q.1 ≠ x := fun x V hx q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm hx
    -- `ap = b + j`
    refine runs_dec (v := A + BitVec.ofNat 64 j) (eval_add2 u _ _ _ _ (eval_vv u sB _ lb) (eval_vv u sJ _ lj))
      (hq _ _ (by decide)) ?_
    let u1 := setVarHOLFinite sAp (.val (.word (A + BitVec.ofNat 64 j))) u
    have la1 : u1.locals.lookup sAp = some (.val (.word (A + BitVec.ofNat 64 j))) := lookup_setVar_same _ _ _
    -- `sh`
    refine runs_dec (v := BitVec.ofNat 64 (8 * (j % 8))) (by
        rw [evb_shl u1 _ _ _ _ (evb_and_c u1 _ _ 7 (eval_vv u1 sAp _ la1)) (evb_const u1 3) (by decide), hs]
        congr 3; apply BitVec.eq_of_toNat_eq
        rw [show (3 : BitVec 64).toNat = 3 from rfl, hsh]; simp; omega) (hq _ _ (by decide)) ?_
    let u2 := setVarHOLFinite sSh (.val (.word (BitVec.ofNat 64 (8 * (j % 8))))) u1
    -- `sk`
    refine runs_dec (v := BitVec.ofNat 64 (63 - 8 * (j % 8)))
      (evn_sub u2 (evn_const u2 63 (by decide)) (evn_var u2 sSh (8 * (j % 8)) (by omega) (by lk [u2])) (by omega)).1
      (hq _ _ (by decide)) ?_
    let u3 := setVarHOLFinite sSk (.val (.word (BitVec.ofNat 64 (63 - 8 * (j % 8))))) u2
    have la3 : u3.locals.lookup sAp = some (.val (.word (A + BitVec.ofNat 64 j))) := by lk [u3, u2]; exact la1
    -- `ap` aligned
    refine runs_seq (ConsLoop.assign_local u3 sAp _ (A + BitVec.ofNat 64 (8 * (j / 8))) _
      (alignE_eval u3 _ A j hA (by omega) (eval_vv u3 sAp _ la3)) la3) (fr_set u3 sAp _ (by simp)) ?_
    let u4 := setVarHOLFinite sAp (.val (.word (A + BitVec.ofNat 64 (8 * (j / 8))))) u3
    obtain ⟨w0, hm0, hd0, hw0⟩ := word_at hb j (by omega)
    have hload := eval_load_word u4 _ _ (eval_vv u4 sAp _ (lookup_setVar_same _ _ _)) hd0
    rw [show u4.memory = u.memory from rfl, hm0] at hload
    refine runs_dec (v := w0) hload (hq _ _ (by decide)) ?_
    let u5 := setVarHOLFinite sW0 (.val (.word w0)) u4
    refine runs_dec (v := 0) (by simp [evalHOLExact]) (hq _ _ (by decide)) ?_
    let u6 := setVarHOLFinite sW1 (.val (.word 0)) u5
    obtain ⟨u', hr, hf, hQ⟩ := litCh_run (A := A) (bs := bs) (j := j) cs.length cs 0 u6
      ⟨bytesAt_congr hb rfl rfl rfl, by lk [u6, u5, u4, u3, u2, u1]; exact lb, by lk [u6, u5, u4, u3, u2, u1]; exact lj,
        by lk [u6, u5, u4, u3, u2, u1]; exact lo, by lk [u6, u5, u4], by lk [u6, u5, u4, u3, u2], by lk [u6, u5, u4, u3],
        ⟨w0, by lk [u6, u5], fun i h1 h2 => hw0 i (by omega) h2⟩, ⟨0, by lk [u6]⟩⟩
      (Nat.le_refl _) hl rfl (by omega)
    exact ⟨u', hr, hf.mono (by simp), hQ⟩
  · simp only [bw, hin, ↓reduceIte, ne_eq, not_true_eq_false,
      litsL_past hne (fun c hc => by simpa using List.all_eq_true.mp hnz c hc) hin, Bool.false_eq_true]
    exact ⟨_, ConsLoop.assign_local u sOk (.const 0) 0 1 (by simp [evalHOLExact]) lo, fr_set u sOk 0 (by simp), by
      simp only [List.mem_singleton]; rintro q rfl; exact lookup_setVar_same _ _ _⟩

/-! ## The number -/

/-- The digit value the loop tests: the byte at `p` less `48`, or `10` at the end of the buffer. -/
def ccW (bs : List UInt8) (p : Nat) : BitVec 64 :=
  if p < bs.length then BitVec.ofNat 64 (byteL bs p).toNat - 48 else 10

/-- The loop tests for a digit. -/
theorem ccW_lt (bs : List UInt8) (p : Nat) :
    (ccW bs p < 10) ↔ ∃ h : p < bs.length, isDigitN bs[p].toNat = true := by
  unfold ccW
  by_cases h : p < bs.length
  · have e : byteL bs p = bs[p] := by simp [byteL, List.getElem?_eq_getElem h]
    have hc := UInt8.toNat_lt bs[p]
    simp only [h, ↓reduceIte, exists_true_left, e, isDigitN, Bool.and_eq_true, decide_eq_true_eq, BitVec.lt_def,
      BitVec.toNat_sub, BitVec.toNat_ofNat, show (48 : BitVec 64).toNat = 48 from rfl, show (10 : BitVec 64).toNat = 10 from rfl]
    omega
  · simp [h]

/-- The loop's invariant at position `p` with `acc` read. -/
def NI (t : PanSemStateFiniteExact 64 σ) (x : MlS) (bs : List UInt8) (j : Nat)
    (u : PanSemStateFiniteExact 64 σ) : Prop :=
  Fr [sCc, x, sFq] t u ∧ ∃ p acc, j ≤ p ∧ p ≤ bs.length ∧ skipDigitsL bs p = skipDigitsL bs j ∧
    readL bs p (skipDigitsL bs j) acc = readL bs j (skipDigitsL bs j) 0 ∧
    u.locals.lookup sFq = some (.val (.word (BitVec.ofNat 64 p))) ∧
    u.locals.lookup x = some (.val (.word (BitVec.ofNat 64 acc))) ∧
    u.locals.lookup sCc = some (.val (.word (ccW bs p)))

theorem num_step (t : PanSemStateFiniteExact 64 σ) (x : MlS) (A : BitVec 64) (bs : List UInt8) (j p acc : Nat)
    (hb : BytesAt t A bs) (hxB : x ≠ sB ∧ x ≠ sN ∧ x ≠ sFq ∧ x ≠ sCc)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (u : PanSemStateFiniteExact 64 σ) (hf : Fr [sCc, x, sFq] t u) (hjp : j ≤ p) (hpl : p < bs.length)
    (hd : isDigitN bs[p].toNat = true)
    (hs : skipDigitsL bs p = skipDigitsL bs j)
    (hr : readL bs p (skipDigitsL bs j) acc = readL bs j (skipDigitsL bs j) 0)
    (lq : u.locals.lookup sFq = some (.val (.word (BitVec.ofNat 64 p))))
    (lx : u.locals.lookup x = some (.val (.word (BitVec.ofNat 64 acc))))
    (lc : u.locals.lookup sCc = some (.val (.word (ccW bs p)))) :
    ∃ u', evaluateHOLFiniteState u (numBody x) = (none, u') ∧ NI t x bs j u' := by
  obtain ⟨hxb, hxn, hxq, hxc⟩ := hxB
  have hL := hb.2.2.1
  have e : byteL bs p = bs[p] := by simp [byteL, List.getElem?_eq_getElem hpl]
  have hd' := hd
  simp only [isDigitN, Bool.and_eq_true, decide_eq_true_eq] at hd'
  have hcc : ccW bs p = BitVec.ofNat 64 (bs[p].toNat - 48) := by
    unfold ccW; rw [ite_eq_left hpl, e]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (48 : BitVec 64).toNat = 48 from rfl]; omega
  have hstep : skipDigitsL bs p = skipDigitsL bs (p + 1) := by
    unfold skipDigitsL; rw [skipL_step isDigitN bs p hpl, ite_eq_left hd]
  have hlt : p < skipDigitsL bs j := by
    rw [← hs, hstep]; exact skipL_ge isDigitN bs _ (p + 1) rfl
  unfold numBody
  have ev1 := eval_muladd u x (vv sCc) _ 10 _ lx (eval_vv u sCc _ lc)
  rw [hcc, show BitVec.ofNat 64 acc * 10 + BitVec.ofNat 64 (bs[p].toNat - 48) =
    BitVec.ofNat 64 (acc * 10 + (bs[p].toNat - 48)) by rw [BitVec.ofNat_add, BitVec.ofNat_mul]; rfl] at ev1
  rw [seq_normal _ (ConsLoop.assign_local u x _ _ _ ev1 lx)]
  let u1 := setVarHOLFinite x (.val (.word (BitVec.ofNat 64 (acc * 10 + (bs[p].toNat - 48))))) u
  have lq1 : u1.locals.lookup sFq = some (.val (.word (BitVec.ofNat 64 p))) := by
    show (setVarHOLFinite x _ u).locals.lookup sFq = _; rw [lookup_setVar_other _ _ (Ne.symm hxq)]; exact lq
  rw [seq_normal _ (ConsLoop.assign_local u1 sFq _ (BitVec.ofNat 64 (p + 1)) _
    (show @evalHOLExact 64 σ _ u1.toExact (fun a => Classical.propDecidable (u1.memaddrs a))
        (.op .add [vv sFq, .const 1]) = _ from
      (evn_add u1 (evn_var u1 sFq p (by omega) lq1) (evn_const u1 1 (by decide)) (by omega)).1) lq1)]
  let u2 := setVarHOLFinite sFq (.val (.word (BitVec.ofNat 64 (p + 1)))) u1
  have hf2 : Fr [sCc, x, sFq] t u2 := (hf.trans (fr_set u x _ (by simp))).trans (fr_set u1 sFq _ (by simp))
  have lq2 : u2.locals.lookup sFq = some (.val (.word (BitVec.ofNat 64 (p + 1)))) := lookup_setVar_same _ _ _
  have lx2 : u2.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (acc * 10 + (bs[p].toNat - 48))))) := by
    show (setVarHOLFinite sFq _ u1).locals.lookup x = _; rw [lookup_setVar_other _ _ hxq]; exact lookup_setVar_same _ _ _
  have lc2 : u2.locals.lookup sCc = some (.val (.word (ccW bs p))) := by
    show (setVarHOLFinite sFq _ (setVarHOLFinite x _ u)).locals.lookup sCc = _
    rw [lookup_setVar_other _ _ (by decide), lookup_setVar_other _ _ (Ne.symm hxc)]; exact lc
  have hbo : ∀ y, y = sB ∨ y = sN → u2.locals.lookup y = t.locals.lookup y := fun y hy => by
    refine hf2.2.2.2.2.2 y ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hy with rfl | rfl <;> rintro (h | h | h) <;>
      first | exact absurd h (by decide) | exact hxb h.symm | exact hxn h.symm
  have lb2 : u2.locals.lookup sB = some (.val (.word A)) := by rw [hbo _ (Or.inl rfl)]; exact lb
  have ln2 : u2.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) := by rw [hbo _ (Or.inr rfl)]; exact ln
  have hb2 : BytesAt u2 A bs := bytesAt_congr hb hf2.1 hf2.2.1 hf2.2.2.2.2.1
  -- the invariant with `cc` set
  have fin : NI t x bs j (setVarHOLFinite sCc (.val (.word (ccW bs (p + 1)))) u2) := by
    refine ⟨hf2.trans (fr_set u2 sCc _ (by simp)), p + 1, acc * 10 + (bs[p].toNat - 48), by omega, by omega,
      hstep.symm.trans hs, ?_, by rw [lookup_setVar_other _ _ (by decide)]; exact lq2,
      by rw [lookup_setVar_other _ _ hxc]; exact lx2, lookup_setVar_same _ _ _⟩
    rw [← hr, readL_step bs p _ acc hlt hpl]
  rw [ite_word u2 _ _ _ _ (ev_ltE u2 _ _ (p + 1) bs.length (evn_var u2 sFq (p + 1) (by omega) lq2)
    (evn_var u2 sN bs.length (by omega) ln2))]
  by_cases hn : p + 1 < bs.length
  · simp only [bw, hn, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have ev3 := eval_sub2 u2 _ _ _ _ (eval_byteE_bytes u2 _ A bs (p + 1) hb2 hn
      (eval_add2 u2 _ _ _ _ (eval_vv u2 sB _ lb2) (eval_vv u2 sFq _ lq2))) (eval_const u2 48)
    rw [show BitVec.ofNat 64 bs[p + 1].toNat - 48 = ccW bs (p + 1) by
      unfold ccW; rw [ite_eq_left hn]; simp [byteL, List.getElem?_eq_getElem hn]] at ev3
    exact ⟨_, ConsLoop.assign_local u2 sCc _ _ _ ev3 lc2, fin⟩
  · simp only [bw, hn, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [show ccW bs (p + 1) = 10 by unfold ccW; rw [ite_eq_right hn]] at fin
    exact ⟨_, ConsLoop.assign_local u2 sCc (.const 10) 10 _ (by simp [evalHOLExact]) lc2, fin⟩

/-- **`numW` reads the digit run**: it stops, or ends with the run's first byte in `y`, its end in `fq` and its
value (modulo `2^64`) in `x`. -/
theorem numW_run (u : PanSemStateFiniteExact 64 σ) (x : MlS) (A : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt u A bs) (hj : j ≤ bs.length)
    (hx : x ≠ sB ∧ x ≠ sN ∧ x ≠ sJ ∧ x ≠ sY ∧ x ≠ sFq ∧ x ≠ sCc)
    (lb : u.locals.lookup sB = some (.val (.word A)))
    (ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (lj : u.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j))))
    (hy : ∃ w, u.locals.lookup sY = some (.val (.word w))) (hq : ∃ w, u.locals.lookup sFq = some (.val (.word w)))
    (hw : ∃ w, u.locals.lookup x = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState u (numW x)).1 ∨
      Runs u (numW x) [sY, sFq, x] [(sY, BitVec.ofNat 64 (byteL bs j).toNat), (sFq, BitVec.ofNat 64 (skipDigitsL bs j)),
        (x, BitVec.ofNat 64 (readL bs j (skipDigitsL bs j) 0))] := by
  obtain ⟨hxb, hxn, hxj, hxy, hxq, hxc⟩ := hx
  obtain ⟨wy, ly⟩ := hy; obtain ⟨wq, lq⟩ := hq; obtain ⟨wx, lx⟩ := hw
  have hL := hb.2.2.1
  unfold numW
  have e1 := bAt_spec u A bs sY (vv sJ) j hb (by omega) wy ly lb ln (eval_vv u sJ _ lj)
  let u1 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) u
  have e2 := ConsLoop.assign_local u1 sFq (vv sJ) (BitVec.ofNat 64 j) wq (eval_vv u1 sJ _ (by lk [u1]; exact lj))
    (by lk [u1]; exact lq)
  let u2 := setVarHOLFinite sFq (.val (.word (BitVec.ofNat 64 j))) u1
  have e3 := ConsLoop.assign_local u2 x (.const 0) 0 wx (by simp [evalHOLExact]) (by
    show (setVarHOLFinite sFq _ (setVarHOLFinite sY _ u)).locals.lookup x = _
    rw [lookup_setVar_other _ _ hxq, lookup_setVar_other _ _ hxy]; exact lx)
  let u3 := setVarHOLFinite x (.val (.word 0)) u2
  have ly3 : u3.locals.lookup sY = some (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) := by
    show (setVarHOLFinite x _ u2).locals.lookup sY = _; rw [lookup_setVar_other _ _ (Ne.symm hxy)]; lk [u2, u1]
  have ev4 := eval_sub_c u3 sY _ 48 ly3
  -- the loop's start; past the end `y` is `0`, and `0 - 48` is no digit either
  let c0 : BitVec 64 := BitVec.ofNat 64 (byteL bs j).toNat - 48
  let u4 := setVarHOLFinite sCc (.val (.word c0)) u3
  have hf4 : Fr [sY, sFq, x, sCc] u u4 := ((fr_set u sY _ (by simp)).trans (fr_set u1 sFq _ (by simp))).trans
    ((fr_set u2 x _ (by simp)).trans (fr_set u3 sCc _ (by simp)))
  have keep : ∀ y, y ∉ [sY, sFq, x, sCc] → u4.locals.lookup y = u.locals.lookup y := hf4.2.2.2.2.2
  have lb4 : u4.locals.lookup sB = some (.val (.word A)) := by
    rw [keep sB (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by decide, by decide, Ne.symm hxb, by decide⟩)]
    exact lb
  have ln4 : u4.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) := by
    rw [keep sN (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by decide, by decide, Ne.symm hxn, by decide⟩)]
    exact ln
  have hb4 : BytesAt u4 A bs := bytesAt_congr hb rfl rfl rfl
  have lq4 : u4.locals.lookup sFq = some (.val (.word (BitVec.ofNat 64 j))) := by
    show (setVarHOLFinite sCc _ (setVarHOLFinite x _ u2)).locals.lookup sFq = _
    rw [lookup_setVar_other _ _ (by decide), lookup_setVar_other _ _ (Ne.symm hxq)]; lk [u2]
  have lx4 : u4.locals.lookup x = some (.val (.word (BitVec.ofNat 64 0))) := by
    show (setVarHOLFinite sCc _ (setVarHOLFinite x _ u2)).locals.lookup x = _
    rw [lookup_setVar_other _ _ hxc]; exact lookup_setVar_same _ _ _
  have ly4 : u4.locals.lookup sY = some (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) := by
    show (setVarHOLFinite sCc _ u3).locals.lookup sY = _; rw [lookup_setVar_other _ _ (by decide)]; exact ly3
  -- the loop ends at the run's end
  let Q : PanSemStateFiniteExact 64 σ → Prop := fun v => Fr [sCc, x, sFq] u4 v ∧
    v.locals.lookup sFq = some (.val (.word (BitVec.ofNat 64 (skipDigitsL bs j)))) ∧
    v.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (readL bs j (skipDigitsL bs j) 0))))
  have loop : Stop (evaluateHOLFiniteState u4 (.while (.cmp .lower (vv sCc) (.const 10)) (numBody x))).1 ∨
      ((evaluateHOLFiniteState u4 (.while (.cmp .lower (vv sCc) (.const 10)) (numBody x))).1 = none ∧
        Q (evaluateHOLFiniteState u4 (.while (.cmp .lower (vv sCc) (.const 10)) (numBody x))).2) := by
    by_cases hjl : j < bs.length
    · refine while_stop _ _ (NI u4 x bs j) Q (fun v hv => ?_) u4 ⟨Fr.refl _ _, j, 0, Nat.le_refl _, hj, rfl, rfl, lq4, lx4, by
        rw [show ccW bs j = c0 by unfold ccW; rw [ite_eq_left hjl]]; exact lookup_setVar_same _ _ _⟩
      obtain ⟨hf, p, acc, hjp, hpl, hs, hr, lq', lx', lc'⟩ := hv
      have hcmp := ConsLoop.eval_cmp_of v .lower (vv sCc) (.const 10) _ 10 (eval_vv v sCc _ lc') (by simp [evalHOLExact])
      refine ⟨_, by simpa [evalHOLFinite] using hcmp, fun h => ?_, fun h _ => ?_⟩
      · have hnd : ¬ ccW bs p < 10 := fun h' => by
          have h : (if decide (ccW bs p < 10) = true then (1 : BitVec 64) else 0) = 0 := h
          rw [ite_eq_left (decide_eq_true h')] at h; exact absurd h (by decide)
        have hp : skipDigitsL bs p = p := by
          by_cases hp : p < bs.length
          · unfold skipDigitsL
            rw [skipL_step isDigitN bs p hp, ite_eq_right (fun hd => hnd ((ccW_lt bs p).mpr ⟨hp, hd⟩))]
          · exact skipL_end isDigitN bs p hp
        have hpe : skipDigitsL bs j = p := hs.symm.trans hp
        rw [hpe, readL_end bs p p acc (by omega)] at hr
        refine ⟨hf, by rw [hpe]; exact lq', by rw [hpe, ← hr]; exact lx'⟩
      · have hd : ccW bs p < 10 := by
          by_cases h' : ccW bs p < 10
          · exact h'
          · have h : (if decide (ccW bs p < 10) = true then (1 : BitVec 64) else 0) ≠ 0 := h
            rw [ite_eq_right (fun e => h' (of_decide_eq_true e))] at h; exact absurd rfl h
        obtain ⟨hp, hd⟩ := (ccW_lt bs p).mp hd
        obtain ⟨v', hv', hI⟩ := num_step u4 x A bs j p acc hb4 ⟨hxb, hxn, hxq, hxc⟩ lb4 ln4 (decClockHOLFinite v)
          hf hjp hp hd hs hr lq' lx' lc'
        rw [hv']; exact Or.inr ⟨rfl, hI⟩
    · -- nothing left: the loop is not entered
      have hsk : skipDigitsL bs j = j := skipL_end isDigitN bs j hjl
      have hc0 : ¬ c0 < 10 := by
        have : byteL bs j = 0 := by simp [byteL, List.getElem?_eq_none (by omega : bs.length ≤ j)]
        simp only [c0, this]; decide
      have hcmp := ConsLoop.eval_cmp_of u4 .lower (vv sCc) (.const 10) _ 10
        (eval_vv u4 sCc _ (lookup_setVar_same _ _ _)) (by simp [evalHOLExact])
      simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc0, decide_false, Bool.false_eq_true, ↓reduceIte] at hcmp
      right
      have : evaluateHOLFiniteState u4 (.while (.cmp .lower (vv sCc) (.const 10)) (numBody x)) = (none, u4) := by
        rw [evaluateHOLFiniteState_eq_evaluate_def]; simp only [evalHOLFinite, hcmp]; simp
      rw [this]
      exact ⟨rfl, Fr.refl _ _, by rw [hsk]; exact lq4, by rw [hsk, readL_end bs j j 0 (by omega)]; exact lx4⟩
  rcases loop with hs | ⟨hn, hf5, lq5, lx5⟩
  · left
    rw [seq_normal _ e1, seq_normal _ e2, seq_normal _ e3]
    exact dec_stop u3 sCc _ _ _ ev4 hs
  · right
    refine runs_seq e1 (fr_set u sY _ (by simp)) (runs_seq e2 (fr_set u1 sFq _ (by simp))
      (runs_seq e3 (fr_set u2 x _ (by simp)) (runs_dec ev4 ?_ ?_)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl)
      · show sY ≠ sCc; decide
      · show sFq ≠ sCc; decide
      · exact hxc
    · refine ⟨_, Prod.ext hn rfl, hf5.mono (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro y h; rcases h with h | h | h <;> simp [h]), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl)
      · show (evaluateHOLFiniteState u4 _).2.locals.lookup sY = _
        rw [hf5.2.2.2.2.2 sY (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by decide, Ne.symm hxy, by decide⟩)]
        exact ly4
      · exact lq5
      · exact lx5

end

end ConPanqueque.Scan.FW
