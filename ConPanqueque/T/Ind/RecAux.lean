import ConPanqueque.T.Ind.RecPins
import ConPanqueque.T.Ind.CtorNamesAll

/-!
# A nested block's auxiliary recursor names

`ran` interns `.str p "rec_<d>"` for `d = 10 t + u < 100` (the digits `t`, `u` passed in): the key block (the prefix
handle, the bytes `rec_` and the one or two digits) and the ported `internNStr`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.Start ConPanqueque.Front ConPanqueque.T.Decl

/-- The digits of `d < 100` as bytes. -/
def recDig (d : Nat) : List UInt8 :=
  if d < 10 then [UInt8.ofNat (48 + d)] else [UInt8.ofNat (48 + d / 10), UInt8.ofNat (48 + d % 10)]

theorem recStr_bytes : ∀ d, d < 100 → strBytes s!"rec_{d}" = [114, 101, 99, 95] ++ recDig d := by decide

theorem w48 (u : Nat) : BitVec.ofNat 64 u + 48#64 = BitVec.ofNat 64 (u + 48) := by
  rw [show (48#64) = BitVec.ofNat 64 48 from rfl, BitVec.ofNat_add_ofNat]

theorem u8_dig (x : Nat) (h : x < 10) : (UInt8.ofNat (48 + x)).toNat = 48 + x := by
  simp [UInt8.toNat_ofNat]; omega

def recPre : List UInt8 := [114, 101, 99, 95]

def ranP := ofString "ran_p"
def ranT := ofString "ran_t"
def ranU := ofString "ran_u"
def ranX := ofString "ran_x"
def fRan := ofString "recAuxName"

def ranParams : List MlS := [ranP, ranT, ranU]
def ranLocals : List MlS := [vKa, ranX]

def ranBody (C : Ctx) : ProgHOL 64 := prologue ranLocals
  (allocP C vKa (.const (BitVec.ofNat 64 56))
  (.seq (.store (vv vKa) (vv ranP))
  (bytesP 1 recPre
  (.ite (.cmp .equal (vv ranT) (.const 0))
    (.seq (.store (.op .add [vv vKa, .const 40]) (.op .add [vv ranU, .const 48]))
    (.seq (.call (some (some (.local, ranX), none)) fInternNStr [vv vKa, .const 6, vv ranP, .const 5])
      (.return (vv ranX))))
    (.seq (.store (.op .add [vv vKa, .const 40]) (.op .add [vv ranT, .const 48]))
    (.seq (.store (.op .add [vv vKa, .const 48]) (.op .add [vv ranU, .const 48]))
    (.seq (.call (some (some (.local, ranX), none)) fInternNStr [vv vKa, .const 7, vv ranP, .const 6])
      (.return (vv ranX)))))))))

section
variable {σ : Type}

theorem ran_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ranLocals → (ctxEnv C ++ ranParams.zip vals).get x = none :=
  Knot.params_none C ranLocals ranParams vals (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- The intern call on a written key and the return of its handle. -/
theorem ran_tail (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNStr = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], nameStrBody, .one))
    (p : NIdx) (str : String) (n : Nat) (hn : (strBytes str).length = n) (hn' : n < 2 ^ 50) (s : AState) (Γ : Env)
    (D : List MlS) (hxD : ranX ∈ D) (o : Nat) (H4 : List (BitVec 64)) (hp4 : C.H <+: H4) (ho : C.H.length ≤ o)
    (hol : o + (n + 1) ≤ H4.length)
    (hkey : ∀ j (hj : j < (Enc.encStr ⟨p, str⟩).length), H4[o + j]? = some ((Enc.encStr ⟨p, str⟩)[j]))
    (e1 e2 : ExpHOL 64) (he1 : sev Γ e1 = some (BitVec.ofNat 64 (n + 1))) (he2 : sev Γ e2 = some (BitVec.ofNat 64 n))
    (hka : Γ.get vKa = some (cellA C o)) (hpp : Γ.get ranP = some (Enc.idxW p)) :
    SpecR (σ := σ) (Inv (ctxH C H4) s Γ [] D)
      (.seq (.call (some (some (.local, ranX), none)) fInternNStr [vv vKa, e1, vv ranP, e2]) (.return (vv ranX))) s
      (internNNode (.str p str)) (PostNm C) := by
  have hkl : (Enc.encStr ⟨p, str⟩).length = n + 1 := by simp [Enc.encStr, Enc.strW, ← hn, strBytes]
  refine specR_congr (m' := internNNode (.str p str) >>= fun a => pure a) (by simp) ?_
  refine specR_callNIA ranX fInternNStr [pKeyN, lEn, lEp, lHn] [vv vKa, e1, vv ranP, e2] nameStrBody
    [cellA C o, BitVec.ofNat 64 (n + 1), Enc.idxW p, BitVec.ofNat 64 n] (by decide) rfl hxD hcN
    ⟨by simp [sev, vv, hka], he1, by simp [sev, vv, hpp], he2, trivial⟩
    (fun a w s' st => internNNode (.str p str) s = .ok (a, s') ∧ PostNm (ctxH (ctxH C H4) C.H) a w s' st)
    (fun a w s' H'' => H'' = C.H ∧ internNNode (.str p str) s = .ok (a, s') ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hr, hw, hsr⟩ => ⟨C.H, ⟨rfl, hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      have hs := nameStr_body_spec (σ := σ) ra (ctxH C H4) (ctxOK_H hok _) (frontOK_H hf _) s p str o C.H hp4
        ho (by rw [hkl]; show o + (n + 1) ≤ H4.length; omega) (by rw [hkl]; omega) hkey
      have e2 : str.toByteArray.data.toList.length = n := hn
      rw [hkl, e2] at hs
      exact hs _ (pre_of_lookups hu [pKeyN, lEn, lEp, lHn] _ rfl hlk)))
    (fun h w s2 H'' ⟨e, hr2, hw⟩ => ?_)
  subst e; subst hw
  rw [ctxH_ctxH, ctxH_self]
  exact specR_returnI (vv ranX) (Enc.idxW h) (by simp [sev, vv, T.Env.get_cons])
    (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

set_option maxHeartbeats 16000000 in
/-- **`recAuxName`**: the handle of `.str p "rec_<10 t + u>"`. -/
theorem ran_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNStr = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], nameStrBody, .one))
    (p : NIdx) (t u : Nat) (ht : t < 10) (hu : u < 10) (s : AState) :
    SpecR (Pre (σ := σ) C s (ranParams.zip [Enc.idxW p, BitVec.ofNat 64 t, BitVec.ofNat 64 u])) (ranBody C) s
      (internNNode (.str p s!"rec_{10 * t + u}")) (PostNm C) := by
  refine specR_prologue (postNm_locals _) (ran_none _ _) ?_
  have hlay := hok.heapLay
  refine specR_allocI vKa _ 7 (by omega) (by decide) (fun v => by simp [sev]) (fun H' ws hpre hwl hcapH => ?_)
  have hCH : C.H.length ≤ H'.length := hpre.length_le
  let o := H'.length
  have hl1 : (H' ++ ws).length = o + 7 := by simp [o, hwl]
  refine specR_heapStoreI (C := ctxH C (H' ++ ws)) (ctxOK_H hok _) (vv vKa) (vv ranP) o
    (by simp only [ctxH]; omega) (Enc.idxW p) (by simp [sev, vv, T.Env.get_cons]; rfl)
    (by simp +decide [sev, vv, Env.get, ranParams, ctxEnv]) ?_
  let H2 := (H' ++ ws).set o (Enc.idxW p)
  have hl2 : H2.length = o + 7 := by simp [H2, hl1]
  refine bytesP_spec C hok s _ [] _ o (by simp [T.Env.get_cons]; rfl) recPre 1
    (ctxH (ctxH C (H' ++ ws)) H2) rfl (by simp only [ctxH, recPre]; simp; omega) (fun H3 hl3 h1 h2 => ?_)
  simp only [ctxH] at hl3 h1
  have hl3' : H3.length = o + 7 := by rw [hl3, hl2]
  have h3o : H3[o]? = some (Enc.idxW p) := by
    rw [h1 o (by omega)]; simp only [H2]; rw [List.getElem?_set_self (by omega)]
  have h3C : ∀ j, j < C.H.length → H3[j]? = H'[j]? := by
    intro j hj
    rw [h1 j (by omega)]
    simp only [H2]; rw [List.getElem?_set, ite_eq_right (by omega), List.getElem?_append_left (by omega)]
  have hd : 10 * t + u < 100 := by omega
  have hb := recStr_bytes _ hd
  have hkeyOf : ∀ (H4 : List (BitVec 64)) (str : String),
      (∀ j, j < (Enc.encStr ⟨p, str⟩).length → H4[o + j]? = (Enc.encStr ⟨p, str⟩)[j]?) →
      ∀ j (hj : j < (Enc.encStr ⟨p, str⟩).length), H4[o + j]? = some ((Enc.encStr ⟨p, str⟩)[j]) :=
    fun H4 str h j hj => by rw [h j hj, List.getElem?_eq_getElem hj]
  have hpre3 : ∀ w, C.H <+: (H3.set (o + 5) w) := fun w => by
    refine prefix_of_agree hpre (by simp; omega) (fun j hj => ?_)
    rw [List.getElem?_set_ne (by omega), h3C j hj]
  have hpre3' : ∀ w w', C.H <+: ((H3.set (o + 5) w).set (o + 6) w') := fun w w' => by
    refine prefix_of_agree hpre (by simp; omega) (fun j hj => ?_)
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h3C j hj]
  have hr : ∀ j (hj : j < 4), H3[o + 1 + j]? = some (BitVec.ofNat 64 (recPre[j]'(by simp [recPre]; omega)).toNat) :=
    fun j hj => h2 j hj
  by_cases ht0 : t = 0
  · subst ht0
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ranParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_heapStoreI (C := ctxH C H3) (ctxOK_H hok _) _ _ (o + 5) (by show o + 5 < H3.length; omega)
      (BitVec.ofNat 64 (u + 48)) (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 5)
      (by simp +decide [sev, Env.get_cons, Env.get, ranParams, ctxEnv]; exact w48 u) ?_
    have hsl : (strBytes s!"rec_{10 * 0 + u}").length = 5 := by rw [hb]; simp [recDig, hu]
    refine ran_tail ra C hok hf hcN p _ 5 hsl (by decide) s _ _ (by decide) o _ (hpre3 _) (by omega)
      (by simp only [ctxH, List.length_set]; omega) (hkeyOf _ _ (fun j hj => ?_)) _ _ (by simp [sev])
      (by simp [sev]) (by simp [Env.get_cons]; rfl) (by simp +decide [Env.get_cons, Env.get, ranParams, ctxEnv])
    have e : Enc.encStr ⟨p, s!"rec_{10 * 0 + u}"⟩ = [Enc.idxW p, BitVec.ofNat 64 114, BitVec.ofNat 64 101,
        BitVec.ofNat 64 99, BitVec.ofNat 64 95, BitVec.ofNat 64 (u + 48)] := by
      show Enc.idxW p :: (strBytes _).map _ = _
      rw [hb, recDig, if_pos (by omega)]
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show 48 + u < 256 by omega), Nat.add_comm 48 u,
        Nat.mod_eq_of_lt (show u + 48 < 256 by omega)]
    rw [e] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Nat.add_zero]; rw [List.getElem?_set_ne (by omega), h3o]; rfl
    · rw [List.getElem?_set_ne (by omega), show o + 1 = o + 1 + 0 by omega, hr 0 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), show o + 2 = o + 1 + 1 by omega, hr 1 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), show o + 3 = o + 1 + 2 by omega, hr 2 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), show o + 4 = o + 1 + 3 by omega, hr 3 (by decide)]; rfl
    · rw [List.getElem?_set_self (by omega)]; rfl
  · have ht1 : BitVec.ofNat 64 t ≠ 0 := fun h => ht0 (by
      have := congrArg BitVec.toNat h; simp at this; omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ranParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ht1]; exact ht1) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_heapStoreI (C := ctxH C H3) (ctxOK_H hok _) _ _ (o + 5) (by show o + 5 < H3.length; omega)
      (BitVec.ofNat 64 (t + 48)) (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 5)
      (by simp +decide [sev, Env.get_cons, Env.get, ranParams, ctxEnv]; exact w48 t) ?_
    refine specR_heapStoreI (C := ctxH C (H3.set (o + 5) (BitVec.ofNat 64 (t + 48)))) (ctxOK_H hok _) _ _ (o + 6)
      (by show o + 6 < (H3.set _ _).length; simp; omega)
      (BitVec.ofNat 64 (u + 48)) (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 6)
      (by simp +decide [sev, Env.get_cons, Env.get, ranParams, ctxEnv]; exact w48 u) ?_
    have hsl : (strBytes s!"rec_{10 * t + u}").length = 6 := by
      rw [hb, recDig, if_neg (by omega)]; simp
    refine ran_tail ra C hok hf hcN p _ 6 hsl (by decide) s _ _ (by decide) o _ (hpre3' _ _) (by omega)
      (by simp only [ctxH, List.length_set]; omega) (hkeyOf _ _ (fun j hj => ?_)) _ _ (by simp [sev])
      (by simp [sev]) (by simp [Env.get_cons]; rfl) (by simp +decide [Env.get_cons, Env.get, ranParams, ctxEnv])
    have e : Enc.encStr ⟨p, s!"rec_{10 * t + u}"⟩ = [Enc.idxW p, BitVec.ofNat 64 114, BitVec.ofNat 64 101,
        BitVec.ofNat 64 99, BitVec.ofNat 64 95, BitVec.ofNat 64 (t + 48), BitVec.ofNat 64 (u + 48)] := by
      show Enc.idxW p :: (strBytes _).map _ = _
      rw [hb, recDig, if_neg (by omega), show (10 * t + u) / 10 = t by omega, show (10 * t + u) % 10 = u by omega]
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show 48 + u < 256 by omega),
        Nat.mod_eq_of_lt (show 48 + t < 256 by omega), Nat.add_comm 48 u, Nat.add_comm 48 t,
        Nat.mod_eq_of_lt (show u + 48 < 256 by omega), Nat.mod_eq_of_lt (show t + 48 < 256 by omega)]
    rw [e] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Nat.add_zero]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h3o]; rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), show o + 1 = o + 1 + 0 by omega,
        hr 0 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), show o + 2 = o + 1 + 1 by omega,
        hr 1 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), show o + 3 = o + 1 + 2 by omega,
        hr 2 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), show o + 4 = o + 1 + 3 by omega,
        hr 3 (by decide)]; rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by first | omega | (simp only [List.length_set]; omega))]; rfl
    · rw [List.getElem?_set_self (by first | omega | (simp only [List.length_set]; omega))]; rfl

/-! ## The auxiliary names' fill -/

def traP := ofString "tra_p"
def traD := ofString "tra_d"
def traI := ofString "tra_i"
def traM := ofString "tra_m"
def traT := ofString "tra_t"
def traU := ofString "tra_u"
def traX := ofString "tra_x"
def traR := ofString "tra_r"
def fTra := ofString "recAuxFill"

def traParams : List MlS := [traP, traD, traI, traM, traT, traU]
def traLocals : List MlS := [traX, traR]

/-- The recursive call from name `i + 1` on, the digits of `i + 2` being `t`, `u`. -/
def traNext (et eu : ExpHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, traR), none)) fTra
      [vv traP, vv traD, .op .add [vv traI, .const 1], vv traM, et, eu])
    (.return (.const 0))

def traBody : ProgHOL 64 := prologue traLocals
  (.ite (.cmp .lower (vv traI) (vv traM))
    (.ite (.cmp .lower (vv traT) (.const 10))
      (.seq (.call (some (some (.local, traX), none)) fRan [vv traP, vv traT, vv traU])
      (.seq (.store (.op .add [vv traD, .op .add [.panop .mul [vv traI, .const 8], .const 8]]) (vv traX))
      (.ite (.cmp .equal (vv traU) (.const 9))
        (traNext (.op .add [vv traT, .const 1]) (.const 0))
        (traNext (vv traT) (.op .add [vv traU, .const 1])))))
      hang)
    (.return (.const 0)))

/-- The auxiliary names from `i` on, past the frozen prefix `Hc`: `r` (the `n - i` names) at cells `o + 1 + i …`. -/
def PostTRA (C : Ctx) (Hc : List (BitVec 64)) (o i n : Nat) (r : List NIdx) (_ : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H', Hc <+: H' ∧ SR (ctxH C H') s' st ∧ r.length + i = n ∧
    ∀ j (hj : j < r.length), H'[o + 1 + i + j]? = some (Enc.idxW r[j])

theorem postTRA_locals (C : Ctx) (Hc : List (BitVec 64)) (o i n : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTRA C Hc o i n a w s' st → PostTRA C Hc o i n a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, hl, h⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, hl, h⟩

theorem tra_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ traLocals → (ctxEnv C ++ traParams.zip vals).get x = none :=
  Knot.params_none C traLocals traParams vals (by decide) (by decide)

/-- The twin's auxiliary names. -/
def auxName (n0 : NIdx) (i : Nat) : AM NIdx := internNNode (.str n0 s!"rec_{i + 1}")

set_option maxHeartbeats 16000000 in
/-- **`recAuxFill`**: the names `n₀.rec_{i+1} … n₀.rec_m` into the block at `o` (a name past `rec_99` hangs). -/
theorem tra_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNStr =
      some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], nameStrBody, .one))
    (hcr : C.code.lookup fRan = some (ranParams.map (fun p => (p, ShapeHOL.one)), ranBody C, .one))
    (hc : C.code.lookup fTra = some (traParams.map (fun p => (p, ShapeHOL.one)), traBody, .one))
    (n0 : NIdx) (m o : Nat) (hml : m < 2 ^ 58) :
    ∀ k i t u (H Hc : List (BitVec 64)) (s : AState), m - i = k → i ≤ m → 10 * t + u = i + 1 → u < 10 →
      Hc.length ≤ o + 1 + i → Hc <+: H → o + 1 + m ≤ H.length → C.H <+: Hc →
      SpecR (Pre (σ := σ) (ctxH C H) s (traParams.zip [Enc.idxW n0, cellA C o, BitVec.ofNat 64 i,
        BitVec.ofNat 64 m, BitVec.ofNat 64 t, BitVec.ofNat 64 u])) traBody s
        (((List.range m).drop i).mapM (auxName n0)) (PostTRA C Hc o i m) := by
  intro k
  induction k with
  | zero =>
    intro i t u H Hc s hk hi htu hu hHc hp hl h0
    have hin : i = m := by omega
    subst hin
    refine specR_prologue (postTRA_locals _ _ _ _ _) (tra_none _ _) ?_
    have hlw := nd_lt_iff i i (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, traParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_eq_nil_of_le (by simp), List.mapM_nil]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, sr_of_eq ht.sr rfl rfl rfl rfl, by simp, fun j hj => by simp at hj⟩)
  | succ k ih =>
    intro i t u H Hc s hk hi htu hu hHc hp hl h0
    have hil : i < m := by omega
    refine specR_prologue (postTRA_locals _ _ _ _ _) (tra_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff i m (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, traParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hlt := nd_lt_iff t 10 (by omega) (by omega)
    by_cases ht10 : t < 10
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, traParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
          <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, traParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    have h0H := h0.trans hp
    rw [List.drop_eq_getElem_cons (by simpa using hil), List.mapM_cons, List.getElem_range]
    have hname : auxName n0 i = internNNode (.str n0 s!"rec_{10 * t + u}") := by rw [auxName, htu]
    rw [hname]
    refine specR_callNIA traX fRan ranParams [vv traP, vv traT, vv traU] (ranBody C)
      [Enc.idxW n0, BitVec.ofNat 64 t, BitVec.ofNat 64 u] (by decide) rfl (by decide) hcr
      ⟨by simp +decide [sev, Env.get, traParams, ctxEnv], by simp +decide [sev, Env.get, traParams, ctxEnv],
        by simp +decide [sev, Env.get, traParams, ctxEnv], trivial⟩
      (PostNm (ctxH C H)) (fun a w s' H' => H' = H ∧ w = Enc.idxW a)
      (fun a w s' st ⟨hw, hsr⟩ => ⟨H, ⟨rfl, hw⟩, hsr⟩)
      (fun u' hu' _ hlk => Knot.specR_of_pre u' (pre_of_lookups hu' ranParams _ rfl hlk)
        (ran_spec ra (ctxH C H) (ctxOK_H hok H) (frontOK_H hf H) hcN n0 t u ht10 hu s))
      (fun v w s1 H1 ⟨e, hw⟩ => ?_)
    subst H1; subst hw
    rw [ctxH_ctxH]
    have hj : o + 1 + i < (ctxH C H).H.length := by show o + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv traX) (o + 1 + i) hj (Enc.idxW v)
      (by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv]; exact cellA_mulIdx C o i (by omega))
      (by simp [sev, Env.get_cons]) ?_
    change SpecR (Inv (ctxH C (H.set (o + 1 + i) (Enc.idxW v))) _ _ _ _) _ _ _ _
    generalize hB : H.set (o + 1 + i) (Enc.idxW v) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[o + 1 + i]? = some (Enc.idxW v) := by rw [← hB, List.getElem?_set_self (by omega)]
    have hpB : Hc <+: B := by
      refine prefix_of_get? (by have := hp.length_le; omega) (fun j hj => ?_)
      rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
      exact get_prefix (List.getElem?_eq_getElem hj) hp
    let Hc' := B.take (o + 2 + i)
    have hpc' : Hc' <+: B := List.take_prefix _ _
    have hHcc : Hc <+: Hc' := by
      refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun j hj => ?_)
      simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      exact get_prefix (List.getElem?_eq_getElem hj) hpB
    -- the recursive call at the next digits
    have hnext : ∀ (t' u' : Nat) (et eu : ExpHOL 64), 10 * t' + u' = i + 2 → u' < 10 → t' < 2 ^ 60 →
        sev ((traX, Enc.idxW v) :: (ctxEnv (ctxH C H) ++ traParams.zip [Enc.idxW n0, cellA C o, BitVec.ofNat 64 i,
          BitVec.ofNat 64 m, BitVec.ofNat 64 t, BitVec.ofNat 64 u])) et = some (BitVec.ofNat 64 t') →
        sev ((traX, Enc.idxW v) :: (ctxEnv (ctxH C H) ++ traParams.zip [Enc.idxW n0, cellA C o, BitVec.ofNat 64 i,
          BitVec.ofNat 64 m, BitVec.ofNat 64 t, BitVec.ofNat 64 u])) eu = some (BitVec.ofNat 64 u') →
        SpecR (σ := σ) (Inv (ctxH C B) s1 ((traX, Enc.idxW v) :: (ctxEnv (ctxH C H) ++ traParams.zip [Enc.idxW n0,
          cellA C o, BitVec.ofNat 64 i, BitVec.ofNat 64 m, BitVec.ofNat 64 t, BitVec.ofNat 64 u])) []
          (ctxLocals ++ traLocals)) (traNext et eu) s1
          (((List.range m).drop (i + 1)).mapM (auxName n0) >>= fun vs => pure (v :: vs))
          (PostTRA C Hc o i m) := by
      intro t' u' et eu htu' hu' ht' het heu
      refine specR_callNIG (C := ctxH C B) traR fTra traParams
        [vv traP, vv traD, .op .add [vv traI, .const 1], vv traM, et, eu] traBody
        [Enc.idxW n0, cellA C o, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 m, BitVec.ofNat 64 t',
          BitVec.ofNat 64 u'] (by decide) rfl (by decide) hc
        ⟨by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv], het, heu, trivial⟩
        (PostTRA C Hc' o (i + 1) m)
        (fun r w s' H' => Hc' <+: H' ∧ r.length + (i + 1) = m ∧
          ∀ j (hj : j < r.length), H'[o + 1 + (i + 1) + j]? = some (Enc.idxW r[j]))
        (fun r w s' st ⟨H', hp', hs', hl', hc'⟩ => ⟨H', ⟨hp', hl', hc'⟩, hs'⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu traParams _ rfl hlk)
          (ih (i + 1) t' u' B Hc' s1 (by omega) (by omega) (by omega) hu' (by simp [Hc']; omega) hpc' (by omega)
            (h0.trans hHcc)))
        (fun r w s2 H' ⟨hp', hl', hc'⟩ => ?_)
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H', hHcc.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl,
        by simp only [List.length_cons]; omega, fun j hj => by
          rcases j with _ | j
          · have := get_prefix (show Hc'[o + 1 + i]? = some (Enc.idxW v) by
              simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
            simpa using this
          · have := hc' j (by simp at hj; omega)
            simp only [List.getElem_cons_succ]
            rw [show o + 1 + i + (j + 1) = o + 1 + (i + 1) + j by omega]; exact this⟩)
    by_cases hu9 : u = 9
    · subst hu9
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact hnext (t + 1) 0 _ _ (by omega) (by omega) (by omega)
        (by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv]; exact word_add1_eq t)
        (by simp +decide [sev])
    · have hu9' : BitVec.ofNat 64 u ≠ 9#64 := fun h => hu9 (by
        have := congrArg BitVec.toNat h; simp at this; omega)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hu9']) (fun h => absurd rfl h) (fun _ => ?_)
      exact hnext t (u + 1) _ _ (by omega) (by omega) (by omega)
        (by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv])
        (by simp +decide [sev, Env.get_cons, Env.get, traParams, ctxEnv]; exact word_add1_eq u)

/-! ## The records' names, split by target -/

/-- A record is selected at `f`: its target is a member (`f = true`) or is not (`f = false`). -/
def recSel (k : Nat) (f : Bool) (rc : RecShape) : Bool := decide (rc.tgt < k) == f

def trfOr := ofString "trf_or"
def trfO := ofString "trf_o"
def trfI := ofString "trf_i"
def trfN := ofString "trf_n"
def trfK := ofString "trf_k"
def trfF := ofString "trf_f"
def trfJ := ofString "trf_j"
def trfMi := ofString "trf_mi"
def trfTg := ofString "trf_tg"
def trfOc := ofString "trf_oc"
def trfY := ofString "trf_y"
def trfR := ofString "trf_r"
def fTrf := ofString "recNamesSel"

def trfParams : List MlS := [trfOr, trfO, trfI, trfN, trfK, trfF, trfJ]
def trfLocals : List MlS := [trfMi, trfTg, trfOc, trfY, trfR]

def trfStore : ProgHOL 64 :=
  .seq (.assign .local trfOc (.load .one (vv trfMi)))
  (.seq (.assign .local trfY (.load .one (vv trfOc)))
  (.seq (.store (.op .add [vv trfO, .op .add [.panop .mul [vv trfJ, .const 8], .const 8]]) (vv trfY))
  (.seq (.call (some (some (.local, trfR), none)) fTrf
      [vv trfOr, vv trfO, .op .add [vv trfI, .const 1], vv trfN, vv trfK, vv trfF, .op .add [vv trfJ, .const 1]])
    (.return (vv trfR)))))

def trfSkip : ProgHOL 64 :=
  .seq (.call (some (some (.local, trfR), none)) fTrf
      [vv trfOr, vv trfO, .op .add [vv trfI, .const 1], vv trfN, vv trfK, vv trfF, vv trfJ])
    (.return (vv trfR))

def trfBody : ProgHOL 64 := prologue trfLocals
  (.ite (.cmp .lower (vv trfI) (vv trfN))
    (.seq (.assign .local trfMi (.load .one (.op .add [vv trfOr, .op .add [.panop .mul [vv trfI, .const 8], .const 8]])))
    (.seq (.assign .local trfTg (.load .one (.op .add [vv trfMi, .const 24])))
    (.ite (.cmp .lower (vv trfTg) (vv trfK))
      (.ite (.cmp .equal (vv trfF) (.const 0)) trfSkip trfStore)
      (.ite (.cmp .equal (vv trfF) (.const 0)) trfStore trfSkip))))
    (.return (vv trfJ)))

/-- The selected names `xs` at cells `o + 1 + j …` past the frozen prefix `Hc`, their count after `j` returned. -/
def PostTRF (C : Ctx) (Hc : List (BitVec 64)) (o : Nat) (xs : List RecShape) (j n : Nat) (_ : Unit)
    (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', Hc <+: H' ∧ n ≤ H'.length ∧ SR (ctxH C H') s' st ∧ w = BitVec.ofNat 64 (j + xs.length) ∧
    ∀ q (hq : q < xs.length), H'[o + 1 + j + q]? = some (Enc.idxW xs[q].cvR.name)

theorem postTRF_locals (C : Ctx) (Hc : List (BitVec 64)) (o : Nat) (xs : List RecShape) (j n : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTRF C Hc o xs j n a w s' st → PostTRF C Hc o xs j n a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hs, hw, h⟩ => ⟨H', hp, hl, sr_of_eq hs rfl rfl rfl rfl, hw, h⟩

theorem trf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ trfLocals → (ctxEnv C ++ trfParams.zip vals).get x = none :=
  Knot.params_none C trfLocals trfParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **`recNamesSel`**: the names of the records from `i` on selected at `f`, into the block at `o` from slot `j`. -/
theorem trf_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fTrf = some (trfParams.map (fun p => (p, ShapeHOL.one)), trfBody, .one))
    (rs : List RecShape) (orr o : Nat) (hR : PtrsRep C C.H orr (RecRep C C.H) rs) (hrl : rs.length < 2 ^ 58)
    (k : Nat) (hk : k < 2 ^ 62) (f : Bool) :
    ∀ n i j (H Hc : List (BitVec 64)) (s : AState), rs.length - i = n → i ≤ rs.length → j ≤ i → C.H <+: Hc →
      Hc.length ≤ o + 1 + j → Hc <+: H → o + 1 + rs.length ≤ H.length →
      SpecR (Pre (σ := σ) (ctxH C H) s (trfParams.zip [cellA C orr, cellA C o, BitVec.ofNat 64 i,
        BitVec.ofNat 64 rs.length, BitVec.ofNat 64 k, boolW f, BitVec.ofNat 64 j])) trfBody s (pure ())
        (PostTRF C Hc o ((rs.drop i).filter (recSel k f)) j H.length) := by
  intro n
  induction n with
  | zero =>
    intro i j H Hc s hn hi hj h0 hHc hp hl
    refine specR_prologue (postTRF_locals _ _ _ _ _ _) (trf_none _ _) ?_
    have hil : i = rs.length := by omega
    subst hil
    have hlw := nd_lt_iff rs.length rs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get, trfParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.filter_nil]
    exact specR_returnI _ (BitVec.ofNat 64 j) (by simp +decide [sev, Env.get, trfParams, ctxEnv])
      (fun t ht => ⟨H, hp, le_refl _, sr_of_eq ht.sr rfl rfl rfl rfl, by simp, fun q hq => by simp at hq⟩)
  | succ n ih =>
    intro i j H Hc s hn hi hj h0 hHc hp hl
    have hil : i < rs.length := by omega
    refine specR_prologue (postTRF_locals _ _ _ _ _ _) (trf_none _ _) ?_
    have hlw := nd_lt_iff i rs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get, trfParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have h0H := h0.trans hp
    obtain ⟨mi, hmi, hrep⟩ := hR.2 i hil
    obtain ⟨⟨oc, hoc, hcv⟩, -, -, htgE, -, -⟩ := hrep
    refine UD.specR_heapLoadI' (C := ctxH C H) trfMi _ (orr + 1 + i) _ (get_prefix hmi h0H)
      (by decide) (by simp +decide [sev, Env.get, trfParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) trfTg _ (mi + 3) _ (get_prefix htgE.1 h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C mi 3) ?_
    have htgb := htgE.2
    -- the two continuations
    have hstore : recSel k f rs[i] = true → SpecR (σ := σ) (Inv (ctxH C H) s ((trfTg, BitVec.ofNat 64 rs[i].tgt) ::
        (trfMi, cellA C mi) :: (ctxEnv (ctxH C H) ++ trfParams.zip [cellA C orr, cellA C o, BitVec.ofNat 64 i,
        BitVec.ofNat 64 rs.length, BitVec.ofNat 64 k, boolW f, BitVec.ofNat 64 j])) [] (ctxLocals ++ trfLocals))
        trfStore s (pure ()) (PostTRF C Hc o ((rs.drop i).filter (recSel k f)) j H.length) := by
      intro hsel
      unfold trfStore
      refine UD.specR_heapLoadI' (C := ctxH C H) trfOc (vv trfMi) mi _ (get_prefix hoc h0H)
        (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) trfY (vv trfOc) oc _ (get_prefix hcv.1 h0H)
        (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
      have hjl : o + 1 + j < (ctxH C H).H.length := by show o + 1 + j < H.length; omega
      refine specR_heapStoreI (ctxOK_H hok H) _ (vv trfY) (o + 1 + j) hjl (Enc.idxW rs[i].cvR.name)
        (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv]; exact cellA_mulIdx C o j (by omega))
        (by simp [sev, Env.get_cons]) ?_
      change SpecR (Inv (ctxH C (H.set (o + 1 + j) (Enc.idxW rs[i].cvR.name))) _ _ _ _) _ _ _ _
      generalize hB : H.set (o + 1 + j) (Enc.idxW rs[i].cvR.name) = B
      have hBl : B.length = H.length := by rw [← hB]; simp
      have hBi : B[o + 1 + j]? = some (Enc.idxW rs[i].cvR.name) := by rw [← hB, List.getElem?_set_self (by omega)]
      have hpB : Hc <+: B := by
        refine prefix_of_get? (by have := hp.length_le; omega) (fun q hq => ?_)
        rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hq]
        exact get_prefix (List.getElem?_eq_getElem hq) hp
      let Hc' := B.take (o + 2 + j)
      have hpc' : Hc' <+: B := List.take_prefix _ _
      have hHcc : Hc <+: Hc' := by
        refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun q hq => ?_)
        simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hq]
        exact get_prefix (List.getElem?_eq_getElem hq) hpB
      rw [List.drop_eq_getElem_cons hil, List.filter_cons_of_pos hsel]
      refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
      refine specR_callNIG (C := ctxH C B) trfR fTrf trfParams
        [vv trfOr, vv trfO, .op .add [vv trfI, .const 1], vv trfN, vv trfK, vv trfF, .op .add [vv trfJ, .const 1]]
        trfBody [cellA C orr, cellA C o, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, BitVec.ofNat 64 k,
          boolW f, BitVec.ofNat 64 (j + 1)] (by decide) rfl (by decide) hcode
        ⟨by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv]; exact word_add1_eq j, trivial⟩
        (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧
          PostTRF C Hc' o ((rs.drop (i + 1)).filter (recSel k f)) (j + 1) B.length a w s' st)
        (fun a w s' H' => s' = s ∧ Hc' <+: H' ∧ H.length ≤ H'.length ∧
          w = BitVec.ofNat 64 (j + 1 + ((rs.drop (i + 1)).filter (recSel k f)).length) ∧
          ∀ q (hq : q < ((rs.drop (i + 1)).filter (recSel k f)).length),
            H'[o + 1 + (j + 1) + q]? = some (Enc.idxW ((rs.drop (i + 1)).filter (recSel k f))[q].cvR.name))
        (fun a w s' st ⟨hr, H', hp', hl', hs', hw', hc'⟩ => by
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, rfl⟩ := hr
          exact ⟨H', ⟨rfl, hp', hBl ▸ hl', hw', hc'⟩, hs'⟩)
        (fun u hu _ hlk => specR_run (fun w hw => by
          subst hw
          exact ih (i + 1) (j + 1) B Hc' s (by omega) (by omega) (by omega) (h0.trans hHcc) (by simp [Hc']; omega)
            hpc' (by omega) _ (pre_of_lookups hu trfParams _ rfl hlk)))
        (fun a w s' H' ⟨hs', hp', hl', hw', hc'⟩ => ?_)
      subst hs'
      exact specR_returnI _ w (by simp [sev, Env.get_cons]) (fun t ht => ⟨H', hHcc.trans hp', hl',
        sr_of_eq ht.sr rfl rfl rfl rfl, by rw [hw']; simp only [List.length_cons]; congr 1; omega, fun q hq => by
          rcases q with _ | q
          · have := get_prefix (show Hc'[o + 1 + j]? = some (Enc.idxW rs[i].cvR.name) by
              simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
            simpa using this
          · have := hc' q (by simp at hq; omega)
            simp only [List.getElem_cons_succ]
            rw [show o + 1 + j + (q + 1) = o + 1 + (j + 1) + q by omega]; exact this⟩)
    have hskip : recSel k f rs[i] = false → SpecR (σ := σ) (Inv (ctxH C H) s ((trfTg, BitVec.ofNat 64 rs[i].tgt) ::
        (trfMi, cellA C mi) :: (ctxEnv (ctxH C H) ++ trfParams.zip [cellA C orr, cellA C o, BitVec.ofNat 64 i,
        BitVec.ofNat 64 rs.length, BitVec.ofNat 64 k, boolW f, BitVec.ofNat 64 j])) [] (ctxLocals ++ trfLocals))
        trfSkip s (pure ()) (PostTRF C Hc o ((rs.drop i).filter (recSel k f)) j H.length) := by
      intro hsel
      unfold trfSkip
      rw [List.drop_eq_getElem_cons hil, List.filter_cons_of_neg (by simp [hsel])]
      refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
      refine specR_callNIG (C := ctxH C H) trfR fTrf trfParams
        [vv trfOr, vv trfO, .op .add [vv trfI, .const 1], vv trfN, vv trfK, vv trfF, vv trfJ]
        trfBody [cellA C orr, cellA C o, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, BitVec.ofNat 64 k,
          boolW f, BitVec.ofNat 64 j] (by decide) rfl (by decide) hcode
        ⟨by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv], trivial⟩
        (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧
          PostTRF C Hc o ((rs.drop (i + 1)).filter (recSel k f)) j H.length a w s' st)
        (fun a w s' H' => s' = s ∧ Hc <+: H' ∧ H.length ≤ H'.length ∧
          w = BitVec.ofNat 64 (j + ((rs.drop (i + 1)).filter (recSel k f)).length) ∧
          ∀ q (hq : q < ((rs.drop (i + 1)).filter (recSel k f)).length),
            H'[o + 1 + j + q]? = some (Enc.idxW ((rs.drop (i + 1)).filter (recSel k f))[q].cvR.name))
        (fun a w s' st ⟨hr, H', hp', hl', hs', hw', hc'⟩ => by
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, rfl⟩ := hr
          exact ⟨H', ⟨rfl, hp', hl', hw', hc'⟩, hs'⟩)
        (fun u hu _ hlk => specR_run (fun w hw => by
          subst hw
          exact ih (i + 1) j H Hc s (by omega) (by omega) (by omega) h0 hHc hp hl _
            (pre_of_lookups hu trfParams _ rfl hlk)))
        (fun a w s' H' ⟨hs', hp', hl', hw', hc'⟩ => ?_)
      subst hs'
      exact specR_returnI _ w (by simp [sev, Env.get_cons]) (fun t ht => ⟨H', hp', hl',
        sr_of_eq ht.sr rfl rfl rfl rfl, hw', hc'⟩)
    have hlt := nd_lt_iff rs[i].tgt k (by omega) (by omega)
    by_cases htk : rs[i].tgt < k
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun _ => ?_) (fun h => absurd h (by decide))
      cases f
      · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv, boolW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => hskip (by simp [recSel, htk]))
          (fun h => absurd h (by decide))
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv, boolW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => hstore (by simp [recSel, htk]))
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => ?_)
      cases f
      · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv, boolW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => hstore (by simp [recSel, htk]))
          (fun h => absurd h (by decide))
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, trfParams, ctxEnv, boolW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => hskip (by simp [recSel, htk]))

end

end ConPanqueque.T.Ind
