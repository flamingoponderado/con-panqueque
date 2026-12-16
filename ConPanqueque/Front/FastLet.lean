import ConPanqueque.Front.FastApp
import ConPanqueque.Scan.FastLetL

/-! # The letE line's fast scanners

A let line has four numbers (type, value, body, index), one more than the key buffer holds, so it is
matched twice: `fastLetB` reads the line's prefix through the body (`fastLetBL`), and `fastLet` the
whole line (`fastLetAL`: value, type, index), its `nondep` flag by `boolSeg`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Front
open ConPanqueque.Scan ConPanqueque.T ConPanqueque.Scan.FA

variable {σ : Type}

def fFastLet : MlS := ofString "fastLet"
def fFastLetB : MlS := ofString "fastLetB"

/-- The `nondep` value at `j`: `true` or `false`; `j` moves past it. -/
def boolSeg (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local sQf (kc 0)) (.seq (tryLit LTr 4) (.seq (tryLit LFa 5)
    (.ite (cEq sQf 0) retZ (.seq (.assign .local sJ (.op .add [vv sJ, vv sQf])) rest))))

theorem boolSeg_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt t A bs) (hroom : j + 64 < 2 ^ 64) (rest : ProgHOL 64)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop) (hz : P 0 0 0 0)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB bs j u)
    (hk : ∀ u' pb, boolL bs j = some pb → FAI t A KB bs pb u' →
      (∀ x, x ≠ sY → x ≠ sOk → x ≠ sQf → x ≠ sJ → u'.locals.lookup x = u.locals.lookup x) → RetK KB u' rest P) :
    RetK KB u (boolSeg rest) P := by
  obtain ⟨hkf, ⟨wq, lq⟩, ha, hf, he, hKB, hdom⟩ := id hu
  unfold boolSeg
  have e0 := ConsLoop.assign_local u sQf (kc 0) (BitVec.ofNat 64 0) wq (by simp [kc, evalHOLExact]) lq
  let u0 := setVarHOLFinite sQf (.val (.word (BitVec.ofNat 64 0))) u
  have L0 : ∀ z, z ≠ sQf → u0.locals.lookup z = u.locals.lookup z := fun z h => lookup_setVar_other _ _ h
  have hf0 : FAI t A KB bs j u0 := ⟨kf_other t u A bs j 0 hkf sQf _ (by decide), ⟨_, lookup_setVar_same _ _ _⟩,
    by obtain ⟨w, l⟩ := ha; exact ⟨w, by rw [L0 _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := hf; exact ⟨w, by rw [L0 _ (by decide)]; exact l⟩,
    by obtain ⟨w, l⟩ := he; exact ⟨w, by rw [L0 _ (by decide)]; exact l⟩, hKB, hdom⟩
  refine retK_seqF hu e0 hf0 ?_
  obtain ⟨u1, e1, hf1, lq1, fr1⟩ := tryLit_spec t A KB bs j hb LTr 4 0 (by decide) (by decide) (by simp [LTr]; omega) u0 hf0
    (lookup_setVar_same _ _ _)
  refine retK_seqF hf0 e1 hf1 ?_
  generalize hv1 : (if 0 = 0 ∧ litsL bs j LTr 0 = true then 4 else 0) = v1 at lq1
  have hv1b : v1 < 2 ^ 64 := by rw [← hv1]; split <;> decide
  obtain ⟨u2, e2, hf2, lq2, fr2⟩ := tryLit_spec t A KB bs j hb LFa 5 v1 (by decide) hv1b (by simp [LFa]; omega) u1 hf1 lq1
  refine retK_seqF hf1 e2 hf2 ?_
  generalize hv2 : (if v1 = 0 ∧ litsL bs j LFa 0 = true then 5 else v1) = v2 at lq2
  have hv2b : v2 < 2 ^ 64 := by rw [← hv2]; split <;> omega
  have fr : ∀ x, x ≠ sY → x ≠ sOk → x ≠ sQf → u2.locals.lookup x = u.locals.lookup x := fun x h1 h2 h3 => by
    rw [fr2 x h1 h2 h3, fr1 x h1 h2 h3, L0 x h3]
  have hbi : (v2 = 0 ∧ boolL bs j = none) ∨ (v2 ≠ 0 ∧ v2 ≤ 5 ∧ boolL bs j = some (j + v2)) := by
    subst hv1 hv2
    unfold boolL
    cases hT : litsL bs j LTr 0 <;> cases hF : litsL bs j LFa 0 <;> simp
  obtain ⟨hKB2, hdom2⟩ := FAI.kb hf2
  refine retK_ite (ev_eq u2 sQf v2 0 hv2b (by decide) lq2) (fun _ => ?_) (fun hw => ?_)
  · rcases hbi with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact retZ_spec hKB2 hdom2 hz
    · exfalso; simp [bw, h0] at *
  · rcases hbi with ⟨h0, _⟩ | ⟨h0, h5, hB⟩
    · subst h0; simp [bw] at hw
    obtain ⟨⟨m, d, c, g, b, lb, ln, lj, ll, hx, hy, ho⟩, hq, ha3, hf3', he3, -⟩ := id hf2
    have ea := ConsLoop.assign_local u2 sJ (.op .add [vv sJ, vv sQf]) (BitVec.ofNat 64 (j + v2)) _
      (evn_add u2 (evn_var u2 sJ j (by omega) lj) (evn_var u2 sQf v2 hv2b lq2) (by omega)).1 lj
    let u4 := setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 (j + v2)))) u2
    have L4 : ∀ y, y ≠ sJ → u4.locals.lookup y = u2.locals.lookup y := fun y h => lookup_setVar_other _ _ h
    have hf4 : FAI t A KB bs (j + v2) u4 := ⟨⟨m, d, c, g, b, by rw [L4 _ (by decide)]; exact lb,
        by rw [L4 _ (by decide)]; exact ln, lookup_setVar_same _ _ _, by rw [L4 _ (by decide)]; exact ll,
        by obtain ⟨w, l⟩ := hx; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
        by obtain ⟨w, l⟩ := hy; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
        by obtain ⟨w, l⟩ := ho; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩⟩,
      by obtain ⟨w, l⟩ := hq; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
      by obtain ⟨w, l⟩ := ha3; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
      by obtain ⟨w, l⟩ := hf3'; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩,
      by obtain ⟨w, l⟩ := he3; exact ⟨w, by rw [L4 _ (by decide)]; exact l⟩, hKB, hdom⟩
    refine retK_seqF hf2 ea hf4 ?_
    exact hk u4 (j + v2) hB hf4 (fun x h1 h2 h3 h4 => by rw [L4 x h4, fr x h1 h2 h3])

/-! ## The prefix scanner: `{"ie":E,"letE":{"body":B` -/

/-- The prefix match: the body plus one in every key-buffer word (`0` is no match). -/
def finSegB : ProgHOL 64 :=
  .seq (kbStore 0 (vv sAf)) (.seq (kbStore 1 (vv sAf))
    (.seq (kbStore 2 (.op .add [vv sAf, .const (BitVec.ofNat 64 1)])) (.return (.op .add [vv sJ, .const (BitVec.ofNat 64 0)]))))

def fastLetBBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 3 101 gLH (advSeg 6 (numSeg sEf (litSeg gLetK (advSeg 16 (numSeg sAf finSegB))))))

/-- `fastLetB(b, n, i)`: the let line's body, plus one, in the key buffer's last word. -/
def fastLetBFun : ProgHOL 64 := decsOf fastLocals fastLetBBody

/-- `fastLetB`'s answer: `0`, or the body of `fastLetBL`'s match plus one. -/
def FastPB (bs : List UInt8) (i : Nat) (_w _w0 _w1 w2 : BitVec 64) : Prop :=
  w2 = 0 ∨ ∃ bd x e q, fastLetBL bs i = some (bd, x, e, q) ∧ bd < natCap ∧ w2 = BitVec.ofNat 64 (bd + 1)

theorem fastLetBFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastLetBFun (FastPB bs i) := by
  have hz : FastPB bs i 0 0 0 0 := Or.inl rfl
  have hN := natCap_lt
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB bs i hb 3 101 gLH _ _ hz u1 hf1 (by simp [gLH]; omega) (by omega) (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gLH (by decide) (by decide) hl0
  simp only [show gLH.length = 6 from rfl] at e0
  refine advSeg_spec t A KB bs i 6 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB bs (i + 6) hb e0 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v2 hv2
    (fun v3 e p1 hE he hv3 _ _ => ?_)
  have ep1 := digL_le e0 hE
  refine litSeg_spec t A KB bs p1 hb gLetK _ _ hz v3 hv3 (by simp [gLetK]; omega) (fun v4 hv4 _ hlk => ?_)
  have ek := lits_end gLetK (by decide) (by decide) hlk
  simp only [show gLetK.length = 16 from rfl] at ek
  refine advSeg_spec t A KB bs p1 16 (by omega) _ _ v4 hv4 (fun v5 hv5 _ => ?_)
  refine numSeg_spec t A KB bs (p1 + 16) hb ek hroom hsd hrn sAf (Or.inl rfl) _ _ hz v5 hv5
    (fun w bd q1 hD1 hbd hw la _ => ?_)
  have eq1 := digL_le ek hD1
  obtain ⟨⟨-, -, -, -, -, -, -, ljw, -⟩, -, -, -, -, -, -⟩ := id hw
  have ⟨gk, dk⟩ := FAI.kb hw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := kb3_ret w KB (vv sAf) (vv sAf) (.op .add [vv sAf, .const (BitVec.ofNat 64 1)])
    (.op .add [vv sJ, .const (BitVec.ofNat 64 0)]) _ _ (BitVec.ofNat 64 (bd + 1)) (BitVec.ofNat 64 (q1 + 0)) gk dk
    (fun v hv => eval_vv v sAf _ (by rw [hv]; exact la)) (fun v hv => eval_vv v sAf _ (by rw [hv]; exact la))
    (fun v hv => by
      rw [eval_add_c v sAf _ _ (by rw [hv]; exact la)]; congr 3; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add])
    (fun v hv => return_addc v sJ q1 0 (by omega) (by rw [hv]; exact ljw))
  refine Or.inr ⟨_, _, _, _, r1, Or.inr ⟨bd, 0, e, q1, ?_, hbd, rfl⟩, r2, r3, r4, r5, r6⟩
  unfold fastLetBL
  simp only [hl0, ↓reduceIte, hE, hlk, hD1]

/-! ## The whole line -/

def fastLetBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 3 101 gLH (advSeg 6 (numSeg sEf (litSeg gLetK (advSeg 16 (numSeg sAf
      (litSeg gName (advSeg 8 (numSeg sAf (litSeg gNon (advSeg 10 (boolSeg
        (litSeg gType (advSeg 8 (numSeg sFf (litSeg gVal (advSeg 9 (numSeg sAf
          (litSeg gLE (finSegK 3))))))))))))))))))))

/-- `fastLet(b, n, i)`: the let line's value, type and index. -/
def fastLetFun : ProgHOL 64 := decsOf fastLocals fastLetBody

theorem fastLetFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastLetFun (FastPM fastLetAL bs i) := by
  have hz : FastPM fastLetAL bs i 0 0 0 0 := Or.inl rfl
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB bs i hb 3 101 gLH _ _ hz u1 hf1 (by simp [gLH]; omega) (by omega) (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gLH (by decide) (by decide) hl0
  simp only [show gLH.length = 6 from rfl] at e0
  refine advSeg_spec t A KB bs i 6 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB bs (i + 6) hb e0 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v2 hv2
    (fun v3 e p1 hE he hv3 le3 fr3 => ?_)
  have ep1 := digL_le e0 hE
  refine litSeg_spec t A KB bs p1 hb gLetK _ _ hz v3 hv3 (by simp [gLetK]; omega) (fun v4 hv4 fr4 hlk => ?_)
  have ek := lits_end gLetK (by decide) (by decide) hlk
  simp only [show gLetK.length = 16 from rfl] at ek
  refine advSeg_spec t A KB bs p1 16 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine numSeg_spec t A KB bs (p1 + 16) hb ek hroom hsd hrn sAf (Or.inl rfl) _ _ hz v5 hv5
    (fun v6 bd q1 hD1 _ hv6 _ fr6 => ?_)
  have eq1 := digL_le ek hD1
  have le6 : v6.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr6 _ (by decide) (by decide) (by decide) (by decide), fr5 _ (by decide), fr4 _ (by decide) (by decide)]
    exact le3
  refine litSeg_spec t A KB bs q1 hb gName _ _ hz v6 hv6 (by simp [gName]; omega) (fun v7 hv7 fr7 hl2 => ?_)
  have e2 := lits_end gName (by decide) (by decide) hl2
  simp only [show gName.length = 8 from rfl] at e2
  refine advSeg_spec t A KB bs q1 8 (by omega) _ _ v7 hv7 (fun v8 hv8 fr8 => ?_)
  refine numSeg_spec t A KB bs (q1 + 8) hb e2 hroom hsd hrn sAf (Or.inl rfl) _ _ hz v8 hv8
    (fun v9 nm q2 hD2 _ hv9 _ fr9 => ?_)
  have eq2 := digL_le e2 hD2
  have le9 : v9.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact le6
  refine litSeg_spec t A KB bs q2 hb gNon _ _ hz v9 hv9 (by simp [gNon]; omega) (fun v10 hv10 fr10 hl3 => ?_)
  have e3 := lits_end gNon (by decide) (by decide) hl3
  simp only [show gNon.length = 10 from rfl] at e3
  refine advSeg_spec t A KB bs q2 10 (by omega) _ _ v10 hv10 (fun v11 hv11 fr11 => ?_)
  refine boolSeg_spec t A KB bs (q2 + 10) hb (by omega) _ _ hz v11 hv11 (fun v12 q3 hB hv12 fr12 => ?_)
  have hq3 : q3 ≤ q2 + 10 + 5 := by
    unfold boolL at hB; split at hB
    · simp only [Option.some.injEq] at hB; omega
    · split at hB
      · simp only [Option.some.injEq] at hB; omega
      · cases hB
  have le12 : v12.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr12 _ (by decide) (by decide) (by decide) (by decide), fr11 _ (by decide), fr10 _ (by decide) (by decide)]
    exact le9
  refine litSeg_spec t A KB bs q3 hb gType _ _ hz v12 hv12 (by simp [gType]; omega) (fun v13 hv13 fr13 hl4 => ?_)
  have e4 := lits_end gType (by decide) (by decide) hl4
  simp only [show gType.length = 8 from rfl] at e4
  refine advSeg_spec t A KB bs q3 8 (by omega) _ _ v13 hv13 (fun v14 hv14 fr14 => ?_)
  refine numSeg_spec t A KB bs (q3 + 8) hb e4 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v14 hv14
    (fun v15 ty q4 hD4 hty hv15 lf15 fr15 => ?_)
  have eq4 := digL_le e4 hD4
  have le15 : v15.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr15 _ (by decide) (by decide) (by decide) (by decide), fr14 _ (by decide), fr13 _ (by decide) (by decide)]
    exact le12
  refine litSeg_spec t A KB bs q4 hb gVal _ _ hz v15 hv15 (by simp [gVal]; omega) (fun v16 hv16 fr16 hl5 => ?_)
  have e5 := lits_end gVal (by decide) (by decide) hl5
  simp only [show gVal.length = 9 from rfl] at e5
  refine advSeg_spec t A KB bs q4 9 (by omega) _ _ v16 hv16 (fun v17 hv17 fr17 => ?_)
  refine numSeg_spec t A KB bs (q4 + 9) hb e5 hroom hsd hrn sAf (Or.inl rfl) _ _ hz v17 hv17
    (fun v18 vl q5 hD5 hvl hv18 la18 fr18 => ?_)
  have eq5 := digL_le e5 hD5
  have le18 : v18.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e))) := by
    rw [fr18 _ (by decide) (by decide) (by decide) (by decide), fr17 _ (by decide), fr16 _ (by decide) (by decide)]
    exact le15
  have lf18 : v18.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 ty))) := by
    rw [fr18 _ (by decide) (by decide) (by decide) (by decide), fr17 _ (by decide), fr16 _ (by decide) (by decide)]
    exact lf15
  refine litSeg_spec t A KB bs q5 hb gLE _ _ hz v18 hv18 (by simp [gLE]; omega) (fun w hw frw hl6 => ?_)
  have e6 := lits_end gLE (by decide) (by decide) hl6
  simp only [show gLE.length = 3 from rfl] at e6
  refine finSegK_spec t A KB bs q5 3 vl ty e (by omega) _ ?_ w hw
    (by rw [frw _ (by decide) (by decide)]; exact la18) (by rw [frw _ (by decide) (by decide)]; exact lf18)
    (by rw [frw _ (by decide) (by decide)]; exact le18)
  refine Or.inr ⟨vl, ty, e, q5 + 3, ?_, hvl, hty, he, e6, rfl, rfl, rfl, rfl⟩
  unfold fastLetAL fastLetL
  simp only [hl0, ↓reduceIte, hE, hlk, hD1, hl2, hD2, hl3, hB, hl4, hD4, hl5, hD5, hl6]

end ConPanqueque.Front
