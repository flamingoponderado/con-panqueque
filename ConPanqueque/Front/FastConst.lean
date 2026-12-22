import ConPanqueque.Front.FastApp
import ConPanqueque.Front.Const
import ConPanqueque.Scan.FastConstL

/-! # The const line's fast scanner and line function

`fastConst` matches the whole line `{"const":{"name":N,"us":[..]},"ie":E}` and its newline: the key buffer gets
the level list's position, `N` and `E`, and the position after the newline is returned, or `0`.  The list is read
by `natList` (con-leche's `scanNatList`), so any list the general path takes is taken here with the same meaning.
`line11f` (`constLineFP`) interns the expression with no rescan of the record. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Front
open ConPanqueque.Scan ConPanqueque.T ConPanqueque.Scan.FA

variable {σ : Type}

def fFastConst : MlS := ofString "fastConst"

/-- The fast `const` line (`line11f`): the name in `fU`, the level list's position in `kPos`. -/
def constLineFP (C : Ctx) : ProgHOL 64 := .seq (.assign .local fV2 (vv kPos)) (exConstP C)

/-- The level list at `j`: its position to `sAf`, `j` moves past its closing bracket. -/
def listSeg (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local sAf (vv sJ)) (.seq (callTo sQf fNatList [vv sB, vv sN, vv sJ])
    (.ite (.cmp .lower (vv sJ) (vv sQf)) (.seq (.assign .local sJ (vv sQf)) rest) retZ))

/-- The frame after setting a scratch local (`j` itself, or `sAf`, `sQf`). -/
theorem FAI.sets {t u u1 : PanSemStateFiniteExact 64 σ} {A KB : BitVec 64} {bs : List UInt8} {j j' : Nat}
    (hu : FAI t A KB bs j u) {x : MlS} {w : BitVec 64} (hx : x = sAf ∨ x = sQf ∨ x = sJ) (hs : SetsLocal u x w u1)
    (lj : u1.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j')))) : FAI t A KB bs j' u1 := by
  obtain ⟨⟨m, d, c, g, b, lb, ln, -, ll, hxx, hyy, ho⟩, hq, ha, hf, he, hKB, hdom⟩ := hu
  obtain ⟨m1, d1, g1, c1, b1, lx, lo⟩ := hs
  have ex : ∀ z, (∃ v, u.locals.lookup z = some (.val (.word v))) → ∃ v, u1.locals.lookup z = some (.val (.word v)) := by
    intro z ⟨v, l⟩
    by_cases hz : z = x
    · subst hz; exact ⟨_, lx⟩
    · exact ⟨v, by rw [lo z hz]; exact l⟩
  have nb : sB ≠ x ∧ sN ≠ x ∧ sL ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  exact ⟨⟨m1.trans m, d1.trans d, c1.trans c, g1.trans g, b1.trans b, by rw [lo _ nb.1]; exact lb,
    by rw [lo _ nb.2.1]; exact ln, lj, by rw [lo _ nb.2.2]; exact ll, ex _ hxx, ex _ hyy, ex _ ho⟩,
    ex _ hq, ex _ ha, ex _ hf, ex _ he, hKB, hdom⟩

theorem setsLocal_set (u : PanSemStateFiniteExact 64 σ) (x : MlS) (w : BitVec 64) :
    SetsLocal u x w (setVarHOLFinite x (.val (.word w)) u) :=
  ⟨rfl, rfl, rfl, rfl, rfl, lookup_setVar_same _ _ _, fun _ h => lookup_setVar_other _ _ h⟩

theorem listSeg_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (b : ByteArray) (hp : Plat b) (j : Nat)
    (hb : BytesAt t A b.data.toList) (hj : j ≤ b.size) (hsc : ScanCodes t) (rest : ProgHOL 64)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop) (hz : P 0 0 0 0)
    (u : PanSemStateFiniteExact 64 σ) (hu : FAI t A KB b.data.toList j u)
    (hk : ∀ u' us e, ConLeche.Frontend.scanNatList b (USize.ofNat j) = .ok us (USize.ofNat e) → j < e → e ≤ b.size →
      FAI t A KB b.data.toList e u' → u'.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 j))) →
      (∀ y, y ≠ sAf → y ≠ sQf → y ≠ sJ → u'.locals.lookup y = u.locals.lookup y) → RetK KB u' rest P) :
    RetK KB u (listSeg rest) P := by
  have hL : b.size < 2 ^ 64 := hp.size
  have hLs : b.data.toList.length = b.size := by simp
  have hj64 : (USize.ofNat j).toNat = j := toNat_u hp (by omega)
  unfold listSeg
  obtain ⟨⟨m, d, c, g, be, lb, ln, lj, -⟩, -, ⟨wa, la⟩, -⟩ := id hu
  -- the list's position
  let u1 := setVarHOLFinite sAf (.val (.word (BitVec.ofNat 64 j))) u
  have s1 := setsLocal_set u sAf (BitVec.ofNat 64 j)
  have L1 : ∀ y, y ≠ sAf → u1.locals.lookup y = u.locals.lookup y := s1.2.2.2.2.2.2
  have hu1 : FAI t A KB b.data.toList j u1 := hu.sets (Or.inl rfl) s1 (by rw [L1 _ (by decide)]; exact lj)
  refine retK_seqF hu (ConsLoop.assign_local u sAf (vv sJ) _ _ (eval_vv u sJ _ lj) la) hu1 ?_
  -- the list
  obtain ⟨⟨m1, d1, c1, g1, be1, lb1, ln1, lj1, -⟩, ⟨wq, lq⟩, -⟩ := id hu1
  have hcu : ScanCodes u1 := hsc.congr c1
  have hcall := call3_retP u1 sQf fNatList sB sN sI nlFun (vv sB) (vv sN) (vv sJ) A
    (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 (USize.ofNat j).toNat) wq _
    (by decide) (by decide) (by decide) hcu.2.2.2.2.2.2.2.1 (eval_vv u1 sB _ lb1)
    (eval_vv u1 sN _ (by rw [← hLs]; exact ln1)) (eval_vv u1 sJ _ (by rw [hj64]; exact lj1)) lq
    (fun callee h1 h2 h3 => nlFun_sound (callEntryStateHOLFinite u1 callee) A b hp
      (bytesAt_congr hb m1 d1 be1) (USize.ofNat j) (by rw [hj64]; exact hj)
      (hcu.entry rfl callee).2.2.2.2.1 (hcu.entry rfl callee).2.1 h1 h2 h3)
  rcases hcall with hs | ⟨w, u2, ⟨E, us, rfl, hEl, hnl⟩, hu2e, s2⟩
  · exact Or.inl (seq_stop u1 _ _ hs)
  have L2 := s2.2.2.2.2.2.2
  have hu2 : FAI t A KB b.data.toList j u2 := hu1.sets (Or.inr (Or.inl rfl)) s2 (by rw [L2 _ (by decide)]; exact lj1)
  refine retK_seqF hu1 hu2e hu2 ?_
  have lq2 := s2.2.2.2.2.2.1
  have lj2 : u2.locals.lookup sJ = some (.val (.word (BitVec.ofNat 64 j))) := by rw [L2 _ (by decide)]; exact lj1
  have ⟨gk, dk⟩ := FAI.kb hu2
  refine retK_ite (eval_lower u2 (vv sJ) (vv sQf) j E.toNat (by omega) (by omega) (eval_vv u2 sJ _ lj2)
    (eval_vv u2 sQf _ lq2)) (fun hw => ?_) (fun _ => retZ_spec gk dk hz)
  have hjE : j < E.toNat := by
    by_cases h : j < E.toNat
    · exact h
    · simp [bw, h] at hw
  let u3 := setVarHOLFinite sJ (.val (.word (BitVec.ofNat 64 E.toNat))) u2
  have s3 := setsLocal_set u2 sJ (BitVec.ofNat 64 E.toNat)
  have L3 : ∀ y, y ≠ sJ → u3.locals.lookup y = u2.locals.lookup y := s3.2.2.2.2.2.2
  have hu3 : FAI t A KB b.data.toList E.toNat u3 := hu2.sets (Or.inr (Or.inr rfl)) s3 (lookup_setVar_same _ _ _)
  refine retK_seqF hu2 (ConsLoop.assign_local u2 sJ (vv sQf) _ _ (eval_vv u2 sQf _ lq2) lj2) hu3 ?_
  exact hk u3 us E.toNat (by rw [hnl, USize.ofNat_toNat]) hjE hEl hu3
    (by rw [L3 _ (by decide), L2 _ (by decide)]; exact lookup_setVar_same _ _ _)
    (fun y h1 h2 h3 => by rw [L3 y h3, L2 y h2, L1 y h1])

def fastConstBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 2 99 gCH (advSeg 17 (numSeg sFf (litSeg gCU (advSeg 6 (listSeg (litSeg fL3 (advSeg 7 (numSeg sEf
      (litSeg fL4 (finSegK 2)))))))))))

/-- `fastConst(b, n, i)`: the const line's fast match. -/
def fastConstFun : ProgHOL 64 := decsOf fastLocals fastConstBody

/-- `fastConst`'s result at the line `i`: `0`, or the const record `scanLineFwd` reads there. -/
def FastPC (b : ByteArray) (i : USize) (w w0 w1 w2 : BitVec 64) : Prop :=
  w = 0 ∨ ∃ (pu n e q : Nat) (us : List Nat) (eu : USize),
    ConLeche.Frontend.scanNatList b (USize.ofNat pu) = .ok us eu ∧
    ConLeche.Frontend.scanLineFwd b i = .ok (.expr e (.const n us)) (USize.ofNat q) ∧
    pu ≤ b.size ∧ n < natCap ∧ e < natCap ∧ q ≤ b.size ∧
    w = BitVec.ofNat 64 q ∧ w0 = BitVec.ofNat 64 pu ∧ w1 = BitVec.ofNat 64 n ∧ w2 = BitVec.ofNat 64 e

theorem fastConstFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (b : ByteArray) (hp : Plat b) (i : USize)
    (hb : BytesAt t A b.data.toList) (hi : i.toNat ≤ b.size) (hsc : ScanCodes t)
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))) :
    RetK KB t fastConstFun (FastPC b i) := by
  have hz : FastPC b i 0 0 0 0 := Or.inl rfl
  have hLs : b.data.toList.length = b.size := by simp
  have hr := hp.room
  have hroom : b.data.toList.length + 64 < 2 ^ 64 := by omega
  have hsd := hsc.2.1
  have hrn := hsc.2.2.2.2.2.1
  refine fast_entry t A KB b.data.toList i.toNat _ _ hKB hdom lb (by rw [hLs]; exact ln) li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB _ i.toNat hb 2 99 gCH _ _ hz u1 hf1 (by simp [gCH]; omega) (by omega)
    (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gCH (by decide) (by decide) hl0
  simp only [show gCH.length = 17 from rfl] at e0
  refine advSeg_spec t A KB _ i.toNat 17 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB _ (i.toNat + 17) hb e0 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v2 hv2
    (fun v3 n p1 hN hn hv3 lf3 _ => ?_)
  have ep1 := digL_le e0 hN
  refine litSeg_spec t A KB _ p1 hb gCU _ _ hz v3 hv3 (by simp [gCU]; omega) (fun v4 hv4 fr4 hl1 => ?_)
  have e1 := lits_end gCU (by decide) (by decide) hl1
  simp only [show gCU.length = 6 from rfl] at e1
  refine advSeg_spec t A KB _ p1 6 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine listSeg_spec t A KB b hp (p1 + 6) hb (by omega) hsc _ _ hz v5 hv5
    (fun v6 us pu hnl hpu hpl hv6 la6 fr6 => ?_)
  have lf6 : v6.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 n))) := by
    rw [fr6 _ (by decide) (by decide) (by decide), fr5 _ (by decide), fr4 _ (by decide) (by decide)]; exact lf3
  refine litSeg_spec t A KB _ pu hb fL3 _ _ hz v6 hv6 (by simp [fL3]; omega) (fun v7 hv7 fr7 hl2 => ?_)
  have e2 := lits_end fL3 (by decide) (by decide) hl2
  simp only [show fL3.length = 7 from rfl] at e2
  refine advSeg_spec t A KB _ pu 7 (by omega) _ _ v7 hv7 (fun v8 hv8 fr8 => ?_)
  refine numSeg_spec t A KB _ (pu + 7) hb e2 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v8 hv8
    (fun v9 e p2 hE he hv9 le9 fr9 => ?_)
  have ep2 := digL_le e2 hE
  have L9 : ∀ y, y ≠ sQf → y ≠ sY → y ≠ sEf → y ≠ sJ → y ≠ sOk → v9.locals.lookup y = v6.locals.lookup y :=
    fun y h1 h2 h3 h4 h5 => by rw [fr9 y h1 h2 h3 h4, fr8 y h4, fr7 y h2 h5]
  refine litSeg_spec t A KB _ p2 hb fL4 _ _ hz v9 hv9 (by simp [fL4]; omega) (fun w hw frw hl3 => ?_)
  have e3 := lits_end fL4 (by decide) (by decide) hl3
  simp only [show fL4.length = 2 from rfl] at e3
  refine finSegK_spec t A KB _ p2 2 (p1 + 6) n e (by omega) _ ?_ w hw
    (by rw [frw _ (by decide) (by decide), L9 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact la6)
    (by rw [frw _ (by decide) (by decide), L9 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lf6)
    (by rw [frw _ (by decide) (by decide)]; exact le9)
  exact Or.inr ⟨p1 + 6, n, e, p2 + 2, us, _, hnl, fastConst_sound hp i n p1 pu e p2 us hl0 hN hl1 hnl hpu hl2 hE hl3,
    by omega, hn, he, by omega, rfl, rfl, rfl, rfl⟩

end ConPanqueque.Front
