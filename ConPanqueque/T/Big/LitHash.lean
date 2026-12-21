import ConPanqueque.T.Big.Pow
import ConPanqueque.T.Big.CopyHash
import ConPanqueque.T.Big.LitKey
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.Hash
open ConRon.Arena

/-!
# A literal's limbs copied and hashed by a function of their own

`litHash(x)`: `x` holds the block `[|limbs n|, limbs n…]`. The key `0 :: limbs n` is built in place at the
top of the key heap of the literal tier the intern will insert into (the scratch tier when the flag at `FLe` is
set), after a check that it fits (else it hangs); its limbs are copied by `copyHashLoop`, which folds them into
the literal's hash `nh` and the key hash's fold `fwh` on the way. A fresh three-word block gets
`[nh, fwh, K]`, `K` the key's address. The loop's few words stay in registers in this small function;
inside `litBlk` (the probe and the insert are inlined there) they lived on the stack.
-/

namespace ConPanqueque.T.Big.LitHash

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Big
open ConPanqueque.V.Enc ConPanqueque.VKeyIn

def fLitHash := ofString "litHash"
def lhX := ofString "lhx"
/-- `litBlk`'s local for the block `litHash` answers. -/
def lhR := ofString "lhr"
/-- The scratch flag, the target tier's descriptor, its count word's address, its key heap's end and top. -/
def lhGt := ofString "lgt"
def lhGd := ofString "lgd"
def lhGc := ofString "lgc"
def lhGk := ofString "lgk"
def lhIk := ofString "lik"

def lhLocals : List MlS := [lNn, lEn, lSrc, lDst, lCi, lCz, lCn, lFw, lNh, MixK.lCzm, lhGt, lhGd, lhGc, lhGk, lhIk]
def lhParams : List MlS := [lhX]

def lhCore (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lNn (.load .one (vv lhX)))
  (.seq (.assign .local lEn (.const 3))
  (allocP C lKb (.panop .mul [vv lEn, .const 8])
  (.seq (.assign .local lhGt (.load .one (vv lFle)))
  (.seq (.assign .local lhGd (descK 17 0))
  (.seq (.ite (vv lhGt) (.assign .local lhGd (descK 17 1)) .skip)
  (.seq (.assign .local lhGc (.load .one (.op .add [vv lhGd, .const 24])))
  (.seq (.assign .local lhGk (.load .one (.op .add [vv lhGd, .const 48])))
  (.seq (.assign .local lhIk (.load .one (.op .add [vv lhGc, .const 8])))
  (.seq (.ite (.cmp .lower (.shift .lsr (.op .sub [vv lhGk, vv lhIk]) (.const 3)) (.op .add [vv lNn, .const 1])) hang .skip)
  (.seq (.store (vv lhIk) (.const 0))
  (.seq (.store (.op .add [vv lKb, .const 16]) (vv lhIk))
  (.seq (.assign .local lSrc (.op .add [vv lhX, .const 8]))
  (.seq (.assign .local lDst (.op .add [vv lhIk, .const 8]))
  (.seq (.assign .local lCi (.const 0))
  (.seq (.assign .local lCn (vv lNn))
  (.seq (.assign .local lFw (.const 0))
  (.seq (.assign .local lNh (.const 0))
  (.seq copyHashLoop
  (.seq (.store (vv lKb) (vv lNh))
  (.seq (.store (.op .add [vv lKb, .const 8]) (vv lFw))
  (.return (vv lKb))))))))))))))))))))))

def lhBody (C : Ctx) : ProgHOL 64 := prologue lhLocals (lhCore C)

theorem lhBody_H (C : Ctx) (H : List (BitVec 64)) : lhBody (ctxH C H) = lhBody C := rfl

/-- The block `litHash` builds: the two hashes, then the key's address. -/
def lhBlk (n : Nat) (K : BitVec 64) : List (BitVec 64) := [(foldW (natWords n)).toBitVec, hashF (limbs n), K]

/-- The literal tier an intern from `s` inserts into. -/
def litG (C : Ctx) (s : AState) : VGeo := C.L.geo 17 (if s.store.scratchOn then 1 else 0)

section
variable {σ : Type}

/-- `litHash`'s answer: a fresh block `lhBlk n K` above the caller's heap `H1`, and the key `0 :: limbs n` at
`K`, the old top `KH + 8·hu` of the target tier's key heap (with room for it). -/
def PostLH (C : Ctx) (s : AState) (n : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H1 H2 hu, C.H <+: H1 ∧ H1 <+: H2 ∧ w = cellA C H1.length ∧
    (∀ k, k < 3 → H2[H1.length + k]? = (lhBlk n ((litG C s).KH + BitVec.ofNat 64 (8 * hu)))[k]?) ∧ s' = s ∧
    SR (ctxH C H2) s st ∧ hu + 1 + (limbs n).length ≤ (litG C s).kcap ∧
    ∀ b v, (b, v) ∈ keyM (litG C s) hu (limbs n) → st.memaddrs b ∧ st.memory b = .word v

theorem postLH_locals (C : Ctx) (s : AState) : ∀ (a : Nat) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostLH C s a w s' st → PostLH C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H1, H2, hu, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨H1, H2, hu, h1, h2, h3, h4, h5, sr_of_eq h6 rfl rfl rfl rfl, h7, h8⟩

theorem cellA_addK (C : Ctx) (o k : Nat) : cellA C o + BitVec.ofNat 64 (8 * k) = cellA C (o + k) := by
  unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem lh_spec (C : Ctx) (hok : CtxOK C) (s : AState) (n o : Nat) (hb : BlkAt C.H o (limbs n)) :
    SpecR (Pre (σ := σ) C s [(lhX, cellA C o)]) (lhBody C) s (pure n : AM Nat) (PostLH C s) := by
  refine specR_prologue (postLH_locals C s) (fun x hx => ?_) ?_
  · simp only [lhLocals, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hbl := blkAt_len hb
  have hl0 : C.H[o]? = some (BitVec.ofNat 64 (limbs n).length) := by simpa using hb.1
  refine UD.specR_heapLoadI' lNn (vv lhX) o _ hl0 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lEn (.const 3) (BitVec.ofNat 64 3) (by decide) rfl ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsm := blk_small hok ht0.sr hb
  generalize hL : (limbs n).length = len at hbl hl0 hsm
  refine specR_allocI lKb (.panop .mul [vv lEn, .const 8]) 3 (by omega) (by decide)
    (fun v => by simp +decide [sev, Env.get]) (fun H' ws hpre hwl hcap => ?_)
  have hpl := hpre.length_le
  have eL : ∀ H, (ctxH C H).L = C.L := fun _ => rfl
  -- the target tier and its top, read off the state
  intro t ht
  let T := if s.store.scratchOn then 1 else 0
  have hT2 : T < 2 := by by_cases h : s.store.scratchOn <;> simp [T, h]
  have hgT : litG C s = C.L.geo 17 T := rfl
  obtain ⟨hu, htop, hule, htopd, hdesc⟩ : ∃ hu, t.memory ((C.L.geo 17 T).C + 8) =
      .word ((C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * hu)) ∧ hu ≤ (C.L.geo 17 T).kcap ∧
      t.memaddrs ((C.L.geo 17 T).C + 8) ∧ DescV t (descAddr C.L 17 T) (C.L.geo 17 T) (C.L.base 17 T) :=
    lit_top ht.sr T hT2
  obtain ⟨l1, l2, l3, l4, l5⟩ : (C.L.geo 17 T).KH.toNat + 8 * (C.L.geo 17 T).kcap < 2 ^ 64 ∧
      (C.L.geo 17 T).C.toNat + 16 ≤ (C.L.geo 17 T).S.toNat ∧ (C.L.geo 17 T).S.toNat ≤ (C.L.geo 17 T).R.toNat ∧
      (C.L.geo 17 T).R.toNat ≤ (C.L.geo 17 T).D.toNat ∧ (C.L.geo 17 T).D.toNat ≤ (C.L.geo 17 T).KH.toNat :=
    lit_lay ht.sr T hT2
  let K := (C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * hu)
  let Ke := (C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * (C.L.geo 17 T).kcap)
  let fW : BitVec 64 := if s.store.scratchOn then 1 else 0
  have tK : ∀ k, k ≤ (C.L.geo 17 T).kcap → ((C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * k)).toNat = (C.L.geo 17 T).KH.toNat + 8 * k := fun k hk => tn _ _ (by omega)
  have tC8 : ((C.L.geo 17 T).C + 8).toNat = (C.L.geo 17 T).C.toNat + 8 := tn8 _ (by omega)
  let M0 : Mem := [(C.FLe, fW), (descAddr C.L 17 T + 24, (C.L.geo 17 T).C), (descAddr C.L 17 T + 48, Ke), ((C.L.geo 17 T).C + 8, K)]
  have hM0 : ∀ a v, (a, v) ∈ M0 → t.memaddrs a ∧ t.memory a = .word v := by
    intro a v ha
    simp only [M0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht.sr.rep.e.fl
    · exact hdesc 3 (by decide)
    · exact hdesc 6 (by decide)
    · exact ⟨htopd, htop⟩
  let Γ2 := (lKb, cellA C H'.length) :: (lEn, BitVec.ofNat 64 3) :: (lNn, BitVec.ofNat 64 len) ::
    (ctxEnv C ++ [(lhX, cellA C o)])
  suffices H : SpecR (Inv (ctxH C (H' ++ ws)) s Γ2 M0 (ctxLocals ++ lhLocals)) _ s (pure n : AM Nat) (PostLH C s) from
    H t ⟨ht.sr, ht.env, hM0, ht.decl⟩
  -- the flag and the descriptor
  refine specR_step (step_loadI lhGt (vv lFle) C.FLe fW (by decide) (by simp +decide [sev, Env.get, Γ2, ctxEnv])
    (by simp [M0])) ?_
  refine specR_assignI lhGd (descK 17 0) (descAddr C.L 17 0) (by decide)
    (by simp +decide [sev, Env.get, Γ2, ctxEnv, descK, descAddr]) ?_
  refine specR_step (step_ifCH (vv lhGt) fW (by simp +decide [sev, Env.get]) (Q := Inv (ctxH C (H' ++ ws)) s
      ((lhGd, descAddr C.L 17 T) :: (lhGt, fW) :: Γ2) M0 (ctxLocals ++ lhLocals)) (fun hw => ?_) (fun hw => ?_)) ?_
  · have hon : s.store.scratchOn = true := by
      by_contra hc; simp [fW, hc] at hw
    refine step_mono (step_assignI lhGd (descK 17 1) (descAddr C.L 17 1) (by decide)
      (by simp +decide [sev, Env.get, Γ2, ctxEnv, descK, descAddr])) (fun _ h => h) (fun u hu' => inv_envMono hu' ?_)
    intro z v hz
    simp only [T, hon, ↓reduceIte] at hz
    simp only [Env.get_cons] at hz ⊢
    by_cases e : z = lhGd
    · simp only [e, ite_true] at hz ⊢; exact hz
    · simp only [e, ite_false] at hz ⊢
      by_cases e2 : z = lhGt
      · simp only [e2, ite_true] at hz ⊢; exact hz
      · simp only [e2, ite_false] at hz ⊢; exact hz
  · have hon : s.store.scratchOn = false := by
      by_contra hc; simp [fW, hc] at hw
    refine step_skipK (fun u hu' => inv_envMono hu' ?_)
    intro z v hz
    simp only [T, hon, Bool.false_eq_true, ↓reduceIte] at hz
    simp only [Env.get_cons] at hz ⊢
    by_cases e : z = lhGd
    · simp only [e, ite_true] at hz ⊢; exact hz
    · simp only [e, ite_false] at hz ⊢
      by_cases e2 : z = lhGd
      · exact absurd e2 e
      · by_cases e3 : z = lhGt
        · simp only [e3, ite_true] at hz ⊢; exact hz
        · simp only [e3, ite_false] at hz ⊢; exact hz
  -- the target tier's count address, key-heap end and top
  refine specR_step (step_loadI lhGc _ (descAddr C.L 17 T + 24) (C.L.geo 17 T).C (by decide) (by simp +decide [sev, Env.get]) (by simp [M0])) ?_
  refine specR_step (step_loadI lhGk _ (descAddr C.L 17 T + 48) Ke (by decide) (by simp +decide [sev, Env.get]) (by simp [M0])) ?_
  refine specR_step (step_loadI lhIk _ ((C.L.geo 17 T).C + 8) K (by decide) (by simp +decide [sev, Env.get]) (by simp [M0])) ?_
  -- room for the key
  have hroomv : (Ke - K) >>> (3 : Nat) = BitVec.ofNat 64 ((C.L.geo 17 T).kcap - hu) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, tK _ (Nat.le_refl _),
      tK _ hule, toNat_ofNat_lt _ (by omega), Nat.shiftRight_eq_div_pow]
    omega
  refine specR_hangIfI _ (if (C.L.geo 17 T).kcap - hu < len + 1 then 1 else 0) (by
    simp only [sev, Env.get, Γ2, List.cons_append, beq_iff_eq]
    simp +decide [hroomv]
    rw [word_add1_eq]
    have e : (BitVec.ofNat 64 ((C.L.geo 17 T).kcap - hu) < BitVec.ofNat 64 (len + 1)) ↔ (C.L.geo 17 T).kcap - hu < len + 1 := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : (C.L.geo 17 T).kcap - hu < len + 1
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hroomv, e.mpr h, h]
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hroomv, (not_congr e).mpr h, h]) (fun hv => ?_)
  have hfit : hu + 1 + len ≤ (C.L.geo 17 T).kcap := by
    by_contra hc; simp [show (C.L.geo 17 T).kcap - hu < len + 1 by omega] at hv
  -- the key's leading zero, at the old top
  have hKn : K.toNat = (C.L.geo 17 T).KH.toNat + 8 * hu := tK _ hule
  have hinR : ∀ k, hu ≤ k → k < (C.L.geo 17 T).kcap → inR (C.L.geo 17 T) ((C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * k)) := fun k h1 h2 =>
    ⟨by rw [tK _ (by omega)]; omega, by rw [tK _ (by omega)]; omega⟩
  have hKin : inR (C.L.geo 17 T) K := hinR hu (Nat.le_refl _) (by omega)
  have hFL : ¬ inR (C.L.geo 17 T) C.FLe := by
    have := hok.sepLit.fls C.FLe (Or.inr (Or.inr (Or.inr rfl)))
    by_cases h : s.store.scratchOn
    · simp only [T, h, ↓reduceIte]; exact this.2.1
    · simp only [T, h, Bool.false_eq_true, ↓reduceIte]; exact this.1
  have hDs : ∀ m, m < 8 → ¬ inR (C.L.geo 17 T) (descAddr C.L 17 T + BitVec.ofNat 64 (8 * m)) := by
    intro m hm
    have := hok.sepLit.dsc 17 T m (by decide) hT2 hm
    by_cases h : s.store.scratchOn
    · simp only [T, h, ↓reduceIte] at this ⊢; exact this.2.1
    · simp only [T, h, Bool.false_eq_true, ↓reduceIte] at this ⊢; exact this.1
  refine specR_step (step_storeFreeI (C := ctxH C (H' ++ ws)) (ctxOK_H hok _) T hT2 K (M' := (K, 0) :: M0)
    (by simp [M0, ctxH]) (vv lhIk) (.const 0) K 0
    (by simp +decide [sev, Env.get]) rfl hu (by show hu < (C.L.geo 17 T).kcap; omega) rfl (Nat.le_refl _) (fun b v hb => ?_)) ?_
  · simp only [List.mem_cons, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | hb
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨hb, ?_⟩
      simp only [M0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact fun e => hFL (e ▸ hKin)
      · exact fun e => hDs 3 (by decide) (e ▸ hKin)
      · exact fun e => hDs 6 (by decide) (e ▸ hKin)
      · exact ne_of_toNat (by rw [tC8, hKn]; omega)
  -- drop the flag and descriptor facts; the block's third word is the key's address
  refine specR_memWeak (M' := [(K, 0), ((C.L.geo 17 T).C + 8, K)]) (fun a v ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with h | h
    · exact Or.inl h
    · rw [h]; exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?_
  have hj : H'.length + 2 < (ctxH C (H' ++ ws)).H.length := by show _ < (H' ++ ws).length; simp; omega
  have hC8in : inR (C.L.geo 17 T) ((C.L.geo 17 T).C + 8) := ⟨by rw [tC8]; omega, by rw [tC8]; omega⟩
  have hM1 : ∀ a v, (a, v) ∈ [(K, (0 : BitVec 64)), ((C.L.geo 17 T).C + 8, K)] → inAny C.L a := by
    intro a v ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨17, T, by decide, hT2, hKin⟩
    · exact ⟨17, T, by decide, hT2, hC8in⟩
  refine specR_heapStoreOI (ctxOK_H hok _) (.op .add [vv lKb, .const 16]) (vv lhIk) _ hj K
    (by simp +decide [sev, Env.get, Γ2]; exact cellA_addK C _ 2) (by simp +decide [sev, Env.get]) hM1 ?_
  let B0 := (H' ++ ws).set (H'.length + 2) K
  have hB0 : B0.length = H'.length + 3 := by simp [B0, hwl]
  refine specR_assignI lSrc _ (cellA C (o + 1 + 0)) (by decide)
    (by simp +decide [sev, Env.get, Γ2, ctxEnv]; exact cellA_add8 C _) ?_
  refine specR_assignI lDst _ ((C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * (hu + 1 + 0))) (by decide)
    (by simp +decide [sev, Env.get]; exact add8_succ (C.L.geo 17 T).KH hu) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_assignI lCn (vv lNn) (BitVec.ofNat 64 len) (by decide) (by simp +decide [sev, Env.get, Γ2]) ?_
  refine specR_assignI lFw (.const 0) (0 : BitVec 64) (by decide) rfl ?_
  refine specR_assignI lNh (.const 0) (0 : BitVec 64) (by decide) rfl ?_
  let Γc : Env := [(lCn, BitVec.ofNat 64 len), (lKb, cellA C H'.length)]
  refine specR_envWeak (Γb := (lCi, BitVec.ofNat 64 0) :: (lDst, (C.L.geo 17 T).KH + BitVec.ofNat 64 (8 * (hu + 1 + 0))) ::
    (lSrc, cellA C (o + 1 + 0)) :: (lFw, 0) :: (lNh, 0) :: Γc) (fun z v hz => ?_) ?_
  · simp only [Γc, Env.get_cons] at hz ⊢
    by_cases e10 : z = lFw
    · subst e10; simpa +decide using hz
    by_cases e11 : z = lNh
    · subst e11; simpa +decide using hz
    by_cases e1 : z = lCi
    · subst e1; simpa +decide using hz
    by_cases e2 : z = lDst
    · subst e2; simpa +decide using hz
    by_cases e3 : z = lSrc
    · subst e3; simpa +decide using hz
    by_cases e4 : z = lCn
    · subst e4; simpa +decide using hz
    by_cases e5 : z = lKb
    · subst e5; simpa +decide [Γ2, ctxEnv] using hz
    simp +decide [e1, e2, e3, e4, e5, e10, e11, Env.get] at hz
  have hlw : (natWords n).map UInt64.toBitVec = limbs n := natWords_limbs n
  have hln : (natWords n).length = (limbs n).length := by rw [← hlw, List.length_map]
  have hsrc : ∀ j (hj : j < (natWords n).length), (ctxH C B0).H[o + 1 + j]? = some (natWords n)[j].toBitVec := by
    intro j hj
    have hj' : j < (limbs n).length := by rw [← hln]; exact hj
    have e1 : B0[o + 1 + j]? = (H' ++ ws)[o + 1 + j]? := List.getElem?_set_ne (by omega)
    show B0[o + 1 + j]? = _
    rw [e1, List.getElem?_append_left (by omega)]
    obtain ⟨r, hr⟩ := hpre
    rw [← hr, List.getElem?_append_left (by omega), hb.2 j hj']
    have e2 : (limbs n)[j]? = some (natWords n)[j].toBitVec := by
      rw [← hlw, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    rw [List.getElem?_eq_getElem hj'] at e2; exact e2
  refine specR_copyHashKI (C := ctxH C B0) (ctxOK_H hok _) T hT2 K [(K, 0), ((C.L.geo 17 T).C + 8, K)] (by simp only [eL]; simp) (natWords n)
    (o + 1) (hu + 1) (by decide) (by decide) hsrc (by rw [eL, hln, hL]; omega) l1 (by rw [eL, hKn]; omega)
    (fun b v hb i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ne_of_toNat (by rw [eL, hKn, tK _ (by rw [hln, hL] at hi; omega)]; omega)
      · exact ne_of_toNat (by rw [eL, tC8, tK _ (by rw [hln, hL] at hi; omega)]; omega))
    (by rw [hln, hL]; omega) (by simp [Γc, Env.get, hln, hL]) (by simp +decide [Γc, Env.get])
    (by simp +decide [Γc, Env.get]) ?_
  rw [hlw, hln, hL]
  -- the two hashes into the block
  have hMk : ∀ a v, (a, v) ∈ keyF (C.L.geo 17 T).KH (hu + 1) (limbs n) len ++ [(K, (0 : BitVec 64)), ((C.L.geo 17 T).C + 8, K)] → inAny C.L a := by
    intro a v ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨j, hj, rfl⟩ := keyF_addr (C.L.geo 17 T).KH (hu + 1) (limbs n) len a v ha
      exact ⟨17, T, by decide, hT2, hinR _ (by omega) (by omega)⟩
    · exact hM1 a v ha
  have hj0 : H'.length < (ctxH C B0).H.length := by show _ < B0.length; rw [hB0]; omega
  refine specR_heapStoreOI (ctxOK_H hok _) (vv lKb) (vv lNh) _ hj0 (foldW (natWords n)).toBitVec
    (by simp +decide [sev, Env.get, Γc]; rfl) (by simp +decide [sev, Env.get]) hMk ?_
  let B1 := B0.set H'.length (foldW (natWords n)).toBitVec
  have hj1 : H'.length + 1 < (ctxH C B1).H.length := by show _ < B1.length; simp [B1, hB0]
  refine specR_heapStoreOI (ctxOK_H hok _) (.op .add [vv lKb, .const 8]) (vv lFw) _ hj1 (hashF (limbs n))
    (by simp +decide [sev, Env.get, Γc]; exact cellA_add8 C _) (by simp +decide [sev, Env.get]) hMk ?_
  let B2 := B1.set (H'.length + 1) (hashF (limbs n))
  refine specR_returnI _ (cellA C H'.length) (by simp +decide [sev, Env.get, Γc]) (fun t ht => ?_)
  have hp0 : H' <+: B0 := prefix_set_ge (List.prefix_append H' ws) _ (by omega) _
  have hp2 : H' <+: B2 := prefix_set_ge (prefix_set_ge hp0 _ (Nat.le_refl _) _) _ (by omega) _
  refine ⟨H', B2, hu, hpre, hp2, rfl, fun k hk => ?_, rfl, sr_of_eq ht.sr rfl rfl rfl rfl,
    by rw [hgT, hL]; exact hfit, fun b v hb => ?_⟩
  · have hB2 : ∀ j, B2[j]? = if j = H'.length + 1 then some (hashF (limbs n)) else
        if j = H'.length then some (foldW (natWords n)).toBitVec else B0[j]? := by
      intro j
      simp only [B2, B1]
      by_cases e1 : j = H'.length + 1
      · subst e1; rw [List.getElem?_set_self (by simp [hB0])]; simp
      by_cases e2 : j = H'.length
      · subst e2; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hB0]; omega)]; simp
      rw [List.getElem?_set_ne (Ne.symm e1), List.getElem?_set_ne (Ne.symm e2)]; simp [e1, e2]
    rw [hB2]
    rcases k with _ | _ | _ | k
    · simp [lhBlk]
    · simp [lhBlk]
    · simp only [show ¬ (H'.length + 2 = H'.length + 1) by omega, show ¬ (H'.length + 2 = H'.length) by omega, ite_false]
      simp only [B0]; rw [List.getElem?_set_self (by simp; omega)]; rfl
    · omega
  · have := ht.mem b v (by rw [hgT] at hb; unfold keyM at hb; rw [hL] at hb; exact hb)
    exact ⟨this.1, this.2⟩

end

end ConPanqueque.T.Big.LitHash
