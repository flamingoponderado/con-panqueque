import ConPanqueque.T.Big.Div
import ConPanqueque.T.Big.Pow
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `Nat.gcd`

Euclid's algorithm, recursively: `gcd(x, y)` answers `x` when `y = 0`, else `gcd(y, x % y)`, the remainder by the
verified `bigMod` (`dm_spec`, any number of limbs). The recursion is on `y`, which drops at each call (`x % y < y`);
each level allocates only what one `bigMod` allocates.
-/

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

def fGcd := ofString "bigGcd"
def fDm (isMod : Bool) : MlS := if isMod then ofString "bigMod" else ofString "bigDiv"

def gcR := ofString "gcr"
def gcG := ofString "gcg"

@[simp] theorem gc_gR_ne_gG : gcR ≠ gcG := by decide
@[simp] theorem gc_gG_ne_gR : gcG ≠ gcR := by decide
@[simp] theorem gc_gR_ne_rLb : gcR ≠ rLb := by decide
@[simp] theorem gc_rLb_ne_gR : rLb ≠ gcR := by decide
@[simp] theorem gc_gG_ne_rLb : gcG ≠ rLb := by decide
@[simp] theorem gc_rLb_ne_gG : rLb ≠ gcG := by decide
@[simp] theorem gc_gR_ne_rX : gcR ≠ rX := by decide
@[simp] theorem gc_rX_ne_gR : rX ≠ gcR := by decide
@[simp] theorem gc_gG_ne_rX : gcG ≠ rX := by decide
@[simp] theorem gc_rX_ne_gG : rX ≠ gcG := by decide
@[simp] theorem gc_gR_ne_rY : gcR ≠ rY := by decide
@[simp] theorem gc_rY_ne_gR : rY ≠ gcR := by decide
@[simp] theorem gc_gG_ne_rY : gcG ≠ rY := by decide
@[simp] theorem gc_rY_ne_gG : rY ≠ gcG := by decide

def gcdCore : ProgHOL 64 :=
  .seq (.assign .local rLb (.load .one (vv rY)))
  (.ite (.cmp .equal (vv rLb) (.const 0)) (.return (vv rX))
    (.seq (.call (some (some (.local, gcR), none)) (fDm true) [vv rX, vv rY])
    (.seq (.call (some (some (.local, gcG), none)) fGcd [vv rY, vv gcR])
    (.return (vv gcG)))))

def gcdLocals : List MlS := [rLb, gcR, gcG]
def gcdBody (_C : Ctx) : ProgHOL 64 := prologue gcdLocals gcdCore

section
variable {σ : Type}

theorem blk_word {H : List (BitVec 64)} {o a : Nat} (hba : BlkAt H o (limbs a)) (h1 : (limbs a).length ≤ 1) :
    a < B ∧ H[o + (limbs a).length]? = some (BitVec.ofNat 64 a) := by
  have haB1 : a < B := by have := (limbs_length_lt_iff a 1).mp h1; simpa using this
  refine ⟨haB1, ?_⟩
  rcases (by omega : (limbs a).length = 0 ∨ (limbs a).length = 1) with h | h
  · have haz : a = 0 := by have := (limbs_length_lt_iff a 0).mp (by omega); simpa using this
    have := hba.1
    rw [h, Nat.add_zero, this, h, haz]
  · rw [h, show o + 1 = o + 1 + 0 by rfl, hba.2 0 (by omega), limbs_getElem a 0 (by omega)]
    simp only [Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt haB1]

theorem gcd_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gcdLocals → (ctxEnv C ++ dmParams.zip vals).get x = none :=
  Knot.params_none C gcdLocals dmParams vals (by decide) (by decide)

theorem dmBody_H (C : Ctx) (H : List (BitVec 64)) (isMod : Bool) : dmBody (ctxH C H) isMod = dmBody C isMod := rfl

theorem gcd_rec' (a b : Nat) : Nat.gcd a b = Nat.gcd b (a % b) := by
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

theorem gcd_spec_aux (b : Nat) : ∀ (C : Ctx) (hok : CtxOK C)
    (hcd : C.code.lookup (fDm true) = some (dmParams.map (fun p => (p, ShapeHOL.one)), dmBody C true, .one))
    (hcg : C.code.lookup fGcd = some (dmParams.map (fun p => (p, ShapeHOL.one)), gcdBody C, .one))
    (s : AState) (a oa ob : Nat) (hba : BlkAt C.H oa (limbs a)) (hbb : BlkAt C.H ob (limbs b)),
    SpecR (σ := σ) (Pre C s (dmParams.zip [cellA C oa, cellA C ob])) (gcdBody C) s
      (pure (Nat.gcd a b) : AM Nat) (PostH C s) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro C hok hcd hcg s a oa ob hba hbb
  refine specR_prologue (postH_locals C s) (gcd_none C _) ?_
  unfold gcdCore
  have hlb0 : C.H[ob]? = some (BitVec.ofNat 64 (limbs b).length) := by simpa using hbb.1
  refine UD.specR_heapLoadI' rLb (vv rY) ob _ hlb0 (by decide) (by simp +decide [Env.get, dmParams, ctxEnv]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hlb58 := blk_small hok ht0.sr hbb
  by_cases hb0 : (limbs b).length = 0
  · have hbz : b = 0 := by
      have := (limbs_length_lt_iff b 0).mp (by omega); simpa using this
    subst hbz
    refine specR_ifI _ 1 (by simp [sev, Env.get, hb0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    rw [Nat.gcd_zero_right]
    refine specR_returnI _ (cellA C oa) (by simp +decide [sev, Env.get, dmParams, ctxEnv]) (fun t ht => ?_)
    exact ⟨C.H, oa, List.prefix_refl _, rfl, hba, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  have hb0w : BitVec.ofNat 64 (limbs b).length ≠ 0 := fun e => hb0 (by
    have := congrArg BitVec.toNat e; simp at this; omega)
  refine specR_ifI _ 0 (by simp [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hb0w)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, limbs_zero] at hb0; simp at hb0
    · exact h
  refine specR_congr (m' := (fun r => (pure (Nat.gcd b r) : AM Nat) >>= fun _ => (pure (Nat.gcd a b) : AM Nat))
    (a % b)) rfl ?_
  refine specR_callPH (k := fun r => (pure (Nat.gcd b r) : AM Nat) >>= fun _ => (pure (Nat.gcd a b) : AM Nat))
    gcR (fDm true) dmParams _ (dmBody C true) [cellA C oa, cellA C ob] (a % b) (by decide) rfl (by decide)
    hcd ⟨by simp +decide [sev, Env.get, dmParams, ctxEnv], by simp +decide [sev, Env.get, dmParams, ctxEnv], trivial⟩
    (dm_spec C hok s true a b oa ob hba hbb) (fun H1 o1 hp1 hb1 => ?_)
  refine specR_callPH (C := ctxH C H1) (k := fun _ => (pure (Nat.gcd a b) : AM Nat))
    gcG fGcd dmParams _ (gcdBody C) [cellA C ob, cellA C o1] (Nat.gcd b (a % b)) (by decide) rfl (by decide)
    hcg ⟨by simp +decide [sev, Env.get, dmParams, ctxEnv], by simp [sev], trivial⟩
    (ih (a % b) (Nat.mod_lt _ hbpos) (ctxH C H1) (ctxOK_H hok _) (by rw [dmBody_H]; exact hcd) hcg s b ob o1
      (blkAt_mono hbb hp1) hb1) (fun H2 o2 hp2 hb2 => ?_)
  refine specR_returnI _ (cellA C o2) (by simp [sev]; rfl) (fun t ht => ?_)
  rw [gcd_rec' a b]
  exact ⟨H2, o2, hp1.trans hp2, rfl, hb2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩

theorem gcd_spec (C : Ctx) (hok : CtxOK C)
    (hcd : C.code.lookup (fDm true) = some (dmParams.map (fun p => (p, ShapeHOL.one)), dmBody C true, .one))
    (hcg : C.code.lookup fGcd = some (dmParams.map (fun p => (p, ShapeHOL.one)), gcdBody C, .one))
    (s : AState) (a b : Nat) (oa ob : Nat)
    (hba : BlkAt C.H oa (limbs a)) (hbb : BlkAt C.H ob (limbs b)) :
    SpecR (σ := σ) (Pre C s (dmParams.zip [cellA C oa, cellA C ob])) (gcdBody C) s
      (pure (Nat.gcd a b) : AM Nat) (PostH C s) :=
  gcd_spec_aux b C hok hcd hcg s a oa ob hba hbb

end

end ConPanqueque.T.Big
