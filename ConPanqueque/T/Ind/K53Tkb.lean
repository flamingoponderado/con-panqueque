import ConPanqueque.T.Ind.EraseFVars
import ConPanqueque.T.Ind.PiCount

/-!
# A block's elements (`ElemsAt`) and slice (`blockSlice`)

Split from `K53` so that the nested positivity group (below `CheckPos`) can use them.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-- The elements of a block at `pa` from position `0` are `xs` (the block may hold more). -/
def ElemsAt (H : List (BitVec 64)) (pa : Nat) (xs : List EIdx) : Prop :=
  ∀ j (hj : j < xs.length), H[pa + 1 + j]? = some (Enc.idxW xs[j])

theorem elemsAt_mono {H H' : List (BitVec 64)} (hp : H <+: H') {pa : Nat} {xs : List EIdx} (h : ElemsAt H pa xs) :
    ElemsAt H' pa xs := fun j hj => get_prefix (h j hj) hp

theorem elemsAt_of_blk {H : List (BitVec 64)} {pa : Nat} {xs : List EIdx} {ys : List (BitVec 64)}
    (h : BlkAt H pa (xs.map Enc.idxW ++ ys)) : ElemsAt H pa xs := fun j hj => by
  have := h.2 j (by simp; omega)
  rwa [List.getElem_append_left (by simpa using hj), List.getElem_map] at this

theorem elemsAt_bound {H : List (BitVec 64)} {pa : Nat} {xs : List EIdx} (h : ElemsAt H pa xs) (j : Nat)
    (hj : j < xs.length) : pa + 1 + j < H.length := (List.getElem?_eq_some_iff.mp (h j hj)).1

/-! ## A block's slice -/

def tkbA := ofString "tkb_a"
def tkbI := ofString "tkb_i"
def tkbN := ofString "tkb_n"
def tkbX := ofString "tkb_x"
def fTkb := ofString "blockSlice"

def tkbParams : List MlS := [tkbA, tkbI, tkbN]
def tkbLocals : List MlS := gaaLocals ++ [tkbX]

def tkbBody (C : Ctx) : ProgHOL 64 := prologue tkbLocals
  (.ite (.cmp .lower (vv tkbI) (vv tkbN))
    (.seq (.assign .local tkbX (.load .one (.op .add [vv tkbA, .op .add [.panop .mul [vv tkbI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, ExS.lY), none)) fTkb [vv tkbA, .op .add [vv tkbI, .const 1], vv tkbN])
      (prependP C tkbX)))
    (alloc1 C lW (.const 0) (.return (vv lW))))

section
variable {σ : Type}

theorem tkb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tkbLocals → (ctxEnv C ++ tkbParams.zip vals).get x = none :=
  Knot.params_none C tkbLocals tkbParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`(xs.take n).drop i`**, a fresh block (the state kept). -/
theorem tkb_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fTkb = some (tkbParams.map (fun p => (p, ShapeHOL.one)), tkbBody C, .one))
    (xs : List EIdx) (pa n : Nat) (hn : n ≤ xs.length) (hxl : xs.length < 2 ^ 61) (H0 : List (BitVec 64))
    (hp0 : C.H <+: H0) (hA : ElemsAt H0 pa xs) :
    ∀ f i (H : List (BitVec 64)) (s : AState), n - i = f → i ≤ n → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (tkbParams.zip [cellA C pa, BitVec.ofNat 64 i, BitVec.ofNat 64 n]))
        (tkbBody C) s (pure ((xs.take n).drop i)) (PostA (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp
    have hin : i = n := by omega
    subst hin
    refine specR_prologue (postA_locals _) (tkb_none _ _) ?_
    have hlw := nd_lt_iff i i (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, tkbParams, ctxEnv]; simp +decide [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_of_length_le (show ((xs.take i).length ≤ i) by simp)]
    refine specR_alloc1I (ctxOK_H hok H) lW (.const 0) 0 (by decide) (fun _ => rfl) (fun H2 ws hp2 hws => ?_)
    have hg : ((H2 ++ ws).set H2.length (0 : BitVec 64))[H2.length]? = some 0 := List.getElem?_set_self (by simp [hws])
    have hpr' : H2 <+: (H2 ++ ws).set H2.length (0 : BitVec 64) := prefix_set (List.prefix_append _ _) (Nat.le_refl _) _
    exact specR_returnI _ (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨_, H2.length,
      (hp2 : H <+: H2).trans hpr', rfl, ⟨by simpa using hg, fun i hi => absurd hi (by simp)⟩,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp
    have hin : i < n := by omega
    refine specR_prologue (postA_locals _) (tkb_none _ _) ?_
    have hlw := nd_lt_iff i n (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, tkbParams, ctxEnv]; simp +decide [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := hA i (by omega)
    refine UD.specR_heapLoadI' (C := ctxH C H) tkbX _ (pa + 1 + i) _ (get_prefix hx hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, tkbParams, ctxEnv]; exact cellA_mulIdx C pa i (by omega)) ?_
    have hdc : (xs.take n).drop i = xs[i] :: (xs.take n).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [hdc]
    refine specR_congr (m' := (pure ((xs.take n).drop (i + 1)) : AM (List EIdx)) >>= fun r => pure (xs[i] :: r))
      (by simp) ?_
    refine specR_callNIH (C := ctxH C H) ExS.lY fTkb tkbParams [vv tkbA, .op .add [vv tkbI, .const 1], vv tkbN]
      (tkbBody C) [cellA C pa, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 n] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, tkbParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, tkbParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, tkbParams, ctxEnv], trivial⟩
      (PostA (ctxH C H)) (fun rs w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (rs.map Enc.idxW))
      (fun rs w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tkbParams _ rfl hlk)
        (ih (i + 1) H s (by omega) (by omega) hp))
      (fun rs w s2 H2 hp2 ⟨oy, hw, hry⟩ => ?_)
    subst hw
    have hp2' : H <+: H2 := hp2
    refine ExPre.prepend_spec C hok (H := H2) tkbX (Enc.idxW xs[i]) oy (rs.map Enc.idxW) (by decide)
      (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons]) hry (by decide)
      (by simp +decide [Env.get_cons, Env.get, tkbParams, ctxEnv]) (by decide) (fun H' o t hp' hb hsr => ?_)
    exact ⟨H', o, hp2'.trans hp', rfl, by simpa using hb, hsr⟩

end

end ConPanqueque.T.Ind
