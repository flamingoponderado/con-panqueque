import ConPanqueque.T.Ind.FormerTys
import ConPanqueque.T.Ind.AnnEqRec

/-!
# Some class outside the block (GENERAL.md §17 step 8)

`anoBody` (params `[oms, i, n]`): `1` when some class of the class block from `i` on has no member (member word
`0`), else `0`: the twin's `ms.any (·.member.isNone)`, the elimination guard's nested bit.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def anoOms := ofString "ano_oms"
def anoI := ofString "ano_i"
def anoN := ofString "ano_n"
def anoOp := ofString "ano_op"
def anoMw := ofString "ano_mw"
def anoR := ofString "ano_r"
def fAno := ofString "anyOutside"

def anoParams : List MlS := [anoOms, anoI, anoN]
def anoLocals : List MlS := [anoOp, anoMw, anoR]

def anoBody : ProgHOL 64 := prologue anoLocals
  (.ite (.cmp .lower (vv anoI) (vv anoN))
    (.seq (.assign .local anoOp (.load .one (.op .add [vv anoOms, .op .add [.panop .mul [vv anoI, .const 8], .const 8]])))
    (.seq (.assign .local anoMw (.load .one (.op .add [vv anoOp, .const 16])))
    (.ite (.cmp .equal (vv anoMw) (.const 0)) (.return (.const 1))
      (.seq (.call (some (some (.local, anoR), none)) fAno [vv anoOms, .op .add [vv anoI, .const 1], vv anoN])
        (.return (vv anoR))))))
    (.return (.const 0)))

section
variable {σ : Type}

/-- A boolean answer, the heap unchanged. -/
def PostBH (C : Ctx) (r : Bool) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop := w = boolW r ∧ SR C s' st

theorem postBH_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostBH C a w s' st → PostBH C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩


theorem ano_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ anoLocals → (ctxEnv C ++ anoParams.zip vals).get x = none :=
  Knot.params_none C anoLocals anoParams vals (by decide) (by decide)

/-- **Some class from `i` on has no member.** -/
theorem ano_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fAno = some (anoParams.map (fun p => (p, ShapeHOL.one)), anoBody, .one))
    (ms : List TargetMajor) (oms : Nat) (H : List (BitVec 64)) (hT : TMBlkR C H oms ms) (hmsl : ms.length < 2 ^ 58) :
    ∀ f i (s : AState), ms.length - i = f → i ≤ ms.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (anoParams.zip [cellA C oms, BitVec.ofNat 64 i, BitVec.ofNat 64 ms.length]))
        anoBody s (pure ((ms.drop i).any (·.member.isNone))) (PostBH (ctxH C H)) := by
  obtain ⟨ps, hpsl, hpsb, hpsr⟩ := hT
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = ms.length := by omega
    subst hin
    refine specR_prologue (postBH_locals _) (ano_none _ _) ?_
    have hlw := nd_lt_iff ms.length ms.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, anoParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hil : i < ms.length := by omega
    refine specR_prologue (postBH_locals _) (ano_none _ _) ?_
    have hlw := nd_lt_iff i ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, anoParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨op, hop, hrep⟩ := hpsr i hil
    have hio : i < ps.length := by omega
    have hpe := hpsb.2 i (by simp; omega)
    simp only [List.getElem_map] at hpe
    have hpi : ps[i] = op := by simpa [List.getElem?_eq_getElem hio] using hop
    rw [hpi] at hpe
    obtain ⟨-, -, -, -, -, -, -, -, hmw, hmb⟩ := hrep
    refine UD.specR_heapLoadI' (C := ctxH C H) anoOp _ (oms + 1 + i) _ hpe (by decide)
      (by simp +decide [sev, Env.get, anoParams, ctxEnv]; exact cellA_mulIdx C oms i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) anoMw _ (op + 2) _ hmw (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C op 2) ?_
    rw [List.drop_eq_getElem_cons hil, List.any_cons]
    generalize hmem : ms[i].member = mb at hmw hmb
    rcases mb with _ | t
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Option.isNone_none, Bool.true_or]
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have htb := hmb t rfl
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Option.isNone_some, Bool.false_or]
    refine specR_congr (m' := pure ((ms.drop (i + 1)).any (·.member.isNone)) >>= fun r => pure r) (by rw [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H) anoR fAno anoParams [vv anoOms, .op .add [vv anoI, .const 1], vv anoN]
      anoBody [cellA C oms, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, anoParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, anoParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, anoParams, ctxEnv], trivial⟩
      (PostBH (ctxH C H)) (fun r w _ H' => H' = H ∧ w = boolW r)
      (fun r w s' st ⟨hw, hsr⟩ => ⟨H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu anoParams _ rfl hlk)
        (ih (i + 1) s (by omega) (by omega)))
      (fun r w s3 H3 hp3 ⟨eH, hw⟩ => ?_)
    subst eH hw
    exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
