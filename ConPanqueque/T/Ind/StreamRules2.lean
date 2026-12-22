import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.Ind.RecTyCheck
import ConPanqueque.T.Ind.StreamChk

/-!
# `streamRulesCheck` with the twin's `ruleAgree`

`sr2Body`: as `srrBody`, but a right-hand side that is not the generated one is compared up to definitional
equality (`rag`, the twin's `ruleAgree`) at the generated constant's level parameters (block word `sr2Lg`, which must
be the record's, `sr2Lr`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def sr2W := ofString "sr2_w"
def sr2G := ofString "sr2_g"
def sr2I := ofString "sr2_i"
def sr2N := ofString "sr2_n"
def sr2P := ofString "sr2_p"
def sr2R := ofString "sr2_r"
def sr2F := ofString "sr2_f"
def sr2H := ofString "sr2_h"
def sr2K := ofString "sr2_k"
def sr2Y := ofString "sr2_y"
def sr2Gv := ofString "sr2_gv"
def sr2X := ofString "sr2_x"
def sr2Lg := ofString "sr2_lg"
def sr2Lr := ofString "sr2_lr"
def fSr2 := ofString "streamRulesCheckD"

def sr2Params : List MlS := [sr2W, sr2G, sr2I, sr2N, sr2P, sr2Lg, sr2Lr]
def sr2Locals : List MlS := [sr2R, sr2F, sr2H, sr2K, sr2Y, sr2Gv, sr2X]

def sr2Body : ProgHOL 64 := prologue sr2Locals
  (.ite (.cmp .lower (vv sr2I) (vv sr2N))
    (.seq (.assign .local sr2R (.load .one (.op .add [vv sr2W, .op .add [.panop .mul [vv sr2I, .const 8], .const 8]])))
    (.seq (.assign .local sr2F (.load .one (.op .add [vv sr2R, .const 8])))
    (.seq (.assign .local sr2H (.load .one (.op .add [vv sr2R, .const 40])))
    (.seq (.assign .local sr2K (.op .add [vv sr2P, vv sr2F]))
    (.seq (.call (some (some (.local, sr2Y), none)) fStripLams [vv sr2K, vv sr2H])
    (.ite (.cmp .equal (vv sr2Y) (.const 0)) hang
    (.seq (.assign .local sr2Gv (.load .one (.op .add [vv sr2G, .op .add [.panop .mul [vv sr2I, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, sr2X), none)) fRag [vv sr2H, vv sr2Gv, vv sr2Lg, vv sr2Lr])
    (.seq (.call (some (some (.local, sr2X), none)) fSr2
      [vv sr2W, vv sr2G, .op .add [vv sr2I, .const 1], vv sr2N, vv sr2P, vv sr2Lg, vv sr2Lr])
      (.return (.const 0)))))))))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem sr2_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sr2Locals → (ctxEnv C ++ sr2Params.zip vals).get x = none :=
  Knot.params_none C sr2Locals sr2Params vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`streamRulesCheck`** from position `i` on (each rule's right-hand side the generated one). -/
theorem streamRulesCheck_cons (mode : ConLeche.CheckMode) (fe : IFEnv) (lps : List NIdx) (rP : Nat) (r : IRecRule)
    (rs : List IRecRule) (g : EIdx) (gs : List EIdx) :
    streamRulesCheck mode fe lps rP (r :: rs) (g :: gs) = (ruleBinds rP r >>= fun _ =>
      (unless r.rhs == g do ruleAgree mode fe lps r.rhs g) >>= fun _ => streamRulesCheck mode fe lps rP rs gs) := by
  simp only [streamRulesCheck]; split <;> simp

theorem sr2_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hs : C.side = false)
    (hcs : C.code.lookup fStripLams = some ([(pFu, .one), (pH, .one)], stripBody C fStripLams 5, .one))
    (hc : C.code.lookup fSr2 = some (sr2Params.map (fun p => (p, ShapeHOL.one)), sr2Body, .one))
    (mode : ConLeche.CheckMode) (hrag : RAGCodes mode C) (lpsG lpsR : List NIdx) (wg wr : BitVec 64)
    (hG : ENList C.HB C.H wg lpsG) (hR : ENList C.HB C.H wr lpsR) (hlr : lpsR.length < 2 ^ 59)
    (ks : List ConLeche.Name) (hkl : ks.length = lpsR.length)
    (hks : ∀ j (hj : j < lpsR.length), denoteN C.St.ns lpsR[j] = some (ks[j]'(by omega)))
    (rP : Nat) (hrP : rP < 2 ^ 62)
    (rs : List IRecRule) (orl : Nat)
    (hr : ∀ i (hi : i < rs.length), ∃ q, C.H[orl + 1 + i]? = some (cellA C q) ∧ RuleE C.HB C.H q rs[i])
    (gs : List EIdx) (og : Nat)
    (hg : ∀ i (hi : i < gs.length), C.H[og + 1 + i]? = some (Enc.idxW gs[i])) (hlen : rs.length = gs.length)
    (hgl : gs.length < 2 ^ 58) :
    ∀ f i (H : List (BitVec 64)) (s : AState), gs.length - i = f → i ≤ gs.length → C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (sr2Params.zip [cellA C orl, cellA C og, BitVec.ofNat 64 i, BitVec.ofNat 64 gs.length,
        BitVec.ofNat 64 rP, wg, wr])) sr2Body s (streamRulesCheck mode C.fe lpsG rP (rs.drop i) (gs.drop i))
        (Decl.PostU (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp
    have hin : i = gs.length := by omega
    subst hin
    refine specR_prologue (Decl.postU_locals _) (sr2_none _ _) ?_
    have hlw := nd_lt_iff gs.length gs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sr2Params, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, show rs.drop gs.length = [] by simp [hlen]]
    simp only [streamRulesCheck]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp
    have hin : i < gs.length := by omega
    have hir : i < rs.length := by omega
    refine specR_prologue (Decl.postU_locals _) (sr2_none _ _) ?_
    have hlw := nd_lt_iff i gs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sr2Params, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨q, hq, hrq⟩ := hr i hir
    obtain ⟨-, ⟨hnf, hnfb⟩, -, hrh⟩ := hrq
    refine UD.specR_heapLoadI' (C := ctxH C H) sr2R _ (orl + 1 + i) _ (get_prefix hq hp) (by decide)
      (by simp +decide [sev, Env.get, sr2Params, ctxEnv]; exact cellA_mulIdx C orl i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sr2F _ (q + 1) _ (get_prefix hnf hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C q) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sr2H _ (q + 5) _ (get_prefix hrh hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C q 5) ?_
    refine specR_assignI sr2K _ (BitVec.ofNat 64 (rP + rs[i].nfields)) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv]; rw [BitVec.ofNat_add]) ?_
    rw [List.drop_eq_getElem_cons hir, List.drop_eq_getElem_cons hin]
    rw [streamRulesCheck_cons]
    simp only [ruleBinds, bind_assoc]
    refine specR_callNIH (C := ctxH C H) sr2Y fStripLams [pFu, pH] [vv sr2K, vv sr2H] (stripBody C fStripLams 5)
      [BitVec.ofNat 64 (rP + rs[i].nfields), Enc.idxW rs[i].rhs] (by decide) rfl (by decide) hcs
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostSP (ctxH C H)) (fun o w s' H' => (o = none → w = 0) ∧
        ∀ tys b, o = some (tys, b) → ∃ ob', w = cellA C ob' ∧ BlkAt H' ob' (tys.map Enc.idxW ++ [Enc.idxW b]))
      (fun o w s' st ⟨H', hp', hs', h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hs'⟩)
      (fun u hu _ hlk => fun w hw => by
        subst hw; exact stripLams_spec C hok hcs (rP + rs[i].nfields) (by omega) H s rs[i].rhs _ (pre_of_lookups hu [pFu, pH] _ rfl hlk))
      (fun o w s1 H1 hp1 ⟨hn0, hsm⟩ => ?_)
    have hpH1 : H <+: H1 := hp1
    rcases o with _ | ⟨tys, bb⟩
    · have e0 := hn0 rfl
      subst e0
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    obtain ⟨ob', rfl, hblk⟩ := hsm tys bb rfl
    refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
    have hol := blkAt_lt hblk
    have hHN' : H1.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hne : cellA C ob' ≠ 0 := cellA_ne0 C hok ob' (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    try simp only [pure_bind]
    have hgi := hg i (by omega)
    try simp only [List.getElem_map] at hgi
    refine UD.specR_heapLoadI' (C := ctxH C H1) sr2Gv _ (og + 1 + i) _ (get_prefix hgi (hp.trans hpH1)) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv]; exact cellA_mulIdx C og i (by omega)) ?_
    have hpC1 : C.H <+: H1 := hp.trans hpH1
    refine specR_callNIH (C := ctxH C H1) sr2X fRag ragParams [vv sr2H, vv sr2Gv, vv sr2Lg, vv sr2Lr] ragBody
      [Enc.idxW rs[i].rhs, Enc.idxW gs[i], wg, wr] (by decide) rfl (by decide) hrag.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ragParams _ rfl hlk)
        (rag_spec mode ra (ctxH C H1) (ctxOK_H hok H1) hs (by ctx_trg hrag) lpsG lpsR wg wr (enlist_mono hpC1 hG)
          (enlist_mono hpC1 hR) hlr ks hkl hks rs[i].rhs gs[i] s1))
      (fun _ w s2 H2 hp2 _ => ?_)
    have hp2' : H1 <+: H2 := hp2
    refine specR_congr (m' := streamRulesCheck mode C.fe lpsG rP (rs.drop (i + 1)) (gs.drop (i + 1)) >>= fun r => pure r)
      (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H2) sr2X fSr2 sr2Params
      [vv sr2W, vv sr2G, .op .add [vv sr2I, .const 1], vv sr2N, vv sr2P, vv sr2Lg, vv sr2Lr]
      sr2Body [cellA C orl, cellA C og, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 gs.length, BitVec.ofNat 64 rP, wg, wr]
      (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sr2Params, ctxEnv],
        trivial⟩
      (Decl.PostU (ctxH C H2)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sr2Params _ rfl hlk)
        (ih (i + 1) H2 s2 (by omega) (by omega) (hpC1.trans hp2')))
      (fun _ w s3 H3 hp3 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H3, hpH1.trans (hp2'.trans hp3), sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
