import ConPanqueque.T.Ind.AuxFire
import ConPanqueque.T.Ind.EnvRules

/-!
# The generated recursor's firing words at its major (`generatedFire`, GENERAL.md §17 steps 8–10)

`gfwBody` (params `[om, rP]`, `om` the major's class record): at a member the words of `.plain` (`0, 0, 0`); at an
outside major `auxRuleFire` (`arf`) turned into its environment words (`fw`).  The answer is a value-heap triple
`[tag, levels, pins]` of environment words.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem sumRules_map_plain : ∀ (cs : List (IConstantVal × Nat)) (rhss : List EIdx),
    (sumRules cs rhss).map (fun r => { r with fire := .plain }) = sumRules cs rhss
  | c :: cs, r :: rhss => by simp only [sumRules, List.map_cons, sumRules_map_plain cs rhss]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem generatedRules_eq (rP : Nat) (M : TargetMajor) (rhss : List EIdx) :
    generatedRules rP M rhss =
      generatedFire M rP >>= fun f => pure ((sumRules M.ctors rhss).map (fun r => { r with fire := f })) := by
  unfold generatedRules generatedFire
  cases M.member with
  | some _ => simp only [pure_bind]; rw [sumRules_map_plain]
  | none => rfl

def gfwOm := ofString "gfw_om"
def gfwRp := ofString "gfw_rp"
def gfwMw := ofString "gfw_mw"
def gfwOa := ofString "gfw_oa"
def gfwUs := ofString "gfw_us"
def gfwDs := ofString "gfw_ds"
def gfwDn := ofString "gfw_dn"
def gfwFi := ofString "gfw_fi"
def gfwW := ofString "gfw_w"
def gfwO := ofString "gfw_o"
def fGfw := ofString "generatedFireW"

def gfwParams : List MlS := [gfwOm, gfwRp]
def gfwLocals : List MlS := [gfwMw, gfwOa, gfwUs, gfwDs, gfwDn, gfwFi, gfwW, gfwO]

def gfwBody (C : Ctx) : ProgHOL 64 := prologue gfwLocals
  (.seq (.assign .local gfwMw (.load .one (.op .add [vv gfwOm, .const 16])))
  (.ite (.cmp .equal (vv gfwMw) (.const 0))
    (.seq (.assign .local gfwOa (.load .one (.op .add [vv gfwOm, .const 24])))
    (.seq (.assign .local gfwUs (.load .one (.op .add [vv gfwOa, .const 8])))
    (.seq (.assign .local gfwDs (.load .one (.op .add [vv gfwOa, .const 16])))
    (.seq (.assign .local gfwDn (.load .one (vv gfwDs)))
    (.seq (.call (some (some (.local, gfwFi), none)) fArf [vv gfwUs, vv gfwDs, vv gfwDn, vv gfwRp])
    (.seq (.call (some (some (.local, gfwW), none)) fFireEnv [vv gfwFi])
      (.return (vv gfwW))))))))
    (alloc6 C gfwO (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.return (vv gfwO)))))

structure GFWCodes (C : Ctx) : Prop where
  arf : ARFCodes C
  fw : C.code.lookup fFireEnv = some (fwParams.map (fun p => (p, ShapeHOL.one)), fwBody C, .one)
  cp : C.code.lookup fCpy = some (Decl.cpParams.map (fun p => (p, ShapeHOL.one)), cpyBody, .one)
  self : C.code.lookup fGfw = some (gfwParams.map (fun p => (p, ShapeHOL.one)), gfwBody C, .one)

section
variable {σ : Type}

/-- The firing words of `f` in a fresh value-heap triple, the environment heap grown. -/
def PostGF (C : Ctx) (f : IRecRuleFire) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' EH' o tg lvw psw, C.H <+: H' ∧ C.EH <+: EH' ∧ w = cellA C o ∧ H'[o]? = some tg ∧
    H'[o + 1]? = some lvw ∧ H'[o + 2]? = some psw ∧ FireW C.EB EH' tg lvw psw f ∧ SR (ctxE (ctxH C H') EH') s' st

theorem postGF_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostGF C a w s' st → PostGF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', EH', o, tg, lvw, psw, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨H', EH', o, tg, lvw, psw, h1, h2, h3, h4, h5, h6, h7, sr_of_eq h8 rfl rfl rfl rfl⟩

theorem gfw_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gfwLocals → (ctxEnv C ++ gfwParams.zip vals).get x = none :=
  Knot.params_none C gfwLocals gfwParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`generatedFire M rP`** as environment words. -/
theorem gfw_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : GFWCodes C)
    (M : TargetMajor) (om : Nat) (hM : TMRep C C.H om M) (rP : Nat) (hrP : rP < 2 ^ 63) (s : AState) :
    SpecR (σ := σ) (Pre C s (gfwParams.zip [cellA C om, BitVec.ofNat 64 rP])) (gfwBody C) s (generatedFire M rP)
      (PostGF C) := by
  refine specR_prologue (postGF_locals _) (gfw_none _ _) ?_
  obtain ⟨oa, hoa, hind, hlvs, ⟨od, hod, hdsb⟩, -, -, -, hmw, hmb⟩ := hM
  refine UD.specR_heapLoadI' (C := C) gfwMw _ (om + 2) _ hmw (by decide)
    (by simp +decide [sev, Env.get, gfwParams, ctxEnv]; exact cellA_add_ofNat C om 2) ?_
  unfold generatedFire
  generalize hmem : M.member = mb at hmw hmb
  rcases mb with _ | t
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine UD.specR_heapLoadI' (C := C) gfwOa _ (om + 3) _ hoa (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gfwParams, ctxEnv]; exact cellA_add_ofNat C om 3) ?_
    refine UD.specR_heapLoadI' (C := C) gfwUs _ (oa + 1) _ hlvs (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oa) ?_
    refine UD.specR_heapLoadI' (C := C) gfwDs _ (oa + 2) _ hod (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oa 2) ?_
    have hdn : C.H[od]? = some (BitVec.ofNat 64 M.ds.length) := by simpa using hdsb.1
    refine UD.specR_heapLoadI' (C := C) gfwDn (vv gfwDs) od _ hdn (by decide) (by simp [sev, Env.get_cons] <;> rfl) ?_
    rw [← bind_pure (auxRuleFire M rP)]
    unfold auxRuleFire
    refine specR_callNIH (C := C) gfwFi fArf arfParams [vv gfwUs, vv gfwDs, vv gfwDn, vv gfwRp] (arfBody C)
      [Enc.idxW M.lvls, cellA C od, BitVec.ofNat 64 M.ds.length, BitVec.ofNat 64 rP] (by decide) rfl (by decide)
      hc.arf.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, gfwParams, ctxEnv], trivial⟩
      (PostFX (ctxH C C.H)) (fun f w _ H' => ∃ o, w = cellA C o ∧ FireE C.HB H' o f)
      (fun f w s' st ⟨H', hp', hsr, o, hw, hf⟩ => ⟨H', hp', ⟨o, hw, hf⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu arfParams _ rfl hlk)
        (arf_spec ra C hok hc.arf M.lvls M.ds od rP hrP C.H hdsb s))
      (fun f w s1 H1 hp1 ⟨ofi, hw, hfi⟩ => ?_)
    subst hw
    have hp1' : C.H <+: H1 := hp1
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure f) (by rw [pure_bind]) ?_
    refine specR_callNC (C := ctxH C H1) gfwW fFireEnv fwParams [vv gfwFi] (fwBody C) [cellA C ofi]
      (by decide) rfl (by decide) hc.fw ⟨by simp +decide [sev, Env.get_cons], trivial⟩
      (PostFW (ctxH C H1) f s1)
      (fun _ w s' C' => s' = s1 ∧ ∃ H' EH' o tg lvw psw, C' = ctxE (ctxH C H') EH' ∧ H1 <+: H' ∧ C.EH <+: EH' ∧
        w = cellA C o ∧ H'[o]? = some tg ∧ H'[o + 1]? = some lvw ∧ H'[o + 2]? = some psw ∧ FireW C.EB EH' tg lvw psw f)
      (fun _ w s' st ⟨hs', H', EH', o, tg, lvw, psw, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
        subst hs'
        exact ⟨_, ⟨rfl, H', EH', o, tg, lvw, psw, rfl, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fwParams _ rfl hlk)
        (fw_spec (ctxH C H1) (ctxOK_H hok H1) hc.cp f ofi hfi s1))
      (fun _ w s2 C2 ⟨hs2, H2, EH2, o, tg, lvw, psw, eC, hp2, hpe2, hw, h4, h5, h6, h7⟩ => ?_)
    subst eC hw hs2
    exact specR_returnI _ (cellA C o) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H2, EH2, o, tg, lvw, psw, hp1'.trans hp2, hpe2, rfl, h4, h5, h6, h7,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · have htb := hmb t rfl
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_alloc6I hok gfwO _ _ _ _ _ _ 0 0 0 0 0 0 (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun H2 ws hp2 hws hroom => ?_)
    obtain ⟨g0, g1, g2, -, -, -⟩ := img6_get H2 ws 0 0 0 0 0 0 hws
    exact specR_returnI _ (cellA C H2.length) (by simp [sev, Env.get_cons] <;> rfl) (fun tt htt =>
      ⟨_, C.EH, H2.length, 0, 0, 0, (hp2 : C.H <+: H2).trans (img6_prefix _ _ _ _ _ _ _ _ hws), List.prefix_refl _,
        rfl, g0, g1, g2, rfl, sr_of_eq htt.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
