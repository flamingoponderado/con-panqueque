import ConPanqueque.T.Ind.NestFramesCtors
import ConPanqueque.T.SameLay

/-!
# Nested positivity through container frames: `nestFrameF`

The group's constructors are stored constants (`ngc_env`), so they denote at any state; the frame's constructors are
walked at the store floor raised to the call's state.  `NGood` bundles the walk's standing assumptions and carries
over to `ctxH`/`ctxSt` contexts.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC


/-- `cv` is the value of some stored constant. -/
def EnvCV (fe : IFEnv) (cv : IConstantVal) : Prop := ∃ n ci, fe.find? n = some ci ∧ ci.toConstantVal = cv

theorem nce_val (c : NIdx) (ci : IConstantInfo) {s s' : AState} {r : Option (IConstantVal × Nat × Nat)}
    (h : nestCtorEntry c ci s = .ok (r, s')) : ∀ x, r = some x → x.1 = ci.toConstantVal := by
  intro x hx
  subst hx
  cases ci with
  | ctorInfo cv nPc nF rr =>
    simp only [nestCtorEntry] at h
    obtain ⟨q, s1, h1, h2⟩ := bind_ok_inv' h
    rcases q with _ | q
    · simp [pure, StateT.pure, Except.pure] at h2
    · simp only at h2
      obtain ⟨hd, s2, h3, h4⟩ := bind_ok_inv' h2
      split at h4
      · obtain ⟨v, s3, h5, h6⟩ := bind_ok_inv' h4
        rcases v with _ | ⟨n, _⟩
        · simp [failDanglingE, fail, throw, throwThe, MonadExceptOf.throw, StateT.lift, ExceptT.lift] at h6 <;> cases h6
        · simp only at h6
          split at h6
          · simp [pure, StateT.pure, Except.pure] at h6; rw [← h6.1]; rfl
          · simp [pure, StateT.pure, Except.pure] at h6
      · simp [pure, StateT.pure, Except.pure] at h4
  | _ => simp [nestCtorEntry, pure, StateT.pure, Except.pure] at h


theorem filterMapM_all {α β : Type} (f : α → AM (Option β)) (P : β → Prop)
    (hf : ∀ a s s' r, f a s = .ok (r, s') → ∀ x, r = some x → P x) :
    ∀ (l : List α) (s s' : AState) (r : List β), l.filterMapM f s = .ok (r, s') → ∀ x ∈ r, P x := by
  intro l
  induction l with
  | nil => intro s s' r h x hx; simp [List.filterMapM_nil, pure, StateT.pure, Except.pure] at h; rw [h.1] at hx; simp at hx
  | cons a l ih =>
    intro s s' r h x hx
    rw [List.filterMapM_cons] at h
    obtain ⟨o, s1, h1, h2⟩ := bind_ok_inv' h
    rcases o with _ | b
    · exact ih s1 s' r h2 x hx
    · simp only at h2
      obtain ⟨r2, s2, h3, h4⟩ := bind_ok_inv' h2
      simp [pure, StateT.pure, Except.pure] at h4
      rw [← h4.1] at hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact hf a s s1 (some b) h1 b rfl
      · exact ih s1 s2 r2 h3 x e

theorem ntc_env (fe : IFEnv) (c : NIdx) {s s' : AState} {np : Nat} {cs : List (IConstantVal × Nat)}
    (h : nestContainer fe c s = .ok (some (np, cs), s')) : ∀ x ∈ cs, EnvCV fe x.1 := by
  unfold nestContainer at h
  cases hf : fe.find? c with
  | none => simp [hf, pure, StateT.pure, Except.pure] at h
  | some ci =>
    rw [hf] at h
    cases ci with
    | indInfo cv caps =>
      try simp only at h
      obtain ⟨l, s1, h1, h2⟩ := bind_ok_inv' h
      have hl := filterMapM_all (fun n => match fe.find? n with
          | some ci => nestCtorEntry c ci
          | none => pure none) (fun y => EnvCV fe y.1)
        (fun n s s' r hr x hx => by
          try simp only at hr
          cases hci : fe.find? n with
          | none => rw [hci] at hr; simp [pure, StateT.pure, Except.pure] at hr; rw [← hr.1] at hx; cases hx
          | some ci => rw [hci] at hr; exact ⟨n, ci, hci, (nce_val c ci hr x hx).symm⟩)
        caps.ctors s s1 l h1
      cases l with
      | nil => simp [pure, StateT.pure, Except.pure] at h2; intro x hx; rw [h2.1.2] at hx; simp at hx
      | cons y ys =>
        simp [pure, StateT.pure, Except.pure] at h2
        intro x hx
        rw [← h2.1.2] at hx
        rcases List.mem_cons.mp hx with e | e
        · rw [e]; exact hl y (by simp)
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp e; exact hl z (by simp [hz])
    | _ => simp [pure, StateT.pure, Except.pure] at h

theorem ngc_env (fe : IFEnv) (nPc : Nat) : ∀ (names : List NIdx) (out : List (IConstantVal × Nat)) (s s' : AState)
    (r : List (IConstantVal × Nat)), nestGroupCtors fe nPc names out s = .ok (r, s') → (∀ x ∈ out, EnvCV fe x.1) →
    ∀ x ∈ r, EnvCV fe x.1 := by
  intro names
  induction names with
  | nil => intro out s s' r h ho; simp [nestGroupCtors, pure, StateT.pure, Except.pure] at h; rw [← h.1]; exact ho
  | cons c cs ih =>
    intro out s s' r h ho
    simp only [nestGroupCtors] at h
    obtain ⟨o, s1, h1, h2⟩ := bind_ok_inv' h
    rcases o with _ | ⟨np, ctors⟩
    · simp [fail, throw, throwThe, MonadExceptOf.throw, StateT.lift, ExceptT.lift] at h2 <;> cases h2
    · simp only at h2
      split at h2
      · simp [fail, throw, throwThe, MonadExceptOf.throw, StateT.lift, ExceptT.lift] at h2 <;> cases h2
      · exact ih (out ++ ctors) s1 s' r h2 (fun x hx => by
          rcases List.mem_append.mp hx with e | e
          · exact ho x e
          · exact ntc_env fe c h1 x e)

theorem envCV_den {fe : IFEnv} {st : EStore} (h : ConstDen fe st) {cv : IConstantVal} (hc : EnvCV fe cv) :
    CVDen cv st := by
  obtain ⟨n, ci, hf, rfl⟩ := hc
  obtain ⟨h1, h2, h3, -, -⟩ := h n ci hf
  exact ⟨h1, h2, h3⟩


/-- Level equivalence by the port at every context of `C`'s layout. -/
def EqvS (σ : Type) (C : Ctx) : Prop :=
  ∀ (C' : Ctx), SameLay C C' → CtxOK C' → ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState)
    (lu lv : ConLeche.Level), denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
    SpecR (σ := σ) (Pre (ctxH C' H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
      (fun o w s' st => LLeq.PostLB (ctxH C' H) o w s' st)

theorem eqvS_H {σ : Type} {C : Ctx} (h : EqvS σ C) (H : List (BitVec 64)) : EqvS σ (ctxH C H) :=
  fun C' hl => h C' hl

theorem eqvS_St {σ : Type} {C : Ctx} (h : EqvS σ C) (St : EStore) : EqvS σ (ctxSt C St) :=
  fun C' hl => h C' hl

/-- The walk's standing assumptions at a context. -/
structure NGood (σ : Type) (mode : ConLeche.CheckMode) (C : Ctx) (ms : List MemberShape) (om : Nat) (ctx : NestCtx)
    (pp : Nat) : Prop where
  hok : CtxOK C
  hs : C.side = false
  hk : KCodes C Comp.kBodies
  hac : Comp.AllCodes mode C
  hc : NFRCodes C
  hE : NEnv C ms om ctx pp
  heq : EqvS σ C

theorem nGood_H {σ : Type} {mode : ConLeche.CheckMode} {C : Ctx} {ms : List MemberShape} {om : Nat} {ctx : NestCtx}
    {pp : Nat} (h : NGood σ mode C ms om ctx pp) (H : List (BitVec 64)) (hp : C.H <+: H) :
    NGood σ mode (ctxH C H) ms om ctx pp :=
  ⟨ctxOK_H h.hok H, h.hs, by ctx_tr h.hk, by ctx_tr h.hac, by ctx_tr h.hc,
    ⟨ptrsRep_mono hp (fun _ _ => memberRep_mono hp) h.hE.hM, h.hE.hml, h.hE.hnP, h.hE.hN, h.hE.hI, h.hE.hnI,
      blkAt_mono h.hE.hpp hp, h.hE.hpl, h.hE.hSd, h.hE.hlv⟩, eqvS_H h.heq H⟩

theorem nGood_St {σ : Type} {mode : ConLeche.CheckMode} {C : Ctx} {ms : List MemberShape} {om : Nat} {ctx : NestCtx}
    {pp : Nat} (h : NGood σ mode C ms om ctx pp) (St : EStore) (hx : Ext C.St St) :
    NGood σ mode (ctxSt C St) ms om ctx pp :=
  ⟨ctxOK_St h.hok St, h.hs, by ctx_tr h.hk, by ctx_tr h.hac, by ctx_tr h.hc,
    ⟨h.hE.hM, h.hE.hml, h.hE.hnP, h.hE.hN, h.hE.hI, h.hE.hnI, h.hE.hpp, h.hE.hpl,
      let ⟨l, hl⟩ := h.hE.hSd; ⟨l, denoteL_ext hl hx⟩, let ⟨l, hl⟩ := h.hE.hlv; ⟨l, denoteLs_ext hl hx⟩⟩,
    eqvS_St h.heq St⟩

theorem pRep_append {α : Type} {C : Ctx} {H : List (BitVec 64)} {o : Nat} {Rep : List (BitVec 64) → Nat → α → Prop}
    {xs ys : List α} (os1 os2 : List Nat) (hl1 : os1.length = xs.length) (hl2 : os2.length = ys.length)
    (hr1 : ∀ i (hi : i < xs.length) (ho : i < os1.length), Rep H os1[i] xs[i])
    (hr2 : ∀ i (hi : i < ys.length) (ho : i < os2.length), Rep H os2[i] ys[i])
    (hb : BlkAt H o (os1.map (cellA C) ++ os2.map (cellA C))) : PRep C H o Rep (xs ++ ys) := by
  refine ⟨os1 ++ os2, by simp [hl1, hl2], by simpa using hb, fun i hi ho => ?_⟩
  by_cases hil : i < xs.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]; exact hr1 i hil (by omega)
  · simp only [List.length_append] at hi ho
    have e1 : (os1 ++ os2)[i]'(by simp; omega) = os2[i - xs.length]'(by omega) := by
      rw [List.getElem_append_right (by omega)]; simp [hl1]
    have e2 : (xs ++ ys)[i]'(by simp; omega) = ys[i - xs.length]'(by omega) := List.getElem_append_right (by omega)
    rw [e1, e2]; exact hr2 _ _ _

theorem ctorsRep_len58 {C : Ctx} {H : List (BitVec 64)} {o : Nat} {cs : List (IConstantVal × Nat)}
    (hH : H.length < 2 ^ 58) (h : CtorsRep C H o cs) : cs.length < 2 ^ 58 := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | h0
  · omega
  · obtain ⟨oc, h1, -, -⟩ := h.2 (cs.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp h1).1
    omega

section
variable {σ : Type}

theorem nfr_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nfrLocals → (ctxEnv C ++ nfrParams.zip vals).get x = none :=
  Knot.params_none C nfrLocals nfrParams vals (by decide) (by decide)

theorem postNS_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNS C a w s' st → PostNS C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

theorem postNS_lower {C : Ctx} {St : EStore} (hx : Ext C.St St) :
    ∀ a w s' (st : PState σ), PostNS (ctxSt C St) a w s' st → PostNS C a w s' st :=
  fun _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_lower (C := ctxH C H') hs hx⟩

set_option maxHeartbeats 64000000 in
/-- **`nestFrameF`** at fuel `n`, from `nestCtorsF` (a container frame) at `n` at every good context. -/
theorem nfr_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp) (n : Nat)
    (hncg : ∀ C', NGood σ mode C' ms om ctx pp → NCGSpec (σ := σ) mode C' om ctx pp n) :
    NFRSpec (σ := σ) mode C om ctx pp n := by
  intro prog pg ns ons hi us ds od nPc grp gn gt H s hp hus hpg hns hod hdl hnPc hgn hgt hhi hn
  have hok := hG.hok
  have hc := hG.hc
  have hE := hG.hE
  have hhi' : hi < 2 ^ 58 := by rw [hhi]; simp only [NestCtx.hiAt, hE.hN, List.length_map]; have := hE.hml; have := hE.hnP; have := hpg.2.1; omega
  refine specR_prologue (postNS_locals _) (nfr_none _ _) ?_
  rw [nestFrame]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H.length ≤ C.HN := hHN
  have hcap := hok.heapCap
  have hgnl := blkAt_len_le hgn
  simp only [List.length_map] at hgnl
  refine UD.specR_heapLoadI' (C := ctxH C H) nfrDl (vv nfrDs) od _ (show H[od]? = some (BitVec.ofNat 64 ds.length) by simpa using hod.1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) nfrLg (vv nfrGn) gn _ (show H[gn]? = some (BitVec.ofNat 64 grp.length) by simpa using hgn.1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl) ?_
  have hgn1 : BlkAt H gn ((grp.map (·.1)).map Enc.idxW) := by simpa [List.map_map, Function.comp_def] using hgn
  refine specR_callNIH (C := ctxH C H) nfrU fFamilyKeyChecks fksParams
    [vv nfrHi, vv nfrUs, vv nfrDs, vv nfrDl, vv nfrGn, .const 0, vv nfrLg] fksBody
    [BitVec.ofNat 64 hi, Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length, cellA C gn, BitVec.ofNat 64 0,
      BitVec.ofNat 64 (grp.map (·.1)).length] (by decide) rfl (by decide) hc.fks.self
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (Decl.PostU (ctxH C H)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fksParams _ rfl hlk) (by
      have h := fks_spec (σ := σ) mode ra C hok hG.hs hG.hk hG.hac hc.fks us ds (grp.map (·.1)) od gn hi (by omega) H
        hod hgn1 _ 0 H s rfl (by omega) hp (List.prefix_refl _)
      simp only [List.drop_zero] at h; exact h))
    (fun _ wu s1 H1 hp1 _ => ?_)
  have hp1' : H <+: H1 := hp1
  refine specR_alloc1I (ctxOK_H hok H1) nfrA0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ha wsa hpa hwsa => ?_)
  have ga : ((Ha ++ wsa).set Ha.length 0)[Ha.length]? = some 0 := by simp [List.getElem?_set, hwsa]
  have hpa' : H1 <+: _ := (hpa : H1 <+: Ha).trans (img1_prefix Ha wsa 0 hwsa)
  have hpHa : H <+: _ := hp1'.trans hpa'
  have hA0 : PRep C ((Ha ++ wsa).set Ha.length 0) Ha.length (HoleRep C) ([] : List NestHole) :=
    ⟨[], rfl, ⟨by simpa using ga, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
  refine specR_congr (m' := (framesOf us ds hi (grp.drop 0) >>= fun r => pure ([] ++ r)) >>= fun fr =>
    nestGroupCtors C.fe nPc ((grp.map (·.1)).drop 0) [] >>= fun ctors =>
    pure (ctors.drop 0) >>= fun ctors' =>
    (holesFrom hi 0 ((grp.map (·.2)).drop 0) >>= fun r => pure ([] ++ r)) >>= fun holes =>
    nestCtors mode C.fe ctx false n (prog ++ fr) (hi + grp.length) us ds (grp.map (·.1)) holes ctors' ns [] >>= fun r =>
    (if ctx.bound then nestFrameSorts mode C.fe ctx.sort (hi + grp.length) ctors' r.1 else pure ()) >>= fun _ =>
    pure r.2) (by simp only [List.drop_zero, List.nil_append, bind_pure, pure_bind, framesOf, ← holesFrom_zipIdx]
                  cases ctx.bound <;> simp) ?_
  refine specR_callNIH (C := ctxH C _) nfrFr fFro froParams
    [vv nfrGn, vv nfrGt, .const 0, vv nfrA0, vv nfrUs, vv nfrDs, vv nfrHi] (froBody C)
    [cellA C gn, cellA C gt, BitVec.ofNat 64 0, cellA C Ha.length, Enc.idxW us, cellA C od, BitVec.ofNat 64 hi]
    (by decide) rfl (by decide) hc.fro
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), trivial⟩
    (fun r w s' st => (framesOf us ds hi (grp.drop 0) >>= fun r => pure ([] ++ r)) s1 = .ok (r, s') ∧
      PostHoles (ctxH C _) r w s' st)
    (fun r w s' H' => (framesOf us ds hi (grp.drop 0) >>= fun r => pure ([] ++ r)) s1 = .ok (r, s') ∧
      ∃ o, w = cellA C o ∧ PRep C H' o (HoleRep C) r ∧
      ∀ k (hk : k < r.length), r[k].key.ds.length < 2 ^ 56 ∧ r[k].nIdx < 2 ^ 62)
    (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hb, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr, hb⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu froParams _ rfl hlk)
      (fro_spec C hok hc us ds hi (by omega) grp gn gt od H hgn hgt hod hdl _ 0 _ s1 [] Ha.length rfl (by omega) hpHa
        hA0 (fun k hk => by simp at hk))))
    (fun fr wf s2 H2 hp2 ⟨hrunf, ofr, hwf, hfr, hfrb⟩ => ?_)
  have hfrlen : fr.length = grp.length := by
    obtain ⟨r0, s0, h0r, h1r⟩ := bind_ok_inv' hrunf
    simp [pure, StateT.pure, Except.pure] at h1r
    rw [← h1r.1]; simp only [List.drop_zero] at h0r; exact (mapM_len _ grp s1 s0 r0 h0r)
  subst hwf
  have hp2' : _ <+: H2 := hp2
  have hpH2 : H <+: H2 := hpHa.trans hp2'
  obtain ⟨osf, hlf, hbf, hrf⟩ := hfr
  refine UD.specR_heapLoadI' (C := ctxH C H2) nfrLw (vv nfrFr) ofr _ (show H2[ofr]? = some (BitVec.ofNat 64 fr.length) by simpa [hlf] using hbf.1) (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  refine specR_atEntry fun tq htq => ?_
  have hfr58 := Big.blk_small0 (ctxOK_H hok H2) htq.sr hbf
  simp only [List.length_map] at hfr58
  have hfr58' : fr.length < 2 ^ 58 := by rw [← hlf]; omega
  by_cases hfrl : fr.length < 2 ^ 56
  swap
  · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]<;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega))
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]<;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega))
    (fun h => absurd rfl h) (fun _ => ?_)
  obtain ⟨osp, hlp, hbp, hrp⟩ := progOK_mono hpH2 hpg |>.1
  refine specR_callPure (C := ctxH C H2) nfrPg2 fCat catParams [vv nfrWp, vv nfrFr, .const 0] catBody
    [cellA C pg, cellA C ofr, BitVec.ofNat 64 0] (osp.map (cellA C) ++ (osf.map (cellA C)).drop 0) (by decide) rfl
    (by decide) hc.cat.self ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
    (fun r w s' st => ∃ H' o, H2 <+: H' ∧ s' = s2 ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
    (fun r w s' H' => ∃ o, w = cellA C o ∧ BlkAt H' o r)
    (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
      (cat_spec C hok hc.cat (osf.map (cellA C)) ofr (by simp; omega) _ 0 (osp.map (cellA C)) pg H2 s2 rfl (by omega)
        hbp hbf))
    (fun w H3 hp3 ⟨opg, hw3, hb3⟩ => ?_)
  subst hw3
  have hp3' : H2 <+: H3 := hp3
  have hpH3 : H <+: H3 := hpH2.trans hp3'
  simp only [List.drop_zero] at hb3
  refine UD.specR_heapLoadI' (C := ctxH C H3) nfrLw (vv nfrPg2) opg _ (show H3[opg]? = some (BitVec.ofNat 64 (prog.length + fr.length)) by simpa [hlp, hlf] using hb3.1) (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  have hpg56 := hpg.2.1
  by_cases hpgl : prog.length + fr.length < 2 ^ 56
  swap
  · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]<;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega))
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]<;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega))
    (fun h => absurd rfl h) (fun _ => ?_)
  have hprog2 : ProgOK C H3 opg (prog ++ fr) := by
    refine ⟨pRep_append osp osf hlp hlf (fun i hi ho => holeRep_mono hp3' (hrp i hi ho))
      (fun i hi ho => holeRep_mono hp3' (hrf i hi ho)) hb3, by simp; omega, fun k hk => ?_⟩
    by_cases hkp : k < prog.length
    · rw [List.getElem_append_left hkp]; exact hpg.2.2 k hkp
    · rw [List.getElem_append_right (by omega)]; simp only [List.length_append] at hk; exact hfrb _ (by omega)
  -- the group's constructors
  refine specR_alloc1I (ctxOK_H hok H3) nfrC0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Hc wsc hpc hwsc => ?_)
  have gc : ((Hc ++ wsc).set Hc.length 0)[Hc.length]? = some 0 := by simp [List.getElem?_set, hwsc]
  have hpc' : H3 <+: _ := (hpc : H3 <+: Hc).trans (img1_prefix Hc wsc 0 hwsc)
  have hC0 : PRep C ((Hc ++ wsc).set Hc.length 0) Hc.length (CtorRec C) ([] : List (IConstantVal × Nat)) :=
    ⟨[], rfl, ⟨by simpa using gc, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
  refine specR_callNIH (C := ctxH C _) nfrCr fNestGroupCtors ngcParams
    [vv nfrGn, .const 0, vv nfrLg, vv nfrNpc, vv nfrC0] ngcBody
    [cellA C gn, BitVec.ofNat 64 0, BitVec.ofNat 64 (grp.map (·.1)).length, BitVec.ofNat 64 nPc, cellA C Hc.length]
    (by decide) rfl (by decide) hc.ngc.self
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv], (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]),
      by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
    (fun a w s' st => nestGroupCtors C.fe nPc ((grp.map (·.1)).drop 0) [] s2 = .ok (a, s') ∧ PostCRs (ctxH C _) a w s' st)
    (fun a w s' H' => nestGroupCtors C.fe nPc ((grp.map (·.1)).drop 0) [] s2 = .ok (a, s') ∧
      ∃ o, w = cellA C o ∧ PRep C H' o (CtorRec C) a)
    (fun a w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ngcParams _ rfl hlk)
      (ngc_spec C hok hc.ngc (grp.map (·.1)) gn nPc (by omega) H hgn1 _ 0 _ s2 [] Hc.length rfl (by omega)
        (hpH3.trans hpc') hC0)))
    (fun cs wc s4 H4 hp4 ⟨hrun4, ocr, hwc, hcr⟩ => ?_)
  subst hwc
  have hp4' : _ <+: H4 := hp4
  have hpH4 : H <+: H4 := (hpH3.trans hpc').trans hp4'
  have hcsE : ∀ x ∈ cs, EnvCV C.fe x.1 :=
    ngc_env C.fe nPc _ [] s2 s4 cs hrun4 (fun x hx => by simp at hx)
  refine specR_callNIH (C := ctxH C H4) nfrCs fRcv rcvParams [vv nfrCr, .const 0] (rcvBody C)
    [cellA C ocr, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.rcv
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
    (fun a w s' st => (pure (cs.drop 0) : AM (List (IConstantVal × Nat))) s4 = .ok (a, s') ∧ PostCtors (ctxH C H4) a w s' st)
    (fun a w s' H' => (pure (cs.drop 0) : AM (List (IConstantVal × Nat))) s4 = .ok (a, s') ∧
      ∃ o, w = cellA C o ∧ CtorsRep C H' o a)
    (fun a w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu rcvParams _ rfl hlk)
      (rcv_spec C hok hc cs ocr H4 hcr _ 0 H4 s4 rfl (by omega) (List.prefix_refl _))))
    (fun cs' wcs s5 H5 hp5 ⟨hrun5, ocs, hwcs, hcs⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun5
  obtain ⟨hcs', hs5⟩ := hrun5
  subst hcs'; subst hs5; subst hwcs
  have hp5' : H4 <+: H5 := hp5
  have hpH5 : H <+: H5 := hpH4.trans hp5'
  -- the holes
  refine specR_alloc1I (ctxOK_H hok H5) nfrH0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Hh wsh hph hwsh => ?_)
  have gh : ((Hh ++ wsh).set Hh.length 0)[Hh.length]? = some 0 := by simp [List.getElem?_set, hwsh]
  have hph' : H5 <+: _ := (hph : H5 <+: Hh).trans (img1_prefix Hh wsh 0 hwsh)
  have hH0 : BlkAt ((Hh ++ wsh).set Hh.length 0) Hh.length (([] : List EIdx).map Enc.idxW) :=
    ⟨by simpa using gh, fun i hi => by simp at hi⟩
  have hgt2 : BlkAt H gt ((grp.map (·.2)).map Enc.idxW) := by simpa [List.map_map, Function.comp_def] using hgt
  refine specR_callNIH (C := ctxH C _) nfrHs fHlf hlfParams [vv nfrGt, .const 0, vv nfrH0, vv nfrHi] hlfBody
    [cellA C gt, BitVec.ofNat 64 0, cellA C Hh.length, BitVec.ofNat 64 hi] (by decide) rfl (by decide) hc.hlf
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), trivial⟩
    (PostA (ctxH C _)) (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
    (fun a w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu hlfParams _ rfl hlk)
      (hlf_spec ra C hok hc (grp.map (·.2)) gt hi (by omega) H hgt2 _ 0 _ s4 [] Hh.length rfl (by omega)
        (hpH5.trans hph') hH0))
    (fun holes wh s6 H6 hp6 ⟨oh, hwh, hhb⟩ => ?_)
  subst hwh
  have hp6' : _ <+: H6 := hp6
  have hpH6 : H <+: H6 := (hpH5.trans hph').trans hp6'
  refine UD.specR_heapLoadI' (C := ctxH C H6) nfrLh (vv nfrHs) oh _ (show H6[oh]? = some (BitVec.ofNat 64 holes.length) by simpa using hhb.1) (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  refine specR_atEntry fun tq6 htq6 => ?_
  have hho58 := Big.blk_small0 (ctxOK_H hok H6) htq6.sr hhb
  simp only [List.length_map] at hho58
  by_cases hhl : holes.length < 2 ^ 56
  swap
  · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]<;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega))
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]<;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega))
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_callPure (C := ctxH C H6) nfrDh fCat catParams [vv nfrDs, vv nfrHs, .const 0] catBody
    [cellA C od, cellA C oh, BitVec.ofNat 64 0] (ds.map Enc.idxW ++ (holes.map Enc.idxW).drop 0) (by decide) rfl
    (by decide) hc.cat.self ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
    (fun r w s' st => ∃ H' o, H6 <+: H' ∧ s' = s6 ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
    (fun r w s' H' => ∃ o, w = cellA C o ∧ BlkAt H' o r)
    (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
      (cat_spec C hok hc.cat (holes.map Enc.idxW) oh (by simp; omega) _ 0 (ds.map Enc.idxW) od H6 s6 rfl (by omega)
        (blkAt_mono hod hpH6) hhb))
    (fun w H7 hp7 ⟨odh, hw7, hb7⟩ => ?_)
  subst hw7
  have hp7' : H6 <+: H7 := hp7
  have hpH7 : H <+: H7 := hpH6.trans hp7'
  have hdh : BlkAt H7 odh ((ds ++ holes).map Enc.idxW) := by simpa using hb7
  -- the names, members-shaped
  refine specR_congr (m' := (pure ([] ++ (grp.map (·.1)).drop 0) : AM (List NIdx)) >>= fun _ =>
    nestCtors mode C.fe ctx false n (prog ++ fr) (hi + grp.length) us ds (grp.map (·.1)) holes cs ns [] >>= fun r =>
    (if ctx.bound then nestFrameSorts mode C.fe ctx.sort (hi + grp.length) cs r.1 else pure ()) >>= fun _ =>
    pure r.2) (by simp) ?_
  refine specR_alloc1I (ctxOK_H hok H7) nfrN0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Hn wsn hpn hwsn => ?_)
  have gn0 : ((Hn ++ wsn).set Hn.length 0)[Hn.length]? = some 0 := by simp [List.getElem?_set, hwsn]
  have hpn' : H7 <+: _ := (hpn : H7 <+: Hn).trans (img1_prefix Hn wsn 0 hwsn)
  have hN0 : PRep C ((Hn ++ wsn).set Hn.length 0) Hn.length (fun H' o' n => NameRep C H' o' n) ([] : List NIdx) :=
    ⟨[], rfl, ⟨by simpa using gn0, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
  refine specR_callNIH (C := ctxH C _) nfrNmb fNam namParams [vv nfrGn, .const 0, vv nfrN0] (namBody C)
    [cellA C gn, BitVec.ofNat 64 0, cellA C Hn.length] (by decide) rfl (by decide) hc.nam
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
    (fun r w s' st => (pure ([] ++ (grp.map (·.1)).drop 0) : AM (List NIdx)) s6 = .ok (r, s') ∧
      PostNamB (ctxH C _) r w s' st)
    (fun r w s' H' => (pure ([] ++ (grp.map (·.1)).drop 0) : AM (List NIdx)) s6 = .ok (r, s') ∧
      ∃ o, w = cellA C o ∧ PtrsRep C H' o (NameRep C H') r)
    (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu namParams _ rfl hlk)
      (nam_spec C hok hc (grp.map (·.1)) gn H hgn1 _ 0 _ s6 [] Hn.length rfl (by omega) (hpH7.trans hpn') hN0)))
    (fun names wn s8 H8 hp8 ⟨hrun8, onm, hwn, hnm⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero, List.nil_append] at hrun8
  obtain ⟨hnames, hs8⟩ := hrun8
  subst hnames; subst hs8
  subst hwn
  have hp8' : _ <+: H8 := hp8
  have hpH8 : H <+: H8 := (hpH7.trans hpn').trans hp8'
  refine specR_alloc1I (ctxOK_H hok H8) nfrO0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ho wso hpo hwso => ?_)
  have go0 : ((Ho ++ wso).set Ho.length 0)[Ho.length]? = some 0 := by simp [List.getElem?_set, hwso]
  have hpo' : H8 <+: _ := (hpo : H8 <+: Ho).trans (img1_prefix Ho wso 0 hwso)
  have hO0 : PRep C ((Ho ++ wso).set Ho.length 0) Ho.length (OutRep C) ([] : List (List NestFieldKind × EIdx)) :=
    ⟨[], rfl, ⟨by simpa using go0, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
  set H9 := (Ho ++ wso).set Ho.length 0 with hH9
  have hpH9 : H <+: H9 := hpH8.trans hpo'
  have hp39 : H3 <+: H9 := hpc' |>.trans hp4' |>.trans hp5' |>.trans hph' |>.trans hp6' |>.trans hp7' |>.trans hpn'
    |>.trans hp8' |>.trans hpo'
  refine specR_assignI nfrHi2 _ (BitVec.ofNat 64 (hi + grp.length)) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]; rw [BitVec.ofNat_add_ofNat]) ?_
  -- raise the floor to the call's store, then the constructors
  refine specR_atEntry fun t9 ht9 => ?_
  have hx9 : Ext C.St s6.store := ht9.sr.floor
  have hden9 : ConstDen C.fe s6.store := ht9.sr.envd.1
  have hHN9 : H9.length ≤ C.HN := inv_heapLen ht9
  have hcsH9 : CtorsRep C H9 ocs cs :=
    ctorsRep_mono ((((((hph'.trans hp6').trans hp7').trans hpn').trans hp8').trans hpo')) hcs
  have hcsl : cs.length < 2 ^ 58 := ctorsRep_len58 (by have := hok.heapCap; omega) hcsH9
  refine specR_invRaise (R' := PostNS (ctxSt (ctxH C H) s6.store)) ?_
    (fun a w s' t hx hpost => postNS_lower (C := ctxH C H) hx a w s' t hpost)
  set C2 := ctxSt (ctxH C H9) s6.store with hC2
  have hG2 : NGood σ mode C2 ms om ctx pp := nGood_St (nGood_H hG H9 (hp.trans hpH9)) s6.store hx9
  refine specR_callNIH (C := C2) nfrR fNcg ncgParams
    ([vv nfrCs, .const 0, vv nfrNs, vv nfrO0, vv nfrHi2, vv nfrUs, vv nfrDs, vv nfrDh, vv nfrDl, vv nfrNmb,
      vv nfrPg2, vv nfrFu, .const 0] ++ cxArgs nfrMs nfrNp nfrLv nfrPp nfrSrt nfrBd) (ncgBody C)
    ([cellA C ocs, BitVec.ofNat 64 0, cellA C ons, cellA C Ho.length, BitVec.ofNat 64 (hi + grp.length), Enc.idxW us,
      cellA C od, cellA C odh, BitVec.ofNat 64 ds.length, cellA C onm, cellA C opg, BitVec.ofNat 64 n, 0] ++
      cxW C om ctx pp) (by decide) rfl (by decide) hc.ncg
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), rfl, (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]),
      rfl, (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), trivial⟩
    (PostNCG C2) (fun r w _ H' => ∃ o oo on, w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧ PRep C H' oo (OutRep C) r.1 ∧
      H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
    (fun r w s' st ⟨H', o, oo, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, oo, on, hw, h1, h2, h3, h4⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncgParams _ rfl hlk)
      (hncg C2 hG2 (prog ++ fr) opg ns ons [] Ho.length (hi + grp.length) us ds holes od odh (grp.map (·.1)) onm cs
        ocs 0 H9 s6 (List.prefix_refl _)
        (let ⟨v, hv⟩ := hus; ⟨v, denoteLs_ext hv hx9⟩)
        (progOK_mono (C := C) hp39 hprog2)
        (nsRep_mono (C := C) hpH9 hns) hO0 (blkAt_mono hod hpH9) (blkAt_mono hdh (hpn'.trans (hp8'.trans hpo'))) hdl
        (ptrsRep_mono (C := C) hpo' (fun _ _ => nameRep_mono hpo') hnm) (by simp; omega)
        hcsH9 hcsl
        (fun c hc' => envCV_den hden9 (hcsE c hc')) (Nat.zero_le _)
        (by rw [hhi]; simp [NestCtx.hiAt, hfrlen]; omega) hn))
    (fun r wr s10 H10 hp10 ⟨o10, oo10, on10, hwr, h10a, hout10, h10, hns10⟩ => ?_)
  subst hwr
  obtain ⟨outs, ns2⟩ := r
  simp only at hout10 hns10 ⊢
  refine UD.specR_heapLoadI' (C := ctxH C2 H10) nfrOs (vv nfrR) o10 _ h10a (by decide)
    (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C2 H10) nfrNs2 _ (o10 + 1) _ h10 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o10) ?_
  rcases hbd : ctx.bound with _ | _
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv, hbd, boolW,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [Bool.false_eq_true, if_false, pure_bind]
    exact specR_returnI _ (cellA C on10) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H10, on10, hpH9.trans hp10, rfl, hns10, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv, hbd, boolW,
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [if_true]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN10 => ?_)
  have hHN10' : H10.length ≤ C.HN := hHN10
  have hcapx := hok.heapCap
  obtain ⟨lsrt, hsrt⟩ := hG2.hE.hSd
  refine specR_callNIH (C := ctxH C2 H10) nfrU2 fNfs nfsParams [vv nfrCs, vv nfrOs, .const 0, vv nfrHi2, vv nfrSrt]
    (nfsBody C) [cellA C ocs, cellA C oo10, BitVec.ofNat 64 0, BitVec.ofNat 64 (hi + grp.length), Enc.idxW ctx.sort]
    (by decide) rfl (by decide) hc.nfs.self
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons],
      (by simp +decide [sev, Env.get_cons, Env.get, nfrParams, cxW, ctxEnv]), trivial⟩
    (Decl.PostU (ctxH C2 H10)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfsParams _ rfl hlk)
      (by
        have h := nfs_spec (σ := σ) mode ra (ctxH C2 H10) (ctxOK_H hG2.hok H10) hG2.hs (by ctx_tr hG2.hk)
          (by ctx_tr hG2.hac) (by ctx_tr hc.nfs) (hG2.heq _ rfl (ctxOK_H hG2.hok H10)) ctx lsrt hsrt (hi + grp.length)
          (by simp only [NestCtx.hiAt, hE.hN, List.length_map] at hhi
              have := hE.hml; have := hE.hnP; have := hprog2.2.1
              simp only [List.length_append, hfrlen] at this; omega)
          cs ocs (ctorsRep_mono (C := C) hp10 hcsH9) hcsl outs oo10 hout10
          (pRep_len58 (by show H10.length < _; omega) hout10) _ 0 H10 s10 rfl (Nat.zero_le _) (List.prefix_refl _)
        rw [List.drop_zero, List.drop_zero] at h; exact h))
    (fun r w s11 H11 hp11 _ => ?_)
  exact specR_returnI _ (cellA C on10) (by simp +decide [sev, Env.get_cons])
    (fun t ht => ⟨H11, on10, (hpH9.trans hp10).trans hp11, rfl, nsRep_mono (C := C) hp11 hns10,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
