import ConPanqueque.Front.IndLine
import ConPanqueque.T.Ind.ReadBlockRecs
import ConPanqueque.T.Ind.NestCtxRun
import ConPanqueque.T.Ind.ReadBlockSplit
import ConPanqueque.T.Ind.CrtDischarge
import ConPanqueque.T.Ind.IndArm2

/-! # The inductive record's twin-run facts, from the front end

`IndRun C block nP` (`T/Ind/IndArm2.lean`) is what the fold's inductive arm (`ki_spec`) takes of the
twin: facts of the block `readBlock` answers when it runs at a checking state (con-ron's `FoldOK`) at
which the block denotes.  `indRun_of_front` derives it from what the front end establishes of the
block (`IndBoundsP`: the inductive line's store-free bounds) and the store's size at the run.

The derivation reads `readBlock` through con-ron's relational spec (`readBlock_run`: the answer
denotes con-leche's `readBlock` of the denoted block) and con-leche's inversion (`readBlock_inv`):
every member, constructor and recursor of the answer denotes a record of the block, so the front
end's bounds on the block's records bound the answer's fields. -/

open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.T.Ind

set_option autoImplicit false

/-! ## Helpers -/

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], ys, _, x, hx => absurd hx List.not_mem_nil
  | a :: as, ys, h, x, hx => by
    obtain ⟨y, ys', rfl, ha, has⟩ := ConRon.Bridge.Inductives.mapM_option_cons_inv h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, ha⟩
    · obtain ⟨y', hy', hf⟩ := mapM_some_mem has x hx
      exact ⟨y', List.mem_cons_of_mem _ hy', hf⟩

theorem mapM_sum_eq {α β : Type} {f : α → Option β} (g : α → Nat) (g' : β → Nat)
    (hg : ∀ x y, f x = some y → g x = g' y) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → (xs.map g).sum = (ys.map g').sum
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: as, ys, h => by
    obtain ⟨y, ys', rfl, ha, has⟩ := ConRon.Bridge.Inductives.mapM_option_cons_inv h
    simp only [List.map_cons, List.sum_cons, hg a y ha, mapM_sum_eq g g' hg has]

theorem denoteCV_parts {st : EStore} {v : IConstantVal} {c : ConLeche.ConstantVal}
    (h : Frontend.denoteCV st v = some c) :
    Frontend.denoteNList st.ns v.levelParams = some c.levelParams ∧ denoteE st v.type = some c.type := by
  simp only [Frontend.denoteCV] at h
  cases h1 : denoteN st.ns v.name <;> cases h2 : Frontend.denoteNList st.ns v.levelParams <;>
    cases h3 : denoteE st v.type <;> simp only [h1, h2, h3, reduceCtorEq, Option.some.injEq] at h
  subst h; exact ⟨rfl, rfl⟩

theorem lps_len_of_denote {st : EStore} {v : IConstantVal} {c : ConLeche.ConstantVal}
    (h : Frontend.denoteCV st v = some c) : v.levelParams.length = c.levelParams.length :=
  denoteNList_length (denoteCV_parts h).1

theorem cvDen_of_denote {st : EStore} {v : IConstantVal} {c : ConLeche.ConstantVal}
    (h : Frontend.denoteCV st v = some c) (hl : c.levelParams.length < 2 ^ 55) : CVDen v st := by
  obtain ⟨h1, h2⟩ := denoteCV_parts h
  have hl' := denoteNList_length h1
  refine ⟨fun n hn => ?_, by rw [h2]; rfl, by omega⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  rw [denoteNList_get h1 j hj (by omega)]; rfl

theorem ks_of_denote {st : EStore} {v : IConstantVal} {c : ConLeche.ConstantVal}
    (h : Frontend.denoteCV st v = some c) :
    ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = v.levelParams.length,
      ∀ j (hj : j < v.levelParams.length), denoteN st.ns v.levelParams[j] = some (ks[j]'(by omega)) := by
  obtain ⟨h1, -⟩ := denoteCV_parts h
  have hl := denoteNList_length h1
  exact ⟨c.levelParams, hl.symm, fun j hj => denoteNList_get h1 j hj (by omega)⟩

/-! ## The firing modes -/

theorem fireDen_of_denote {st : EStore} {f : IRecRuleFire} {x : ConLeche.RecRuleFire}
    (h : Frontend.denoteFire st f = some x) : FireDen f st := by
  have hl : ∀ (lv : List LIdx) (ls : List ConLeche.Level), denoteLList st.ls lv = some ls →
      ∀ u ∈ lv, (denoteL st.ls u).isSome = true := fun lv ls hd u hu => by
    obtain ⟨hlen, hg⟩ := ConPanqueque.T.LLeq.denoteLList_get st.ls lv ls hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    rw [hg j hj]; rfl
  cases f with
  | plain =>
    refine ⟨fun lv h => ?_, fun lv pins h => ?_⟩
    · rcases h with ⟨_, h⟩ | h <;> cases h
    · cases h
  | nested lvls pins =>
    simp only [Frontend.denoteFire] at h
    cases h1 : denoteLList st.ls lvls <;> cases h2 : Frontend.denoteEList st pins <;> simp only [h1, h2, reduceCtorEq] at h
    rename_i ls ps
    refine ⟨fun lv hlv u hu => ?_, fun lv pins' he p hp => ?_⟩
    · rcases hlv with ⟨_, he⟩ | he <;> cases he
      exact hl _ _ h1 u hu
    · cases he
      exact denoteEList_get h2 p hp
  | levels lvls =>
    simp only [Frontend.denoteFire] at h
    cases h1 : denoteLList st.ls lvls <;> simp only [h1, Option.map_none, Option.map_some, reduceCtorEq] at h
    refine ⟨fun lv hlv u hu => ?_, fun lv pins' he => by cases he⟩
    rcases hlv with ⟨_, he⟩ | he <;> cases he
    exact hl _ _ h1 u hu

theorem fireDen_ext {st st' : EStore} (hx : Ext st st') {f : IRecRuleFire} (h : FireDen f st) : FireDen f st' :=
  ⟨fun lv hlv u hu => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (h.1 lv hlv u hu)
    rw [ConRon.Bridge.denoteL_ext hl hx]; rfl,
   fun lv pins hf p hp => denoteE_isSome_ext hx (h.2 lv pins hf p hp)⟩

theorem recFires_den {p : BlockShape} {pP : ConLeche.BlockShape} :
    ∀ (rcs : List RecShape) (rcsP : List ConLeche.RecShape) (sa sb : AState) (fs : List IRecRuleFire),
      StateOK sa → PinsOK sa → ConRon.Bridge.Inductives.dShape sa.store p = some pP →
      rcs.mapM (ConRon.Bridge.Inductives.dRec sa.store) = some rcsP → rcs.mapM (recFire p) sa = .ok (fs, sb) →
      Ext sa.store sb.store ∧ ∀ f ∈ fs, FireDen f sb.store
  | [], rcsP, sa, sb, fs, hok, hpo, hp, hrs, hrun => by
    simp only [List.mapM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨Ext.refl _, fun f hf => absurd hf List.not_mem_nil⟩
  | rc :: rest, rcsP, sa, sb, fs, hok, hpo, hp, hrs, hrun => by
    obtain ⟨rcP, rsP', -, hrc, hrs'⟩ := ConRon.Bridge.Inductives.mapM_option_cons_inv hrs
    rw [List.mapM_cons] at hrun
    obtain ⟨f, s1, k1, z1⟩ := bind_ok_inv' hrun
    obtain ⟨fs', s2, k2, z2⟩ := bind_ok_inv' z1
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at z2
    obtain ⟨rfl, rfl⟩ := z2
    obtain ⟨p1, -, hf⟩ := ConRon.Bridge.Inductives.recFire_run hok hpo hp hrc k1
    obtain ⟨hx2, hfs⟩ := recFires_den rest rsP' s1 s2 fs' p1.ok (hpo.mono p1.ext p1.pins)
      (ConRon.Bridge.Inductives.dShape_ext p1.ext _ _ hp)
      (ConRon.Bridge.Inductives.dRec_ext.list p1.ext _ _ hrs') k2
    refine ⟨p1.ext.trans hx2, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fireDen_ext hx2 (fireDen_of_denote hf)
    · exact hfs g hg

/-! ## The walk's context at the reduced members -/

open ConRon.Bridge.Inductives in
/-- **The walk's context after `reduceMembers`** (`CBKRun.bn`): along the twin's `cbkPre` from a checking state,
the reduced members denote (`reduceMembers_spec`), so the shape with them does, and `blockNestCtx_facts` applies. -/
theorem bn_discharge {env : ConLeche.Env} {fe : IFEnv} {p₀ : BlockShape} {p₀P : ConLeche.BlockShape}
    {s0 s sa sb : AState} {ms : List MemberShape} {isRec : Bool} {r0 : LIdx} {ip : Bool} {ctx : NestCtx}
    {holes : List EIdx}
    (hck : CheckOK false env fe s0) (henv : ConLeche.EnvWF env) (hp : dShape s0.store p₀ = some p₀P)
    (hpre : cbkPre .verified fe p₀ s0 = .ok ((ms, isRec), s)) (hst : StateOK sa) (hxa : Ext s.store sa.store)
    (hd : (denoteL sa.store.ls r0).isSome = true)
    (hb : blockNestCtx { p₀ with members := ms, resSort := r0, isProp := ip } sa = .ok ((ctx, holes), sb)) :
    (∃ vs, denoteLs sb.store.lss ctx.lvls = some vs) ∧ ctx.params.length = p₀.nP ∧
      holes.length = p₀.members.length := by
  have hk : CoreSpec checkFuel := CoreSpec.of_core
  obtain ⟨hms₀, -⟩ := dShape_inv hp
  unfold cbkPre at hpre
  obtain ⟨ms', s₁, h1, h2⟩ := AM.bind_ok hpre
  have hlen := memKeep_len (reduceMembers_keep p₀.members s0 s₁ ms' h1)
  obtain ⟨c1, msP, hmsP, -⟩ := reduceMembers_spec fe hk henv p₀.nP p₀.members p₀P.members s0 s₁ ms' hck hms₀ h1
  obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, -, hs2⟩ := ReadOK.flush c1.ok.toR h3
  have x12 : Ext s0.store s₂.store := by rw [hs2]; exact c1.ext
  obtain ⟨isRec', s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨p3, -⟩ := blockIsRec_spec p₀ p₀P s₂ s₃ isRec' c2.state (dShape_ext x12 _ _ hp) h5
  obtain ⟨e6, rfl⟩ := AM.pure_ok h6
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e6
  have x13 := x12.trans p3.ext
  have hsh : dShape s.store { p₀ with members := ms } = some { p₀P with members := msP } :=
    BT.dShape_members (dShape_ext x13 _ _ hp)
      (dMember_ext.list (show Ext s₁.store s.store by rw [← hs2]; exact p3.ext) _ _ hmsP)
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hd
  have hp' := dShape_at (dShape_ext hxa _ _ hsh) r0 ip l hl
  obtain ⟨h1', h2', h3'⟩ := blockNestCtx_facts hst hp' hb
  exact ⟨h1', h2', by rw [h3']; exact hlen⟩

/-! ## What the front end supplies -/

/-- **The inductive record's twin-run facts, from the front end's**: `readBlock`'s
answer denotes con-leche's (`readBlock_run`), whose records are the block's (`readBlock_records`), whose
counts and level-parameter lists the inductive line bounded (`IndBoundsP`); the telescopes are bounded by the
store's size (`teleLen_le_nodeCount`). -/
theorem indRun_of_front {C : Ctx} {block : List IConstantInfo} {nP : Nat} (hB : IndBoundsP block nP) :
    IndRun C block nP := by
  intro env fe b s p s' hfo hx hnc hb0' hrun
  obtain ⟨hps, hrel⟩ := ConRon.Bridge.Inductives.readBlock_run nP block b s s' (.ok p) hfo.check hb0' hrun
  obtain ⟨pP, hpP, hdsh⟩ := hrel
  have hpPr : ConLeche.readBlock nP b = .ok pP := ConRon.Bridge.Inductives.toOption_eq_some hpP
  obtain ⟨hnPP, hmemP, hrecP, hsumP⟩ := readBlock_records hpPr
  obtain ⟨hmsD, hrsD, hnPD, -, -, -, -⟩ := ConRon.Bridge.Inductives.dShape_inv hdsh
  have hlenb : block.length = b.length := denoteCIList_length hb0'
  have hb0 := hb0'
  -- the block's records, bounded
  have H1 : ∀ c ∈ b, c.toConstantVal.levelParams.length < 2 ^ 55 ∧
      ConLeche.Frontend.indPiTeleLen c.toConstantVal.type < 2 ^ 55 := by
    intro c hc
    obtain ⟨ci, hci, hd⟩ := denoteCIList_mem hb0 c hc
    have hcv := denoteCI_toCV hd
    refine ⟨by rw [← lps_len_of_denote hcv]; exact hB.lps ci hci,
      Nat.lt_of_le_of_lt (teleLen_le_nodeCount (denoteCV_parts hcv).2) hnc⟩
  have H2 : ∀ cv np nf T, ConLeche.ConstantInfo.ctorInfo cv np nf T ∈ b → np < 2 ^ 55 ∧ nf < 2 ^ 55 := by
    intro cv np nf T hc
    obtain ⟨ci, hci, hd⟩ := denoteCIList_mem hb0 _ hc
    obtain ⟨v, iT, rfl⟩ := denoteCI_ctor hd
    exact hB.ctor _ hci v np nf iT rfl
  have H3 : ∀ cv mi rp k rules, ConLeche.ConstantInfo.recInfo cv mi rp k rules ∈ b →
      mi < 2 ^ 56 ∧ rp < 2 ^ 57 ∧ rules.length < 2 ^ 55 := by
    intro cv mi rp k rules hc
    obtain ⟨ci, hci, hd⟩ := denoteCIList_mem hb0 _ hc
    obtain ⟨v, rs, rfl, hrl⟩ := denoteCI_rec hd
    obtain ⟨h1, h2, h3, -⟩ := hB.rcs _ hci v mi rp k rs rfl
    exact ⟨h1, h2, by rw [← hrl]; exact h3⟩
  -- the answer's members and recursors, bounded
  have HM : ∀ ms ∈ p.members, ∃ mP ∈ pP.members, ConRon.Bridge.Inductives.dMember s'.store ms = some mP :=
    fun ms hms => mapM_some_mem hmsD ms hms
  have HR : ∀ rc ∈ p.recs, ∃ rcP ∈ pP.recs, ConRon.Bridge.Inductives.dRec s'.store rc = some rcP :=
    fun rc hrc => mapM_some_mem hrsD rc hrc
  have HMb : ∀ ms ∈ p.members, ms.nIdx < 2 ^ 56 ∧ CVDen ms.cvT s'.store ∧ CVDen ms.declared s'.store ∧
      ms.cvT.levelParams.length < 2 ^ 55 ∧ ms.declared.levelParams.length < 2 ^ 55 ∧
      ∀ c ∈ ms.ctors, CVDen c.1 s'.store ∧ c.1.levelParams.length < 2 ^ 55 ∧ c.2 < 2 ^ 55 := by
    intro ms hms
    obtain ⟨mP, hmP, hdm⟩ := HM ms hms
    obtain ⟨hcvT, hnI, hcs, hdecl⟩ := ConRon.Bridge.Inductives.dMember_inv hdm
    obtain ⟨⟨caps, hind⟩, hdeq, hnb, hcts⟩ := hmemP mP hmP
    have hlT : mP.cvT.levelParams.length < 2 ^ 55 := (H1 _ hind).1
    rw [hdeq] at hdecl
    refine ⟨?_, cvDen_of_denote hcvT hlT, cvDen_of_denote hdecl hlT, by rw [lps_len_of_denote hcvT]; exact hlT,
      by rw [lps_len_of_denote hdecl]; exact hlT, fun c hc => ?_⟩
    · rw [hnI]
      rcases hnb with ⟨caps', cv, hcv, hle⟩ | ⟨cv, mI, rP, isK, rules, hrc, hle⟩
      · have : ConLeche.Frontend.indPiTeleLen cv.type < 2 ^ 55 := (H1 _ hcv).2
        omega
      · have := (H3 _ _ _ _ _ hrc).1; omega
    · obtain ⟨cP, hcP, hdc⟩ := mapM_some_mem hcs c hc
      simp only [ConRon.Bridge.Inductives.dCtor, Option.map_eq_some_iff] at hdc
      obtain ⟨cv, hcv, rfl⟩ := hdc
      obtain ⟨np, T, hct⟩ := hcts _ hcP
      have hl : cv.levelParams.length < 2 ^ 55 := (H1 _ hct).1
      exact ⟨cvDen_of_denote hcv hl, by rw [lps_len_of_denote hcv]; exact hl, (H2 _ _ _ _ hct).2⟩
  have HRb : ∀ rc ∈ p.recs, CVDen rc.cvR s'.store ∧ rc.cvR.levelParams.length < 2 ^ 55 ∧ rc.mI < 2 ^ 56 ∧
      rc.rP < 2 ^ 57 ∧ rc.rules.length < 2 ^ 55 := by
    intro rc hrc
    obtain ⟨rcP, hrcP, hdr⟩ := HR rc hrc
    obtain ⟨hcvR, hrP, hmI, -, hrules, -⟩ := ConRon.Bridge.Inductives.dRec_inv hdr
    have hin := hrecP rcP hrcP
    have hl : rcP.cvR.levelParams.length < 2 ^ 55 := (H1 _ hin).1
    obtain ⟨h1, h2, h3⟩ := H3 _ _ _ _ _ hin
    exact ⟨cvDen_of_denote hcvR hl, by rw [lps_len_of_denote hcvR]; exact hl, by rw [hmI]; exact h1,
      by rw [hrP]; exact h2, by rw [denoteRules_length hrules]; exact h3⟩
  have hnPa : p.nP = nP := by rw [hnPD, hnPP]
  have hnP55 : nP < 2 ^ 55 := hB.np
  obtain ⟨hspre, hlpsA⟩ := readBlock_facts hrun
  have hsum : (p.members.map (·.ctors.length)).sum < 2 ^ 58 := by
    have e := mapM_sum_eq (f := ConRon.Bridge.Inductives.dMember s'.store) (fun m => m.ctors.length)
      (fun m => m.ctors.length) (fun x y hxy => by
        obtain ⟨-, -, hcs, -⟩ := ConRon.Bridge.Inductives.dMember_inv hxy
        exact (ConLeche.option_mapM_length hcs).symm) hmsD
    have := hB.len
    rw [e]; omega
  refine ⟨⟨fun ms hms => by have := (HMb ms hms).1; omega, fun ms hms => by have := (HMb ms hms).1; omega,
    fun ms hms => by have := (HMb ms hms).2.2.2.2.1; omega,
    fun ms hms c hc => by have := ((HMb ms hms).2.2.2.2.2 c hc).2.1; omega,
    fun rc hrc => by have := (HRb rc hrc).2.1; omega, hsum,
    ⟨fun ms hms => ⟨(HMb ms hms).2.2.1, (HMb ms hms).2.1, fun c hc => ((HMb ms hms).2.2.2.2.2 c hc).1⟩,
      fun rc hrc => (HRb rc hrc).1⟩,
    fun sa sb fs hst hpo hxa hfr => (recFires_den p.recs pP.recs sa sb fs hst hpo
      (ConRon.Bridge.Inductives.dShape_ext hxa _ _ hdsh)
      (ConRon.Bridge.Inductives.dRec_ext.list hxa _ _ hrsD) hfr).2⟩, hspre, fun C' hSt hcode hsp => ?_⟩
  have hmlen : p.members.length < 2 ^ 55 + 2 ∧ p.recs.length < 2 ^ 55 + 2 := by
    obtain ⟨cvTs, cs, rs, hbs, hk, hr⟩ := hspre
    obtain ⟨-, hl⟩ := blockSplit_layout _ _ _ _ hbs
    have hk' : cvTs.length = p.members.length := hk
    have := hB.len
    omega
  have hbn : ∀ (env' : ConLeche.Env) (s0 : AState) (ms : List MemberShape) (isRec : Bool) (s₁ : AState) (r0 : LIdx)
      (ip : Bool) (sa sb : AState) (ctx : NestCtx) (holes : List EIdx),
      CheckOK false env' C'.fe s0 → ConLeche.EnvWF env' → ConRon.Bridge.Inductives.EnvRel env' C'.fe s0.store →
      Ext C'.St s0.store → cbkPre .verified C'.fe p s0 = .ok ((ms, isRec), s₁) → StateOK sa → Ext s₁.store sa.store →
      (denoteL sa.store.ls r0).isSome = true →
      blockNestCtx { p with members := ms, resSort := r0, isProp := ip } sa = .ok ((ctx, holes), sb) →
      (∃ vs, denoteLs sb.store.lss ctx.lvls = some vs) ∧ ctx.params.length < 2 ^ 56 ∧ holes.length < 2 ^ 56 := by
    intro env' s0 ms isRec s₁ r0 ip sa sb ctx holes hck henv _ hx0 hpre hst hxa hd hb
    rw [hSt] at hx0
    obtain ⟨h1, h2, h3⟩ := bn_discharge hck henv (ConRon.Bridge.Inductives.dShape_ext hx0 _ _ hdsh) hpre hst hxa hd hb
    refine ⟨h1, ?_, ?_⟩
    · rw [h2]; omega
    · rw [h3]; omega
  have htb : ∀ (s₁ : AState) (Q : List IProjTable) (s₂ : AState), StateOK s₁ → Ext C'.St s₁.store →
      blockTables p p.projMembers s₁ = .ok (some Q, s₂) → ∀ t ∈ Q, ConPanqueque.T.Decl.NewTblDen t s₂.store ∧
        (∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
          ∀ j (hj : j < t.levelParams.length), denoteN s₂.store.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj))) ∧
        t.levelParams.length < 2 ^ 59 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 63 ∧ t.bodies.size < 2 ^ 58 := by
    intro s₁ Q s₂ hst hxs hbt t ht
    rw [hSt] at hxs
    have hd1 := ConRon.Bridge.Inductives.dShape_ext hxs _ _ hdsh
    obtain ⟨-, -, hR⟩ := ConRon.Bridge.Inductives.blockTables_run p.projMembers pP.projMembers hst hd1
      (ConRon.Bridge.Inductives.BlockShape.projMembers_spec hd1) hbt
    obtain ⟨q, hq, hRT⟩ := hR
    obtain ⟨hQ, hok⟩ := hRT
    obtain ⟨pt, hpt, hdt⟩ := denoteProjTableList_mem hQ t ht
    obtain ⟨hl, hnp, hnf, hbd⟩ := denoteProjTable_parts hdt
    obtain ⟨hlps, hnP', m, hm, c, hc, hnfc⟩ := blockTables_mem pP.projMembers q hq pt hpt
    have hlpsP : pP.lps.length < 2 ^ 55 := by
      unfold ConLeche.BlockShape.lps
      cases hmm : pP.members with
      | nil => simp
      | cons m0 rest =>
        obtain ⟨⟨caps, hind⟩, -⟩ := hmemP m0 (by rw [hmm]; exact List.mem_cons_self)
        have : m0.cvT.levelParams.length < 2 ^ 55 := (H1 _ hind).1
        simpa using this
    have hc2 : c.2 < 2 ^ 55 := by
      obtain ⟨-, -, -, hcts⟩ := hmemP m (ConLeche.mem_projMembers hm)
      obtain ⟨np, T, hct⟩ := hcts c hc
      exact (H2 _ _ _ _ hct).2
    have hlen := denoteNList_length hl
    have hbs : t.bodies.size = t.numFields := (hok t ht).bodies
    have hlt : t.levelParams.length < 2 ^ 55 := by rw [hlen, hlps]; exact hlpsP
    refine ⟨⟨fun n hn => ?_, fun x hx => ?_, by omega, hbs⟩, ⟨pt.levelParams, hlen.symm,
      fun j hj => denoteNList_get hl j hj (by omega)⟩, by omega, by rw [hnp, hnP', hnPP]; omega,
      by rw [hnf, hnfc]; omega, by rw [hbs, hnf, hnfc]; omega⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      rw [denoteNList_get hl j hj (by omega)]; rfl
    · obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp hbd
      exact denoteEList_get hys x hx
  have hsum_le : ∀ (l : List MemberShape) (m : MemberShape), m ∈ l → m.ctors.length ≤ (l.map (·.ctors.length)).sum := by
    intro l m hm
    induction l with
    | nil => cases hm
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have := ih hm; omega
  refine ⟨hsp, by omega, by omega, hlpsA, fun ms hms => ?_, fun rc hrc => ?_,
    ⟨hbn, fun nb env' s0 ms isRec s₁ q s5 Q s6 s3 g0 cvRis s7 pre s₂ s'' cvs hck henv hrel hx0 hpre hpass htab
      hctb hga hpb hcro => crt_discharge (ConLeche.readBlock_declared hpPr) hck henv hrel
        (ConRon.Bridge.Inductives.dShape_ext (by rw [hSt] at hx0; exact hx0) _ _ hdsh)
        (ConRon.Bridge.denoteCIList_mono (hps.ext.trans (by rw [hSt] at hx0; exact hx0)) _ _ hb0')
        hpre hpass htab hctb hga hpb hcro, htb, fun rc hrc sa sb f hst hpo hxa hfr => by
      rw [hSt] at hxa
      obtain ⟨rcP, -, hdr⟩ := HR rc hrc
      have hrun1 : [rc].mapM (recFire p) sa = .ok ([f], sb) := by
        simp only [List.mapM_cons, List.mapM_nil]; rw [am_bind_run hfr]; rfl
      exact (recFires_den [rc] [rcP] sa sb [f] hst hpo (ConRon.Bridge.Inductives.dShape_ext hxa _ _ hdsh)
        (by simp [ConRon.Bridge.Inductives.dRec_ext hxa _ _ hdr]) hrun1).2 f (List.mem_singleton_self _)⟩⟩
  · obtain ⟨hni, hcvT, hdd, hlT, -, hcts⟩ := HMb ms hms
    obtain ⟨mP, -, hdm⟩ := HM ms hms
    obtain ⟨hcvT', -, -, -⟩ := ConRon.Bridge.Inductives.dMember_inv hdm
    have hcl : ms.ctors.length < 2 ^ 58 := by have := hsum_le _ ms hms; omega
    refine ⟨by omega, hni, hcl, fun c hc => by have := (hcts c hc).2.2; omega,
      by rw [hSt]; exact ks_of_denote hcvT', by rw [hSt]; exact hdd, fun c hc => ?_⟩
    obtain ⟨hcd, hcl', hc2⟩ := hcts c hc
    refine ⟨by rw [hSt]; exact hcd, by omega, by omega, ?_⟩
    obtain ⟨cP, -, hdc⟩ := mapM_some_mem (ConRon.Bridge.Inductives.dMember_inv hdm).2.2.1 c hc
    simp only [ConRon.Bridge.Inductives.dCtor, Option.map_eq_some_iff] at hdc
    obtain ⟨cv, hcv, -⟩ := hdc
    obtain ⟨ks, hkl, hks⟩ := ks_of_denote hcv
    refine ⟨ks, hkl, fun j hj => ?_⟩
    rw [hSt, hks j hj, List.getElem?_eq_getElem]
  · obtain ⟨hrd, hlR, hmI, hrP, hrl⟩ := HRb rc hrc
    obtain ⟨rcP, -, hdr⟩ := HR rc hrc
    obtain ⟨hcvR', -, -, -, -, -⟩ := ConRon.Bridge.Inductives.dRec_inv hdr
    exact ⟨hmI, by omega, by omega, by omega, by rw [hSt]; exact ks_of_denote hcvR', by rw [hSt]; exact hrd⟩

end ConPanqueque.Front
