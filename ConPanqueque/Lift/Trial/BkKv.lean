import ConPanqueque.Lift.Trial.BkKu

/-!
# Trial: the generator stage is `genRecCheck`

**`genRec_of`**: what the program finds in `ind_gen_rec_check` makes the reference's stage succeed, with the generated types and rules as its result, and gives the rows of the generated types.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- A block's constants within more level parameters. -/
theorem Stg.qinS {Q : QCtx} {T : Nat → Expr} {env env' : Env} {ps qs : List Name} (h : Stg Q T env env' ps) (hs : ∀ a ∈ ps, a ∈ qs) : QIn Q env env' (some qs) where
  old := h.old
  new q := by obtain ⟨ci, h1, -⟩ := h.has.has q; rw [h1]; rfl
  lv q qs' e := by
    obtain rfl := Option.some.inj e
    rw [h.lv q, List.all_eq_true]
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    simp only [Level.allParamsDefined, List.contains_iff_mem]; exact hs p hp

theorem mapM_ix {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {g : Nat → β}, (∀ i (h : i < l.length), f l[i] = .ok (g i)) → l.mapM f = .ok ((List.range l.length).map g)
  | [], _, _ => rfl
  | a :: l, g, h => by
    have h0 : f a = .ok (g 0) := h 0 (Nat.zero_lt_succ _)
    have ih := mapM_ix (l := l) (g := fun i => g (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    rw [List.mapM_cons, h0, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

/-- What `targetRecPins` says about the recursors' level parameters and names. -/
theorem pins_inv {p : BlockShape} {block : List ConstantInfo} (h : targetRecPins (m := CheckM) p block = .ok ()) : blockRecLpsOk p = true ∧ blockRecNamesUnreserved p = true ∧ (p.recs.map (·.cvR.name)).Nodup := by
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  have h1 : blockRecLpsOk p = true := Classical.byContradiction fun hn => by rw [ite_eq_right hn] at h; exact nomatch h
  rw [ite_eq_left h1] at h
  have h2 : blockRecNamesUnreserved p = true := Classical.byContradiction fun hn => by rw [ite_eq_right hn] at h; exact nomatch h
  rw [ite_eq_left h2] at h
  refine ⟨h1, h2, Classical.byContradiction fun h3 => ?_⟩
  split at h
  · split at h
    · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem SlRs.minN {g : Nat → Option Expr} {a b : List ClassSlot} (h : SlRs g a b) : (a.filter ClassSlot.isMinor).length = Front.minN b := by
  unfold Front.minN
  induction h with
  | nil => rfl
  | cons h _ ih => cases h <;> simp only [List.filter_cons, ClassSlot.isMinor, List.length_cons, ih, ite_true, Bool.false_eq_true, ite_false]

universe w
variable {V : Type w} [ConLeche.SetTheory V]

/-- **The result of the stage.** -/
def outL (B : BlE) (tv : List Expr) (tbl : List NestCtorNf) (Ms : List TargetMajor) (cls : List Nat) (Er : Nat → Expr) (Rl : Nat → Nat → Expr) : List (ConstantVal × TargetMajor × List Expr) :=
  (List.range B.rcs.length).map fun r => (⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩, (Ms.map (clN tv tbl)).getD (cls.getD r 0) default, (List.range (Ms.getD (cls.getD r 0) default).ctors.length).map (Rl r))

theorem pvL_eq {g : ClassGen} {tv : List Expr} (h1 : g.nP = tv.length) (h2 : g.params = tv) (n : Nat) : pvL g (tv.length + n) = tv ++ (List.range n).map (slV tv.length) := by
  refine List.ext_getElem (by simp [pvL]) fun i a1 a2 => ?_
  have a1 : i < tv.length + n := by simpa [pvL] using a1
  refine (List.getElem_map ..).trans ?_
  rw [List.getElem_range, h1, h2]
  by_cases c : i < tv.length
  · rw [ite_eq_left c, List.getElem_append_left c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]; rfl
  · rw [ite_eq_right c, List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
    unfold ClassGen.slotVar slV
    rw [h1]

set_option maxHeartbeats 4000000 in
/-- **The stage.** -/
theorem genRec_of {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} {env env' : Env} {M : Name → List Nat → V} {q : QCtx} {T : Nat → Expr} (hS : Stg q T env env' B.lps) (hx : EnvX env env')
    (hnew : ∀ r, r < B.rcs.length → env'.find? (B.rcD r).nm = none) (hnt : 0 < B.tys.length) (pins : targetRecPins (m := CheckM) ((B.shc ns cv).withSort s0) B.block = .ok ())
    (cs : ∀ r, r < B.rcs.length → CvS env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty) (cq : ∀ r, r < B.rcs.length → CvQ env M q T (B.rcD r).lps (B.rcD r).ty)
    {nb : Bool} {tv : List Expr} {tbl : List NestCtorNf} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} (hg : B.elim.isSome = true → ElG s0 B.tys.length ((B.shc ns cv).withSort s0).numCtors nb Ms) (hpf : ∀ M ∈ Ms, M.pfvs = tv) (htv : B.np = tv.length)
    (hv : ∀ v ∈ tv, ∃ i t, v = .fvar i t) (hcl : cls.length = B.rcs.length) (hc : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length) {fs : Nat → Option Expr} (hs : SlRs fs sl0 sl) (hcnt : minN sl = cB Ms Ms.length) (hml : (motPos sl).length = Ms.length) (hB : IhB Ms.length sl)
    {Y : Nat → ClassCtor} (hct : classesCtors (semOps V env M s0) env' ((B.shc ns cv).withSort s0) (((B.shc ns cv).withSort s0).formers.map (·.type)) ⟨sl0, cls⟩ (Ms.map (clN tv tbl)) 0 (Ms.map (clN tv tbl)) = .ok (ctYs Ms Y))
    {Ni : Nat → Nat × List (Nat × Nat)} (hN : ∀ c (h : c < Ms.length) j (hj : j < Ms[c].ctors.length), minHits sl c Ms[c].ctors[j].1.name = [Ni (cB Ms c + j)] ∧ (Y (cB Ms c + j)).cv = Ms[c].ctors[j].1)
    {ty fts : Nat → Expr} {bs : List Expr} {el : Level} (hty : ∀ c (h : c < Ms.length), instPisWith Ms[c].ds (fts c) = some (ty c) ∧ FmR env (cvZ cv) B.tys.length Ms[c] (fts c)) (hbl : bs.length = sl.length)
    (hbs : ∀ i, i < sl.length → SlE Ms (motPos sl) ty tv.length el Y sl i (tv.length + i) (bs.getD i default)) (hel : structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large = el)
    {PB : List Expr} (hPB : PB = tv.map Expr.fvarTypeD ++ bs) {Er : Nat → Expr} (hE : ∀ r, r < B.rcs.length → RcF B Ms (motPos sl) ty tv.length PB r (cls.getD r 0) (Er r)) (hE' : ∀ r, r < B.rcs.length → RcQ env M q T Ms sl tv.length PB.length (B.rcD r).lps (B.rcD r).ty (Er r))
    (hln : ∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) {Rl : Nat → Nat → Expr}
    (hR : ∀ r, r < B.rcs.length → ∀ j, j < (Ms.getD (cls.getD r 0) default).ctors.length → RlC PB Ms tv.length (Ni (cB Ms (cls.getD r 0) + j)).1 (rhE (fun r => (B.rcD r).nm) (rfA cls cls.length 0) ((B.rcD r).lps.map .param) (tv ++ (List.range sl.length).map (slV tv.length))) (B.rcD r).lps
      (Y (cB Ms (cls.getD r 0) + j)) (Rl r j)) :
    genRecCheck (semOps V env M s0) (mkFEnv env') ((B.shc ns cv).withSort s0) nb tv tbl ⟨sl0, cls⟩ Ms B.block = .ok (outL B tv tbl Ms cls Er Rl) ∧ ∀ r, r < B.rcs.length → TyLane (semOps V env M s0) env' tv.length PB.length (Er r) := by
  obtain ⟨pn1, pn2, -⟩ := pins_inv pins
  have hrs : ((B.shc ns cv).withSort s0).recs = B.rcs.map fun r => ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := rfl
  have hk : ((B.shc ns cv).withSort s0).k = B.tys.length := by show ((List.range B.tys.length).map _).length = _; rw [List.length_map, List.length_range]
  have hlen : ((B.shc ns cv).withSort s0).recs.length = B.rcs.length := by rw [hrs, List.length_map]
  have hrc : ∀ r (h : r < ((B.shc ns cv).withSort s0).recs.length), ((B.shc ns cv).withSort s0).recs[r] = ⟨⟨(B.rcD r).nm, (B.rcD r).lps, (B.rcD r).ty⟩, (B.rcD r).rp, (B.rcD r).mi, B.tgt (B.rcD r), (B.rcD r).rules, (B.rcD r).k⟩ := fun r h => by
    have h' : r < B.rcs.length := hlen ▸ h
    rw [BlE.rcD_eq h']; exact List.getElem_map ..
  have eM : ∀ {c} (h : c < Ms.length), Ms.getD c default = Ms[c] := fun h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have eN : ∀ {c} (h : c < Ms.length), (Ms.map (clN tv tbl)).getD c default = clN tv tbl Ms[c] := fun h => by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
  have hfv : (tv.map Expr.fvarTypeD).length = tv.length := List.length_map _
  have hPl : PB.length = tv.length + sl.length := by rw [hPB, List.length_append, hfv, hbl]
  -- the level parameters
  have hL : ((B.shc ns cv).withSort s0).lps = B.lps := BlE.lps0 hnt ns cv s0
  have hsub : ∀ r, r < B.rcs.length → ∀ a ∈ B.lps, a ∈ (B.rcD r).lps := fun r hr a ha => by
    have h1 := List.all_eq_true.1 pn1 _ (List.getElem_mem (show r < ((B.shc ns cv).withSort s0).recs.length by rw [hlen]; exact hr))
    rw [hrc r (by rw [hlen]; exact hr)] at h1
    dsimp only at h1
    split at h1
    · have h1 : (B.rcD r).lps = _ := beq_iff_eq.1 h1
      rw [h1]; exact List.mem_cons_of_mem _ (by rw [hL]; exact ha)
    · have h1 : (B.rcD r).lps = _ := beq_iff_eq.1 h1
      rw [h1, hL]; exact ha
  have hres : ∀ r, r < B.rcs.length → reservedRecName (B.rcD r).nm = false := fun r hr => by
    have h1 := List.all_eq_true.1 pn2 _ (List.getElem_mem (show r < ((B.shc ns cv).withSort s0).recs.length by rw [hlen]; exact hr))
    rw [hrc r (by rw [hlen]; exact hr)] at h1
    exact beq_iff_eq.1 h1
  -- the stream's recursors
  have st1 : classStreamRecs (semOps V env M s0) (mkFEnv env') ((B.shc ns cv).withSort s0).recs = .ok (((B.shc ns cv).withSort s0).recs.map (·.cvR)) := streamRecs_of fun rc hrc' => by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrc'
    have hr' : r < B.rcs.length := hlen ▸ hr
    rw [hrc r hr, checkConstantValF_eq]
    obtain ⟨cx, d, us, h1, h2⟩ := cq r hr'
    have hs := cs r hr'
    obtain ⟨r1, r2⟩ := h1.says (Stg.qinS hS (hsub r hr'))
    obtain ⟨t', v, e1, e2, -⟩ := semSort_ok (s := s0) (h2.row hS.has r1 0)
    have hred : reduceOpNames.contains (B.rcD r).nm = false := by rw [List.contains_eq_mem]; exact decide_eq_false hs.red
    have hsor : sorryAxNameAt (B.rcD r).nm = false := by unfold sorryAxNameAt; exact beq_eq_false_iff_ne.2 hs.sor
    unfold checkConstantVal
    simp only [hnew r hr', hs.op, hred, hsor, hs.lit, hs.nd, hs.cl, hs.nf, r2, show Expr.constsResolve env' (B.rcD r).ty = true from r1, Option.isSome_none, Bool.false_and, bind, Except.bind, pure, Except.pure, e1, e2, Bool.false_eq_true, ite_true, ite_false]
  -- the generated types resolve
  have res : ∀ r, r < B.rcs.length → (Er r).constsResolve env' = true := fun r hr => by
    obtain ⟨⟨cx, d, us, h1, -⟩, -, -⟩ := hE' r hr
    exact (h1.says (Stg.qinS hS (hsub r hr))).1
  refine ⟨?_, fun r hr => (hE' r hr).2.2 env' B.lps s0 hS hln (res r hr)⟩
  -- the classes' formers
  have hfm : ∀ t, t < B.tys.length → (((B.shc ns cv).withSort s0).formers.getD t default).type = cvZ cv t := fun t ht => by
    have e : ((B.shc ns cv).withSort s0).formers = (List.range B.tys.length).map fun i => { B.tv i with type := cvZ cv i } := by
      show ((List.range B.tys.length).map _).map _ = _
      rw [List.map_map]; rfl
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl
  have st3 : (Ms.map (clN tv tbl)).mapM (classFormerTy (semOps V env M s0) (mkFEnv env') ((B.shc ns cv).withSort s0).formers) = .ok ((List.range Ms.length).map fts) := by
    have := mapM_ix (l := Ms.map (clN tv tbl)) (f := classFormerTy (semOps V env M s0) (mkFEnv env') ((B.shc ns cv).withSort s0).formers) (g := fts) fun c h => by
      have hc' : c < Ms.length := by simpa using h
      rw [List.getElem_map]
      exact (hty c hc').2 _ _ _ hfm hx (fun n ci q => by rw [mkFEnv_find?]; exact hx.1 n ci q) rfl
    rw [List.length_map] at this; exact this
  -- the guard
  have hgd : (((B.shc ns cv).withSort s0).large && !blockLargeElimAllowed ((B.shc ns cv).withSort s0) (nb || Ms.any (·.member.isNone))) = false := by
    have hlg : ((B.shc ns cv).withSort s0).large = B.elim.isSome := rfl
    cases e : B.elim.isSome with
    | false => rw [hlg, e]; rfl
    | true =>
      have ha : blockLargeElimAllowed ((B.shc ns cv).withSort s0) (nb || Ms.any (·.member.isNone)) = true := by
        unfold blockLargeElimAllowed
        rcases hg e with h | ⟨h1, h2, h3, h4⟩
        · rw [show ((B.shc ns cv).withSort s0).resSort = s0 from rfl, h]; rfl
        · have h5 : Ms.any (·.member.isNone) = false := by
            rw [List.any_eq_false]
            intro M' hM'
            have := h4 M' hM'
            cases h' : M'.member with
            | none => rw [h'] at this; exact nomatch this
            | some t => simp
          have h6 : (((B.shc ns cv).withSort s0).numCtors == 0 || ((B.shc ns cv).withSort s0).numCtors == 1) = true := by
            rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]; omega
          rw [hlg, e, hk, h1, h2, h5, h6]; simp
      rw [ha]; simp
  have hcn : ((sl0.filter ClassSlot.isMinor).length == ((ctYs Ms Y).map List.length).sum) = true := by
    rw [beq_iff_eq]
    have h1 : (sl0.filter ClassSlot.isMinor).length = minN sl := hs.minN
    rw [h1, hcnt]
    unfold cB ctYs
    rw [List.take_length, List.map_map]
    refine congrArg List.sum (List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]) fun c h1 h2 => ?_)
    have hc' : c < Ms.length := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    show _ = ((List.range _).map _).length
    refine Eq.trans ?_ ((List.length_map _).trans List.length_range).symm
    rw [eM hc']
  -- the generator
  have G0 : ∀ pre, GnR ⟨((B.shc ns cv).withSort s0).nP, tv, Ms.map (clN tv tbl), (List.range Ms.length).map fts, sl0, ctYs Ms Y, structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large, pre⟩ tv tbl Ms sl fts el Y := fun pre =>
    ⟨htv, rfl, rfl, fun c hc' => by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc']; rfl, ⟨_, hs⟩, rfl, hel⟩
  have hpre := (G0 []).prefix hml hB (fun c h => (hty c h).1) hbl hbs
  rw [← hPB] at hpre
  have G1 := G0 PB
  have hSl : ∀ i, i < sl.length → SlE Ms (motPos sl) ty tv.length el Y sl i (tv.length + i) (PB.getD (tv.length + i) default) := fun i hi => by
    have : PB.getD (tv.length + i) default = bs.getD i default := by
      rw [hPB, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hfv, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [this]; exact hbs i hi
  have st5 : classRecTysOk (semOps V env M s0) (mkFEnv env') ⟨((B.shc ns cv).withSort s0).nP, tv, Ms.map (clN tv tbl), (List.range Ms.length).map fts, sl0, ctYs Ms Y, structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large, PB⟩ ((B.shc ns cv).withSort s0).k
      ((B.shc ns cv).withSort s0).recs (((B.shc ns cv).withSort s0).recs.map (·.cvR)) cls = .ok (((B.shc ns cv).withSort s0).recs.mapIdx fun r rc => { rc.cvR with type := Er r }) := recTys_of (by rw [hlen, hcl]) fun r hr => by
    have hr' : r < B.rcs.length := hlen ▸ hr
    have hF := hE r hr'
    obtain ⟨⟨cx, d, us, h1, h2⟩, h3, -⟩ := hE' r hr'
    have hcc := hc r hr'
    obtain ⟨e1, e2, e3, e4, e5⟩ := G1.clsG (cls.getD r 0)
    have emb : ((Ms.map (clN tv tbl)).getD (cls.getD r 0) default).member = (Ms.getD (cls.getD r 0) default).member := by
      rw [eN hcc, eM hcc]; rfl
    refine recTyOk_of (c := cls.getD r 0) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hrc r hr, hk]; exact hF.tgt.trans (congrArg (·.getD B.tys.length) emb.symm)
    · rw [hrc r hr]; exact hF.rp.trans (by rw [hPl]; show _ = B.np + sl0.length; rw [htv, hs.len])
    · rw [hrc r hr]; exact hF.mi.trans (by rw [e4]; show _ = (B.rcD r).rp + _; rw [hF.rp])
    · refine G1.recTy (fun c h => (hty c h).1) hcc ?_
      rw [← eM hcc]; exact hF.shp
    · rw [hrc r hr]
      exact constOk_of (hnew r hr') (hres r hr') (cs r hr').nd hF.cl (res r hr') h2 hS.has s0
    · rw [hrc r hr]; exact eqOk h3 hS.has s0 0
  -- the environment of the rules
  have ecv : (((B.shc ns cv).withSort s0).recs.mapIdx fun r rc => { rc.cvR with type := Er r }) = (List.range B.rcs.length).map fun r => (⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩ : ConstantVal) := by
    refine List.ext_getElem (by rw [List.length_mapIdx, List.length_map, List.length_range, hlen]) fun r h1 h2 => ?_
    have h3 : r < ((B.shc ns cv).withSort s0).recs.length := by simpa using h1
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_range, hrc r h3]
  rw [ecv] at st5
  generalize hcvs : ((List.range B.rcs.length).map fun r => (⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩ : ConstantVal)) = cvs at st5
  have lcv : cvs.length = B.rcs.length := by rw [← hcvs, List.length_map, List.length_range]
  have gcv : ∀ r (h : r < cvs.length), cvs[r] = ⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩ := fun r h => by subst hcvs; rw [List.getElem_map, List.getElem_range]
  have hro : ∀ t, classRecOf cls cvs t = (rfA cls cls.length 0 t).map fun r => (B.rcD r).nm := fun t => by
    unfold classRecOf rfA
    rw [lcv, hcl, List.drop_zero]
    cases e : (List.range B.rcs.length).find? fun r => cls.getD r 0 == t with
    | none => rfl
    | some r =>
      have hr : r < cvs.length := by rw [lcv]; exact List.mem_range.1 (List.mem_of_find?_eq_some e)
      show some (cvs.getD r default).name = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some, gcv r hr]; rfl
  have hfr : ∀ t r, rfA cls cls.length 0 t = some r → r < B.rcs.length := fun t r e => by
    unfold rfA at e
    rw [List.drop_zero, hcl] at e
    exact List.mem_range.1 (List.mem_of_find?_eq_some e)
  have feR : classFeR ((B.shc ns cv).withSort s0) (Ms.map (clN tv tbl)) cvs cls (mkFEnv env') = mkFEnv (consBlockRecsBare ((B.shc ns cv).withSort s0) 0 ((cvs.zip cls).map fun (cv, c) => (cv, ((Ms.map (clN tv tbl)).getD c default).nIdx)) env') := consBlockRecsBareF_mkFEnv ..
  have st6 := recsRules_of (ops := semOps V env M s0) (feT := mkFEnv env') (feR := classFeR ((B.shc ns cv).withSort s0) (Ms.map (clN tv tbl)) cvs cls (mkFEnv env'))
    (g := ⟨((B.shc ns cv).withSort s0).nP, tv, Ms.map (clN tv tbl), (List.range Ms.length).map fts, sl0, ctYs Ms Y, structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large, PB⟩) (recOf := classRecOf cls cvs) (cvs := cvs) (cs := cls) (Er := Rl) (by rw [lcv, hcl]) fun r hr j hj => by
    have hr' : r < B.rcs.length := lcv ▸ hr
    have hcc := hc r hr'
    have ec : (ctYs Ms Y).getD (cls.getD r 0) [] = (List.range (Ms.getD (cls.getD r 0) default).ctors.length).map fun j => Y (cB Ms (cls.getD r 0) + j) := by
      rw [List.getD_eq_getElem?_getD]; unfold ctYs
      rw [List.getElem?_map, List.getElem?_range hcc]; rfl
    have hj' : j < (Ms.getD (cls.getD r 0) default).ctors.length := by
      have hj : j < ((ctYs Ms Y).getD (cls.getD r 0) []).length := hj
      rw [ec] at hj; simpa using hj
    have ex : ((ctYs Ms Y).getD (cls.getD r 0) [])[j]'hj = Y (cB Ms (cls.getD r 0) + j) := by
      have : ((ctYs Ms Y).getD (cls.getD r 0) [])[j]? = some (Y (cB Ms (cls.getD r 0) + j)) := by rw [ec, List.getElem?_map, List.getElem?_range hj']; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans this)
    have hRl := hR r hr' j hj'
    have hj2 : j < Ms[cls.getD r 0].ctors.length := by rw [← eM hcc]; exact hj'
    obtain ⟨n1, n2⟩ := hN _ hcc j hj2
    obtain ⟨m1, m2⟩ := minSlot_at hcnt hN hSl hcc hj2
    show classGenRule _ _ _ _ (((ctYs Ms Y).getD (cls.getD r 0) [])[j]'hj) = _ ∧ classRuleCheck _ _ _ _ (_ + (((ctYs Ms Y).getD (cls.getD r 0) [])[j]'hj).nF) _ = _
    rw [ex, gcv r hr]
    refine ⟨G1.rule (ihs := (Ni (cB Ms (cls.getD r 0) + j)).2) (n := (Ni (cB Ms (cls.getD r 0) + j)).1) (by rw [n2]; exact n1) ?_, ?_⟩
    · have hh : (fun t => (classRecOf cls cvs t).map fun r' => (Expr.const r' ((B.rcD r).lps.map .param)).mkAppN (pvL ⟨((B.shc ns cv).withSort s0).nP, tv, Ms.map (clN tv tbl), (List.range Ms.length).map fts, sl0, ctYs Ms Y, structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large, PB⟩ PB.length)) =
          rhE (fun r => (B.rcD r).nm) (rfA cls cls.length 0) ((B.rcD r).lps.map .param) (tv ++ (List.range sl.length).map (slV tv.length)) := by
        funext t
        rw [hro t, hPl, pvL_eq htv rfl]; rfl
      show RuT PB Ms tv.length _ _ _ _
      rw [hh]; exact hRl.ru
    · rw [feR]
      have e : ((B.shc ns cv).withSort s0).nP + sl0.length = PB.length := by rw [hPl, hs.len]; show B.np + _ = _; rw [htv]
      show classRuleCheck _ _ _ _ (((B.shc ns cv).withSort s0).nP + sl0.length + _) _ = _
      rw [e]
      refine rule_ok (fun n h => bare_some h) (hE r hr').shp (res r hr') (by rw [hPl]; omega) m2 hRl (rhE_res (fun v h => ?_) fun t r' e' => ?_)
      · rcases List.mem_append.1 h with h | h
        · exact hv v h
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, _, rfl⟩
      · have hr1 := hfr t r' e'
        have hr2 : r' < cvs.length := by rw [lcv]; exact hr1
        have hr3 : r' < cls.length := by rw [hcl]; exact hr1
        refine bare_new (((⟨(B.rcD r').nm, (B.rcD r').lps, Er r'⟩ : ConstantVal)), ((Ms.map (clN tv tbl)).getD cls[r'] default).nIdx) (List.mem_map.2 ⟨(cvs[r'], cls[r']), List.mem_iff_getElem.2 ⟨r', by rw [List.length_zip]; omega, List.getElem_zip ..⟩, by rw [gcv r' hr2]⟩)
  -- together
  unfold genRecCheck
  simp only [pins, st1, hk, hnt, hgd, clN_eq Ms hpf, mkFEnv_env, hct, hcn, st3, hpre, unwrapOr, bind, Except.bind, pure, Except.pure, ite_true, Bool.false_eq_true, ite_false]
  rw [hk] at st5
  simp only [st5]
  refine st6.trans (congrArg Except.ok (List.ext_getElem (by simp [outL, lcv]) fun r h1 h2 => ?_))
  have hr : r < cvs.length := by simpa using h1
  have hcc := hc r (lcv ▸ hr)
  refine Eq.trans ?_ (List.getElem_map ..).symm
  rw [List.getElem_mapIdx, List.getElem_range, gcv r hr]
  refine congrArg _ (congrArg _ (congrArg (fun n => (List.range n).map (Rl r)) ?_))
  show ((ctYs Ms Y).getD (cls.getD r 0) []).length = _
  rw [List.getD_eq_getElem?_getD]; unfold ctYs
  rw [List.getElem?_map, List.getElem?_range hcc]; simp

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.genRec_of
