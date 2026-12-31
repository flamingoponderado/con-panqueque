import ConPanqueque.NM.L2.ProjArm

/-!
# NM/L2/Guard: the body of `check_proj_guard` on rows

`check_proj_guard` after its memo probe (`13_tc.pk:463-517` at nm-pancake ab85d44) against L1's
`projGuardS` over `guardRowsS` (`NM/S/Proj`).

* `formerSortS_eq`: L1's failing walk is the walk with the answer "no sort", then a failure.
* `gsAt`: the guard sort at a family whose type shows its sort (`linst(CRESSORT, inst_mk(…))`).
* `rowOk2`, `rowsOk2`, `sim_rowsOk`: the third loop (`infer_val_p`, `whnf`, the sort row,
  `lv_zero_where_zero`) against `rowsOkS`.
* `openParams2`, `sim_openParams`: the first loop (the parameters opened at the variables of
  levels `0`, `1`, …) against `openParamsM`.
* `guardRows2`, `sim_guardRows`: the second loop (the fields before the projected one; a row
  where the codomain's mask has bit 0) against `guardRowsM`.
* `guardRowsTop2`, `sim_guardRowsTop`: the constructor's row, its type under the levels, the
  three loops, against `guardRowsS`.
* `guard2`, **`sim_guard`**: the whole body against `projGuardS`.
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

theorem kindOf_eq_four {o : Option ConstantInfo} :
    kindOf o = 4 ↔ ∃ cv caps, o = some (.indInfo cv caps) := by
  constructor
  · intro h
    cases o with
    | none => exact nomatch h
    | some ci => cases ci <;> first | exact ⟨_, _, rfl⟩ | exact nomatch h
  · rintro ⟨cv, caps, rfl⟩; rfl

/-! ## L1: the walk that fails is the walk that answers, then a failure -/

theorem formerSortS_eq {σ : Type} (wh : Val → NM.M σ Val) : ∀ (n : Nat) (t : Val),
    formerSortS wh n t = formerSortOS wh n t >>= fun r =>
      match r with
      | some s => pure s
      | none => M.fail
  | 0, t => by
    rw [formerSortS, formerSortOS, M.bind_assoc]
    congr 1
    funext w
    cases w <;> rfl
  | n + 1, t => by
    rw [formerSortS, formerSortOS, M.bind_assoc]
    congr 1
    funext w
    cases w with
    | pi ty b inst slots =>
      dsimp only
      cases NM.eval ty ⟨inst, slots⟩ with
      | none => rfl
      | some dom =>
        dsimp only
        cases NM.eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
        | none => rfl
        | some cod => exact formerSortS_eq wh n cod
    | _ => rfl

/-! ## The guard sort at a stored result sort -/

/-- `linst(rs, inst_mk(lps, ls))` (`13_tc.pk:468-469`). -/
def gsAt (ops : AtomOps) (io : InstOps) (lps : List Name) (rs ls : Nat) : M Nat :=
  mbind (atomM fun a => io.instMk a lps ls) fun inst => atomM fun a => ops.linst a rs inst

theorem gsAt_spec {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {s s' : State} {lps : List Name} {rs ls l : Nat} (hrs : rs < s.atoms.nl)
    (hls : ls < s.atoms.nls) (h : gsAt ops io lps rs ls s = .ok (l, s')) :
    AStep s s' ∧ LvR s' l ((s.atoms.lvl rs).subst lps (s.atoms.lvls ls)) := by
  obtain ⟨inst, s1, h1, h2⟩ := mbind_ok h
  obtain ⟨a1, hf1, rfl⟩ := atomM_ok h1
  obtain ⟨hx1, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hf1
  obtain ⟨a2, hf2, rfl⟩ := atomM_ok h2
  obtain ⟨hx2, hl, hlv⟩ := hops.linst _ _ _ _ _ (Nat.lt_of_lt_of_le hrs hx1.nl) hin hf2
  refine ⟨AStep.trans ⟨a1, rfl, hx1, hinj⟩ ⟨a2, rfl, hx2, fun hj => hk.linst _ _ _ _ _ hj hf2⟩,
    hl, ?_⟩
  show a2.lvl l = _
  rw [hlv, hinst, hx1.lvl rs hrs, subst_mk']

/-! ## The third loop: the rows -/

/-- One row (`13_tc.pk:509-514`): the cheap type of the domain, which must not be a `∀` row;
its `whnf` must be a sort row; `lv_zero_where_zero(gs, VA(w))`. -/
def rowOk2 (cmp : LvlCmp) (wh2 infv2 : Nat → K Nat) (gs d : Nat) : K Bool :=
  infv2 d >>= fun t =>
    K.read (fun s => (rowD s t).kind != 6) >>= fun np =>
      match np with
      | true =>
        wh2 t >>= fun w =>
          K.read (fun s => sortRow s w) >>= fun r =>
            match r with
            | some u => K.read fun s => cmp.zww s.atoms gs u
            | none => K.fail .internal
      | false => K.fail .internal

/-- The rows, left to right (`13_tc.pk:508-516`). -/
def rowsOk2 (cmp : LvlCmp) (wh2 infv2 : Nat → K Nat) (gs : Nat) : List Nat → K Bool
  | [] => pure true
  | d :: rest =>
    rowOk2 cmp wh2 infv2 gs d >>= fun r =>
      match r with
      | true => rowsOk2 cmp wh2 infv2 gs rest
      | false => pure false

section Rows
variable {cmp : LvlCmp} (hcmp : cmp.OK) {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
  (hwh : RedSim env tr wh2 whS) {infv2 : Nat → K Nat} {infvS : Val → NM.M St Val}
  (hinf : IoSim env tr infv2 infvS)
include hcmp hwh hinf

theorem sim_rowOk (gs d : Nat) (g : Level) (D : Val) :
    Sim env tr (fun s => LvR s gs g ∧ VR s d D) (rowOk2 cmp wh2 infv2 gs d)
      (rowOkS whS infvS g D) BR := by
  unfold rowOk2 rowOkS
  refine Sim.fix fun s0 hI0 ⟨hg, hd⟩ => ?_
  refine Sim.bindF ((hinf d D).pre (by rintro s - rfl; exact hd)) fun t T s1 hI1 hle1 ht => ?_
  refine Sim.readL (pre := fun s => s = s1) fun s1' _ hs => ?_
  subst hs
  rw [VR.neverPi hI1 ht]
  cases (rowD s1' t).kind != 6 with
  | false => exact Sim.fail
  | true =>
    rw [ite_eq_left rfl]
    refine Sim.bindF ((hwh t T).pre (by rintro s - rfl; exact ht)) fun w W s2 hI2 hle2 hw => ?_
    refine Sim.readL (pre := fun s => s = s2) fun s2' _ hs => ?_
    subst hs
    rcases sortRow_spec hI2.wf hw with ⟨l, h1, hl, rfl⟩ | ⟨h1, -⟩
    · rw [h1]
      dsimp only
      refine Sim.read fun s _ hs => ?_
      subst hs
      have hg2 := hg.mono (hle1.trans hle2)
      show Level.zeroWhereZero g (s.atoms.lvl l) = cmp.zww s.atoms gs l
      rw [hcmp.zww _ gs l hg2.1 hl, hg2.2]
    · rw [h1]
      exact Sim.fail

theorem sim_rowsOk (gs : Nat) (g : Level) : ∀ (ds : List Nat) (rows : List (Nat × Val)),
    Sim env tr (fun s => LvR s gs g ∧ VRs s ds (rows.map Prod.snd))
      (rowsOk2 cmp wh2 infv2 gs ds) (rowsOkS whS infvS g rows) BR
  | [], [] => by
    rw [rowsOk2, rowsOkS]
    exact Sim.pure fun _ _ _ => rfl
  | [], _ :: _ => Sim.fix fun _ _ hp => nomatch hp.2.2
  | _ :: _, [] => Sim.fix fun _ _ hp => nomatch hp.2.2
  | d :: ds, p :: rows => by
    rw [rowsOk2, rowsOkS]
    refine Sim.fix fun s0 hI0 ⟨hg, hr⟩ => ?_
    have h2 := hr.2
    simp only [List.map_cons] at h2
    obtain ⟨hd2, hr2⟩ := List.cons.inj h2
    have hd : VR s0 d p.2 := ⟨hr.1 d (List.mem_cons_self ..), hd2⟩
    have hrest : VRs s0 ds (rows.map Prod.snd) :=
      ⟨fun v hv => hr.1 v (List.mem_cons_of_mem _ hv), hr2⟩
    refine Sim.bindF ((sim_rowOk hcmp hwh hinf gs d g p.2).pre (by
      rintro s - rfl; exact ⟨hg, hd⟩)) fun r r' s1 hI1 hle1 hrr => ?_
    subst hrr
    cases r' with
    | true =>
      exact (sim_rowsOk gs g ds rows).pre (by
        rintro s - rfl; exact ⟨hg.mono hle1, hrest.mono hI0.wf hle1⟩)
    | false => exact Sim.pure fun _ _ _ => rfl

end Rows

/-! ## The first loop: the parameters -/

/-- **The first loop of `check_proj_guard`** (`13_tc.pk:488-494`): `n` times, the value as it
is must be a `∀` row; its domain, the variable `fresh(lvl, d)` at the COUNTER, the codomain. -/
def openParams2 (ops : AtomOps) (k : Nat) : Nat → Nat → Nat → K Nat
  | 0, _, ct => pure ct
  | n + 1, i, ct =>
    K.read (fun s => piKids s ct) >>= fun q =>
      match q with
      | some (d, b, pf) =>
        K.lift (domM ops k (.val ct) d pf) >>= fun dom =>
          K.lift (fresh2 i dom) >>= fun x =>
            piCod2 ops k b pf x >>= fun cod => openParams2 ops k n (i + 1) cod
      | none => K.fail .internal

theorem fresh_vd (i : Nat) (dom : Val) : (fresh i dom).vd = i + 1 := by
  unfold fresh; rw [Val.vd]

/-- The codomain of a `∀` of depth at most `i`, entered at the variable of level `i`, has depth
at most `i + 1`. -/
theorem cod_vd {b : Expr} {fr : Frame} {i : Nat} {dom cod : Val} (hvs : vds fr.slots ≤ i)
    (hcod : NM.eval b (trimFor b ⟨fr.inst, fresh i dom :: fr.slots⟩) = some cod) :
    cod.vd ≤ i + 1 := by
  refine Nat.le_trans (eval_vd hcod) (Nat.le_trans (vds_trimFor_le _ _) ?_)
  show vds (fresh i dom :: fr.slots) ≤ i + 1
  rw [vds, fresh_vd]
  exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_succ_of_le hvs⟩

theorem sim_openParams {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} :
    ∀ (n i ct : Nat) (CT : Val), CT.vd ≤ i →
    Sim env tr (fun s => VR s ct CT) (openParams2 ops k n i ct)
      (M.lift (openParamsM n i CT) : NM.M St Val) (fun s r R => VR s r R ∧ R.vd ≤ i + n)
  | 0, i, ct, CT, hvd => by
    rw [openParams2, openParamsM]
    exact Sim.pure fun s _ h => ⟨h, hvd⟩
  | n + 1, i, ct, CT, hvd => by
    rw [openParams2]
    refine Sim.readL fun s0 hI0 hct => ?_
    rcases piKids_spec hI0 hct with ⟨pd, pb, pf, ty, b, fr, hk1, rfl, hcp, hnd, hnb, hf⟩ | ⟨hk1, -⟩
    · rw [hk1]
      dsimp only
      obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI0 hnd hnb hcp
      obtain ⟨hcb, cod, hcod⟩ := hbody (fresh i dom) rfl
      have hvs : vds fr.slots ≤ i := by rwa [Val.vd] at hvd
      have hdv : dom.vd ≤ i := Nat.le_trans (eval_vd hdom) hvs
      have hcv : cod.vd ≤ i + 1 := cod_vd hvs hcod
      refine Sim.eqS (mS' := M.lift (openParamsM n (i + 1) cod)) (by
        rw [openParamsM, show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
        dsimp only
        rw [hcod]) ?_
      refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
        rintro s - rfl; exact ⟨hk1, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
      refine Sim.bindLF (R := VR) ((sim_fresh2 (l := i) (D := dom)).pre (by
        rintro s - rfl; exact hd)) fun x s3 hI3 hle3 hx => ?_
      rw [Nat.max_eq_left hdv] at hx
      have hle13 := hle2.trans hle3
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI0.wf hle13, hf.mono hI0.wf hle13, hx⟩)) fun c s4 hI4 hle4 hc => ?_
      exact ((sim_openParams hops hk n (i + 1) c cod hcv).pre (by
        rintro s - rfl; exact hc)).weaken (fun _ _ h => h)
        (fun _ _ _ _ h => ⟨h.1, by have := h.2; omega⟩)
    · rw [hk1]
      exact Sim.fail

/-! ## The second loop: the fields -/

/-- **The second loop** (`13_tc.pk:498-508`): `j` fields before the projected one; the domain
of a field is a row where the codomain's node has bit 0 of its mask (`NM1(NB(VA(ct)))`); the
projected field's domain is the last row. -/
def guardRows2 (ops : AtomOps) (k : Nat) : Nat → Nat → Nat → K (List Nat)
  | 0, _, ct =>
    K.read (fun s => piKids s ct) >>= fun q =>
      match q with
      | some (d, _, pf) => K.lift (domM ops k (.val ct) d pf) >>= fun dom => pure [dom]
      | none => K.fail .internal
  | j + 1, i, ct =>
    K.read (fun s => piKids s ct) >>= fun q =>
      match q with
      | some (d, b, pf) =>
        K.lift (domM ops k (.val ct) d pf) >>= fun dom =>
          K.read (fun s => usesVar s b) >>= fun u =>
            K.lift (fresh2 i dom) >>= fun x =>
              piCod2 ops k b pf x >>= fun cod =>
                guardRows2 ops k j (i + 1) cod >>= fun rows =>
                  pure (if u = true then dom :: rows else rows)
      | none => K.fail .internal

theorem sim_guardRows {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} :
    ∀ (j i ct : Nat) (CT : Val), CT.vd ≤ i →
    Sim env tr (fun s => VR s ct CT) (guardRows2 ops k j i ct)
      (M.lift (guardRowsM j i CT) : NM.M St (List (Nat × Val)))
      (fun s rows Rows => VRs s rows (Rows.map Prod.snd))
  | 0, i, ct, CT, hvd => by
    rw [guardRows2]
    refine Sim.readL fun s0 hI0 hct => ?_
    rcases piKids_spec hI0 hct with ⟨pd, pb, pf, ty, b, fr, hk1, rfl, hcp, hnd, hnb, hf⟩ | ⟨hk1, -⟩
    · rw [hk1]
      dsimp only
      obtain ⟨hcd, ⟨dom, hdom⟩, -⟩ := pi_evals hI0 hnd hnb hcp
      refine Sim.eqS (mS' := Pure.pure [(i, dom)]) (by
        rw [guardRowsM, show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
        rfl) ?_
      refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
        rintro s - rfl; exact ⟨hk1, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
      refine Sim.pure fun s _ hs => ?_
      subst hs
      refine ⟨fun v hv => ?_, ?_⟩
      · obtain rfl := List.mem_singleton.mp hv
        exact hd.1
      · show [absV s d] = [dom]
        rw [hd.2]
    · rw [hk1]
      exact Sim.fail
  | j + 1, i, ct, CT, hvd => by
    rw [guardRows2]
    refine Sim.readL fun s0 hI0 hct => ?_
    rcases piKids_spec hI0 hct with ⟨pd, pb, pf, ty, b, fr, hk1, rfl, hcp, hnd, hnb, hf⟩ | ⟨hk1, -⟩
    · rw [hk1]
      dsimp only
      obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI0 hnd hnb hcp
      obtain ⟨hcb, cod, hcod⟩ := hbody (fresh i dom) rfl
      have hvs : vds fr.slots ≤ i := by rwa [Val.vd] at hvd
      have hdv : dom.vd ≤ i := Nat.le_trans (eval_vd hdom) hvs
      have hcv : cod.vd ≤ i + 1 := cod_vd hvs hcod
      refine Sim.eqS (mS' := (M.lift (guardRowsM j (i + 1) cod) : NM.M St _) >>= fun rows =>
          pure (if (nmask b).keep 0 = true then (i, dom) :: rows else rows)) (by
        rw [guardRowsM, show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
        dsimp only
        rw [hcod]
        dsimp only
        cases guardRowsM j (i + 1) cod <;> rfl) ?_
      refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
        rintro s - rfl; exact ⟨hk1, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
      refine Sim.readL (pre := fun s => s = s2) fun s2' _ hs => ?_
      subst hs
      have hu : usesVar s2' pb = (nmask b).keep 0 := by
        have hnb2 := hnb.mono hI0.wf hle2
        obtain ⟨eb, heb⟩ := get_of_lt hnb2.1
        unfold usesVar
        rw [heb]
        dsimp only
        rw [hI2.wf.nodes.mask pb eb heb, hnb2.2]
      rw [hu]
      refine Sim.bindLF (R := VR) ((sim_fresh2 (l := i) (D := dom)).pre (by
        rintro s - rfl; exact hd)) fun x s3 hI3 hle3 hx => ?_
      rw [Nat.max_eq_left hdv] at hx
      have hle13 := hle2.trans hle3
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI0.wf hle13, hf.mono hI0.wf hle13, hx⟩)) fun c s4 hI4 hle4 hc => ?_
      refine Sim.bindF ((sim_guardRows hops hk j (i + 1) c cod hcv).pre (by
        rintro s - rfl; exact hc)) fun rows Rows s5 hI5 hle5 hrows => ?_
      have hd5 := hd.mono hI2.wf (hle3.trans (hle4.trans hle5))
      refine Sim.pure fun s _ hs => ?_
      subst hs
      by_cases hb : (nmask b).keep 0 = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        refine ⟨fun v hv => ?_, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact hd5.1
          · exact hrows.1 v hv
        · show absV s d :: rows.map (absV s) = dom :: Rows.map Prod.snd
          rw [hd5.2, hrows.2]
      · rw [ite_eq_right hb, ite_eq_right hb]
        exact hrows
    · rw [hk1]
      exact Sim.fail

/-! ## The rows of a guard -/

/-- **The rows of `check_proj_guard`** (`13_tc.pk:481-516`): the structure's constructor must be
a stored constant; its type under the levels; the three loops. -/
def guardRowsTop2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat)
    (wh2 infv2 : Nat → K Nat) (t ls i gs : Nat) : K Bool :=
  K.read (fun s => ((s.ct t).tbl, s.ct, (s.atoms.lvls ls).length)) >>= fun q =>
    match q.1 with
    | some (tc, np, _, _) =>
      if (q.2.1 tc).kind ≠ 0 ∧ (q.2.1 tc).nlps = q.2.2 then
        K.lift (instFrame io (q.2.1 tc).lps ls []) >>= fun fe =>
          K.lift (eval ops false k (q.2.1 tc).ty fe) >>= fun ct =>
            openParams2 ops k np 0 ct >>= fun r =>
              guardRows2 ops k i np r >>= fun rows => rowsOk2 cmp wh2 infv2 gs rows
      else K.fail .internal
    | none => K.fail .internal

section Top
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} (hops : ops.OK) (hk : ops.KeepsInj)
  (hio : io.OK) (hcmp : cmp.OK) {k : Nat} {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
  (hwh : RedSim env tr wh2 whS) {infv2 : Nat → K Nat} {infvS : Val → NM.M St Val}
  (hinf : IoSim env tr infv2 infvS)
include hops hk hio hcmp hwh hinf

theorem sim_guardRowsTop (t ls i gs : Nat) (entry : ProjEntry) (us : List Level) (g : Level) :
    Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us ∧ LvR s gs g)
      (guardRowsTop2 ops io cmp k wh2 infv2 t ls i gs)
      (guardRowsS env whS infvS entry us g) BR := by
  unfold guardRowsTop2
  refine Sim.readLT fun s0 hI0 ⟨hfp, hls, hus, hg⟩ hct _ => ?_
  dsimp only
  obtain ⟨tb, hft, hi, rfl⟩ := Env.findProj?_some hfp
  have htbl := hct.tbl t
  rw [hft] at htbl
  cases hq : (s0.ct t).tbl with
  | none => exact Sim.fail
  | some q =>
    obtain ⟨tc, np, nf, nl⟩ := q
    rw [hq] at htbl
    obtain ⟨hctor, hnp, -, -⟩ := htbl
    subst hnp
    dsimp only
    by_cases hc : (s0.ct tc).kind ≠ 0 ∧ (s0.ct tc).nlps = (s0.atoms.lvls ls).length
    · rw [ite_eq_left hc]
      obtain ⟨hk0, hnl⟩ := hc
      have hkind := hct.kind tc
      cases hfind : env.find? (s0.atoms.name tc) with
      | none => rw [hfind] at hkind; exact absurd hkind hk0
      | some ci =>
        obtain ⟨hlps, hnlps, hty, htyN, -, -⟩ := hct.gen tc ci hfind
        have hl : us.length = ci.toConstantVal.levelParams.length := by rw [← hnlps, hnl, hus]
        obtain ⟨-, -, -, hcl, -, -⟩ := hct.wf.consts _ (Env.find?_mem hfind)
        have hcov : Covers ci.toConstantVal.type
            (Frame.root (Inst.mk' ci.toConstantVal.levelParams us)).slots := Covers.of_closed hcl _
        have hFv : ci.toConstantVal.type.hasFvar = false := by
          rw [← htyN]; exact absN_noFvar hI0.wf.nodes _
        obtain ⟨CT, hCT⟩ := eval_total hcov hFv
        have hvd0 : CT.vd ≤ 0 := by
          have := eval_vd hCT
          rwa [show (Frame.root (Inst.mk' ci.toConstantVal.levelParams us)).slots = [] from rfl,
            vds] at this
        refine Sim.eqS (mS' := (M.lift (openParamsM (tb.entry i).numParams 0 CT) : NM.M St _) >>=
            fun r => (M.lift (guardRowsM (tb.entry i).idx (tb.entry i).numParams r) :
              NM.M St _) >>= fun rows => rowsOkS whS infvS g rows) (by
          unfold guardRowsS
          rw [show (tb.entry i).ctor = s0.atoms.name tc from hctor.symm, hfind]
          dsimp only
          rw [ite_eq_left hl, hCT]
          dsimp only
          cases openParamsM (tb.entry i).numParams 0 CT with
          | none => rfl
          | some r =>
            rw [show (M.lift (some r) : NM.M St Val) = pure r from rfl, M.pure_bind]
            dsimp only
            cases guardRowsM (tb.entry i).idx (tb.entry i).numParams r <;> rfl) ?_
        rw [hlps]
        refine Sim.bindLF (b := Frame.root (Inst.mk' ci.toConstantVal.levelParams us)) (R := FR)
          ((sim_instFrame hio).pre (by
            rintro s - rfl
            exact ⟨hls, hus, ⟨fun _ hv => (nomatch hv), rfl⟩⟩)) fun fe s2 hI2 hle2 hfe => ?_
        refine Sim.bindLF (b := CT) (R := VR) ((sim_evalP hops hk hcov hCT).pre (by
          rintro s - rfl
          exact ⟨(show NR s0 _ _ from ⟨hty, htyN⟩).mono hI0.wf hle2, hfe⟩))
          fun ct s3 hI3 hle3 hct3 => ?_
        refine Sim.bindF ((sim_openParams hops hk tb.numParams 0 ct CT hvd0).pre (by
          rintro s - rfl; exact hct3)) fun r R s4 hI4 hle4 hr => ?_
        refine Sim.bindF ((sim_guardRows hops hk i tb.numParams r R (by
          have := hr.2; omega)).pre (by
            rintro s - rfl; exact hr.1)) fun rows Rows s5 hI5 hle5 hrows => ?_
        exact (sim_rowsOk hcmp hwh hinf gs g rows Rows).pre (by
          rintro s - rfl
          exact ⟨hg.mono (hle2.trans (hle3.trans (hle4.trans hle5))), hrows⟩)
    · rw [ite_eq_right hc]
      exact Sim.fail

/-- After the guard sort: nothing to show where it is never zero (`may == 0`), else the
rows. -/
def guardTail2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat)
    (wh2 infv2 : Nat → K Nat) (t ls i gs : Nat) : K Bool :=
  K.read (fun s => cmp.never s.atoms gs) >>= fun nz =>
    match nz with
    | true => pure true
    | false => guardRowsTop2 ops io cmp k wh2 infv2 t ls i gs

theorem sim_guardTail (t ls i gs : Nat) (entry : ProjEntry) (us : List Level) (g : Level) :
    Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us ∧ LvR s gs g)
      (guardTail2 ops io cmp k wh2 infv2 t ls i gs)
      (if g.isNeverZero = true then pure true else guardRowsS env whS infvS entry us g) BR := by
  unfold guardTail2
  refine Sim.readL fun s0 hI0 hp => ?_
  rw [hcmp.never _ gs hp.2.2.2.1, hp.2.2.2.2]
  cases g.isNeverZero with
  | true =>
    rw [ite_eq_left rfl]
    exact Sim.pure fun _ _ _ => rfl
  | false =>
    rw [ite_eq_right (by decide)]
    exact (sim_guardRowsTop hops hk hio hcmp hwh hinf t ls i gs entry us g).pre (by
      rintro s - rfl; exact hp)

/-- **The body of `check_proj_guard`** (`13_tc.pk:463-517` at nm-pancake ab85d44): the
structure must be an inductive at its number of levels; the guard sort is the stored result
sort under the levels, or what the walk of the type reaches; where it may be zero, the rows.
A `false` is the program's `throw`. -/
def guard2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat) (wh2 infv2 : Nat → K Nat)
    (t ls i : Nat) : K Bool :=
  K.read (fun s => (s.ct t, (s.atoms.lvls ls).length)) >>= fun q =>
    if q.1.kind = 4 ∧ q.1.nlps = q.2 then
      match q.1.res with
      | some rs =>
        K.lift (gsAt ops io q.1.lps rs ls) >>= fun gs =>
          guardTail2 ops io cmp k wh2 infv2 t ls i gs
      | none =>
        K.lift (instFrame io q.1.lps ls []) >>= fun fe =>
          K.lift (eval ops false k q.1.ty fe) >>= fun ty =>
            formerSort2 ops k wh2 (q.1.inp + q.1.nidx) ty >>= fun r =>
              match r with
              | some gs => guardTail2 ops io cmp k wh2 infv2 t ls i gs
              | none => K.fail .internal
    else K.fail .internal

/-- **The body of `check_proj_guard` on the flat stores is L1's `projGuardS` over
`guardRowsS`.** -/
theorem sim_guard (t ls i : Nat) (entry : ProjEntry) (us : List Level) :
    Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us)
      (guard2 ops io cmp k wh2 infv2 t ls i)
      (projGuardS env whS (guardRowsS env whS infvS) entry us) BR := by
  unfold guard2
  refine Sim.readLT fun s0 hI0 ⟨hfp, hls, hus⟩ hct _ => ?_
  dsimp only
  by_cases hc : (s0.ct t).kind = 4 ∧ (s0.ct t).nlps = (s0.atoms.lvls ls).length
  · rw [ite_eq_left hc]
    obtain ⟨h4, hlen⟩ := hc
    obtain ⟨tb, hft, hi, rfl⟩ := Env.findProj?_some hfp
    have hsn : tb.structName = s0.atoms.name t := (Env.findTable?_mem hft).2.1
    obtain ⟨cv, caps, hfind⟩ := kindOf_eq_four.mp ((hct.kind t).symm.trans h4)
    obtain ⟨hlps, hnlps, -⟩ := hct.ind t cv caps hfind
    obtain ⟨-, -, hty, htyN, -, hres⟩ := hct.gen t _ hfind
    obtain ⟨hinp, hnidx, -⟩ := hct.icaps t cv caps hfind
    simp only [ConstantInfo.toConstantVal] at htyN hres
    have hl : us.length = cv.levelParams.length := by rw [← hnlps, hlen, hus]
    have hfS : env.find? (tb.entry i).structName = some (.indInfo cv caps) := by
      rw [show (tb.entry i).structName = tb.structName from rfl, hsn]; exact hfind
    have hpre : ∀ {s : State}, s0.Le s →
        env.findProj? (s.atoms.name t) i = some (tb.entry i) ∧ ls < s.atoms.nls ∧
          s.atoms.lvls ls = us := fun hle =>
      ⟨by rw [hle.atoms.name]; exact hfp, Nat.lt_of_lt_of_le hls hle.atoms.nls,
        by rw [hle.atoms.lvls ls hls]; exact hus⟩
    cases hr : (s0.ct t).res with
    | some rs =>
      rw [hr] at hres
      dsimp only
      refine Sim.eqS (mS' :=
          if ((s0.atoms.lvl rs).subst cv.levelParams us).isNeverZero = true then pure true
          else guardRowsS env whS infvS (tb.entry i) us
            ((s0.atoms.lvl rs).subst cv.levelParams us)) (by
        unfold projGuardS
        rw [hfS]
        dsimp only
        rw [hres.2]
        dsimp only
        rw [ite_eq_left hl]) ?_
      rw [hlps]
      refine Sim.bindLF (b := (s0.atoms.lvl rs).subst cv.levelParams us) (R := LvR)
        (Sim.astep fun s l s' hI hs hct' hm => ?_) fun gs s1 hI1 hle1 hgs => ?_
      · subst hs
        obtain ⟨hst, hl'⟩ := gsAt_spec hops hk hio hres.1 hls hm
        rw [hus] at hl'
        exact ⟨hst, hl'⟩
      · exact (sim_guardTail hops hk hio hcmp hwh hinf t ls i gs (tb.entry i) us _).pre (by
          rintro s - rfl
          obtain ⟨h1, h2, h3⟩ := hpre hle1
          exact ⟨h1, h2, h3, hgs⟩)
    | none =>
      rw [hr] at hres
      dsimp only
      obtain ⟨-, -, -, hcl, -, -⟩ := hct.wf.consts _ (Env.find?_mem hfind)
      simp only [ConstantInfo.toConstantVal] at hcl
      have hcov : Covers cv.type (Frame.root (Inst.mk' cv.levelParams us)).slots :=
        Covers.of_closed hcl _
      have hFv : cv.type.hasFvar = false := by
        rw [← htyN]; exact absN_noFvar hI0.wf.nodes _
      obtain ⟨Tl, hTl⟩ := eval_total hcov hFv
      refine Sim.eqS (mS' := formerSortOS whS (caps.nparams + caps.nIdx) Tl >>= fun r =>
          match r with
          | some s =>
            if s.isNeverZero = true then pure true
            else guardRowsS env whS infvS (tb.entry i) us s
          | none => M.fail) (by
        unfold projGuardS
        rw [hfS]
        dsimp only
        rw [hres]
        dsimp only
        rw [ite_eq_left hl, hTl]
        dsimp only
        rw [formerSortS_eq, M.bind_assoc]
        congr 1
        funext r
        cases r with
        | none => rfl
        | some s =>
          show (if (Level.zeronessOf s).isNever = true then _ else _) = _
          rw [isNever_zeronessOf]) ?_
      rw [hlps, hinp, hnidx]
      refine Sim.bindLF (b := Frame.root (Inst.mk' cv.levelParams us)) (R := FR)
        ((sim_instFrame hio).pre (by
          rintro s - rfl
          exact ⟨hls, hus, ⟨fun _ hv => (nomatch hv), rfl⟩⟩)) fun fe s2 hI2 hle2 hfe => ?_
      refine Sim.bindLF (b := Tl) (R := VR) ((sim_evalP hops hk hcov hTl).pre (by
        rintro s - rfl
        exact ⟨(show NR s0 _ _ from ⟨hty, htyN⟩).mono hI0.wf hle2, hfe⟩))
        fun ty s3 hI3 hle3 hty3 => ?_
      refine Sim.bindF ((sim_formerSort hops hk hwh _ ty Tl).pre (by
        rintro s - rfl; exact hty3)) fun r r' s4 hI4 hle4 hr4 => ?_
      cases r with
      | none => exact Sim.fail
      | some gs =>
        cases r' with
        | none => exact hr4.elim
        | some u =>
          exact (sim_guardTail hops hk hio hcmp hwh hinf t ls i gs (tb.entry i) us u).pre (by
            rintro s - rfl
            obtain ⟨h1, h2, h3⟩ := hpre (hle2.trans (hle3.trans hle4))
            exact ⟨h1, h2, h3, hr4⟩)
  · rw [ite_eq_right hc]
    exact Sim.fail

end Top

end NM.L2

#print axioms NM.L2.sim_guard
