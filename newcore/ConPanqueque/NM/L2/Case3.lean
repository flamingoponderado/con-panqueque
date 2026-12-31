import ConPanqueque.NM.L2.FastClass

/-!
# NM/L2/Case3: `iota_case3` on rows

`iota_case3` with `former_never_zero_at` and `former_sort_walk` (`12_red.pk:556-592` at
nm-pancake 3953d8e) against L1's `case3S` (`NM/S/Knot`).

* `case3S_k`, `case3S_noFam`, `case3S_len`, `case3S_nz`, `case3S_res`, `case3S_walk`: `case3S`
  by the cases the program distinguishes.
* `neverAt`: `lv_never_zero(linst(CRESSORT, inst_mk(CLPS, us)))`.
* `formerSort2`, `sim_formerSort`: the walk (`whnf`, `pi_dom`, `fresh`, `pi_cod`) against
  `formerSortOS`.
* **`sim_case3`**: `case3_2` simulates `case3S` over any `whnf` that simulates.
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

/-! ## `case3S` by cases -/

theorem isNever_zeronessOf : ∀ u : Level, (Level.zeronessOf u).isNever = u.isNeverZero
  | .zero => rfl
  | .succ _ => rfl
  | .param _ => rfl
  | .max a b => by
    rw [Level.zeronessOf, Level.isNeverZero, ← isNever_zeronessOf a, ← isNever_zeronessOf b]
    cases Level.zeronessOf a <;> cases Level.zeronessOf b <;> rfl
  | .imax a b => by rw [Level.zeronessOf, Level.isNeverZero, isNever_zeronessOf b]

section L1
variable {σ : Type} {wh : Val → NM.M σ Val} {T : Name} {us : List Level}

theorem case3S_k : case3S env wh true T us = pure false := by
  unfold case3S
  rw [ite_eq_left (by unfold case3Static iotaNoCert; rfl)]

theorem case3S_noFam (h : ctorFamily env.find? T = none) :
    case3S env wh false T us = pure true := by
  unfold case3S
  rw [ite_eq_right (by unfold case3Static iotaNoCert; simp [h]), h]

variable {cvT : ConstantVal} {caps : IndCaps}

theorem case3S_len (h : ctorFamily env.find? T = some (cvT, caps))
    (hl : cvT.levelParams.length ≠ us.length) : case3S env wh false T us = pure true := by
  unfold case3S
  rw [ite_eq_right (by unfold case3Static iotaNoCert; simp [h, hl]), h]
  exact ite_eq_right fun hh => hl hh.1

theorem case3S_nz (h : ctorFamily env.find? T = some (cvT, caps))
    (hl : cvT.levelParams.length = us.length) (hnz : caps.neverZero = true) :
    case3S env wh false T us = pure false := by
  unfold case3S
  rw [ite_eq_left (by unfold case3Static iotaNoCert; simp [h, hl, hnz])]

theorem case3S_res (h : ctorFamily env.find? T = some (cvT, caps))
    (hl : cvT.levelParams.length = us.length) (hnz : caps.neverZero = false) {u : Level}
    (hr : formerResSort cvT.type = some u) :
    case3S env wh false T us = pure (!(u.subst cvT.levelParams us).isNeverZero) := by
  have hf : formerNeverZero cvT us = (u.subst cvT.levelParams us).isNeverZero := by
    unfold formerNeverZero formerZ
    rw [hr]
    dsimp only
    rw [← Level.zeronessOf_subst, isNever_zeronessOf]
  have hs : case3Static env false T us = !(u.subst cvT.levelParams us).isNeverZero := by
    unfold case3Static iotaNoCert; simp [h, hl, hnz, hf]
  unfold case3S
  rw [hs]
  cases (u.subst cvT.levelParams us).isNeverZero with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide), h]
    exact ite_eq_right fun hh => by rw [hr] at hh; exact nomatch hh.2

theorem case3S_walk (h : ctorFamily env.find? T = some (cvT, caps))
    (hl : cvT.levelParams.length = us.length) (hnz : caps.neverZero = false)
    (hr : formerResSort cvT.type = none) {t : Val}
    (ht : NM.eval cvT.type (Frame.root (Inst.mk' cvT.levelParams us)) = some t) :
    case3S env wh false T us =
      formerSortOS wh (caps.nparams + caps.nIdx) t >>= fun r =>
        match r with
        | some s => pure (!(Level.zeronessOf s).isNever)
        | none => pure true := by
  have hf : formerNeverZero cvT us = false := by
    unfold formerNeverZero formerZ; rw [hr]; rfl
  have hs : case3Static env false T us = true := by
    unfold case3Static iotaNoCert; simp [h, hl, hnz, hf]
  unfold case3S
  rw [hs, ite_eq_right (by decide), h]
  dsimp only
  rw [ite_eq_left ⟨hl, hr⟩, ht]
  rfl

end L1

/-! ## The stored result sort -/

/-- `lv_never_zero(linst(rs, inst_mk(lps, ls)))`, negated: the answer of `iota_case3` at a
family whose type shows its sort. -/
def neverAt (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (lps : List Name) (rs ls : Nat) :
    M Bool :=
  mbind (atomM fun a => io.instMk a lps ls) fun inst =>
    mbind (atomM fun a => ops.linst a rs inst) fun l s => .ok (!(cmp.never s.atoms l), s)

theorem neverAt_spec {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} (hops : ops.OK)
    (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) {s s' : State} {lps : List Name}
    {rs ls : Nat} {r : Bool} (hrs : rs < s.atoms.nl) (hls : ls < s.atoms.nls)
    (h : neverAt ops io cmp lps rs ls s = .ok (r, s')) :
    AStep s s' ∧ r = !((s.atoms.lvl rs).subst lps (s.atoms.lvls ls)).isNeverZero := by
  obtain ⟨inst, s1, h1, h2⟩ := mbind_ok h
  obtain ⟨a1, hf1, rfl⟩ := atomM_ok h1
  obtain ⟨hx1, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hf1
  obtain ⟨l, s2, h3, h4⟩ := mbind_ok h2
  obtain ⟨a2, hf2, rfl⟩ := atomM_ok h3
  obtain ⟨hx2, hl, hlv⟩ := hops.linst _ _ _ _ _ (Nat.lt_of_lt_of_le hrs hx1.nl) hin hf2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h4)
  refine ⟨AStep.trans ⟨a1, rfl, hx1, hinj⟩ ⟨a2, rfl, hx2, fun hj => hk.linst _ _ _ _ _ hj hf2⟩,
    ?_⟩
  show (!(cmp.never a2 l)) = _
  rw [hcmp.never a2 l hl, hlv, hinst, hx1.lvl rs hrs, subst_mk']

/-- A computation that grows the atom stores only, against a pure L1 value. -/
theorem Sim.astep {α β : Type} {pre : State → Prop} {m : M α} {b : β}
    {R : State → α → β → Prop}
    (h : ∀ s a s', Inv s → pre s → CtOK env s → m s = .ok (a, s') → AStep s s' ∧ R s' a b) :
    Sim env tr pre (K.lift m) (Pure.pure b : NM.M St β) R := by
  refine Sim.liftT fun s a s' hI hp hct hm => ?_
  obtain ⟨hs, hr⟩ := h s a s' hI hp hct hm
  obtain ⟨hJ', hle⟩ := (J.mk hI hct).step hs
  obtain ⟨a', rfl, -, -⟩ := hs
  exact ⟨hle, hJ'.inv.wf, hJ'.inv.cok, hJ'.inv.inj, rfl, rfl, hJ'.inv.cov, hr⟩

/-! ## The walk -/

/-- An optional level id denotes an optional level. -/
def OLR (s : State) : Option Nat → Option Level → Prop
  | some l, some u => LvR s l u
  | none, none => True
  | _, _ => False

/-- The level of a sort row. -/
def sortRow (s : State) (w : Nat) : Option Nat :=
  match rowD s w with
  | .sort l => some l
  | _ => none

theorem sortRow_spec {s : State} (hwf : s.WF) {w : Nat} {W : Val} (hw : VR s w W) :
    (∃ l, sortRow s w = some l ∧ l < s.atoms.nl ∧ W = .sort (s.atoms.lvl l)) ∨
      (sortRow s w = none ∧ ∀ u, W ≠ .sort u) := by
  obtain ⟨r, hr, hrd, hok, hX⟩ := val_view hwf hw
  subst hX
  unfold sortRow
  rw [hrd]
  cases r with
  | sort l => exact .inl ⟨l, rfl, hok, rfl⟩
  | lam n f =>
    obtain ⟨ty, b, fr, -, -, hA⟩ := lam_view hwf hok
    rw [hA]; exact .inr ⟨rfl, fun u hu => nomatch hu⟩
  | pi n f =>
    obtain ⟨ty, b, fr, -, -, hA⟩ := pi_view hwf hok
    rw [hA]; exact .inr ⟨rfl, fun u hu => nomatch hu⟩
  | _ => exact .inr ⟨rfl, fun u hu => nomatch hu⟩

/-- **`former_sort_walk`'s loop** (`12_red.pk:561-572`): `n` times a `∀` row entered under a
fresh variable of its domain, then a sort row; no level where a head normal form is neither. -/
def formerSort2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) : Nat → Nat → K (Option Nat)
  | 0, t => wh2 t >>= fun w => K.read fun s => sortRow s w
  | n + 1, t =>
    wh2 t >>= fun w =>
      K.read (fun s => (piKids s w, vdOf s w)) >>= fun q =>
        match q.1 with
        | some (d, b, pf) =>
          K.lift (domM ops k (.val w) d pf) >>= fun dom =>
            K.lift (fresh2 q.2 dom) >>= fun x =>
              piCod2 ops k b pf x >>= fun cod => formerSort2 ops k wh2 n cod
        | none => pure none

theorem sim_formerSort {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) :
    ∀ (n t : Nat) (T : Val),
      Sim env tr (fun s => VR s t T) (formerSort2 ops k wh2 n t) (formerSortOS whS n T) OLR
  | 0, t, T => by
    rw [formerSort2, formerSortOS]
    refine Sim.fix fun s0 hI0 ht => ?_
    refine Sim.bindF ((hwh t T).pre (by rintro s - rfl; exact ht)) fun w W s1 hI1 hle1 hw => ?_
    rcases sortRow_spec hI1.wf hw with ⟨l, h1, hl, rfl⟩ | ⟨h1, hne⟩
    · exact Sim.read fun s _ hs => by subst hs; rw [h1]; exact ⟨hl, rfl⟩
    · refine Sim.eqS (mS' := Pure.pure none) ?_
        (Sim.read fun s _ hs => by subst hs; rw [h1]; trivial)
      cases W <;> first | rfl | exact absurd rfl (hne _)
  | n + 1, t, T => by
    rw [formerSort2, formerSortOS]
    refine Sim.fix fun s0 hI0 ht => ?_
    refine Sim.bindF ((hwh t T).pre (by rintro s - rfl; exact ht)) fun w W s1 hI1 hle1 hw => ?_
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    dsimp only
    rcases piKids_spec hI1 hw with ⟨pd, pb, pf, ty, b, fr, hk1, rfl, hcp, hnd, hnb, hf⟩ | ⟨hk1, hne⟩
    · rw [hk1, hw.vd, show (Val.pi ty b fr.inst fr.slots).vd = vds fr.slots from by rw [Val.vd]]
      dsimp only
      obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI1 hnd hnb hcp
      obtain ⟨hcb, cod, hcod⟩ := hbody (fresh (vds fr.slots) dom) rfl
      have hvd : dom.vd ≤ vds fr.slots := eval_vd hdom
      rw [show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
      dsimp only
      rw [hcod]
      dsimp only
      refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
        rintro s - rfl; exact ⟨hk1, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
      refine Sim.bindLF (R := VR) ((sim_fresh2 (l := vds fr.slots) (D := dom)).pre (by
        rintro s - rfl; exact hd)) fun x s3 hI3 hle3 hx => ?_
      rw [Nat.max_eq_left hvd] at hx
      have hle13 := hle2.trans hle3
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI1.wf hle13, hf.mono hI1.wf hle13, hx⟩)) fun c s4 hI4 hle4 hc => ?_
      exact (sim_formerSort hops hk hwh n c cod).pre (by rintro s - rfl; exact hc)
    · rw [hk1]
      refine Sim.eqS (mS' := Pure.pure none) ?_ (Sim.pure fun _ _ _ => trivial)
      cases W <;> first | rfl | exact absurd rfl hne

/-! ## `iota_case3` -/

/-- **`iota_case3`** (`12_red.pk:574-592`): a K recursor needs no certificate; a family that is
not a stored inductive, or at another number of levels, has them run; a family recorded as
never zero needs none; else by the stored result sort at the levels, or, where the type does
not show its sort, by the walk. -/
def case3_2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat) (wh2 : Nat → K Nat)
    (isK : Bool) (c ls : Nat) : K Bool :=
  match isK with
  | true => pure false
  | false =>
    K.read (fun s => (s.ct c, (s.atoms.lvls ls).length)) >>= fun q =>
      if q.1.kind = 4 then
        if q.1.nlps = q.2 then
          match q.1.nz with
          | true => pure false
          | false =>
            match q.1.res with
            | some rs => K.lift (neverAt ops io cmp q.1.lps rs ls)
            | none =>
              K.lift (instFrame io q.1.lps ls []) >>= fun fe =>
                K.lift (eval ops false k q.1.ty fe) >>= fun t =>
                  formerSort2 ops k wh2 (q.1.inp + q.1.nidx) t >>= fun r =>
                    match r with
                    | some l => K.read fun s => !(cmp.never s.atoms l)
                    | none => pure true
        else pure true
      else pure true

theorem ctorFamily_ind {N : Name} {cv : ConstantVal} {caps : IndCaps}
    (h : env.find? N = some (.indInfo cv caps)) : ctorFamily env.find? N = some (cv, caps) := by
  unfold ctorFamily; rw [h]

/-- **`iota_case3` on the flat stores is L1's `case3S`.** -/
theorem sim_case3 {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} (hops : ops.OK)
    (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) {k : Nat} {wh2 : Nat → K Nat}
    {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) (isK : Bool) (c ls : Nat)
    (N : Name) (us : List Level) :
    Sim env tr (fun s => s.atoms.name c = N ∧ ls < s.atoms.nls ∧ s.atoms.lvls ls = us)
      (case3_2 ops io cmp k wh2 isK c ls) (case3S env whS isK N us) BR := by
  cases isK with
  | true =>
    rw [case3S_k]
    exact Sim.pure fun _ _ _ => rfl
  | false =>
    unfold case3_2
    dsimp only
    refine Sim.readLT fun s0 hI0 ⟨hN, hls, hus⟩ hct _ => ?_
    dsimp only
    have hkind := hct.kind c
    rw [hN] at hkind
    have hother : (s0.ct c).kind ≠ 4 → ctorFamily env.find? N = none →
        Sim env tr (fun s => s = s0)
          (if (s0.ct c).kind = 4 then
            if (s0.ct c).nlps = (s0.atoms.lvls ls).length then
              match (s0.ct c).nz with
              | true => pure false
              | false =>
                match (s0.ct c).res with
                | some rs => K.lift (neverAt ops io cmp (s0.ct c).lps rs ls)
                | none =>
                  K.lift (instFrame io (s0.ct c).lps ls []) >>= fun fe =>
                    K.lift (eval ops false k (s0.ct c).ty fe) >>= fun t =>
                      formerSort2 ops k wh2 ((s0.ct c).inp + (s0.ct c).nidx) t >>= fun r =>
                        match r with
                        | some l => K.read fun s => !(cmp.never s.atoms l)
                        | none => pure true
            else pure true
          else pure true) (case3S env whS false N us) BR := by
      intro h4 hfam
      rw [ite_eq_right h4, case3S_noFam hfam]
      exact Sim.pure fun _ _ _ => rfl
    cases hfind : env.find? N with
    | none =>
      rw [hfind] at hkind
      exact hother (by rw [hkind]; decide) (by unfold ctorFamily; rw [hfind])
    | some ci =>
      rw [hfind] at hkind
      cases ci with
      | indInfo cv caps =>
        have hfam := ctorFamily_ind hfind
        obtain ⟨hlps, hnlps, -⟩ := hct.ind c cv caps (by rw [hN]; exact hfind)
        have hnz := hct.nz c cv caps (by rw [hN]; exact hfind)
        obtain ⟨-, -, hty, htyN, -, hres⟩ := hct.gen c _ (by rw [hN]; exact hfind)
        obtain ⟨hinp, hnidx, -⟩ := hct.icaps c cv caps (by rw [hN]; exact hfind)
        simp only [ConstantInfo.toConstantVal] at htyN hres
        rw [ite_eq_left (show (s0.ct c).kind = 4 from hkind)]
        by_cases hlen : (s0.ct c).nlps = (s0.atoms.lvls ls).length
        · rw [ite_eq_left hlen]
          have hl : cv.levelParams.length = us.length := by rw [← hnlps, hlen, hus]
          cases hz : (s0.ct c).nz with
          | true =>
            rw [case3S_nz hfam hl (by rw [← hnz, hz])]
            exact Sim.pure fun _ _ _ => rfl
          | false =>
            have hz' : caps.neverZero = false := by rw [← hnz, hz]
            dsimp only
            cases hr : (s0.ct c).res with
            | some rs =>
              rw [hr] at hres
              rw [case3S_res hfam hl hz' hres.2]
              dsimp only
              refine Sim.astep fun s r s' hI hs hct' hm => ?_
              subst hs
              obtain ⟨hst, hr'⟩ := neverAt_spec hops hk hio hcmp hres.1 hls hm
              exact ⟨hst, by rw [hr', hlps, hus]⟩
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
              rw [case3S_walk hfam hl hz' hres hTl, hlps, hinp, hnidx]
              refine Sim.bindLF (b := Frame.root (Inst.mk' cv.levelParams us)) (R := FR)
                ((sim_instFrame hio).pre (by
                  rintro s - rfl
                  exact ⟨hls, hus, ⟨fun _ hv => (nomatch hv), rfl⟩⟩)) fun fe s2 hI2 hle2 hfe => ?_
              refine Sim.bindLF (b := Tl) (R := VR) ((sim_evalP hops hk hcov hTl).pre (by
                rintro s - rfl
                exact ⟨(show NR s0 _ _ from ⟨hty, htyN⟩).mono hI0.wf hle2, hfe⟩))
                fun t s3 hI3 hle3 ht => ?_
              refine Sim.bindF ((sim_formerSort hops hk hwh _ t Tl).pre (by
                rintro s - rfl; exact ht)) fun r r' s4 hI4 hle4 hr4 => ?_
              cases r with
              | none =>
                cases r' with
                | none => exact Sim.pure fun _ _ _ => rfl
                | some u => exact hr4.elim
              | some l =>
                cases r' with
                | none => exact hr4.elim
                | some u =>
                  refine Sim.read fun s _ hs => ?_
                  subst hs
                  show (!(Level.zeronessOf u).isNever) = !(cmp.never s.atoms l)
                  rw [hcmp.never _ l hr4.1, hr4.2, isNever_zeronessOf]
        · rw [ite_eq_right hlen]
          rw [case3S_len hfam (fun hh => hlen (by rw [hnlps, hh, hus]))]
          exact Sim.pure fun _ _ _ => rfl
      | _ =>
        exact hother (by rw [hkind]; exact fun hh => nomatch hh)
          (by unfold ctorFamily; rw [hfind])

end NM.L2

#print axioms NM.L2.sim_case3
