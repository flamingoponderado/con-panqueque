import ConPanqueque.NM.L2.LitList

/-!
# NM/L2/ProjLit: the projection of a literal (`docs/new-machine/L2-ARCH.md` §9.5)

The two literal cases of `reduce_proj_core` (`nm-pancake/src/12_red.pk:403-418` at ab85d44),
with `byte_lit_data` (`:346-359`) and `str_to_bytes` (`:386-401`).

* `byteDataV`, **`eval_byteLitData`**: the value L1's `eval` gives con-leche's `byteLitData`
  under the root frame.
* `strBytesM`, `bytesG`: the byte array literal of a string literal, by the service
  `LitOps.strBytes` (the UTF-8 loop and `blob_mk` are the service; its contract is stated on
  the denotations).
* `byteData`, `byteData_spec`: `byte_lit_data` in the order of the program (`lit_list` at
  `UInt8`; the level list `[0]`; `UInt8`; `Array.mk.{0}`; the application to both).
* `projLit2`, **`sim_projLit`**: the literal cases against L1's `projLit`.  The guards: the
  structure's NAME is compared (the program compares the id with `G_P_STRING`,
  `G_P_BYTEARRAY`); `G_STRLIT` with `str_table_ok()` is the stored boolean `LitCfg.strOk`
  (`CtOK'.strOk`), as in `infer` of a literal; the same for byte arrays.

With it `Sub.projLit` is no parameter (`L2/CvArm`: `subOf`).
-/

namespace NM.L2
open ConLeche

/-! ## The L1 side -/

/-- The value of `byteLitData b`. -/
def byteDataV (b : ByteArray) : Val :=
  .app (.const arrayMkName [.zero])
    [.const uint8Name [], listLitV uint8Name uint8OfNatName (b.data.toList.map UInt8.toNat)]

theorem byteLitData_eq (b : ByteArray) :
    byteLitData b =
      .app (.app (.const arrayMkName [.zero]) (.const uint8Name []))
        (listLitE uint8Name uint8OfNatName (b.data.toList.map UInt8.toNat)) := by
  unfold byteLitData
  congr 1
  induction b.data.toList with
  | nil => rfl
  | cons c cs ih => simp only [List.foldr_cons, List.map_cons, listLitE, ih]

theorem eval_byteLitData (b : ByteArray) :
    NM.eval (byteLitData b) (Frame.root Inst.id) = some (byteDataV b) := by
  rw [byteLitData_eq]
  have h := eval_listLit uint8Name uint8OfNatName (b.data.toList.map UInt8.toNat)
  simp [NM.eval, NM.evalSp, trimFor_root, NM.strictHead, Expr.getAppFn, NM.mkApp, h, byteDataV,
    Level.subst]

/-! ## The store steps -/

/-- `str_to_bytes`: the byte array literal of the string literal `(k, x)`, as a value. -/
def strBytesM (li : LitOps) (k x : Nat) : M Nat := fun s =>
  match li.strBytes s.atoms k x with
  | .ok ((k', x'), a') => internV (.lit k' x') { s with atoms := a' }
  | .error e => .error e

theorem bytesG {li : LitOps} (hli : li.OK) {s s' : State} {k x v : Nat} {str : String}
    (hwf : s.WF) (hc : s.COK) (hlit : s.atoms.lit k x = .strVal str)
    (h : strBytesM li k x s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧ absV s' v = .lit (.byteArrayVal str.toUTF8) := by
  unfold strBytesM at h
  split at h
  · rename_i k' x' a' hm
    obtain ⟨hx, hlr, hinj, hb⟩ := hli.strBytes _ _ _ _ _ _ hm
    obtain ⟨hle1, hwf1⟩ := hwf.setAtoms hx
    obtain ⟨hle2, hwf2, hrow, hpos, ha, -, -⟩ :=
      internV_spec (r := .lit k' x') hwf1 hlr (fun h => nomatch h) h
    have hc2 : s'.c = s.c := internV_c (s := { s with atoms := a' }) h
    refine ⟨⟨hle1.trans hle2, hwf2, hc.mono hwf (hle1.trans hle2) hc2, fun hj => ha ▸ hinj hj,
      hc2, (Plain.of_vals (s := s) (s' := { s with atoms := a' }) rfl).trans
        (internV_plain rfl h)⟩, ⟨hpos, lt_of_get hrow⟩, ?_⟩
    rw [hwf2.absV_eq hrow]
    show Val.lit (s'.atoms.lit k' x') = _
    rw [ha]
    exact congrArg Val.lit (hb str hlit)
  · exact nomatch h

/-- **`byte_lit_data`** (`12_red.pk:346-359`) on the bytes `xs`. -/
def byteData (li : LitOps) (cfg : LitCfg) (xs : List Nat) : M Nat := fun s => do
  let (l, s1) ← litList2 li cfg.uint8 cfg.uint8OfNat cfg.listNil cfg.listCons xs s
  let (l0, s2) ← atomM li.zeroList s1
  let (u8t, s3) ← internV (.const cfg.uint8 0) s2
  let (mk, s4) ← internV (.const cfg.arrayMk l0) s3
  mkApp2 mk [u8t, l] s4

theorem byteData_spec {li : LitOps} (hli : li.OK) {cfg : LitCfg} {xs : List Nat} {s s' : State}
    {v : Nat} (hwf : s.WF) (hc : s.COK)
    (hnil : s.atoms.name cfg.listNil = listNilName)
    (hcons : s.atoms.name cfg.listCons = listConsName)
    (h : byteData li cfg xs s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧
      absV s' v = .app (.const (s.atoms.name cfg.arrayMk) [.zero])
        [.const (s.atoms.name cfg.uint8) [],
          listLitV (s.atoms.name cfg.uint8) (s.atoms.name cfg.uint8OfNat) xs] := by
  unfold byteData at h
  obtain ⟨⟨l, s1⟩, h1, h⟩ := ebind_ok.mp h
  obtain ⟨⟨l0, s2⟩, h2, h⟩ := ebind_ok.mp h
  obtain ⟨⟨u8t, s3⟩, h3, h⟩ := ebind_ok.mp h
  obtain ⟨⟨mk, s4⟩, h4, h⟩ := ebind_ok.mp h
  obtain ⟨g1, hl⟩ := litList2_spec hli hwf hc hnil hcons h1
  obtain ⟨g2, hl0, el0⟩ := zeroG hli g1.wf g1.cok h2
  have g02 := g1.trans g2
  obtain ⟨g3, hu, eu⟩ := constG g2.wf g2.cok g2.wf.atoms.nls h3
  rw [g2.wf.atoms.lvls0, g02.le.atoms.name] at eu
  have g03 := g02.trans g3
  have hl3 : l0 < s3.atoms.nls := Nat.lt_of_lt_of_le hl0 g3.le.atoms.nls
  have el3 : s3.atoms.lvls l0 = [.zero] := by rw [g3.le.atoms.lvls l0 hl0]; exact el0
  obtain ⟨g4, hm, em⟩ := constG g3.wf g3.cok hl3 h4
  rw [el3, g03.le.atoms.name] at em
  have g04 := g03.trans g4
  have hu4 : VR s4 u8t (.const (s.atoms.name cfg.uint8) []) := VR.mono g3.wf g4.le ⟨hu, eu⟩
  have hl4 := hl.mono g1.wf ((g2.trans g3).trans g4).le
  obtain ⟨g5, hv, ev⟩ := appG g4.wf g4.cok hm
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hu4.1
      · rw [List.mem_singleton.mp hy]; exact hl4.1) h
  refine ⟨g04.trans g5, hv, ?_⟩
  rw [ev, em]
  simp only [List.map_cons, List.map_nil, hu4.2, hl4.2, NM.mkApp]

/-! ## The literal cases of `reduce_proj_core` -/

/-- The literal of a literal row, with its ids. -/
def litOf (s : State) (c : Nat) : Option (Nat × Nat × Literal) :=
  match rowD s c with
  | .lit k x => some (k, x, s.atoms.lit k x)
  | _ => none

theorem litOf_spec {s : State} (hI : Inv s) {c : Nat} {C : Val} (h : VR s c C) :
    (∀ k x l, litOf s c = some (k, x, l) → C = .lit l ∧ s.atoms.lit k x = l) ∧
      (litOf s c = none → ∀ l, C ≠ .lit l) := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hkd := kind_abs hI.wf hr
  rw [h.2] at hkd
  unfold litOf
  rw [rowD_of hr]
  refine ⟨fun k x l hl => ?_, fun hn l hl => ?_⟩
  · cases r with
    | lit k' x' =>
      obtain ⟨rfl, rfl, rfl⟩ : k' = k ∧ x' = x ∧ s.atoms.lit k' x' = l := by
        simpa using hl
      exact ⟨by rw [← h.2, hI.wf.absV_eq hr]; rfl, rfl⟩
    | _ => exact nomatch hl
  · subst hl
    obtain ⟨k, x, rfl⟩ := row_lit_of_kind' hkd.symm
    exact nomatch hn

/-- **`reduce_proj_core` at a string or byte array literal** (`12_red.pk:404-418`). -/
def projLit2 (li : LitOps) (sn i c : Nat) : K (Option Nat) :=
  K.read (fun s => (litOf s c, s.atoms.name sn, s.cfg)) >>= fun q =>
    match q.1 with
    | some (k, x, .strVal _) =>
      if q.2.1 = stringName ∧ i = 0 ∧ q.2.2.strOk = true then
        K.lift (strBytesM li k x) >>= fun v => pure (some v)
      else pure none
    | some (_, _, .byteArrayVal b) =>
      if q.2.1 = byteArrayName ∧ i = 0 ∧ q.2.2.bytesOk = true then
        K.lift (byteData li q.2.2 (b.data.toList.map UInt8.toNat)) >>= fun v => pure (some v)
      else pure none
    | _ => pure none

section
variable {env : Env} {tr : Nat → Option Snap}

/-- **The literal cases of the projection step are L1's `projLit`.** -/
theorem sim_projLit {li : LitOps} (hli : li.OK) (sn i c : Nat) (N : Name) (C : Val) :
    Sim env tr (fun s => s.atoms.name sn = N ∧ VR s c C) (projLit2 li sn i c)
      (Pure.pure (NM.projLit env N i C) : NM.M St (Option Val)) OptR := by
  unfold projLit2
  refine Sim.readLT fun s0 hI0 ⟨hN, hc⟩ hct _ => ?_
  obtain ⟨hsome, hnone⟩ := litOf_spec hI0 hc
  have fin : ∀ (v : Nat) (X : Val) (s1 : State), VR s1 v X →
      Sim env tr (fun s => s = s1) (pure (some v) : K (Option Nat))
        (Pure.pure (some X) : NM.M St (Option Val)) OptR := fun v X s1 hv =>
    Sim.pure fun s _ hs1 => by
      subst hs1
      exact ⟨by simp only [Option.map_some]; rw [hv.2], fun r hr => by
        obtain rfl := Option.some.inj hr; exact hv.1⟩
  cases hl : litOf s0 c with
  | none =>
    have hp : NM.projLit env N i C = none := by
      cases C <;> first | rfl | exact absurd rfl (hnone hl _)
    rw [hp]
    exact Sim.pure fun _ _ _ => optR_none
  | some p =>
    obtain ⟨k, x, l⟩ := p
    obtain ⟨rfl, hlx⟩ := hsome k x l hl
    cases l with
    | natVal n => exact Sim.pure fun _ _ _ => optR_none
    | strVal str =>
      dsimp only
      by_cases hg : s0.atoms.name sn = stringName ∧ i = 0 ∧ s0.cfg.strOk = true
      · rw [ite_eq_left hg]
        have hg' : N = stringName ∧ i = 0 ∧ strLitStored env = true ∧ strTableOk env = true := by
          obtain ⟨h1, h2, h3⟩ := hg
          rw [hct.strOk, Bool.and_eq_true] at h3
          exact ⟨hN ▸ h1, h2, h3⟩
        have hp : NM.projLit env N i (.lit (.strVal str)) =
            some (.lit (.byteArrayVal str.toUTF8)) := by
          unfold NM.projLit; exact ite_eq_left hg'
        rw [hp]
        refine Sim.bindLF (R := VR) (b := .lit (.byteArrayVal str.toUTF8)) ?_
          fun v s1 hI1 hle1 hv => fin v _ s1 hv
        refine Sim.lift fun st v st' hI hst hm => ?_
        subst hst
        obtain ⟨g, hv, ev⟩ := bytesG hli hI.wf hI.cok hlx hm
        exact ⟨g.le, g.wf, g.cok, g.inj hI.inj, by rw [g.c], by rw [g.c],
          hI.cov.plain hI.wf g.le g.plain, hv, ev⟩
      · rw [ite_eq_right hg]
        have hp : NM.projLit env N i (.lit (.strVal str)) = none := by
          unfold NM.projLit
          refine ite_eq_right fun hg' => hg ?_
          obtain ⟨h1, h2, h3, h4⟩ := hg'
          exact ⟨hN.trans h1, h2, by rw [hct.strOk, h3, h4]; rfl⟩
        rw [hp]
        exact Sim.pure fun _ _ _ => optR_none
    | byteArrayVal b =>
      dsimp only
      by_cases hg : s0.atoms.name sn = byteArrayName ∧ i = 0 ∧ s0.cfg.bytesOk = true
      · rw [ite_eq_left hg]
        have hg' : N = byteArrayName ∧ i = 0 ∧ byteLitStored env = true ∧
            byteTableOk env = true := by
          obtain ⟨h1, h2, h3⟩ := hg
          rw [hct.bytesOk, Bool.and_eq_true] at h3
          exact ⟨hN ▸ h1, h2, h3⟩
        have hp : NM.projLit env N i (.lit (.byteArrayVal b)) = some (byteDataV b) := by
          unfold NM.projLit
          dsimp only
          rw [ite_eq_left hg', eval_byteLitData]
        rw [hp]
        refine Sim.bindLF (R := VR) (b := byteDataV b) ?_ fun v s1 hI1 hle1 hv => fin v _ s1 hv
        refine Sim.lift fun st v st' hI hst hm => ?_
        subst hst
        obtain ⟨-, -, -, nnil, ncons, -, nu8, nu8of, namk⟩ := hct.lits
        obtain ⟨g, hv, ev⟩ := byteData_spec hli hI.wf hI.cok nnil ncons hm
        refine ⟨g.le, g.wf, g.cok, g.inj hI.inj, by rw [g.c], by rw [g.c],
          hI.cov.plain hI.wf g.le g.plain, hv, ?_⟩
        rw [ev, nu8, nu8of, namk]
        rfl
      · rw [ite_eq_right hg]
        have hp : NM.projLit env N i (.lit (.byteArrayVal b)) = none := by
          unfold NM.projLit
          refine ite_eq_right fun hg' => hg ?_
          obtain ⟨h1, h2, h3, h4⟩ := hg'
          exact ⟨hN.trans h1, h2, by rw [hct.bytesOk, h3, h4]; rfl⟩
        rw [hp]
        exact Sim.pure fun _ _ _ => optR_none

end

end NM.L2

#print axioms NM.L2.sim_projLit
