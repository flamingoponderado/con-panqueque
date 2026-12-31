import ConPanqueque.NM.L2.Lit
import ConPanqueque.NM.L2.Binder
import ConPanqueque.NM.S.ConvRules

/-!
# NM/L2/LitList: the constructor forms of literals, built in the stores (U4e-6, U6)

`lit_list`, `str_lit_of_list` and the string arm of `one_sided` (`12_red.pk:322-366`,
`14_cv.pk:425-440` at nm-pancake 4b647de).

* `listLitE`, `listLitV`, **`eval_listLit`**: the list literal `[ofNat x₀, …] : List elem` as a
  term and as the value L1's `eval` gives it under the root frame; `strLitOfList_eq`,
  `strOfListVal_eq`: con-leche's `strLitOfList` is `String.ofList` of that list at `Char`.
* `Grow`: what a builder of plain rows leaves (growth, the invariants of the stores, the tables
  untouched, no closure row added); `constG`, `appG`, `natG`, `zeroG`: the four store steps.
* `litGo`, `litList2`, **`litList2_spec`**: `lit_list` in the order of the program (the level
  list `[0]` by the service `LitOps.zeroList`; the element type; `List.nil` applied; `List.cons`
  applied to the type once; then from the last element to the first: the numeral by
  `LitOps.mkNat`, `ofNat` applied, the spine extended).
* `strBuild`, `str2`, **`sim_str`**: `one_sided` at a string literal against `oneSidedS`: the
  other side is `String.ofList` applied to one argument, the guard `LitCfg.ofList`
  (`ofListOn env`: `CtOK'.lits`), then `str_lit_of_list` of the literal's code points (read
  from its denotation, decision 13).
-/

namespace NM.L2
open ConLeche

/-! ## The L1 side -/

/-- `[ofNat x₀, …] : List elem`, the term. -/
def listLitE (elem ofNat : Name) : List Nat → Expr
  | [] => .app (.const listNilName [.zero]) (.const elem [])
  | x :: xs =>
    .app (.app (.app (.const listConsName [.zero]) (.const elem []))
      (.app (.const ofNat []) (.lit (.natVal x)))) (listLitE elem ofNat xs)

/-- The value of that term. -/
def listLitV (elem ofNat : Name) : List Nat → Val
  | [] => .app (.const listNilName [.zero]) [.const elem []]
  | x :: xs =>
    .app (.const listConsName [.zero])
      [.const elem [], .app (.const ofNat []) [.lit (.natVal x)], listLitV elem ofNat xs]

theorem trimFor_root (e : Expr) : trimFor e (Frame.root Inst.id) = Frame.root Inst.id := by
  unfold trimFor Frame.root
  simp only [trimGo]
  split <;> rfl

theorem eval_listLit (elem ofNat : Name) : ∀ xs : List Nat,
    NM.eval (listLitE elem ofNat xs) (Frame.root Inst.id) = some (listLitV elem ofNat xs)
  | [] => by
    simp [listLitE, listLitV, NM.eval, NM.evalSp, NM.strictHead, Expr.getAppFn,
      NM.mkApp, Frame.root, Inst.id, Level.subst]
  | x :: xs => by
    have ih := eval_listLit elem ofNat xs
    simp [listLitE, listLitV, NM.eval, NM.evalSp, trimFor_root, NM.strictHead, Expr.getAppFn,
      NM.mkApp, Level.subst, ih]

theorem strLitOfList_eq (s : String) :
    strLitOfList s =
      .app (.const stringOfListName []) (listLitE charName charOfNatName (s.toList.map Char.toNat)) := by
  unfold strLitOfList
  congr 1
  induction s.toList with
  | nil => rfl
  | cons c cs ih => simp only [List.foldr_cons, List.map_cons, listLitE, ih]

/-- The value of the old constructor form of a string literal. -/
def strCtorV (s : String) : Val :=
  .app (.const stringOfListName []) [listLitV charName charOfNatName (s.toList.map Char.toNat)]

theorem strOfListVal_eq (env : Env) (s : String) :
    strOfListVal env s = if ofListOn env = true then some (strCtorV s) else none := by
  unfold strOfListVal
  split
  · rw [strLitOfList_eq]
    have h := eval_listLit charName charOfNatName (s.toList.map Char.toNat)
    simp [NM.eval, NM.evalSp, trimFor_root, NM.strictHead, Expr.getAppFn, NM.mkApp, h, strCtorV]
  · rfl

theorem oneSidedS_str_hit {σ : Type} (env : Env) (wcf : Val → NM.M σ Val) (l : String)
    (x : Val) :
    oneSidedS env wcf (.lit (.strVal l)) (.app (.const stringOfListName []) [x]) =
      match strOfListVal env l with
      | some r => pure (some r)
      | none => pure none := by
  simp [oneSidedS]
  rfl

theorem oneSidedS_str_miss {σ : Type} (env : Env) (wcf : Val → NM.M σ Val) (l : String)
    {Y : Val} (h : ∀ x, Y ≠ .app (.const stringOfListName []) [x]) :
    oneSidedS env wcf (.lit (.strVal l)) Y = pure none := by
  unfold oneSidedS
  dsimp only
  split
  · rename_i c x
    split
    · rename_i hc; subst hc; exact absurd rfl (h x)
    · rfl
  · rfl

/-! ## Store steps that add plain rows -/

/-- **What a builder of plain rows leaves.** -/
structure Grow (s s' : State) : Prop where
  le : s.Le s'
  wf : s'.WF
  cok : s'.COK
  inj : s.atoms.Inj → s'.atoms.Inj
  c : s'.c = s.c
  plain : Plain s s'

theorem Grow.trans {a b c : State} (h1 : Grow a b) (h2 : Grow b c) : Grow a c :=
  ⟨h1.le.trans h2.le, h2.wf, h2.cok, fun h => h2.inj (h1.inj h), h2.c.trans h1.c,
    h1.plain.trans h2.plain⟩

/-- `intern(V_CONST, c, ls)`. -/
theorem constG {s s' : State} {c ls v : Nat} (hwf : s.WF) (hc : s.COK) (hls : ls < s.atoms.nls)
    (h : internV (.const c ls) s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧ absV s' v = .const (s.atoms.name c) (s.atoms.lvls ls) := by
  obtain ⟨hle, hwf', hv0, hv, habs⟩ := internV_abs hwf (r := .const c ls) hls
    (fun hh => nomatch hh) h
  have hcc := internV_c h
  exact ⟨⟨hle, hwf', hc.mono hwf hle hcc, fun hi => internV_atoms h ▸ hi, hcc,
    internV_plain rfl h⟩, ⟨hv0, hv⟩, by rw [habs]; rfl⟩

/-- `mk_app`. -/
theorem appG {s s' : State} {f v : Nat} {more : List Nat} (hwf : s.WF) (hc : s.COK)
    (hf : VOK s f) (hm : ∀ x ∈ more, VOK s x) (h : mkApp2 f more s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧ absV s' v = NM.mkApp (absV s f) (more.map (absV s)) := by
  obtain ⟨hle, hwf', hv0, hv, habs⟩ := mkApp2_spec hwf hf hm h
  have hcc := mkApp2_c h
  exact ⟨⟨hle, hwf', hc.mono hwf hle hcc, fun hi => mkApp2_atoms h ▸ hi, hcc, mkApp2_plain h⟩,
    ⟨hv0, hv⟩, habs⟩

/-- `mk_small`. -/
theorem natG {li : LitOps} (hli : li.OK) {s s' : State} {m v : Nat} (hwf : s.WF) (hc : s.COK)
    (h : mkNatM li m s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧ absV s' v = .lit (.natVal m) := by
  obtain ⟨hle, hwf', hc', hinj, hcc, hv, habs⟩ := mkNatM_spec hli hwf hc h
  exact ⟨⟨hle, hwf', hc', hinj, hcc, mkNatM_plain h⟩, hv, habs⟩

/-- The level list `[0]`. -/
theorem zeroG {li : LitOps} (hli : li.OK) {s s' : State} {l : Nat} (hwf : s.WF) (hc : s.COK)
    (h : atomM li.zeroList s = .ok (l, s')) :
    Grow s s' ∧ l < s'.atoms.nls ∧ s'.atoms.lvls l = [.zero] := by
  unfold atomM at h
  split at h
  · rename_i l2 a' hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hx, hl, hlv, hinj⟩ := hli.zeroList _ _ _ hf
    obtain ⟨hle, hwf'⟩ := hwf.setAtoms hx
    exact ⟨⟨hle, hwf', hc.mono hwf hle rfl, hinj, rfl, Plain.of_vals rfl⟩, hl, hlv⟩
  · exact nomatch h

theorem VR.grow {s s' : State} {v : Nat} {X : Val} (hwf : s.WF) (hg : Grow s s')
    (h : VR s v X) : VR s' v X := h.mono hwf hg.le

/-! ## `lit_list` -/

/-- The loop of `lit_list`, from the last element to the first. -/
def litGo (li : LitOps) (cons1 ofnat : Nat) : List Nat → Nat → M Nat
  | [], acc => fun s => .ok (acc, s)
  | x :: xs, acc => fun s => do
    let (a, s1) ← litGo li cons1 ofnat xs acc s
    let (lit, s2) ← mkNatM li x s1
    let (v, s3) ← mkApp2 ofnat [lit] s2
    mkApp2 cons1 [v, a] s3

theorem litGo_spec {li : LitOps} (hli : li.OK) {elem ofNat : Name} {cons1 ofnat acc : Nat} :
    ∀ (xs : List Nat) {s s' : State} {v : Nat}, s.WF → s.COK →
      VR s cons1 (.app (.const listConsName [.zero]) [.const elem []]) →
      VR s ofnat (.const ofNat []) → VR s acc (listLitV elem ofNat []) →
      litGo li cons1 ofnat xs acc s = .ok (v, s') →
      Grow s s' ∧ VR s' v (listLitV elem ofNat xs)
  | [], s, s', v, hwf, hc, _, _, hacc, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨⟨.refl _, hwf, hc, fun h => h, rfl, Plain.of_vals rfl⟩, hacc⟩
  | x :: xs, s, s', v, hwf, hc, hcons, hof, hacc, h => by
    rw [litGo] at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨lit, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨w, s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨g1, ha⟩ := litGo_spec hli xs hwf hc hcons hof hacc h1
    obtain ⟨g2, hlit, elit⟩ := natG hli g1.wf g1.cok h2
    have g12 := g1.trans g2
    have hof2 := hof.mono hwf g12.le
    obtain ⟨g3, hw, ew⟩ := appG g2.wf g2.cok hof2.1
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact hlit) h3
    have g13 := g12.trans g3
    have hcons3 := hcons.mono hwf g13.le
    have ha3 := ha.mono g1.wf (g2.trans g3).le
    obtain ⟨g4, hv, ev⟩ := appG g3.wf g3.cok hcons3.1 (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hw
      · rw [List.mem_singleton.mp hy]; exact ha3.1) h
    refine ⟨g13.trans g4, hv, ?_⟩
    rw [ev, hcons3.2]
    simp only [List.map_cons, List.map_nil, ew, ha3.2, hof2.2, elit, NM.mkApp, listLitV,
      List.cons_append, List.nil_append]

/-- **`lit_list(elem, of_nat, xs)`** (`12_red.pk:324-343`). -/
def litList2 (li : LitOps) (elemC ofNatC nilC consC : Nat) (xs : List Nat) : M Nat := fun s => do
  let (l0, s1) ← atomM li.zeroList s
  let (et, s2) ← internV (.const elemC 0) s1
  let (nil, s3) ← internV (.const nilC l0) s2
  let (acc, s4) ← mkApp2 nil [et] s3
  let (cons, s5) ← internV (.const consC l0) s4
  let (cons1, s6) ← mkApp2 cons [et] s5
  let (ofnat, s7) ← internV (.const ofNatC 0) s6
  litGo li cons1 ofnat xs acc s7

theorem litList2_spec {li : LitOps} (hli : li.OK) {elemC ofNatC nilC consC : Nat}
    {xs : List Nat} {s s' : State} {v : Nat} (hwf : s.WF) (hc : s.COK)
    (hnil : s.atoms.name nilC = listNilName) (hcons : s.atoms.name consC = listConsName)
    (h : litList2 li elemC ofNatC nilC consC xs s = .ok (v, s')) :
    Grow s s' ∧ VR s' v (listLitV (s.atoms.name elemC) (s.atoms.name ofNatC) xs) := by
  unfold litList2 at h
  obtain ⟨⟨l0, s1⟩, h1, h⟩ := ebind_ok.mp h
  obtain ⟨⟨et, s2⟩, h2, h⟩ := ebind_ok.mp h
  obtain ⟨⟨nil, s3⟩, h3, h⟩ := ebind_ok.mp h
  obtain ⟨⟨acc, s4⟩, h4, h⟩ := ebind_ok.mp h
  obtain ⟨⟨cons, s5⟩, h5, h⟩ := ebind_ok.mp h
  obtain ⟨⟨cons1, s6⟩, h6, h⟩ := ebind_ok.mp h
  obtain ⟨⟨ofnat, s7⟩, h7, h⟩ := ebind_ok.mp h
  obtain ⟨g1, hl0, el0⟩ := zeroG hli hwf hc h1
  have hnm : ∀ {t : State}, s.Le t → t.atoms.name = s.atoms.name := fun hle => hle.atoms.name
  obtain ⟨g2, het, eet⟩ := constG g1.wf g1.cok g1.wf.atoms.nls h2
  rw [g1.wf.atoms.lvls0, hnm g1.le] at eet
  have g02 := g1.trans g2
  have hl2 : l0 < s2.atoms.nls := Nat.lt_of_lt_of_le hl0 g2.le.atoms.nls
  have el2 : s2.atoms.lvls l0 = [.zero] := by rw [g2.le.atoms.lvls l0 hl0]; exact el0
  obtain ⟨g3, hni, eni⟩ := constG g2.wf g2.cok hl2 h3
  rw [el2, hnm g02.le, hnil] at eni
  have g03 := g02.trans g3
  have het3 : VR s3 et (.const (s.atoms.name elemC) []) := VR.mono g2.wf g3.le ⟨het, eet⟩
  obtain ⟨g4, hacc, eacc⟩ := appG g3.wf g3.cok hni
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact het3.1) h4
  rw [eni] at eacc
  simp only [List.map_cons, List.map_nil, het3.2, NM.mkApp] at eacc
  have g04 := g03.trans g4
  have hl4 : l0 < s4.atoms.nls := Nat.lt_of_lt_of_le hl2 (g3.trans g4).le.atoms.nls
  have el4 : s4.atoms.lvls l0 = [.zero] := by rw [(g3.trans g4).le.atoms.lvls l0 hl2]; exact el2
  obtain ⟨g5, hco, eco⟩ := constG g4.wf g4.cok hl4 h5
  rw [el4, hnm g04.le, hcons] at eco
  have g05 := g04.trans g5
  have het5 := het3.mono g3.wf (g4.trans g5).le
  obtain ⟨g6, hc1, ec1⟩ := appG g5.wf g5.cok hco
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact het5.1) h6
  rw [eco] at ec1
  simp only [List.map_cons, List.map_nil, het5.2, NM.mkApp] at ec1
  have g06 := g05.trans g6
  obtain ⟨g7, hon, eon⟩ := constG g6.wf g6.cok g6.wf.atoms.nls h7
  rw [g6.wf.atoms.lvls0, hnm g06.le] at eon
  have g07 := g06.trans g7
  obtain ⟨g8, hv⟩ := litGo_spec hli xs g7.wf g7.cok (VR.mono g6.wf g7.le ⟨hc1, ec1⟩) ⟨hon, eon⟩
    (VR.mono g4.wf ((g5.trans g6).trans g7).le ⟨hacc, eacc⟩) h
  exact ⟨g07.trans g8, hv⟩

/-! ## The string arm of `one_sided` -/

/-- **`str_lit_of_list`** (`12_red.pk:361-366`) on the code points `xs`. -/
def strBuild (li : LitOps) (cfg : LitCfg) (xs : List Nat) : M Nat := fun s => do
  let (l, s1) ← litList2 li cfg.charC cfg.charOfNat cfg.listNil cfg.listCons xs s
  let (of, s2) ← internV (.const cfg.strOfList 0) s1
  mkApp2 of [l] s2

/-- The code points of a string literal row. -/
def strOf (s : State) (v : Nat) : List Nat :=
  match rowD s v with
  | .lit k x =>
    match s.atoms.lit k x with
    | .strVal l => l.toList.map Char.toNat
    | _ => []
  | _ => []

theorem row_lit_of_kind' {r : VRec} (h : r.kind = 2) : ∃ k x, r = .lit k x := by
  cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by simp [VRec.kind])

theorem strOf_spec {s : State} (hI : Inv s) {v : Nat} {l : String}
    (h : VR s v (.lit (.strVal l))) : strOf s v = l.toList.map Char.toNat := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hkd := kind_abs hI.wf hr
  rw [h.2] at hkd
  obtain ⟨k, x, rfl⟩ := row_lit_of_kind' hkd.symm
  have hX : Val.lit (.strVal l) = .lit (s.atoms.lit k x) := by rw [← h.2, hI.wf.absV_eq hr]; rfl
  unfold strOf
  rw [rowD_of hr]
  dsimp only
  rw [← Val.lit.inj hX]

/-- **`one_sided` at a string literal** (`14_cv.pk:426-440`): the other side is an application
of `String.ofList` (no levels) to one argument, and the guard of the rule holds. -/
def str2 (li : LitOps) (s u : Nat) : K (Option Nat) :=
  K.read (fun st => (litShape st u, st.cfg, strOf st s)) >>= fun q =>
    match q.1 with
    | some (N, [_]) =>
      if N = stringOfListName ∧ q.2.1.ofList = true then
        K.lift (strBuild li q.2.1 q.2.2) >>= fun v => pure (some v)
      else pure none
    | _ => pure none

section
variable {env : Env} {tr : Nat → Option Snap}

/-- **The string arm of `one_sided` is L1's.** -/
theorem sim_str {li : LitOps} (hli : li.OK) (wcf : Val → NM.M St Val) (s u : Nat)
    (l : String) (Y : Val) :
    Sim env tr (fun st => VR st s (.lit (.strVal l)) ∧ VR st u Y) (str2 li s u)
      (oneSidedS env wcf (.lit (.strVal l)) Y) OptR := by
  unfold str2
  refine Sim.readLT fun s0 hI0 ⟨hs, hu⟩ hct _ => ?_
  obtain ⟨hsome, hnone⟩ := litShape_spec hI0 hu
  have miss : ∀ {m2 : K (Option Nat)}, m2 = pure none →
      (∀ x, Y ≠ .app (.const stringOfListName []) [x]) →
      Sim env tr (fun st => st = s0) m2 (oneSidedS env wcf (.lit (.strVal l)) Y) OptR := by
    rintro _ rfl hY
    rw [oneSidedS_str_miss env wcf l hY]
    exact Sim.pure fun _ _ _ => ⟨rfl, fun _ h => nomatch h⟩
  cases hsh : litShape s0 u with
  | none => exact miss rfl fun x => hnone hsh _ _
  | some p =>
    obtain ⟨N, args⟩ := p
    obtain ⟨hY, hargs⟩ := hsome N args hsh
    match args, hY, hargs with
    | [], hY, _ => exact miss rfl fun x h => by rw [hY] at h; simp at h
    | _ :: _ :: _, hY, _ => exact miss rfl fun x h => by rw [hY] at h; simp at h
    | [a], hY, hargs =>
      dsimp only
      by_cases hc : N = stringOfListName ∧ s0.cfg.ofList = true
      · rw [ite_eq_left hc]
        obtain ⟨rfl, hon⟩ := hc
        obtain ⟨eon, nch, ncn, nnil, ncons, nsol, -⟩ := hct.lits
        rw [hY]
        simp only [List.map_cons, List.map_nil]
        rw [oneSidedS_str_hit, strOfListVal_eq, ite_eq_left (eon ▸ hon)]
        dsimp only
        refine Sim.bindLF (R := VR) (b := strCtorV l) ?_ fun v s1 hI1 hle1 hv =>
          Sim.pure fun s _ hs1 => by subst hs1; exact ⟨by simp only [Option.map_some]; rw [hv.2], fun r hr => by
            obtain rfl := Option.some.inj hr; exact hv.1⟩
        refine Sim.lift fun st v st' hI hst hm => ?_
        subst hst
        unfold strBuild at hm
        obtain ⟨⟨lv, s1⟩, h1, hm⟩ := ebind_ok.mp hm
        obtain ⟨⟨of, s2⟩, h2, hm⟩ := ebind_ok.mp hm
        obtain ⟨g1, hlv⟩ := litList2_spec hli hI.wf hI.cok nnil ncons h1
        rw [nch, ncn, strOf_spec hI hs] at hlv
        obtain ⟨g2, hof, eof⟩ := constG g1.wf g1.cok g1.wf.atoms.nls h2
        rw [g1.wf.atoms.lvls0, g1.le.atoms.name, nsol] at eof
        have hlv2 := hlv.mono g1.wf g2.le
        obtain ⟨g3, hv, ev⟩ := appG g2.wf g2.cok hof
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact hlv2.1) hm
        have g := (g1.trans g2).trans g3
        refine ⟨g.le, g.wf, g.cok, g.inj hI.inj, by rw [g.c], by rw [g.c],
          hI.cov.plain hI.wf g.le g.plain, hv, ?_⟩
        rw [ev, eof]
        simp only [List.map_cons, List.map_nil, hlv2.2, NM.mkApp, strCtorV]
      · rw [ite_eq_right hc]
        by_cases hN : N = stringOfListName
        · have hoff : ofListOn env = false := by
            rw [← hct.lits.1]
            cases h : s0.cfg.ofList with
            | false => rfl
            | true => exact absurd ⟨hN, h⟩ hc
          subst hN
          rw [hY]
          simp only [List.map_cons, List.map_nil]
          rw [oneSidedS_str_hit, strOfListVal_eq, ite_eq_right (by rw [hoff]; exact fun h => nomatch h)]
          exact Sim.pure fun _ _ _ => ⟨rfl, fun _ h => nomatch h⟩
        · exact miss rfl fun x h => by
            rw [hY] at h
            obtain ⟨h1, -⟩ := Val.app.inj h
            exact hN (Val.const.inj h1).1

end

end NM.L2

#print axioms NM.L2.litList2_spec
#print axioms NM.L2.sim_str
