import ConPanqueque.NM.L2.Install

/-!
# NM/L2/InstallG: the constant table after any constant is stored

`CtOK'.install` is for theorems, definitions and axioms at names without a special meaning.  **`CtOK'.installG`** is for every kind of constant and every name: the row says what the
constant is (`RowG`), and the literals' flags are those of the new environment (`CfgIs`).
-/

namespace NM.L2
open ConLeche

/-- **The literals' configuration is that of the environment.** -/
structure CfgIs (env : Env) (cfg : LitCfg) (a : Atoms) : Prop where
  natLit : cfg.natLit = natLitStored env
  byteLit : cfg.byteLit = byteLitStored env
  strOk : cfg.strOk = (strLitStored env && strTableOk env)
  bytesOk : cfg.bytesOk = (byteLitStored env && byteTableOk env)
  natTy : a.name cfg.natTy = natName
  strTy : a.name cfg.strTy = stringName
  bytesTy : a.name cfg.bytesTy = byteArrayName
  boolT : a.name cfg.boolTrue = boolTrueName
  boolF : a.name cfg.boolFalse = boolFalseName
  lits : cfg.ofList = ofListOn env ∧ a.name cfg.charC = charName ∧
    a.name cfg.charOfNat = charOfNatName ∧ a.name cfg.listNil = listNilName ∧
    a.name cfg.listCons = listConsName ∧ a.name cfg.strOfList = stringOfListName ∧
    a.name cfg.uint8 = uint8Name ∧ a.name cfg.uint8OfNat = uint8OfNatName ∧
    a.name cfg.arrayMk = arrayMkName
  natC : a.name cfg.natZero = natZeroName ∧ a.name cfg.natSucc = natSuccName

theorem CtOK'.cfgIs {env : Env} {ct : CTab} {cfg : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns) : CfgIs env cfg a :=
  ⟨h.natLit, h.byteLit, h.strOk, h.bytesOk, h.natTy, h.strTy, h.bytesTy, h.boolT, h.boolF, h.lits, h.natC⟩

/-- **The row `e` says what the constant `ci` is**, of any kind. -/
structure RowG (a : Atoms) (ns : Array NEnt) (ci : ConstantInfo) (e : CEnt) : Prop extends RowOf a ns ci e where
  ctor : ∀ cv np nf ind, ci = .ctorInfo cv np nf ind → e.cnp = np ∧ e.cnf = nf ∧ a.name e.induct = ind
  recr : ∀ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules → e.mi = mI ∧ e.rp = rP ∧ e.isk = isK ∧ RulesR a ns rP e.rules rules
  ind : ∀ cv caps, ci = .indInfo cv caps → e.eta = caps.eta ∧ e.nz = caps.neverZero ∧ e.inp = caps.nparams ∧ e.nidx = caps.nIdx ∧ e.cts.map a.name = caps.ctors

/-- The leading `∀`s that can be taken off are those that are counted. -/
theorem piCount_iff {e : Expr} {n : Nat} : n ≤ piCount e ↔ (Expr.peelPis n e).isSome = true := by
  constructor
  · intro h
    induction e generalizing n with
    | forallE a b _ ihb =>
      cases n with
      | zero => rfl
      | succ n => exact ihb (by simp only [piCount] at h; omega)
    | _ => obtain rfl : n = 0 := by simp only [piCount] at h; omega
           rfl
  · intro h
    refine Classical.byContradiction fun c => ?_
    rw [peelPis_gt e n (by omega)] at h; exact nomatch h

theorem CtOK'.installG {env : Env} {ct : CTab} {cfg cfg' : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns)
    (hinj : ∀ i j, a.name i = a.name j → i = j) {c : Nat} {ci : ConstantInfo} (hc : a.name c = ci.name) (hfr : env.find? ci.name = none)
    (hwf : EnvWF (env.consC ci)) (hcfg : CfgIs (env.consC ci) cfg' a) {e : CEnt} (he : RowG a ns ci e) :
    CtOK' (env.consC ci) (fun k => if k = c then e else ct k) cfg' a ns := by
  have fnd : ∀ n, (env.consC ci).find? n = if ci.name = n then some ci else env.find? n := fun n => Env.find?_cons
  have fT : ∀ n, (env.consC ci).findTable? n = env.findTable? n := fun n => h.wf.findTable?_cons hfr n
  have cs : ∀ k, (k = c ∧ (env.consC ci).find? (a.name k) = some ci) ∨ (k ≠ c ∧ (env.consC ci).find? (a.name k) = env.find? (a.name k)) := fun k => by
    by_cases q : k = c
    · subst q; exact .inl ⟨rfl, by rw [fnd, ite_eq_left hc.symm]⟩
    · exact .inr ⟨q, by rw [fnd, ite_eq_right fun q' => q (hinj _ _ (q'.symm.trans hc.symm))]⟩
  have t0 : env.findTable? (a.name c) = none := by unfold Env.findTable?; rw [hc, hfr]; rfl
  have hself : (fun k => if k = c then e else ct k) c = e := ite_eq_left rfl
  have hne : ∀ {k}, k ≠ c → (fun k => if k = c then e else ct k) k = ct k := fun q => ite_eq_right q
  generalize hct : (fun k => if k = c then e else ct k) = ct' at hself hne ⊢
  exact {
    wf := hwf
    natLit := hcfg.natLit, byteLit := hcfg.byteLit, strOk := hcfg.strOk, bytesOk := hcfg.bytesOk
    natTy := hcfg.natTy, strTy := hcfg.strTy, bytesTy := hcfg.bytesTy, boolT := hcfg.boolT, boolF := hcfg.boolF
    lits := hcfg.lits
    natC := hcfg.natC
    kind := fun k => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [hself, q]; exact he.kind
      · rw [hne q0, q]; exact h.kind k
    defn := fun k cv v hint hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        obtain ⟨g1, g2, -⟩ := he.defn _ _ _ rfl
        rw [hself]; exact ⟨he.lps, he.nlps, g1, g2⟩
      · rw [q] at hx; rw [hne q0]; exact h.defn k cv v hint hx
    hint := fun k cv v hint hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        obtain ⟨-, -, g1, g2⟩ := he.defn _ _ _ rfl
        rw [hself]; exact ⟨g1, g2⟩
      · rw [q] at hx; rw [hne q0]; exact h.hint k cv v hint hx
    gen := fun k x hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact ⟨he.lps, he.nlps, he.ty.1, he.ty.2, he.arity, he.res⟩
      · rw [q] at hx; rw [hne q0]; exact h.gen k x hx
    ctor := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact ⟨(he.ctor _ _ _ _ rfl).1, (he.ctor _ _ _ _ rfl).2.1, fun n => by rw [he.arity]; exact piCount_iff⟩
      · rw [q] at hx; rw [hne q0]; exact h.ctor k cv np nf ind hx
    clps := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact he.lps
      · rw [q] at hx; rw [hne q0]; exact h.clps k cv np nf ind hx
    cty := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact ⟨he.nlps, he.ty⟩
      · rw [q] at hx; rw [hne q0]; exact h.cty k cv np nf ind hx
    induct := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact (he.ctor _ _ _ _ rfl).2.2
      · rw [q] at hx; rw [hne q0]; exact h.induct k cv np nf ind hx
    recr := fun k cv mI rP isK rules hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; obtain ⟨g1, g2, -, g4⟩ := he.recr _ _ _ _ _ rfl; exact ⟨he.lps, he.nlps, g1, g2, fun n => by rw [he.arity]; exact piCount_iff, g4⟩
      · rw [q] at hx; rw [hne q0]; exact h.recr k cv mI rP isK rules hx
    isk := fun k cv mI rP isK rules hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact (he.recr _ _ _ _ _ rfl).2.2.1
      · rw [q] at hx; rw [hne q0]; exact h.isk k cv mI rP isK rules hx
    ind := fun k cv caps hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact ⟨he.lps, he.nlps, (he.ind _ _ rfl).1⟩
      · rw [q] at hx; rw [hne q0]; exact h.ind k cv caps hx
    nz := fun k cv caps hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact (he.ind _ _ rfl).2.1
      · rw [q] at hx; rw [hne q0]; exact h.nz k cv caps hx
    icaps := fun k cv caps hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx
        rw [hself]; exact (he.ind _ _ rfl).2.2
      · rw [q] at hx; rw [hne q0]; exact h.icaps k cv caps hx
    tbl := fun k => by
      rw [fT]
      by_cases q0 : k = c
      · subst q0; rw [hself, he.tbl, t0]; trivial
      · rw [hne q0]; exact h.tbl k
    bodies := fun k t hx => by
      rw [fT] at hx
      by_cases q0 : k = c
      · subst q0; rw [t0] at hx; cases hx
      · rw [hne q0]; exact h.bodies k t hx
    tlps := fun k t hx => by
      rw [fT] at hx
      by_cases q0 : k = c
      · subst q0; rw [t0] at hx; cases hx
      · rw [hne q0]; exact h.tlps k t hx }

/-- The names that the literals need. -/
def litNeeds : List Name := [natName, natZeroName, natSuccName, stringName, stringOfByteArrayName, listName, listNilName, listConsName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
  uint8Name, uint8OfNatName, stringOfListName, charOfNatName, charName]

/-- They are special. -/
theorem special_lit {n : Name} (h : special n = false) : n ∉ litNeeds := fun hm => by
  have : ∀ x ∈ litNeeds, special x = true := by decide +kernel
  rw [this n hm] at h; exact nomatch h

/-- **A constant at another name leaves the literals' configuration as it is.** -/
theorem CfgIs.consC {env : Env} {cfg : LitCfg} {a : Atoms} (h : CfgIs env cfg a) (hwf : EnvWF env) {ci : ConstantInfo} (hfr : env.find? ci.name = none) (hsp : ci.name ∉ litNeeds) :
    CfgIs (env.consC ci) cfg a ∧ natLitStored (env.consC ci) = natLitStored env ∧ byteLitStored (env.consC ci) = byteLitStored env ∧ strLitStored (env.consC ci) = strLitStored env := by
  have fnd : ∀ n, (env.consC ci).find? n = if ci.name = n then some ci else env.find? n := fun n => Env.find?_cons
  have fP : ∀ n i, (env.consC ci).findProj? n i = env.findProj? n i := fun n i => hwf.findProj?_cons hfr n i
  simp only [litNeeds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3, d4, d5, b3, b4, d6⟩ := hsp
  have eN : natLitStored (env.consC ci) = natLitStored env := by simp only [natLitStored, fnd, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
  have eB : byteLitStored (env.consC ci) = byteLitStored env := by
    simp only [byteLitStored, eN, fnd, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8, ite_eq_right c9, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4, ite_eq_right d5]
  have eS : strLitStored (env.consC ci) = strLitStored env := by simp only [strLitStored, eB, fnd, ite_eq_right c4, ite_eq_right c5]
  have eT : strTableOk (env.consC ci) = strTableOk env := by simp only [strTableOk, fP]
  have eU : byteTableOk (env.consC ci) = byteTableOk env := by simp only [byteTableOk, fP]
  have eO : ofListOn (env.consC ci) = ofListOn env := by simp only [ofListOn, eT, fnd, ite_eq_right b3, ite_eq_right b4, ite_eq_right d6]
  exact ⟨⟨h.natLit.trans eN.symm, h.byteLit.trans eB.symm, by rw [eS, eT]; exact h.strOk, by rw [eB, eU]; exact h.bytesOk, h.natTy, h.strTy, h.bytesTy, h.boolT, h.boolF,
    by rw [eO]; exact h.lits, h.natC⟩, eN, eB, eS⟩

end NM.L2
#print axioms NM.L2.CtOK'.installG
#print axioms NM.L2.CfgIs.consC
