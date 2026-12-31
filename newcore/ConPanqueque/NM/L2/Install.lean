import ConPanqueque.NM.L2.Bound
import ConPanqueque.NM.Sem

/-!
# NM/L2/Install: the constant table after a constant is stored

`fe_inst` writes the row of a checked constant.  **`CtOK'.install`**: if the row says what the constant is (`RowOf`), the constant is new and none of the special
names, the table is that of the extended environment.
-/

namespace NM.L2
open ConLeche

/-- The names con-leche's checker treats specially (those of the front end's list that it reads). -/
def special (n : Name) : Bool := reservedBasisNames.contains n || natOpName n || n == natName || n == natZeroName || n == natSuccName || n == stringName ||
  n == stringOfByteArrayName || n == listName || n == listNilName || n == listConsName || n == byteArrayName || n == byteArrayMkName || n == arrayName || n == arrayMkName ||
  n == uint8Name || n == uint8OfNatName || n == charName

/-- A theorem, a definition or an axiom. -/
def PlainC : ConstantInfo → Prop
  | .axiomInfo _ | .defnInfo .. | .thmInfo _ => True
  | _ => False

/-- **The row `e` says what the constant `ci` is.** -/
structure RowOf (a : Atoms) (ns : Array NEnt) (ci : ConstantInfo) (e : CEnt) : Prop where
  kind : e.kind = kindOf (some ci)
  lps : e.lps = ci.toConstantVal.levelParams
  nlps : e.nlps = ci.toConstantVal.levelParams.length
  ty : e.ty < ns.size ∧ absN a ns e.ty = ci.toConstantVal.type
  arity : e.arity = piCount ci.toConstantVal.type
  res : match e.res with
    | some l => l < a.nl ∧ formerResSort ci.toConstantVal.type = some (a.lvl l)
    | none => formerResSort ci.toConstantVal.type = none
  tbl : e.tbl = none
  defn : ∀ cv value hint, ci = .defnInfo cv value hint → e.val < ns.size ∧ absN a ns e.val = value ∧ e.rank = hintRank hint ∧ e.reg = hintReg hint

theorem CtOK'.install {env : Env} {ct : CTab} {cfg : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns)
    (hinj : ∀ i j, a.name i = a.name j → i = j) {c : Nat} {ci : ConstantInfo} (hc : a.name c = ci.name) (hfr : env.find? ci.name = none)
    (hsp : special ci.name = false) (hpl : PlainC ci) (hwf : EnvWF (env.consC ci)) {e : CEnt} (he : RowOf a ns ci e) :
    CtOK' (env.consC ci) (fun k => if k = c then e else ct k) cfg a ns := by
  have fnd : ∀ n, (env.consC ci).find? n = if ci.name = n then some ci else env.find? n := fun n => Env.find?_cons
  have fT : ∀ n, (env.consC ci).findTable? n = env.findTable? n := fun n => h.wf.findTable?_cons hfr n
  have fP : ∀ n i, (env.consC ci).findProj? n i = env.findProj? n i := fun n i => h.wf.findProj?_cons hfr n i
  simp only [special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hsp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩ := hsp
  have b3 : ci.name ≠ stringOfListName := fun e => by rw [e] at b2; exact absurd b2 (by decide)
  have b4 : ci.name ≠ charOfNatName := fun e => by rw [e] at b2; exact absurd b2 (by decide)
  have eN : natLitStored (env.consC ci) = natLitStored env := by
    simp only [natLitStored, fnd, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
  have eB : byteLitStored (env.consC ci) = byteLitStored env := by
    simp only [byteLitStored, eN, fnd, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8, ite_eq_right c9, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4, ite_eq_right d5]
  have eS : strLitStored (env.consC ci) = strLitStored env := by simp only [strLitStored, eB, fnd, ite_eq_right c4, ite_eq_right c5]
  have eT : strTableOk (env.consC ci) = strTableOk env := by simp only [strTableOk, fP]
  have eU : byteTableOk (env.consC ci) = byteTableOk env := by simp only [byteTableOk, fP]
  have eO : ofListOn (env.consC ci) = ofListOn env := by simp only [ofListOn, eT, fnd, ite_eq_right b3, ite_eq_right b4, ite_eq_right d6]
  have cs : ∀ k, (k = c ∧ (env.consC ci).find? (a.name k) = some ci) ∨ (k ≠ c ∧ (env.consC ci).find? (a.name k) = env.find? (a.name k)) := fun k => by
    by_cases q : k = c
    · subst q; exact .inl ⟨rfl, by rw [fnd, ite_eq_left hc.symm]⟩
    · exact .inr ⟨q, by rw [fnd, ite_eq_right fun q' => q (hinj _ _ (q'.symm.trans hc.symm))]⟩
  have t0 : env.findTable? (a.name c) = none := by unfold Env.findTable?; rw [hc, hfr]; rfl
  have n4 : ∀ cv caps, ci ≠ .indInfo cv caps := fun cv caps e' => by rw [e'] at hpl; exact hpl
  have n5 : ∀ cv np nf ind, ci ≠ .ctorInfo cv np nf ind := fun cv np nf ind e' => by rw [e'] at hpl; exact hpl
  have n6 : ∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules := fun cv mI rP isK rules e' => by rw [e'] at hpl; exact hpl
  have hself : (fun k => if k = c then e else ct k) c = e := ite_eq_left rfl
  have hne : ∀ {k}, k ≠ c → (fun k => if k = c then e else ct k) k = ct k := fun q => ite_eq_right q
  generalize hct : (fun k => if k = c then e else ct k) = ct' at hself hne ⊢
  exact {
    wf := hwf
    natLit := h.natLit.trans eN.symm
    byteLit := h.byteLit.trans eB.symm
    strOk := by rw [eS, eT]; exact h.strOk
    bytesOk := by rw [eB, eU]; exact h.bytesOk
    natTy := h.natTy, strTy := h.strTy, bytesTy := h.bytesTy, boolT := h.boolT, boolF := h.boolF
    lits := by rw [eO]; exact h.lits
    natC := h.natC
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
      · rw [q] at hx; cases hx; exact absurd rfl (n5 _ _ _ _)
      · rw [q] at hx; rw [hne q0]; exact h.ctor k cv np nf ind hx
    clps := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n5 _ _ _ _)
      · rw [q] at hx; rw [hne q0]; exact h.clps k cv np nf ind hx
    cty := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n5 _ _ _ _)
      · rw [q] at hx; rw [hne q0]; exact h.cty k cv np nf ind hx
    induct := fun k cv np nf ind hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n5 _ _ _ _)
      · rw [q] at hx; rw [hne q0]; exact h.induct k cv np nf ind hx
    recr := fun k cv mI rP isK rules hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n6 _ _ _ _ _)
      · rw [q] at hx; rw [hne q0]; exact h.recr k cv mI rP isK rules hx
    isk := fun k cv mI rP isK rules hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n6 _ _ _ _ _)
      · rw [q] at hx; rw [hne q0]; exact h.isk k cv mI rP isK rules hx
    ind := fun k cv caps hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n4 _ _)
      · rw [q] at hx; rw [hne q0]; exact h.ind k cv caps hx
    nz := fun k cv caps hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n4 _ _)
      · rw [q] at hx; rw [hne q0]; exact h.nz k cv caps hx
    icaps := fun k cv caps hx => by
      rcases cs k with ⟨rfl, q⟩ | ⟨q0, q⟩
      · rw [q] at hx; cases hx; exact absurd rfl (n4 _ _)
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

/-- **The row that is written, against the constant**: from the `∀`s that the count went through and the sort at their end. -/
theorem piCount_of {s : State} (hwf : s.WF) : ∀ {k t n : Nat} {e : Expr}, peelN s k t = some n → (∀ a b, nodeRow s n ≠ some (.pi a b)) → NR s t e →
    piCount e = k ∧ ∃ e', NR s n e' ∧ e.piResult = e' ∧ e'.piResult = e'
  | 0, t, n, e, h, hs, hn => by
    obtain rfl : t = n := Option.some.inj h
    obtain ⟨row, hrd, -, -, hN⟩ := node_view hwf hn
    subst hN
    cases row with
    | pi a b => exact absurd hrd (hs a b)
    | _ => exact ⟨rfl, _, hn, rfl, rfl⟩
  | k + 1, t, n, e, h, hs, hn => by
    obtain ⟨row, hrd, hkids, -, hN⟩ := node_view hwf hn
    subst hN
    rw [peelN, hrd] at h
    cases row with
    | pi a b =>
      obtain ⟨h1, e', h2, h3, h4⟩ := piCount_of hwf (k := k) (t := b) h hs ⟨(hkids b (by simp [NRec.kids])).1, rfl⟩
      exact ⟨congrArg (· + 1) h1, e', h2, h3, h4⟩
    | _ => exact nomatch h

theorem RowOf.mk' {s : State} (hwf : s.WF) {k t n : Nat} {ci : ConstantInfo} {e : CEnt} (h : peelN s k t = some n) (hs : ∀ a b, nodeRow s n ≠ some (.pi a b))
    (hn : NR s t ci.toConstantVal.type) (e1 : e.kind = kindOf (some ci)) (e2 : e.lps = ci.toConstantVal.levelParams) (e3 : e.nlps = ci.toConstantVal.levelParams.length)
    (e4 : e.ty = t) (e5 : e.arity = k) (e6 : e.res = sortOf s n) (e7 : e.tbl = none)
    (e8 : ∀ cv value hint, ci = .defnInfo cv value hint → NR s e.val value ∧ e.rank = hintRank hint ∧ e.reg = hintReg hint) : RowOf s.atoms s.nodes ci e := by
  obtain ⟨h1, e', h2, h3, h4⟩ := piCount_of hwf h hs hn
  obtain ⟨g1, g2⟩ := sortOf_spec hwf h2
  refine ⟨e1, e2, e3, by rw [e4]; exact hn, e5.trans h1.symm, ?_, e7, fun cv value hint q => have := e8 cv value hint q; ⟨this.1.1, this.1.2, this.2⟩⟩
  rw [e6]
  cases z : sortOf s n with
  | some l => exact ⟨(g1 l z).1, by unfold formerResSort; rw [h3, (g1 l z).2]⟩
  | none =>
    show formerResSort _ = none
    unfold formerResSort; rw [h3]
    cases e' with
    | sort u => exact absurd rfl (g2 z u)
    | _ => rfl

end NM.L2
#print axioms NM.L2.CtOK'.install
