import ConPanqueque.Lift.Trial.GtFin
import ConPanqueque.Lift.Trial.GtDg
import ConPanqueque.Lift.Trial.GtRe

/-!
# Trial: a gated name's header

What the gates' tests give for the header of the record (`gate_hdr`, `red_hdr`), and for the invariant of the old string rule (`OfI.gate`).  `RcR.kept`: the record at hand and the pins stay while the gates run.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (defnC)
open NM.L2 (State Atoms CtOK CtOK' absN numNm fresh_num)

variable {σ : Type}

/-- The header but for the name. -/
structure HdN (env : Env) (cv : ConstantVal) : Prop where
  fresh : env.find? cv.name = none
  closed : cv.type.looseBVarsBounded 0 = true
  nofvar : cv.type.hasFvar = false
  lps : cv.type.allLevelParamsDefined cv.levelParams = true
  resolve : cv.type.constsResolve env = true

/-- It is the header of the same record at another name. -/
theorem HdN.num {env : Env} {cv : ConstantVal} (h : HdN env cv) : ∃ k, NM.HeaderG env ⟨numNm k, cv.levelParams, cv.type⟩ := by
  obtain ⟨k, hk⟩ := fresh_num env
  exact ⟨k, hk, h.closed, h.nofvar, h.lps, h.resolve, litShapeAt_of_reservedRec rfl, rfl⟩

theorem HdN.at {env : Env} {cv : ConstantVal} (h : HdN env cv) (h1 : LitShapeAt cv) (h2 : reservedBasisNames.contains cv.name = false) : NM.HeaderG env cv :=
  ⟨h.fresh, h.closed, h.nofvar, h.lps, h.resolve, h1, h2⟩

/-- The gated names. -/
def gtNm : List Name := natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames

theorem gtNm_num : ∀ n ∈ gtNm, reservedBasisNames.contains n = false ∧ (n = uint8OfNatName ∨ litGuardNames.contains n = false) := by decide +kernel

theorem gtNm_mem {n : Name} (h : natOpName n = true) : n ∈ gtNm := by
  simp only [natOpName, Bool.or_eq_true, List.contains_iff_mem] at h
  simp only [gtNm, List.mem_append]
  exact h

/-- **The header of a gated definition.** -/
theorem gate_hdr {env : Env} {cv : ConstantVal} {n : Nat} (h : HdN env cv) (hop : natOpName cv.name = true) (g : DgP env n cv) (hn : cv.levelParams.length = n) : NM.HeaderG env cv := by
  obtain ⟨h1, h2⟩ := gtNm_num _ (gtNm_mem hop)
  refine h.at (litShapeAt_of_check ?_) h1
  rcases h2 with h2 | h2
  · have b := g.u8 h2
    have hl : cv.levelParams = [] := List.eq_nil_of_length_eq_zero (hn.trans b.nl)
    have e : (ConstantInfo.axiomInfo cv).name = uint8OfNatName := h2
    have ht : cv.type = shE .anonymous 10 := b.ty
    unfold litShapeOk
    rw [e]
    simp [uint8OfNatTyOk, ht, hl, shE, ConstantInfo.toConstantVal, natName, natZeroName, natSuccName, stringName, stringOfByteArrayName, listName, listNilName, listConsName, byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name, uint8OfNatName]
  · exact litShapeOk_of_not_lit h2

/-- **The header of a pinned opaque constant.** -/
theorem red_hdr {env : Env} {cv : ConstantVal} (h : HdN env cv) (hr : cv.name ∈ reduceOpNames) : NM.HeaderG env cv ∧ natOpName cv.name = false := by
  have k : ∀ n ∈ reduceOpNames, reservedBasisNames.contains n = false ∧ litGuardNames.contains n = false ∧ natOpName n = false := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := k _ hr
  exact ⟨h.at (litShapeAt_of_check (litShapeOk_of_not_lit h2)) h1, h3⟩

/-- **The invariant of the old string rule at a gated definition.** -/
theorem OfI.gate {env : Env} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {n : Nat} (h : OfI env) (hwf : EnvWF env) (hfr : env.find? cv.name = none) (g : DgP env n cv) (hn : cv.levelParams.length = n)
    (hs : strTableOk env = true → (env.find? stringName).isSome = true ∧ (env.find? stringOfByteArrayName).isSome = true) : OfI (env.consC (defnC cv v hint)) := by
  have nl : ∀ {k : Nat}, k = 0 → n = k → cv.levelParams.isEmpty = true := fun a b => by rw [List.isEmpty_iff]; exact List.eq_nil_of_length_eq_zero (by omega)
  by_cases h1 : cv.name = stringOfListName
  · obtain ⟨⟨g1, -⟩, ⟨g3, g4⟩, g5, g6⟩ := g.sl h1
    refine h.consSl hwf hfr h1 ?_ g1 g5 (strLitStored_iff.2 ⟨byteLitStored_of_supported ?_, hs g5⟩)
    · show (cv.levelParams.isEmpty && cv.type == _) = true
      rw [nl rfl g3, g4]; simp
    · unfold strCertEnvGuard at g6
      simp only [Bool.and_eq_true] at g6
      exact g6.1.1.1
  by_cases h2 : cv.name = charOfNatName
  · obtain ⟨⟨g1, -⟩, ⟨g3, g4⟩, -⟩ := g.cn h2
    refine h.consCn hwf hfr h2 ?_ g1
    show (cv.levelParams.isEmpty && cv.type == _) = true
    rw [nl rfl g3, g4]; simp
  · exact h.cons hwf hfr h1 h2

/-- What `String`'s table names is stored. -/
theorem str_stored {C : Ctx} {m : W → W} {env : Env} {fs : State} {Rl : Nat → W} (h : CtOK env fs) (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) (hL : LitI m fs.atoms env) (hR : RulB C m Rl fs.ct) (hs : strTableOk env = true) :
    (env.find? stringName).isSome = true ∧ (env.find? stringOfByteArrayName).isSome = true := by
  obtain ⟨c, -, -, -, c1⟩ := hL.cell 68719477400 stringName (by simp [litCells])
  obtain ⟨d, -, -, -, d1⟩ := hL.cell 68719477408 stringOfByteArrayName (by simp [litCells])
  obtain ⟨_, -, -, -, h4⟩ := hR
  have e := (tbl_ok h hinj c (d := d) (n := 2) d1).trans (by rw [c1, ← strQ, hs])
  have e : (fs.ct c).tbl = some (d, 0, 2, 0) := by simpa [tblIs] using e
  have kd : ∀ {x : Nat}, (fs.ct x).kind ≠ 0 → (env.find? (fs.atoms.name x)).isSome = true := fun {x} q => by
    rw [CtOK'.kind h x] at q
    cases f : env.find? (fs.atoms.name x) with
    | none => rw [f] at q; exact absurd rfl q
    | some _ => rfl
  refine ⟨?_, by have := kd (h4 _ _ _ _ _ e); rwa [d1] at this⟩
  rw [← c1]
  have t := CtOK'.tbl h c
  rw [e] at t
  cases f : env.findTable? (fs.atoms.name c) with
  | none => rw [f] at t; exact t.elim
  | some T =>
    have w := ((CtOK'.wf h).table f).1
    have en : T.structName = fs.atoms.name c := by
      unfold Env.findTable? at f
      split at f
      · have w := List.find?_some (p := fun x : ProjTable => x.structName == fs.atoms.name c) f
        exact beq_iff_eq.1 w
      · exact nomatch f
    rw [← en]; exact w

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {G : Gx σ C X} {Z : W → Prop}

theorem quW_lps {q : W} (h1 : 133143986176 ≤ q.toNat) (h2 : q.toNat < 133211095040) : ¬ QuW q := by
  rintro (⟨x, -⟩ | x | x | x | x)
  · unfold NW at x; omega
  · have := x.num'; omega
  · omega
  · omega
  · omega

/-- **The record at hand and the pins stay.** -/
theorem RcR.kept {cv : ConstantVal} {c : Nat} {lpp nlp d : W} (p1 : 133143986176 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * nlp.toNat ≤ 133211095040) (p4 : lpp.toNat % 4 = 0) (hz : ∀ q, PinB q → ¬ Z q)
    (hz2 : ∀ q : W, 133143986176 ≤ q.toNat → q.toNat < 133211095040 → ¬ Z q) : Kept Z (RcR (G := G) cv c lpp nlp d) := ⟨fun {_ _ s s'} Q Q' l ⟨h1, tn, xs, h2, h3⟩ => by
  have pm : ∀ q, PinB q → s'.mem q = s.mem q := fun q hq => l.mem q (pinA_out hq.1).1 (hz q hq) (by unfold PinB PinA at hq; unfold AreaG; omega)
  refine ⟨h1.growB pm l.name l.le l.ab l.id fun p ps x => l.nml p ps x, tn, xs, ⟨h2.c27, l.name ▸ h2.name, ⟨h2.ids.1, fun i hi => ?_⟩, h2.len, ?_, Nat.lt_of_lt_of_le h2.t l.le, (l.ab tn h2.t).trans h2.ty⟩, h3.trans (l.id tn h2.t).symm⟩
  · have e := ad4_toNat (p := lpp) (i := i) (by have := h2.ids.1; omega)
    have hl := h2.len
    refine (ld32_congr (by omega) (l.mem _ ?_ (hz2 _ ?_ ?_) ?_)).trans (h2.ids.2 i hi)
    · have := align8_toNat (ad4 lpp i); exact quW_lps (by omega) (by omega)
    · rw [align8_toNat]; omega
    · rw [align8_toNat]; omega
    · unfold AreaG; rw [align8_toNat]; omega
  · have := h2.lps; unfold nms at this ⊢; rw [l.name]; exact this⟩

instance {cv : ConstantVal} {c : Nat} {lpp nlp d : W} : Has (RcR (G := G) cv c lpp nlp d) CelR := ⟨fun _ h => h.1.cell⟩
instance {cv : ConstantVal} {c : Nat} {lpp nlp d : W} : Has (RcR (G := G) cv c lpp nlp d) PaR := ⟨fun Q h => h.1.tbl.keep (fun _ _ ⟨n, n1, n2, n3⟩ => by rw [n2, ← n3]; exact Q.dn n1) fun _ _ => rfl⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gate_hdr
#print axioms ConPanqueque.Lift.Front.OfI.gate
#print axioms ConPanqueque.Lift.Front.RcR.kept
