import ConPanqueque.Lift.Trial.CertsTop
import ConPanqueque.Lift.Trial.MonoTow

/-!
# Trial: `major_is_proof`, and the recursion at the tower

**`majPrfAt_of`**: `major_is_proof` is the model's `majorIsProof2`.  **`whnf_tower`**: the hypotheses of the closed recursion about the model hold for
the machine whose soundness is proved (`orcAt2`); the one on the fuel is `tower_up`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LitOps LvlOps LvlCmp Atoms VRec K VOK T2 rowD Orc6 RuleEnt whnfCore2 whnf2 certs2 prepareMajor2 case3_2 neverZero2 majorIsProof2
  orcAt2 partsOf subOf steps)

variable {σ : Type}

theorem bit2_iff (w : W) : w >>> (2 : Nat) &&& 1 = 0 ↔ w &&& 4 = 0 := by
  have h4 : ∀ i, i < 64 → i ≠ 2 → (4 : W).getLsbD i = false := by decide
  have h1 : ∀ i, i < 64 → i ≠ 0 → (1 : W).getLsbD i = false := by decide
  constructor
  · intro e
    have e := congrArg (fun x : W => x.getLsbD 0) e
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, show (1 : W).getLsbD 0 = true from by decide, show (0 : W).getLsbD 0 = false from by decide, Bool.and_true] at e
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and, show (0 : W).getLsbD i = false from BitVec.getLsbD_zero]
    by_cases q : i = 2
    · subst q; rw [show w.getLsbD 2 = false from e]; rfl
    · rw [h4 i hi q, Bool.and_false]
  · intro e
    have e := congrArg (fun x : W => x.getLsbD 2) e
    simp only [BitVec.getLsbD_and, show (4 : W).getLsbD 2 = true from by decide, show (0 : W).getLsbD 2 = false from by decide, Bool.and_true] at e
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and, show (0 : W).getLsbD i = false from BitVec.getLsbD_zero]
    by_cases q : i = 0
    · subst q; rw [BitVec.getLsbD_ushiftRight, show w.getLsbD (2 + 0) = false from e]; rfl
    · rw [h1 i hi q, Bool.and_false]

/-- The second half of a run. -/
theorem Runs.rest {α β : Type} {k : Nat × Nat → K α} {g : Nat × Nat → α → K β} {fs fs1 fs2 : NM.L2.State} {a : α} {c : β} (h : Runs k fs a fs1)
    (h' : Runs (fun i => k i >>= g i) fs c fs2) : Runs (fun i => g i a) fs1 c fs2 := by
  obtain ⟨N, seg, h⟩ := h
  obtain ⟨N', seg', h'⟩ := h'
  refine ⟨max N N', seg'.drop seg.length, fun i hi hi' => ?_⟩
  have q : K.bind (k i) (g i) fs = .ok c fs2 seg' := h' i (by omega) (by omega)
  unfold NM.L2.K.bind at q
  rw [h i (by omega) (by omega)] at q
  dsimp only at q
  split at q
  · rename_i a' s' sg e
    injection q with q1 q2 q3
    show g i a fs1 = _
    rw [e, q1, q2, ← q3, List.drop_left]
  · exact nomatch q
  · exact nomatch q

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop}
  {O : Nat × Nat → Orc6} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`fast_class`**: 1 for a proof, 2 for no proof, anything else for no answer.  The model reads the class again whenever it is asked, and a second
reading leaves the state alone; the program keeps the class in the flags of the row. -/
def FastAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∃ (Rd : Nat × Nat → Nat → K (Option Bool)) (Ct : Nat × Nat → Nat → K Bool),
    (∀ i v, (O i).isProof v = Rd i v >>= fun c => match c with | some r => pure r | none => Ct i v) ∧
    ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
      wp (Fd C Nm.prog (nm [102, 97, 115, 116, 95, 99, 108, 97, 115, 115]) [I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
        (fun r fs' _ => Runs (fun i => Rd i v) fs r fs' ∧ Runs (fun i => Rd i v) fs' r fs' ∧ (x = 1 ↔ r = some true) ∧ (x = 2 ↔ r = some false)) s') X s

/-- **`rules_never_zero`** is `neverZero2`. -/
theorem rules_nz_wp (hCt : CtRd L T nn) (hRc : RecRd L T nn IP) (hCr : CtorRd L T nn) (hId : IndRd L T nn IP) (h : EPre L T nn ty b s I fs) {c : Nat}
    (hc : c < 2 ^ 27) (hk6 : (fs.ct c).kind = 6) :
    wp (Nm.l_rules_never_zero C (nw c)) (fun x s' => s' = s ∧ (x = 0 ↔ neverZero2 fs c = false)) X s := by
  obtain ⟨p, rl, -, -, -, -, b5, hrow⟩ := hRc ty b s I fs c h hc hk6
  obtain ⟨⟨w, r1, -, -, -, r5, r6, -⟩, -, hrules⟩ := hrow ty b s I fs h rfl
  dsimp only [Nm.l_rules_never_zero, Nm.s_rules_never_zero]
  unfold neverZero2
  rw [ite_eq_left hk6]
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs.ct c).rules.length) (by exact r6) ?_)
  cases hr : (fs.ct c).rules with
  | nil => exact wp_ite (fun _ => wp_pure ⟨rfl, fun _ => rfl, fun _ => rfl⟩) fun q => absurd rfl q
  | cons re l =>
    rw [hr] at b5 hrules
    obtain ⟨hre, -⟩ := hrules 0 re rfl
    rw [show rl + BitVec.ofNat 64 0 = rl from BitVec.add_zero rl] at hre
    refine wp_ite (fun q => ?_) fun _ => wp_ev (a := w) (by exact r1) (wp_ev (a := rl) (by exact r5) (wp_ev (a := nw re.ctor) (by exact hre.ctor) ?_))
    · have e := nw_inj (a := (re :: l).length) (b := 0) (by omega) (by decide) q
      exact nomatch e
    obtain ⟨w1, x1, x2, x3, -⟩ := hCt.row ty b s I fs re.ctor h hre.ctorLt
    refine wp_ev (a := w1) (by exact x1) (wp_ev (a := nw (fs.ct re.ctor).kind) (by exact x2) (wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => ?_))
    · dsimp only
      rw [ite_eq_right fun e => q (by rw [e]; rfl)]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    have h5 : (fs.ct re.ctor).kind = 5 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
    obtain ⟨pj, -, t2, hrj⟩ := hCr ty b s I fs re.ctor h hre.ctorLt h5
    obtain ⟨⟨w2, y1, -, y2, -⟩, -⟩ := hrj ty b s I fs h rfl
    obtain ⟨w3, z1, z2, z3, -⟩ := hCt.row ty b s I fs _ h t2
    dsimp only
    rw [ite_eq_left h5]
    refine wp_ev (a := w2) (by exact y1) (wp_ev (a := nw (fs.ct re.ctor).induct) (by exact y2) (wp_ev (a := w3) (by exact z1)
      (wp_ev (a := nw (fs.ct (fs.ct re.ctor).induct).kind) (by exact z2) (wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => ?_))))
    · rw [ite_eq_right fun e => q (by rw [e]; rfl)]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    have h4 : (fs.ct (fs.ct re.ctor).induct).kind = 4 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
    obtain ⟨w4, _, u1, -, -, -, -, ⟨fl, u2, u3⟩, -⟩ := hId ty b s I fs _ h t2 h4
    rw [ite_eq_left h4]
    exact wp_ev (a := w4) (by exact u1) (wp_ev (a := fl) (by exact u2) (wp_pure ⟨rfl, (bit2_iff fl).trans u3⟩))

/-- **`major_is_proof`** is `majorIsProof2`. -/
theorem majPrfAt_of (hctx : CtxOK C Nm.prog Nm.exns) (hCt : CtRd L T nn) (hRc : RecRd L T nn IP) (hCr : CtorRd L T nn) (hId : IndRd L T nn IP)
    (hMi : ∀ c v fs r fs', Runs (fun i => majorIsProof2 (O i).isProof c v) fs r fs' → Runs (fun i => (O i).majorIsProof c v) fs r fs')
    {N : Nat} (hFc : FastAt L T O nn N) (hPf : PrfAt L T O nn N) : MajPrfAt L T O nn N := by
  intro ty b s I fs c v hlt h hc hk6 hv
  have hN : s.clock ≤ N := Nat.le_of_lt hlt
  obtain ⟨Rd, Ct, eRd, hFc⟩ := hFc
  unfold Fd; rw [Nm.F_major_is_proof hctx]
  show wp (Nm.l_major_is_proof C (nw c) (I.V v)) _ _ _
  dsimp only [Nm.l_major_is_proof, Nm.s_major_is_proof]
  refine wp_retS (wp_callC (N := N) hN (fun _ => rules_nz_wp hCt hRc hCr hId h.dec hc hk6) ?_)
  rintro x s1 hc1 ⟨rfl, hx⟩
  have run : ∀ r fs', Runs (fun i => if neverZero2 fs c then pure false else (O i).isProof v) fs r fs' → Runs (fun i => (O i).majorIsProof c v) fs r fs' := fun r fs' z =>
    hMi _ _ _ _ _ ((Runs.read (fun s => neverZero2 s c) fs).bind (g := fun i (nz : Bool) => if nz then pure false else (O i).isProof v) z)
  refine wp_ite (fun q => wp_popS ?_) fun q => wp_pure ?_
  rotate_left
  · have hz : neverZero2 fs c = true := by
      cases z : neverZero2 fs c with
      | true => rfl
      | false => exact absurd (hx.mpr z) q
    exact ⟨false, fs, I, ty, ⟨run _ _ ((Runs.pure false fs).eq fun i => by rw [hz]; rfl), fun _ => rfl, fun _ => rfl⟩, EStep.refl h.dec⟩
  have hz := hx.mp q
  refine wp_callC (N := N) hc1 (fun hlt => hFc ty b s.dec.dec I fs v hlt h.dec.dec hv) ?_
  rintro x s2 hc2 ⟨r, fs2, I2, ty2, ⟨a1, a2, a3, a4⟩, a5⟩
  have a5 : EStep L T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 := a5
  have run2 : ∀ q fs', Runs (fun i => (match r with | some r => pure r | none => Ct i v : K Bool)) fs2 q fs' → Runs (fun i => (O i).majorIsProof c v) fs q fs' := fun q fs' z =>
    run _ _ ((a1.bind (g := fun i c => match c with | some r => pure r | none => Ct i v) z).eq fun i => by rw [hz, ← eRd]; rfl)
  refine wp_ite (fun q => wp_pure ?_) fun q2 => wp_ite (fun q => wp_pure ?_) fun q1 => wp_popS ?_
  · obtain rfl := a4.mp q
    exact ⟨false, fs2, I2, ty2, ⟨run2 _ _ (Runs.pure _ _), fun _ => rfl, fun _ => rfl⟩, a5⟩
  · obtain rfl := a3.mp q
    exact ⟨true, fs2, I2, ty2, ⟨run2 _ _ (Runs.pure _ _), fun q => absurd q (by decide), fun q => nomatch q⟩, a5⟩
  obtain rfl : r = none := by
    match r, a3, a4 with
    | none, _, _ => rfl
    | some true, a3, _ => exact absurd (a3.mpr rfl) q1
    | some false, _, a4 => exact absurd (a4.mpr rfl) q2
  rw [← a5.ext.V v hv.2]
  refine wp_callC (N := N) hc2 (fun hlt => hPf ty2 b s2.dec I2 fs2 v hlt a5.pre.dec ⟨hv.1, a5.le.vlt hv.2⟩) ?_
  rintro y s3 hc3 ⟨q, fs3, I3, ty3, ⟨b1, b2⟩, b3⟩
  have b3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := b3
  exact wp_pure ⟨q, fs3, I3, ty3, ⟨run2 _ _ (a2.rest (g := fun i c => match c with | some r => pure r | none => Ct i v) (b1.eq fun i => by rw [eRd])), b2⟩, a5.trans b3⟩
end

/-! ### The tower -/

section
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp)

/-- The oracle of the proved machine, one level of the tower for each unit of the first fuel. -/
def towO (i : Nat × Nat) : Orc6 := orcAt2 ops io li lo (partsOf ops io li lo cmp i.1) i.1 i.1
def towSb (k : Nat) : NM.L2.Sub := subOf ops io li cmp k (towO ops io li lo cmp (k, 0))
def towSx (k : Nat) : NM.L2.Steps := steps ops io li (towSb ops io li lo cmp k) k

/-- **More fuel changes no answer**, where the closed recursion uses it: an answer of `iota_case3` over the reducer of a level is the answer of
the oracle one level up (`Mono.orcAt2_up`). -/
theorem tower_up (isk : Bool) (c ls : Nat) (fs : NM.L2.State) (r : Bool) (fs' : NM.L2.State)
    (h : Runs (fun i => case3_2 ops io cmp i.1 (whnf2 ops (towSx ops io li lo cmp i.1) i.2) isk c ls) fs r fs') :
    Runs (fun i => (towO ops io li lo cmp i).case3 isk c ls) fs r fs' := by
  obtain ⟨N, seg, h⟩ := h
  refine ⟨N + 1, seg, fun (k, n) hk _ => ?_⟩
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have q := h (j, j) (by show N ≤ j; omega) (by show N ≤ j; omega)
  have ho := Mono.orcAt2_up ops io li lo cmp (Nat.le_succ j) j j (Nat.le_refl j)
  have hw := (Mono.knot_up ops (Mono.steps_up ops io li (Mono.subOf_up ops io li cmp ho (Nat.le_succ j)) (Nat.le_succ j)) j j (Nat.le_refl j)).2.2
  rcases (Mono.case3_2_up ops io cmp (Nat.le_succ j) hw isk c ls).at_ fs with e | e
  · exact absurd (q.symm.trans e) (by simp)
  · exact e.symm.trans q

theorem tow_major (c v : Nat) (fs : NM.L2.State) (r : Bool) (fs' : NM.L2.State) (h : Runs (fun i => majorIsProof2 (towO ops io li lo cmp i).isProof c v) fs r fs') :
    Runs (fun i => (towO ops io li lo cmp i).majorIsProof c v) fs r fs' := by
  obtain ⟨N, seg, h⟩ := h
  refine ⟨N + 1, seg, fun (k, n) hk hn => ?_⟩
  have hk : N + 1 ≤ k := hk
  have hn : N + 1 ≤ n := hn
  have q := h (k, n) (by show N ≤ k; omega) (by show N ≤ n; omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact q
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}

/-- **The recursion at the proved machine**: every hypothesis about the model holds by definition, or by `tower_up`. -/
theorem whnf_tower {M : Nat} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hB : ProbeOk (lvlSvc hctx hD hX slot S) T nn) (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hSu : SuccRd (lvlSvc hctx hD hX slot S) T nn)
    (hLe : LvsEqAt (lvlSvc hctx hD hX slot S) T cmp nn) (hLc : LitCtorAt (lvlSvc hctx hD hX slot S) T li nn)
    (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T (towSb (lvlOps slot) (lvlInst slot) li lo cmp) nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      InferAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ ConvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      PrfAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ FastAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      CnvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ ChkAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      LitAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N :=
  whnf_knot7 (li := li) (Sb := towSb (lvlOps slot) (lvlInst slot) li lo cmp) (O := towO (lvlOps slot) (lvlInst slot) li lo cmp)
    (Pm := fun i => prepareMajor2 li (towO (lvlOps slot) (lvlInst slot) li lo cmp i) (whnfCore2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) li lo cmp i.1) i.2 true)
      (whnf2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) li lo cmp i.1) i.2))
    (Ce := fun i => certs2 (lvlOps slot) (lvlInst slot) cmp i.1 (towO (lvlOps slot) (lvlInst slot) li lo cmp i)
      (whnfCore2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) li lo cmp i.1) i.2 true))
    hcmp hX1 hV (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (tower_up (lvlOps slot) (lvlInst slot) li lo cmp) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl) hB hT hSu hLe hLc hLit
    (fun N hN h1 h2 =>
      have ⟨i1, i2, i3, i4, i5, i6⟩ := hI N hN h1 h2
      ⟨i1, i2, i3, majPrfAt_of hctx hT.rd hT.recu hT.ctor hT.ind (tow_major _ _ _ _ _) i4 i3, i5, i6⟩) hLi
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.majPrfAt_of
#print axioms ConPanqueque.Lift.Stores.whnf_tower
