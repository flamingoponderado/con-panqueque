import ConPanqueque.Lift.Trial.BkHb

/-!
# Trial: the positivity stage, second part

**`posStage_ok`**: the walk of all constructors in one list is `nestRoot` and `checkAbsCtorSortsAll`, member by member.
**`Kx.flatRun`**: the loop of `ind_block_positivity` that notes a field which is not flat.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### Member by member -/

theorem uniform_ok {ctx : NestCtx} : ∀ {css : List (List (ConstantVal × Nat))}, (∀ c ∈ css.flatten, nestUniformOk ctx c.1 = true) → nestUniform (m := CheckM) ctx css = .ok () := by
  intro css h
  have : css.findSome? (fun l => l.find? fun c => !nestUniformOk ctx c.1) = none := by
    rw [List.findSome?_eq_none_iff]
    intro l hl
    rw [List.find?_eq_none]
    intro c hc
    rw [h c (List.mem_flatten.2 ⟨l, hl, hc⟩)]; decide
  unfold nestUniform
  rw [this]; rfl

theorem CtsR.split {ctx : NestCtx} {ops : CheckerOps CheckM} {env : Env} {rec : Expr → List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr} {names : List Name} {holes : List Expr} {st' : NestState}
    {cs2 : List (ConstantVal × Nat)} : ∀ {cs : List (ConstantVal × Nat)} {st : NestState} {os : List (List NestFieldKind × Expr)}, CtsR ctx ops env rec prog hi us ds names holes (cs ++ cs2) st os st' →
      ∃ os1 os2 st1, os = os1 ++ os2 ∧ CtsR ctx ops env rec prog hi us ds names holes cs st os1 st1 ∧ CtsR ctx ops env rec prog hi us ds names holes cs2 st1 os2 st'
  | [], st, os, h => ⟨[], os, st, rfl, ⟨rfl, rfl⟩, h⟩
  | c :: cs, st, os, ⟨ks, cl, st1, os', h1, h2, h3⟩ => by
    obtain ⟨o1, o2, st2, g1, g2, g3⟩ := CtsR.split (cs := cs) h3
    exact ⟨(ks, cl) :: o1, o2, st2, by rw [h1, g1]; rfl, ⟨ks, cl, st1, o1, rfl, h2, g2⟩, g3⟩

/-- The check of the sorts of one constructor's fields. -/
def SrtOk (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx) (c : ConstantVal × Nat) (o : List NestFieldKind × Expr) : Prop :=
  o.2.allLevelParamsDefined ctx.lps = true ∧ ∃ fvs B, openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some (fvs, B) ∧ checkStructFieldSortsI ops env (Level.isEquiv ctx.sort .zero) false ctx.sort (ctx.hiAt 0) fvs [] c.2 = .ok ()

theorem absSorts_ok {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} : ∀ {cs : List (ConstantVal × Nat)} {os : List (List NestFieldKind × Expr)}, (∀ p ∈ cs.zip os, SrtOk ops env ctx p.1 p.2) → checkAbsCtorSorts ops env ctx cs os = .ok ()
  | [], _, _ => by unfold checkAbsCtorSorts; rfl
  | _ :: _, [], _ => by unfold checkAbsCtorSorts; rfl
  | c :: cs, o :: os, h => by
    obtain ⟨h0, fvs, B, h1, h2⟩ := h (c, o) List.mem_cons_self
    have ih := absSorts_ok (cs := cs) (os := os) fun p hp => h p (List.mem_cons_of_mem _ hp)
    dsimp only at h0 h1 h2
    unfold checkAbsCtorSorts
    simp only [h0, h1, h2, ih, unwrapOr, bind, Except.bind, pure, Except.pure, ite_true]

/-- **The root frame and the sorts of its fields.** -/
theorem posStage_ok {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} {holes : List Expr} {st' : NestState} : ∀ {css : List (List (ConstantVal × Nat))} {st : NestState} {os : List (List NestFieldKind × Expr)},
    CtsR ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes css.flatten st os st' → (∀ p ∈ css.flatten.zip os, SrtOk ops env ctx p.1 p.2) →
      ∃ outs, outs.flatten = os ∧ nestRoot ops env ctx holes css st = .ok (outs, st') ∧ checkAbsCtorSortsAll ops env ctx css outs = .ok ()
  | [], st, os, h, _ => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by unfold nestRoot; rfl, by unfold checkAbsCtorSortsAll; rfl⟩
  | cs :: css, st, os, h, hs => by
    rw [List.flatten_cons] at h hs
    obtain ⟨o1, o2, st1, rfl, h1, h2⟩ := CtsR.split h
    have hl := (CtsR.len h1).1
    rw [List.zip_append hl.symm] at hs
    obtain ⟨outs, g1, g2, g3⟩ := posStage_ok (css := css) h2 fun p hp => hs p (List.mem_append_right _ hp)
    refine ⟨o1 :: outs, by rw [List.flatten_cons, g1], ?_, ?_⟩
    · unfold nestRoot
      simp only [h1.run, g2, bind, Except.bind, pure, Except.pure]
    · unfold checkAbsCtorSortsAll
      simp only [absSorts_ok fun p hp => hs p (List.mem_append_left _ hp), g3, bind, Except.bind]

/-- The flag of the kinds, on the flat list. -/
def osFlat (os : List (List NestFieldKind × Expr)) : Bool := os.all fun o => o.1.all NestFieldKind.flat

theorem osFlat_eq {outs : List (List (List NestFieldKind × Expr))} : nestKindsFlat (nestOutKinds outs) = osFlat outs.flatten := by
  unfold nestKindsFlat nestOutKinds osFlat
  rw [List.all_flatten, List.all_map]
  congr 1
  funext l
  simp only [Function.comp, List.all_map]
  rfl

theorem low_or (a b : W) : (a ||| b <<< (8 : Nat)) &&& 255 = a &&& 255 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 8
  · simp [h]
  · have : (255#64).getLsbD i = false := by
      have e : (255#64) = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
      rw [e, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [h]
    simp [this]

theorem kdW_flat (k : NestFieldKind) : 2 < kdW k &&& 255 ↔ k.flat = false := by
  cases k with
  | ordinary => decide
  | recursive t => unfold kdW; rw [low_or]; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩
  | reflexive t => unfold kdW; rw [low_or]; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩
  | inProgress => decide
  | nested r => cases r <;> decide

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- The cell of the flag. -/
def NfZ (q : W) : Prop := q = 292057776416

/-- The flag's value. -/
def nfW (b : Bool) : W := if b then 0 else 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The loop over the kinds of all fields.** -/
theorem Kx.flatRun (x : Kx V G g0 s) {ou : W} {lo : Nat} {os : List (List NestFieldKind × Expr)} (ho : x.OsA ou lo os) (hol : os.length < 2 ^ 28) (ho8 : ou.toNat % 8 = 0) (ho1 : 283467841536 ≤ ou.toNat) (ho2 : ou.toNat + 16 * os.length ≤ x.top)
    (h0 : s.mem 292057776416 = 0) {n : W} (hn : n = nw os.length) {us cd np nt : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NfZ y → s'.mem 292057776416 = nfW (osFlat os) → Q (.norm [n, ou, us, cd, n, np, nt]) s') : wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat))) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 12)) fun v_4 => PM.popS (fun vs => vs.tail.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat))) fun v => (if 2 < v &&& 255 then PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776416 1) (PM.pure (SR.norm x)) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: v_4 :: v :: (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat)) :: x)).seqS fun x => PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 1))))) [0, ou, us, cd, n, np, nt]) Q X s := by
  subst hn
  have hxh := x.th
  refine wp_count (a := 0) (b := 4) (n := os.length) (by omega) (fun i vs s5 => i ≤ os.length ∧ vs = [nw i, ou, us, cd, nw os.length, np, nt] ∧ s5.mem 292057776416 = nfW (osFlat (os.take i)) ∧ ∃ y : Kx V G g0 s5, x.Le x.top NfZ y)
    (fun i vs s2 ⟨h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, h0, x, .refl _⟩
  · rintro i vs s5 hi ⟨-, rfl, y1, y, xy⟩
    have xd := xy.trans (y.le_dec (k := y.top)) xy.top
    obtain ⟨kp, c, o1, -, o3, -, o5, -⟩ := (ho.le xd (Nat.le_refl _) (by omega) (by omega) (by omega)) i hi
    have ek : (orA ou i).toNat = ou.toNat + 16 * i := orA_nat (by omega) (by omega)
    have htk := List.take_succ_eq_append_getElem hi
    generalize os[i] = o at o3 o5 htk
    have o51 := o5.1
    have hkl := o51.2.2; have hkm := o51.2.1; have hyh := y.dec.th
    refine wp_ev ((ld64_dom (G.hA (orA ou i) (by omega) (by omega) (by omega))).trans (congrArg some o1)) (wp_ev o3 (wp_popS (wp_seqS ?_)))
    refine wp_count (a := 0) (b := 1) (n := o.1.length) (by omega) (fun j vs s6 => j ≤ o.1.length ∧ vs = [nw j, nw o.1.length, kp, orA ou i, nw i, ou, us, cd, nw os.length, np, nt] ∧ s6.mem 292057776416 = nfW (osFlat (os.take i) && (o.1.take j).all NestFieldKind.flat) ∧ ∃ z : Kx V G g0 s6, x.Le x.top NfZ z ∧ y.dec.Le y.dec.top NfZ z)
      (fun i vs s2 ⟨h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, by rw [List.take_zero, List.all_nil, Bool.and_true]; exact y1, y.dec, xd, .refl _⟩
    · rintro j vs s6 hj ⟨-, rfl, z1, z, xz, yz⟩
      have xzd := xz.trans (z.le_dec (k := z.top)) xz.top
      have rd : ld32 C s6.dec.mem (ad4 kp j) = some (kdW o.1[j]) := by
        have e := ad4_toNat (p := kp) (i := j) (by omega)
        have e8 := align8_toNat (ad4 kp j)
        have o51 := o51.1; have hy8 := y.dec.t8
        exact (ld32_congr (by omega) ((yz.trans z.le_dec yz.top).ar _ (by unfold Arn; omega) (by omega))).trans (o5.2 j hj).1
      have hall : (o.1.take (j + 1)).all NestFieldKind.flat = ((o.1.take j).all NestFieldKind.flat && o.1[j].flat) := by
        rw [List.take_succ_eq_append_getElem hj, List.all_append]; simp
      have e1 : nw j + 1 = nw (j + 1) := by rw [← nwA]; rfl
      refine wp_ev rd (wp_seqS (wp_ite (fun hc => ?_) fun hc => wp_pure (wp_pure ?_)))
      · obtain ⟨e, u, u1, u2⟩ := z.dec.wcel (a := 292057776416) 1 (by decide) (by decide)
        refine wp_upd e (wp_pure (wp_pure ⟨hj, ?_, ?_, u, xzd.trans ((u1 _).mono (Nat.le_refl _) fun _ q => q) xzd.top, (yz.trans z.le_dec yz.top).trans ((u1 _).mono (Nat.le_refl _) fun _ q => q) yz.top⟩))
        · show [nw j + 1, _, _, _, _, _, _, _, _, _, _] = _; rw [e1]
        · rw [hall, (kdW_flat _).1 hc, Bool.and_false, Bool.and_false]
          show upd1 s6.mem 292057776416 1 292057776416 = 1
          exact upd1_self s6.mem 292057776416 1
      · refine ⟨hj, ?_, ?_, z.dec, xzd, yz.trans z.le_dec yz.top⟩
        · show [nw j + 1, _, _, _, _, _, _, _, _, _, _] = _; rw [e1]
        · have hf : o.1[j].flat = true := by
            cases h : o.1[j].flat with
            | true => rfl
            | false => exact absurd ((kdW_flat _).2 h) hc
          rw [hall, hf, Bool.and_true]; exact z1
    · rintro vs s6 ⟨-, rfl, z1, z, xz, -⟩
      refine wp_pure ⟨hi, ?_, ?_, z, xz⟩
      · show [nw i + 1, _, _, _, _, _, _] = _; rw [← nwA]; rfl
      · rw [List.take_length] at z1
        rw [htk, z1]
        unfold osFlat
        rw [List.all_append]; simp
  · rintro vs s5 ⟨-, rfl, y1, y, xy⟩
    rw [List.take_length] at y1
    exact hQ _ y xy y1
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.posStage_ok
#print axioms ConPanqueque.Lift.Front.uniform_ok
#print axioms ConPanqueque.Lift.Front.osFlat_eq
#print axioms ConPanqueque.Lift.Front.Kx.flatRun
