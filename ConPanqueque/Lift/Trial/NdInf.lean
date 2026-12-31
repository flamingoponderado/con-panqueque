import ConPanqueque.Lift.Trial.NdBits
import ConPanqueque.Lift.Trial.NdLv
import ConPanqueque.Lift.Trial.RecInv

/-!
# Trial: what is stored about a node

**`NInf`**: flags, range, mask and parameter set of a node, as functions of its term.  `NInf.app` … give them for a new term from those
of its parts; `NdAll.rng/fv/par/ok` are the invariants of the front end's tests.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

/-- The flags: level parameter 1, constants found 2, free variable 4. -/
def flw (p o v : Bool) : W := (if p then 1 else 0) ||| (if o then 2 else 0) ||| (if v then 4 else 0)

theorem flw_join (p o v p' o' v' : Bool) : ((flw p o v ||| flw p' o' v') &&& 5) ||| (flw p o v &&& flw p' o' v' &&& 2) = flw (p || p') (o && o') (v || v') := by
  revert p o v p' o' v'; decide

theorem flw_lt (p o v : Bool) : (flw p o v).toNat < 8 := by revert p o v; decide
theorem flw_lp (p o v : Bool) : flw p o v &&& 1 = if p then 1 else 0 := by revert p o v; decide
theorem flw_ok (p o v : Bool) : flw p o v &&& 2 = if o then 2 else 0 := by revert p o v; decide
theorem flw_fv (p o v : Bool) : flw p o v &&& 4 = if v then 4 else 0 := by revert p o v; decide

/-- The flags of a term; `o`: all its constants are there. -/
def FlOf (env : Env) (t : Expr) (w : W) : Prop := ∃ o, w = flw t.hasLevelParam o t.hasFvar ∧ (o = true → t.constsResolve env = true)

/-- **What is stored about the node `N` of the term `t`.** -/
structure NInf (C : Ctx) (m : W → W) (A : Atoms) (env : Env) (ps : Nat → List W) (n : Nat) (N : W) (t : Expr) : Prop where
  fl : ∃ w, ld8 C m (N <<< (4 : Nat) + 13) = some w ∧ FlOf env t w
  rng : ∃ w, ld32 C m (N <<< (4 : Nat) + 12) = some w ∧ w >>> (16 : Nat) = nw (NM.rng t)
  mask : ∃ M F, MW C m N M F ∧ Cm M F (NM.nmaskF t)
  par : ∃ i, i < n ∧ ld32 C m (110595407872 + N <<< (2 : Nat)) = some (nw i) ∧ t.allLevelParamsDefined (nms A (ps i)) = true

/-- All nodes. -/
def NdAll (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) (env : Env) (ps : Nat → List W) (n : Nat) : Prop := ∀ N t, Den C m A B N t → NInf C m A env ps n N t

/-- The range that is kept bounds the loose indices, unless it is full. -/
theorem bound_rng : ∀ t : Expr, NM.rng t = 65535 ∨ t.bvarBound ≤ NM.rng t := by
  intro t
  induction t with
  | bvar j => simp only [NM.rng, Expr.bvarBound]; omega
  | app f a ihf iha => have := NM.rng_le f; have := NM.rng_le a; simp only [NM.rng, Expr.bvarBound]; omega
  | lam ty b iht ihb => have := NM.rng_le ty; have := NM.rng_le b; simp only [NM.rng, Expr.bvarBound]; omega
  | forallE ty b iht ihb => have := NM.rng_le ty; have := NM.rng_le b; simp only [NM.rng, Expr.bvarBound]; omega
  | letE ty v b iht ihv ihb => have := NM.rng_le ty; have := NM.rng_le v; have := NM.rng_le b; simp only [NM.rng, Expr.bvarBound]; omega
  | proj _ _ e ih => simpa only [NM.rng, Expr.bvarBound] using ih
  | _ => right; simp only [NM.rng, Expr.bvarBound]; omega

section
variable {C : Ctx} {m : W → W} {A : Atoms} {B : Nat} {env : Env} {ps : Nat → List W} {n : Nat}

theorem NdAll.rng (h : NdAll C m A B env ps n) : RngC C m A B := fun N t hd w hw => by
  obtain ⟨w', h1, h2⟩ := (h N t hd).rng
  obtain rfl := Option.some.inj (hw.symm.trans h1)
  have := NM.rng_le t
  rw [h2, nw_toNat (by omega)]
  exact (bound_rng t).imp (fun e => by rw [e]; rfl) id

theorem NdAll.fv (h : NdAll C m A B env ps n) : FvC C m A B := fun N t hd v hv => by
  obtain ⟨w, h1, o, rfl, -⟩ := (h N t hd).fl
  obtain rfl := Option.some.inj (hv.symm.trans h1)
  rw [flw_fv]
  cases t.hasFvar
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun x => absurd x (by decide), fun x => absurd x (by decide)⟩

/-- A row of the sets, as the tests read it. -/
theorem idA_of {p : W} {L : List W} (h : ArgsAt C m p L) (hl : L.length ≤ 2 ^ 32) : IdA C m p L := ⟨h.fits, fun i hi => by
  have := h.fits
  have e : ad4 p i = slot4 p i := by unfold ad4; rw [off4_shl (by omega)]; rfl
  rw [e]; exact h.rd i _ (List.getElem?_eq_getElem hi)⟩

theorem NdAll.par {P : Nat} (h : NdAll C m A B env ps n) (hP : PsC C m ps n P) : ParC C m A B := fun N t hd => by
  obtain ⟨i, i1, i2, i3⟩ := (h N t hd).par
  have hc := hP.cap; have hp := hP.hP
  refine ⟨nw i, i2, by rw [nw_toNat (by omega)]; omega, fun e => ?_, fun e => ?_⟩
  · obtain rfl : i = 0 := nw_inj (by omega) (by decide) e
    rw [hP.z] at i3; exact i3
  · obtain ⟨o, r1, r3, r4, r5⟩ := hP.row i (Nat.pos_of_ne_zero fun c => e (by rw [c]; rfl)) i1
    refine ⟨nw o, nw (ps i).length, ps i, r3, r4, nw_toNat (by omega), by rw [nw_toNat (by omega), nw_toNat (by omega)]; omega, ?_, i3⟩
    exact idA_of r5 (by omega)

theorem NdAll.ok (hA : DomAll C) (h : NdAll C m A B env ps n) : ∀ N t, Den C m A B N t → m (w1A N) &&& okB ≠ 0 → t.constsResolve env = true := fun N t hd hq => by
  obtain ⟨w, h1, o, h2, h3⟩ := (h N t hd).fl
  obtain ⟨_, _, _, _, r, -⟩ := hd.view
  obtain ⟨-, a1, -⟩ := row_rd (C := C) m r.hi (dom_w1 hA r.lo r.hi).1
  have e := Option.some.inj (h1.symm.trans a1)
  refine h3 ?_
  have q : ¬ (m (w1A N)).toNat / 2 ^ 41 % 2 = 0 := fun c => hq ((and_okB _).2 c)
  have g := flw_ok t.hasLevelParam o t.hasFvar
  rw [← h2, e] at g
  cases o
  · exfalso
    have g := congrArg BitVec.toNat g
    have e2 : (2 : W) = BitVec.twoPow 64 1 := by decide
    have b : (BitVec.ofNat 64 ((m (w1A N)).toNat / 2 ^ 40 % 256)).getLsbD 1 = true := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
    rw [e2, BitVec.and_twoPow, b] at g
    exact absurd g (by decide)
  · rfl
end

/-! ### The parts of a term -/

/-- What `nd_new` puts together: flags, range, mask, set. -/
structure NVal (A : Atoms) (env : Env) (L : List W) (t : Expr) (fl : W) (r : Nat) (M F : W) : Prop where
  fl : FlOf env t fl
  rng : r = NM.rng t
  mask : Cm M F (NM.nmaskF t)
  par : t.allLevelParamsDefined (nms A L) = true

theorem nms_mono {A : Atoms} {L M : List W} (h : SubL L M) : ∀ x ∈ nms A L, x ∈ nms A M := fun x hx => by
  obtain ⟨w, h1, h2⟩ := List.mem_map.1 hx
  exact List.mem_map.2 ⟨w, h w h1, h2⟩

/-- `r - 1`, but a full range stays. -/
def dr (r : Nat) : Nat := r - 1 + r / 65535

section
variable {A : Atoms} {env : Env} {L L1 L2 L3 : List W} {f1 f2 f3 M1 M2 M3 M2' M3' F1 F2 F3 F2' F3' : W} {r1 r2 r3 : Nat} {a b c : Expr}

theorem NVal.app (ha : NVal A env L1 a f1 r1 M1 F1) (hb : NVal A env L2 b f2 r2 M2 F2) (h1 : SubL L1 L) (h2 : SubL L2 L) {M F : W} (hM : ow M = (ow (M1 ||| M2)).clip (max r1 r2)) (hF : Fcut M F (min F1.toNat F2.toNat)) :
    NVal A env L (.app a b) (((f1 ||| f2) &&& 5) ||| (f1 &&& f2 &&& 2)) (max r1 r2) M F := by
  obtain ⟨⟨o1, rfl, g1⟩, rfl, m1, p1⟩ := ha; obtain ⟨⟨o2, rfl, g2⟩, rfl, m2, p2⟩ := hb
  refine ⟨⟨o1 && o2, flw_join .., fun h => ?_⟩, rfl, Cm.cut (by rw [hM, ow_or, m1.1, m2.1]; rfl) (by rw [← m1.2, ← m2.2]; exact hF), ?_⟩
  · rw [Bool.and_eq_true] at h
    simp only [Expr.constsResolve, g1 h.1, g2 h.2, Bool.and_self]
  · simp only [Expr.allLevelParamsDefined, expr_mono (nms_mono h1) _ p1, expr_mono (nms_mono h2) _ p2, Bool.and_self]

theorem NVal.lam (ha : NVal A env L1 a f1 r1 M1 F1) (hb : NVal A env L2 b f2 r2 M2 F2) (h1 : SubL L1 L) (h2 : SubL L2 L) {M F : W} (hd : Cm M2' F2' ((ow M2).down F2.toNat, (ow M2).fdown F2.toNat)) (hM : ow M = (ow (M1 ||| M2')).clip (max r1 (dr r2)))
    (hF : Fcut M F (min F1.toNat F2'.toNat)) :
    NVal A env L (.lam a b) (((f1 ||| f2) &&& 5) ||| (f1 &&& f2 &&& 2)) (max r1 (dr r2)) M F := by
  obtain ⟨⟨o1, rfl, g1⟩, rfl, m1, p1⟩ := ha; obtain ⟨⟨o2, rfl, g2⟩, rfl, m2, p2⟩ := hb
  refine ⟨⟨o1 && o2, flw_join .., fun h => ?_⟩, rfl, Cm.cut (by rw [hM, ow_or, hd.1, m1.1, m2.1, m2.2]; rfl) (by rw [hd.2, m1.2, m2.1, m2.2] at hF; exact hF), ?_⟩
  · rw [Bool.and_eq_true] at h
    simp only [Expr.constsResolve, g1 h.1, g2 h.2, Bool.and_self]
  · simp only [Expr.allLevelParamsDefined, expr_mono (nms_mono h1) _ p1, expr_mono (nms_mono h2) _ p2, Bool.and_self]

theorem NVal.pi (ha : NVal A env L1 a f1 r1 M1 F1) (hb : NVal A env L2 b f2 r2 M2 F2) (h1 : SubL L1 L) (h2 : SubL L2 L) {M F : W} (hd : Cm M2' F2' ((ow M2).down F2.toNat, (ow M2).fdown F2.toNat)) (hM : ow M = (ow (M1 ||| M2')).clip (max r1 (dr r2)))
    (hF : Fcut M F (min F1.toNat F2'.toNat)) :
    NVal A env L (.forallE a b) (((f1 ||| f2) &&& 5) ||| (f1 &&& f2 &&& 2)) (max r1 (dr r2)) M F := by
  obtain ⟨⟨o1, rfl, g1⟩, rfl, m1, p1⟩ := ha; obtain ⟨⟨o2, rfl, g2⟩, rfl, m2, p2⟩ := hb
  refine ⟨⟨o1 && o2, flw_join .., fun h => ?_⟩, rfl, Cm.cut (by rw [hM, ow_or, hd.1, m1.1, m2.1, m2.2]; rfl) (by rw [hd.2, m1.2, m2.1, m2.2] at hF; exact hF), ?_⟩
  · rw [Bool.and_eq_true] at h
    simp only [Expr.constsResolve, g1 h.1, g2 h.2, Bool.and_self]
  · simp only [Expr.allLevelParamsDefined, expr_mono (nms_mono h1) _ p1, expr_mono (nms_mono h2) _ p2, Bool.and_self]

theorem NVal.letE (ha : NVal A env L1 a f1 r1 M1 F1) (hb : NVal A env L2 b f2 r2 M2 F2) (hc : NVal A env L3 c f3 r3 M3 F3) (h1 : SubL L1 L) (h2 : SubL L2 L) (h3 : SubL L3 L) {M F : W} (hd : Cm M3' F3' ((ow M3).down F3.toNat, (ow M3).fdown F3.toNat))
    (hM : ow M = (ow (M1 ||| (M2 ||| M3'))).clip (max r1 (max r2 (dr r3)))) (hF : Fcut M F (min F1.toNat (min F2.toNat F3'.toNat))) :
    NVal A env L (.letE a b c) (((f1 ||| (((f2 ||| f3) &&& 5) ||| (f2 &&& f3 &&& 2))) &&& 5) ||| (f1 &&& (((f2 ||| f3) &&& 5) ||| (f2 &&& f3 &&& 2)) &&& 2)) (max r1 (max r2 (dr r3))) M F := by
  obtain ⟨⟨o1, rfl, g1⟩, rfl, m1, p1⟩ := ha; obtain ⟨⟨o2, rfl, g2⟩, rfl, m2, p2⟩ := hb; obtain ⟨⟨o3, rfl, g3⟩, rfl, m3, p3⟩ := hc
  have e : max (NM.rng a) (max (NM.rng b) (dr (NM.rng c))) = NM.rng (.letE a b c) := (Nat.max_assoc _ _ _).symm
  refine ⟨⟨o1 && (o2 && o3), ?_, fun h => ?_⟩, e, ?_, ?_⟩
  · rw [flw_join, flw_join]; simp only [Expr.hasLevelParam, Expr.hasFvar, Bool.or_assoc]
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, g1 h.1, g2 h.2.1, g3 h.2.2, Bool.and_self]
  · refine Cm.cut ?_ (by rw [hd.2, m1.2, m2.2, m3.1, m3.2, ← Nat.min_assoc] at hF; exact hF)
    rw [hM, ow_or, ow_or, hd.1, m1.1, m2.1, m3.1, m3.2, e]
    congr 1
    exact mask_ext (Nat.or_assoc _ _ _).symm (Bool.or_assoc _ _ _).symm
  · simp only [Expr.allLevelParamsDefined, expr_mono (nms_mono h1) _ p1, expr_mono (nms_mono h2) _ p2, expr_mono (nms_mono h3) _ p3, Bool.and_self]
end
/-! ### Terms without parts, projections -/

section
variable {A : Atoms} {env : Env} {L L1 : List W}

theorem cm0 : Cm 0 4294967295 (NM.Mask.empty, NM.Mask.nofar) := ⟨ow_zero, rfl⟩

theorem NVal.bvar {i : Nat} {M F : W} (hM : ow M = NM.Mask.bvar i) (hF : F.toNat = if i < 63 then NM.Mask.nofar else min i 4294967294) : NVal A env L (.bvar i) (flw false true false) (min (i + 1) 65535) M F := ⟨⟨true, rfl, fun _ => rfl⟩, rfl, ⟨hM, hF⟩, rfl⟩

theorem NVal.sort {l : Level} {f : W} (h : LvIn A L l) (hf : f = bitP l) : NVal A env L (.sort l) (2 ||| f) 0 0 4294967295 := by
  refine ⟨⟨true, ?_, fun _ => rfl⟩, rfl, cm0, h⟩
  subst hf; show _ = flw l.hasParam true false
  unfold bitP; cases l.hasParam <;> decide

theorem NVal.const {k : Name} {ls : List Level} {o : Bool} (h : ∀ l ∈ ls, LvIn A L l) (ho : o = true → (env.find? k).isSome = true) : NVal A env L (.const k ls) (flw (ls.any Level.hasParam) o false) 0 0 4294967295 :=
  ⟨⟨o, rfl, ho⟩, rfl, cm0, List.all_eq_true.2 h⟩

theorem NVal.fvar {i : Nat} {t : Expr} {f : W} {r : Nat} {M F : W} (h : NVal A env L t f r M F) : NVal A env L (.fvar i t) ((f &&& 3) ||| 4) 0 0 4294967295 := by
  obtain ⟨⟨o, rfl, g⟩, -, -, p⟩ := h
  refine ⟨⟨o, ?_, g⟩, rfl, cm0, p⟩
  show _ = flw t.hasLevelParam o true
  cases t.hasLevelParam <;> cases o <;> cases t.hasFvar <;> decide

theorem NVal.proj {k : Name} {i : Nat} {t : Expr} {f : W} {r : Nat} {M M' F F' : W} {o' : Bool} (h : NVal A env L t f r M F) (ho : o' = true → f &&& 2 ≠ 0 ∧ (env.find? k).isSome = true) (hM : ow M' = (ow M).clip r) (hF : Fcut M' F' F.toNat) :
    NVal A env L (.proj k i t) ((f &&& 5) ||| (if o' then 2 else 0)) r M' F' := by
  obtain ⟨⟨o, rfl, g⟩, rfl, m, p⟩ := h
  refine ⟨⟨o', ?_, fun q => ?_⟩, rfl, Cm.cut (by rw [hM, m.1]; rfl) (by rw [← m.2]; exact hF), p⟩
  · show _ = flw t.hasLevelParam o' t.hasFvar
    cases t.hasLevelParam <;> cases o <;> cases t.hasFvar <;> cases o' <;> decide
  · obtain ⟨q1, q2⟩ := ho q
    rw [flw_ok] at q1
    have : o = true := by cases o; exact absurd rfl q1; rfl
    simp only [Expr.constsResolve, q2, g this, Bool.and_self]

theorem NVal.lit {l : Literal} {o : Bool} (ho : o = true → (Expr.lit l).constsResolve env = true) : NVal A env L (.lit l) (if o then 2 else 0) 0 0 4294967295 :=
  ⟨⟨o, (show _ = flw false o false by cases o <;> decide), ho⟩, rfl, cm0, rfl⟩
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdAll.par
#print axioms ConPanqueque.Lift.Nd.NdAll.ok
#print axioms ConPanqueque.Lift.Nd.NVal.letE
#print axioms ConPanqueque.Lift.Nd.NVal.proj
