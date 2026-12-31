import ConPanqueque.Lift.Trial.PairStore

/-!
# Trial: `pair_store`, the whole function

**`pair_store_wp`**: `pair_store` adds a type to the model's list.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM (assoc2All)
open NM.L2 (FCell State VOK VRec Tabs setT posHit2 negHit2)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- What is stored. -/
def oneW (neg : Bool) (t u : W) : Bool := if neg then decide (u = 1) || decide (t = u) else decide (t = 1) || decide (t = u)

set_option maxHeartbeats 4000000 in
/-- **`pair_store`** adds a type to the model's list. -/
theorem pair_store_wp (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hR : PrRep C s.mem I fs) (hf : DropOk s.ffi relName) {neg : Bool} {x y : Nat} {A : Option Nat} (hx : VOK fs x) (hy : VOK fs y) (hA : ∀ t, A = some t → VOK fs t) :
    wp (Nm.l_pair_store C (prT neg).d (if neg then 1 else 0) (pkW I x y) (tyA I A)) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ PrOwn q → s'.mem q = s.mem q) ∧
      PrRep C s'.mem I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs)) X s := by
  obtain ⟨H, hx1, d, m1, m2, m3, d1, d2, c1, c3, c4, c5⟩ := hR.map
  have hT := h.tyWs
  obtain ⟨t31, tne⟩ := hT.lt A hA
  have h0 : (tyA I A = 0) = (tyP I A = 1) := by rw [h.tyA_zero hA, hT.one hA]; simp
  have hkn := h.pk_ne hx hy
  have tsh : tyP I A >>> (31 : Nat) = 0 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0 : W).toNat = 0 from rfl]; omega)
  have hown : ∀ q, ¬ PrOwn q → ¬ T64.Own (prT neg).d (prT neg).p 27 q := fun q c e => c (by cases neg <;> first | exact .inl e | exact .inr (.inl e))
  have hcell : ∀ {p : W}, (p &&& 2147483647).toNat < 268435456 → 150323855360 ≤ (align8 (pdA (p &&& 2147483647))).toNat ∧ (align8 (pdA (p &&& 2147483647))).toNat < 151397597184 ∧ (pdA (p &&& 2147483647)).toNat % 4 = 0 ∧
      C.dom (align8 (pdA (p &&& 2147483647))) = true := fun {p} hq => by
    have hn := pdA_nat hq
    have a8 := align8_toNat (pdA (p &&& 2147483647))
    exact ⟨by omega, by omega, by omega, hD.reg.misc _ (by omega) (by omega) (by omega)⟩
  -- a new word for the pair
  have tabC : ∀ {s' : St σ} {w : W}, w ≠ 0 → w.toNat < 2 ^ 31 → (∀ u c', u ≠ 0 → hitW neg hx1 w c' u (decide (u = 1)) = (oneW neg (tyP I A) u || hitW neg hx1 (H neg (pkW I x y)) (pdW C s.mem (H neg (pkW I x y))) u (decide (u = 1)))) →
      T64.PutPost C (prT neg).d (prT neg).p 27 (T64.fset (H neg) (pkW I x y) (lo32 w)) s.dec s' → SameF s.ffi s'.ffi ∧ (∀ q, ¬ PrOwn q → s'.mem q = s.mem q) ∧ PrRep C s'.mem I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) := by
    intro s' w w0 w31 hw ⟨p1, p2, p3⟩
    rw [lo32_small (by omega)] at p2
    have p3 : ∀ a, ¬ T64.Own (prT neg).d (prT neg).p 27 a → s'.mem a = s.mem a := p3
    obtain ⟨g1, g2, g3, g4⟩ := prMaps hD m1 m2 m3 p2 p3
    have wsh : w >>> (31 : Nat) = 0 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0 : W).toNat = 0 from rfl]; omega)
    refine ⟨p1, fun q hq => p3 q (hown q hq), PrRep.upd h hx hy hA hR.ok c1 c3 c4 g1 g2 g3 d1 d2 (Nat.le_refl _) (fun n k q => putH_ne q) (fun n k _ q => ⟨pdW_congr g4 (by have := c3 n k q; omega), fun _ _ => rfl⟩) (fun u hu _ => ?_) (fun q => ?_) c5⟩
    · rw [putH_self]; exact hw u _ hu
    · rw [putH_self] at q; exact absurd wsh q
  show wp (Nm.s_pair_store C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pair_store]
  refine wp_retS (wp_call ((T64.tab_get_wp (X := X) (s := s.dec) (layPr hD neg) (m1 neg) hkn).imp ?_ fun _ _ _ x => wp_throw x))
  rintro p s1 ⟨rfl, e1, e2⟩
  have e1 : s1.mem = s.mem := e1
  have e2 : s1.ffi = s.ffi := e2
  have hf1 : DropOk s1.ffi relName := e2 ▸ hf
  rw [tyA_one]
  have hr := c3 neg (pkW I x y)
  -- the same tables again
  have tabC1 : ∀ {s' : St σ} {w : W}, w ≠ 0 → w.toNat < 2 ^ 31 → (∀ u c', u ≠ 0 → hitW neg hx1 w c' u (decide (u = 1)) = (oneW neg (tyP I A) u || hitW neg hx1 (H neg (pkW I x y)) (pdW C s.mem (H neg (pkW I x y))) u (decide (u = 1)))) →
      T64.PutPost C (prT neg).d (prT neg).p 27 (T64.fset (H neg) (pkW I x y) (lo32 w)) s1.dec s' → SameF s.ffi s'.ffi ∧ (∀ q, ¬ PrOwn q → s'.mem q = s.mem q) ∧ PrRep C s'.mem I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) :=
    fun w0 w31 hw ⟨p1, p2, p3⟩ => tabC w0 w31 hw ⟨by have p1 : SameF s1.ffi _ := p1; rw [e2] at p1; exact p1, p2, fun a ha => (p3 a ha).trans (congrFun e1 a)⟩
  have put1 : ∀ {w : W} {k : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ s', T64.PutPost C (prT neg).d (prT neg).p 27 (T64.fset (H neg) (pkW I x y) (lo32 w)) s1.dec s' → wp (k 0) Q X s') → (∀ r, k r = k 0) →
      wp ((Nm.l_tab_put C (prT neg).d (pkW I x y) w).call k PM.throw) Q X s1 := fun {w k Q} g gk =>
    wp_call ((T64.tab_put_wp (X := X) (s := s1.dec) (v := w) hX (layPr hD neg) (by show T64.Map64 C s1.mem _ _ _ _; rw [e1]; exact m1 neg) hkn hf1).imp (fun r s' q => by rw [gk r]; exact g s' q) fun _ _ _ x => wp_throw x)
  -- nothing is written
  have same : (∀ u, u ≠ 0 → hitW neg hx1 (H neg (pkW I x y)) (pdW C s.mem (H neg (pkW I x y))) u (decide (u = 1)) = (oneW neg (tyP I A) u || hitW neg hx1 (H neg (pkW I x y)) (pdW C s.mem (H neg (pkW I x y))) u (decide (u = 1)))) →
      SameF s.ffi s1.ffi ∧ (∀ q, ¬ PrOwn q → s1.mem q = s.mem q) ∧ PrRep C s1.mem I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) := fun hw => by
    rw [e1, e2]
    exact ⟨.refl _, fun _ _ => rfl, PrRep.upd h hx hy hA hR.ok c1 c3 c4 m1 m2 m3 d1 d2 (Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun u hu _ => hw u hu) (fun q => ⟨(hr q).1, (hr q).2, fun n k g1 g2 g3 => g1 (c4 _ _ _ _ g2 q g3)⟩) c5⟩
  by_cases p0 : H neg (pkW I x y) = 0
  · -- the first type
    refine wp_popS (wp_seqS (wp_ite (fun _ => wp_seqS (put1 (fun s' g => wp_pure (wp_pure (tabC1 tne t31 (fun u c' hu => ?_) g))) fun _ => rfl)) fun q => absurd p0 q))
    rw [p0]; unfold hitW oneW; rw [ite_eq_right tne, ite_eq_left tsh, ite_eq_left rfl, Bool.or_false]
  -- the word that decides
  have psep : ∀ {q : W}, T64.Own nPX.d nPX.p 26 q → ¬ (150323855360 ≤ q.toNat ∧ q.toNat < 151397597184) ∧ q ≠ PDN := fun {q} hq => by
    have e5 : nPX.d.toNat = 68719481728 := rfl
    have e6 : nPX.p.toNat = 216629510144 := rfl
    have e7 : PDN.toNat = 68719477832 := rfl
    unfold T64.Own at hq
    exact ⟨by omega, fun c => by subst c; omega⟩
  have pdnA : ¬ (150323855360 ≤ PDN.toNat ∧ PDN.toNat < 151397597184) := by decide
  generalize hc0 : pdW C s.mem (H neg (pkW I x y)) = c0 at *
  generalize hp : H neg (pkW I x y) = p at *
  refine wp_popS (wp_seqS (wp_ite (fun q => absurd q p0) fun _ => wp_pure (wp_popS (wp_seqM (fun vs s2 => s1 = s2 ∧ vs = [cellW p c0, if p >>> (31 : Nat) = 0 then 0 else p &&& 2147483647, p, tyP I A, (prT neg).d, if neg then 1 else 0, pkW I x y, tyA I A]) ?_ ?_))))
  · refine wp_ite (fun q => wp_pure ⟨rfl, by have q : p >>> (31 : Nat) = 0 := q; unfold cellW; rw [ite_eq_left q, ite_eq_left q]; rfl⟩) fun q => ?_
    have q : p >>> (31 : Nat) ≠ 0 := q
    obtain ⟨g1, g2, g3, g4⟩ := hcell (p := p) (by have := hr q; omega)
    refine wp_ev (a := c0) (by show ld32 C s1.mem (pdA (p &&& 2147483647)) = _; rw [← hc0, e1]; unfold pdW; rw [ld32_eq C s.mem g3, ite_eq_left g4]; rfl) (wp_pure ⟨rfl, by unfold cellW; rw [ite_eq_right q, ite_eq_right q]; rfl⟩)
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ite (fun q => wp_pure (same fun u _ => hitW_same p0 q)) fun hct => ?_
  -- the cell of the pair is written
  have cellC : ∀ {w : W}, p >>> (31 : Nat) ≠ 0 → w.toNat < 2 ^ 31 → (∀ u, u ≠ 0 → hitW neg hx1 p w u (decide (u = 1)) = (oneW neg (tyP I A) u || hitW neg hx1 p c0 u (decide (u = 1)))) →
      ∃ m', st32 C s1.mem (pdA (p &&& 2147483647)) w = some m' ∧ SameF s.ffi s1.ffi ∧ (∀ q, ¬ PrOwn q → m' q = s.mem q) ∧ PrRep C m' I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) := by
    intro w q w31 hw
    obtain ⟨r1, r2⟩ := hr q
    obtain ⟨g1, g2, g3, g4⟩ := hcell (p := p) (by omega)
    obtain ⟨m', k1, k2, k3, k4⟩ := st32_frame (C := C) (m := s1.mem) w g3 g4
    rw [e1] at k3 k4
    refine ⟨m', k1, e2 ▸ .refl _, fun a ha => k4 a fun c => ha (.inr (.inr (.inr (.inl (c ▸ ⟨g1, g2⟩))))), ?_⟩
    refine PrRep.upd h hx hy hA hR.ok c1 c3 c4 (fun n => (m1 n).frame (layPr hD n) fun a ha => k4 a fun c => (prSep (n' := n) ha).2.2.1 (c ▸ ⟨g1, g2⟩)) (m2.frame (layPX hD) fun a ha => k4 a fun c => (psep ha).1 (c ▸ ⟨g1, g2⟩))
      (by unfold ld64 at m3 ⊢; rw [k4 PDN fun c => pdnA (c ▸ ⟨g1, g2⟩)]; exact m3) d1 d2 (Nat.le_refl _) (fun _ _ _ => rfl) (fun n k g g' => ⟨?_, fun _ _ => rfl⟩) (fun u hu _ => ?_) (fun q => ⟨by rw [hp]; exact r1, by rw [hp]; exact r2, fun n k g1 g2 g3 => g1 (c4 _ _ _ _ g2 q g3)⟩) c5
    · have i1 := (c3 n k g').2
      have n1 := pdA_nat (q := H n k &&& 2147483647) (by omega); have n2 := pdA_nat (q := p &&& 2147483647) (by omega)
      unfold pdW; rw [k3 _ (by omega) fun c => ?_]
      have c := congrArg BitVec.toNat c
      exact g (c4 _ _ neg (pkW I x y) g' (by rw [hp]; exact q) (by rw [hp]; exact BitVec.eq_of_toNat_eq (by omega)))
    · rw [hp, hc0]
      have : pdW C m' p = w := by unfold pdW; rw [k2, lo32_small (by omega)]; rfl
      rw [this]; exact hw u hu
  have pne : p >>> (31 : Nat) = 0 → (if p >>> (31 : Nat) = 0 then (0 : W) else p &&& 2147483647) = 0 := fun q => ite_eq_left q
  have pli : p >>> (31 : Nat) ≠ 0 → (if p >>> (31 : Nat) = 0 then (0 : W) else p &&& 2147483647) = p &&& 2147483647 := fun q => ite_eq_right q
  have qz : (if p >>> (31 : Nat) = 0 then (0 : W) else p &&& 2147483647) = 0 → p >>> (31 : Nat) = 0 := fun q => Decidable.byContradiction fun g => by
    rw [pli g] at q; have := (hr g).1; rw [q, show (0 : W).toNat = 0 from rfl] at this; omega
  -- the word or the cell is replaced
  have repl : ∀ {w : W} {k : List W → PM σ SR}, w ≠ 0 → w.toNat < 2 ^ 31 → (p >>> (31 : Nat) = 0 → ∀ u c', u ≠ 0 → hitW neg hx1 w c' u (decide (u = 1)) = (oneW neg (tyP I A) u || hitW neg hx1 p c0 u (decide (u = 1)))) →
      (p >>> (31 : Nat) ≠ 0 → ∀ u, u ≠ 0 → hitW neg hx1 p w u (decide (u = 1)) = (oneW neg (tyP I A) u || hitW neg hx1 p c0 u (decide (u = 1)))) → ∀ (l : List W) {M : List W → St σ → Prop},
      wp (((if (if p >>> (31 : Nat) = 0 then (0 : W) else p &&& 2147483647) = 0 then (Nm.l_tab_put C (prT neg).d (pkW I x y) w).call (fun _ => PM.pure (SR.norm l)) PM.throw
        else PM.upd (fun z => st32 C z (150323855360 + (if p >>> (31 : Nat) = 0 then (0 : W) else p &&& 2147483647) <<< (2 : Nat)) w) (PM.pure (SR.norm l))).seqS fun _ => PM.pure (SR.retv 0)))
        (midQ M (popQ (fun vs => vs.tail.tail) (popQ List.tail (retQ fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ PrOwn q → s'.mem q = s.mem q) ∧ PrRep C s'.mem I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs))))) X s1 := by
    intro w _ w0 w31 g1 g2 l M
    refine wp_seqS (wp_ite (fun q => ?_) fun q => ?_)
    · refine put1 (k := fun _ => PM.pure (SR.norm l)) (fun s' g => ?_) fun _ => rfl
      exact wp_pure (wp_pure (tabC1 w0 w31 (g1 (qz q)) g))
    · have q' : p >>> (31 : Nat) ≠ 0 := fun c => q (pne c)
      obtain ⟨m', k1, k2, k3, k4⟩ := cellC q' w31 (g2 q')
      refine wp_upd (m := m') ?_ (wp_pure (wp_pure ⟨k2, k3, k4⟩))
      rw [pli q']; exact k1
  have one31 : (1 : W).toNat < 2 ^ 31 := by decide
  refine wp_seqI (fun vs s2 => s1 = s2 ∧ vs = [cellW p c0, if p >>> (31 : Nat) = 0 then 0 else p &&& 2147483647, p, tyP I A, (prT neg).d, if neg then 1 else 0, pkW I x y, tyA I A] ∧ cellW p c0 ≠ 1 ∧ (tyP I A ≠ 1 ∨ neg = true)) ?_ ?_
  · cases neg
    · refine wp_ite (fun _ => ?_) fun e => absurd rfl e
      refine wp_ite (fun q => wp_pure (same fun u _ => by rw [hitW_posAll p0 q, Bool.or_true])) fun hc1 => ?_
      refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, hc1, .inl fun c => q (h0.mpr c)⟩
      have q : tyP I A = 1 := h0.mp q
      have ho : ∀ u, oneW false (tyP I A) u = true := fun u => by unfold oneW; rw [q]; rfl
      exact repl (k := fun _ => PM.pure (SR.retv 0)) (by decide) one31 (fun _ u c' _ => by rw [ho, Bool.true_or]; exact hitW_posOne) (fun g u _ => by rw [ho, Bool.true_or]; exact hitW_posAll p0 (by unfold cellW; exact ite_eq_right g)) _
    · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => ?_
      refine wp_ite (fun q => wp_pure (same fun u _ => by have q : tyP I A = 1 := h0.mp q; rw [q]; exact hitW_negNone p0)) fun ht0 => ?_
      refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, q, .inr rfl⟩
      exact repl (k := fun _ => PM.pure (SR.retv 0)) tne t31 (fun g u c' _ => (hitW_negRepl p0 q tne tsh).1 g c') (fun g u _ => (hitW_negRepl p0 q tne tsh).2 g) _
  rintro _ _ ⟨rfl, rfl, hc1, ht1⟩
  -- the pair has a cell; the type goes to `T_PX`
  refine wp_seqM (fun vs s3 => ∃ (p3 q3 : W) (d3 : Nat) (H3 : Bool → W → W), vs = [cellW p c0, q3, p, tyP I A, (prT neg).d, if neg then 1 else 0, pkW I x y, tyA I A] ∧ SameF s.ffi s3.ffi ∧ (∀ q, ¬ PrOwn q → s3.mem q = s.mem q) ∧
    (∀ n, T64.Map64 C s3.mem (prT n).d (prT n).p 27 (H3 n)) ∧ T64.Map64 C s3.mem nPX.d nPX.p 26 hx1 ∧ ld64 C s3.mem PDN = some (nw d3) ∧ 1 ≤ d3 ∧ d3 ≤ 268435456 ∧ d ≤ d3 ∧
    (∀ n k, ¬ (n = neg ∧ k = pkW I x y) → H3 n k = H n k) ∧ (∀ n k, ¬ (n = neg ∧ k = pkW I x y) → H n k >>> (31 : Nat) ≠ 0 → pdW C s3.mem (H n k) = pdW C s.mem (H n k)) ∧
    H3 neg (pkW I x y) = p3 ∧ p3 ≠ 0 ∧ p3 >>> (31 : Nat) ≠ 0 ∧ q3 = p3 &&& 2147483647 ∧ 1 ≤ q3.toNat ∧ q3.toNat < d3 ∧ pdW C s3.mem p3 = cellW p c0 ∧
    (∀ n k, ¬ (n = neg ∧ k = pkW I x y) → H n k >>> (31 : Nat) ≠ 0 → H n k &&& 2147483647 ≠ q3) ∧
    ∀ u : W, u.toNat < 2 ^ 31 → hitW neg hx1 p3 (cellW p c0) u (decide (u = 1)) = hitW neg hx1 p c0 u (decide (u = 1))) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q' : p >>> (31 : Nat) = 0 := qz q
      have p31 := single_lt q'
      have ec : cellW p c0 = p := by unfold cellW; exact ite_eq_left q'
      have hpdn : C.dom PDN = true := hD.reg.glob PDN (by decide) (by decide) (by decide)
      refine wp_ev (a := nw d) (by show ld64 C s1.mem PDN = _; rw [e1]; exact m3) (wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun g => ?_)
      have g : ¬ (268435456 : W) ≤ nw d := g
      have d3' : d < 268435456 := by
        have e : (nw d).toNat = d := by unfold nw; rw [BitVec.toNat_ofNat]; omega
        rw [BitVec.le_def, e, show (268435456 : W).toNat = 268435456 from rfl] at g; omega
      obtain ⟨l1, l2, l3, l4⟩ := listW d3'
      have es : nw d + 1 = nw (d + 1) := by unfold nw; rw [BitVec.ofNat_add]; rfl
      refine wp_upd (m := upd1 s1.mem PDN (nw (d + 1))) (by show st64 C s1.mem PDN (nw d + 1) = _; rw [st64_upd1, ite_eq_left hpdn, es]) ?_
      obtain ⟨i1, i2, i3, i4⟩ := hcell (p := nw d ||| 2147483648) (by rw [l2]; omega)
      rw [l2] at i1 i2 i3 i4
      obtain ⟨m5, k1, k2, k3, k4⟩ := st32_frame (C := C) (m := upd1 s1.mem PDN (nw (d + 1))) p i3 i4
      refine wp_upd (m := m5) (by show st32 C _ (pdA (nw d)) (cellW p c0) = _; rw [ec]; exact k1) ?_
      have o5 : ∀ a, a ≠ PDN → ¬ (150323855360 ≤ a.toNat ∧ a.toNat < 151397597184) → m5 a = s.mem a := fun a a1 a2 => by
        rw [k4 a fun c => a2 (c ▸ ⟨i1, i2⟩), upd1_ne _ _ a1, e1]
      have n1 : ∀ n, T64.Map64 C m5 (prT n).d (prT n).p 27 (H n) := fun n => (m1 n).frame (layPr hD n) fun a ha => o5 a (prSep (n' := n) ha).2.2.2 (prSep (n' := n) ha).2.2.1
      have n2 : T64.Map64 C m5 nPX.d nPX.p 26 hx1 := m2.frame (layPX hD) fun a ha => o5 a (psep ha).2 (psep ha).1
      have n3 : ld64 C m5 PDN = some (nw (d + 1)) := by unfold ld64; rw [ite_eq_left hpdn, k4 PDN fun c => pdnA (c ▸ ⟨i1, i2⟩), upd1_self]
      refine wp_call ((T64.tab_put_wp (X := X) (s := St.dec { s1 with mem := m5 }) (d := (prT neg).d) (p := (prT neg).p) (cap := 27) (f := H neg) (k := pkW I x y) (v := nw d ||| 2147483648) hX (layPr hD neg) (n1 neg) hkn hf1).imp ?_ fun _ _ _ x => wp_throw x)
      rintro r s4 ⟨p1, p2, p3⟩
      rw [l3] at p2
      obtain ⟨g1, g2, g3, g4⟩ := prMaps hD n1 n2 n3 p2 p3
      refine wp_pure ⟨nw d ||| 2147483648, nw d, d + 1, putH neg (pkW I x y) (nw d ||| 2147483648) H, rfl, by have p1 : SameF s1.ffi _ := p1; rw [e2] at p1; exact p1, fun a ha => ?_, g1, g2, g3, by omega, by omega, by omega, fun n k => putH_ne,
        fun n k g g' => ?_, putH_self, fun c => l1 (by rw [c]; rfl), l1, l2.symm, by omega, by omega, ?_, fun n k g g' c => ?_, fun u u31 => ?_⟩
      · exact (p3 a (hown a ha)).trans (o5 a (fun c => ha (.inr (.inr (.inr (.inr c))))) fun c => ha (.inr (.inr (.inr (.inl c)))))
      · have j := (c3 n k g').2
        have j1 := pdA_nat (q := H n k &&& 2147483647) (by omega); have j2 := pdA_nat (q := nw d) (by omega)
        rw [pdW_congr g4 (by omega)]
        unfold pdW
        rw [k3 _ (by omega) fun c => by have c := congrArg BitVec.toNat c; omega]
        have a8 := align8_toNat (pdA (H n k &&& 2147483647))
        have hne : align8 (pdA (H n k &&& 2147483647)) ≠ PDN := fun c => by
          have c := congrArg BitVec.toNat c
          rw [show PDN.toNat = 68719477832 from rfl] at c; omega
        rw [ld32_congr (m := s.mem) (by omega) (by rw [upd1_ne _ _ hne, e1])]
      · rw [pdW_congr g4 (by rw [l2]; omega), ec]
        unfold pdW; rw [l2, k2, lo32_small (by omega)]; rfl
      · have j := (c3 n k g').2; rw [c] at j; omega
      · rw [ec]
        refine hitW_cell p0 q' (fun c => l1 (by rw [c]; rfl)) l1 ?_ (ec ▸ (Decidable.em (neg = true)).elim .inr fun _ => .inl (ec ▸ hc1))
        rw [l2]; exact Decidable.byContradiction fun c => by have := c5 (nw d) u (by omega) (by omega) c; omega
    · have q' : p >>> (31 : Nat) ≠ 0 := fun c => q (pne c)
      have ec : cellW p c0 = c0 := by unfold cellW; exact ite_eq_right q'
      rw [pli q']
      exact wp_pure ⟨p, _, d, H, rfl, e2 ▸ .refl _, fun _ _ => by rw [e1], fun n => by rw [e1]; exact m1 n, by rw [e1]; exact m2, by rw [e1]; exact m3, d1, d2, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ _ => by rw [e1], hp, p0, q', rfl, (hr q').1, (hr q').2,
        by rw [e1, hc0, ec], fun n k g g' c => g (c4 _ _ neg (pkW I x y) g' (by rw [hp]; exact q') (by rw [hp]; exact c)), fun u _ => by rw [ec]⟩
  rintro _ s3 ⟨p3, q3, d3, H3, rfl, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19⟩
  have hq32 : q3.toNat < 2 ^ 32 := by omega
  have kne : pair q3 (tyP I A) ≠ 0 := fun q => by
    have q := congrArg BitVec.toNat q
    rw [pair_toNat hq32 (by omega), show (0 : W).toNat = 0 from rfl] at q; omega
  refine wp_seqS (wp_call ((T64.tab_put_wp (X := X) (s := s3.dec) (d := nPX.d) (p := nPX.p) (cap := 26) (f := hx1) (k := pair q3 (tyP I A)) (v := 1) hX (layPX hD) f4 kne (DropOk.same hf f1)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro r s4 ⟨p1, p2, p3'⟩
  have p1 : SameF s3.ffi s4.ffi := p1
  have p3 : ∀ a, ¬ T64.Own nPX.d nPX.p 26 a → s4.mem a = s3.mem a := p3'
  have g4 : ∀ a : W, 150323855360 ≤ a.toNat → a.toNat < 151397597184 → s4.mem a = s3.mem a := fun a a1 a2 => p3 a fun c => (psep c).1 ⟨a1, a2⟩
  have fsx : ∀ q t : W, q.toNat < 2 ^ 32 → t.toNat < 2 ^ 32 → ¬ (q = q3 ∧ t = tyP I A) → T64.fset hx1 (pair q3 (tyP I A)) (lo32 1) (pair q t) = hx1 (pair q t) := fun q t q1 q2 q3' => by
    unfold T64.fset; exact ite_eq_right fun c => q3' (pair_inj q1 q2 hq32 (by omega) c)
  refine wp_pure (wp_pure ⟨f1.trans p1, fun a ha => (p3 a fun c => ha (.inr (.inr (.inl c)))).trans (f2 a ha), ?_⟩)
  refine PrRep.upd h hx hy hA hR.ok c1 c3 c4 (fun n => (f3 n).frame (layPr hD n) fun a ha => p3 a (prSep (n' := n) ha).2.1) p2 (by unfold ld64 at f5 ⊢; rw [p3 PDN fun c => (psep c).2 rfl]; exact f5) f6 f7 f8 f9
    (fun n k g g' => ⟨?_, fun t t3 => ?_⟩) (fun u hu u31 => ?_) (fun q => ?_) fun q t q1 q2 g => ?_
  · have j := (c3 n k g').2
    rw [pdW_congr g4 (by omega)]; exact f10 n k g g'
  · have j := (c3 n k g').2
    exact fsx _ _ (by omega) (by omega) fun c => f18 n k g g' c.1
  · rw [f11, hp, hc0, pdW_congr g4 (by rw [← f14]; omega), f17, ← f19 u u31]
    refine hitW_more f12 f13 hc1 ht1 ?_
    rw [← f14]
    by_cases c : u = tyP I A
    · subst c; unfold T64.fset; rw [ite_eq_left rfl]; exact ⟨fun _ => .inl rfl, fun _ => by decide⟩
    · rw [fsx q3 u hq32 (by omega) fun g => c g.2]; exact ⟨.inr, fun g => g.resolve_left c⟩
  · rw [f11] at q ⊢; rw [← f14]; exact ⟨f15, f16, f18⟩
  · by_cases c : q = q3 ∧ t = tyP I A
    · rw [c.1]; exact f16
    · rw [fsx q t q1 q2 c] at g; have := c5 q t q1 q2 g; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pair_store_wp
