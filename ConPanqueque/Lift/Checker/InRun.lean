import ConPanqueque.Lift.Checker.PreIn
import ConPanqueque.Lift.Checker.HdJs

/-!
# the input is read

**`PreE.run`**: the input's first line is its header (`HdOk`), read as con-leche reads it; the rest is read as con-leche reads it.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

theorem bodyL_cut {ln l' : List UInt8} (h : (10 : UInt8) ∉ ln) : ((ln ++ 10 :: l').dropWhile (· != 10)).tail = l' := by
  induction ln with
  | nil => rfl
  | cons c ln ih =>
    have hc : (c != 10) = true := by
      rw [bne_iff_ne]; rintro rfl; exact h (.head _)
    rw [List.cons_append, List.dropWhile_cons, hc]
    exact ih fun x => h (.tail _ x)

theorem take_cut {ln l' : List UInt8} (h : (10 : UInt8) ∉ ln) : (ln ++ 10 :: l').takeWhile (· != 10) = ln := by
  induction ln with
  | nil => rfl
  | cons c ln ih =>
    have hc : (c != 10) = true := by
      rw [bne_iff_ne]; rintro rfl; exact h (.head _)
    rw [List.cons_append, List.takeWhile_cons, hc]
    exact congrArg (c :: ·) (ih fun x => h (.tail _ x))

/-- **The header's line in the text**: `T` at the place 0, and the end of the text or of the line after it. -/
theorem hd_text {B : Nat → Nat} {l T : List UInt8} {e : Nat} (ht : Ats B 0 l) (hz : B l.length = 0) (hT : At B T e) (hr : lineRecord T = some .header) (h : e = l.length ∨ B e = 10) :
    HdOk l ∧ ∃ k, (k = e ∧ e = l.length ∨ k = e + 1 ∧ B e = 10) ∧ k ≤ l.length ∧ bodyL l = l.drop k := by
  have hn : (10 : UInt8) ∉ T := fun c => (hT.ok _ c).2 rfl
  have le := hT.le_z hz
  have hTl := hT.len
  have tk : l.take e = T := by
    refine List.ext_getElem (by rw [List.length_take]; omega) fun i h1 h2 => ?_
    rw [List.getElem_take]
    have a1 := ht i (by omega)
    have a2 := hT.ats i h2
    exact UInt8.toNat_inj.1 (a1.symm.trans a2)
  by_cases c : e = l.length
  · have : l = T := by rw [← tk, c, List.take_length]
    have hw : l.takeWhile (· != 10) = l := by
      have := List.takeWhile_append_of_pos (l₂ := []) (l₁ := l) (p := (· != (10 : UInt8))) fun x hx => by rw [bne_iff_ne]; rintro rfl; exact hn (this ▸ hx)
      simpa using this
    have hd : l.dropWhile (· != 10) = [] := by
      have := List.dropWhile_append_of_pos (l₂ := []) (l₁ := l) (p := (· != (10 : UInt8))) fun x hx => by rw [bne_iff_ne]; rintro rfl; exact hn (this ▸ hx)
      simpa using this
    refine ⟨.inr (by rw [hw, this]; exact hr), e, .inl ⟨rfl, c⟩, by omega, ?_⟩
    unfold bodyL; rw [hd, c, List.drop_length]; rfl
  · have b := h.resolve_left c
    have hlt : e < l.length := by omega
    have e10 : l[e] = 10 := by
      have := ht e hlt
      rw [Nat.zero_add] at this
      exact UInt8.toNat_inj.1 (this.symm.trans b)
    have cut : l = T ++ 10 :: l.drop (e + 1) := by rw [← tk, ← e10, List.getElem_cons_drop, List.take_append_drop]
    refine ⟨.inr ?_, e + 1, .inr ⟨rfl, b⟩, hlt, ?_⟩
    · rw [cut, take_cut hn]; exact hr
    · unfold bodyL
      conv => lhs; rw [cut]
      exact bodyL_cut hn

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S S' : Sm} {s0 s : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {K : W → Expr → Prop} {x0 y0 : Nat} {Q : W → St σ → Prop}

theorem PreV.at {C : Ctx} {m m' : W → W} {f : Nat → Name} {n0 : Nat} {A : Atoms} {B : Nat} (h : PreV C m f n0 K x0 y0 m A B) (hy : y0 ≤ 317827579904) (hx : x0 ≤ 33554416) (o : ∀ q, ¬ HdW q → m' q = m q) : PreV C m' f n0 K x0 y0 m' A B := by
  have hd : ∀ w e, Den C m A B w e → Den C m' A B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => o q fun c => by unfold HdW at c; omega) hd
  refine ⟨fun w e hk => hd _ _ (h.1 w e hk), fun r hr => ?_⟩
  obtain ⟨t, b, t1, t2⟩ := h.2 r hr
  have w32 : ∀ q : W, q.toNat % 4 = 0 → (68719483584 ≤ q.toNat ∧ q.toNat + 8 ≤ 132070244352 ∨ (133143986176 ≤ q.toNat ∧ q.toNat + 8 ≤ 273804165120) ∨ 281320357912 ≤ q.toNat) → ld32 C m' q = ld32 C m q := fun q q4 hq => by
    have := align8_toNat q
    exact ld32_congr q4 (o _ fun c => by unfold HdW at c; omega)
  have r1 := rkrA_nat (r := r) (by omega)
  have r4 : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
  have x1 := rkxoA_nat (r := r) (by omega)
  have x2 := rkxoA_nat (r := r + 1) (by omega)
  obtain ⟨fl, hf⟩ := b.fl
  exact ⟨t, b.move (by omega) hd (fun u hu => w32 _ (by have := nmxA_nat (i := u) (by omega); omega) (by have := nmxA_nat (i := u) (by omega); omega)) ⟨fl, (w32 _ (by omega) (by omega)).trans hf⟩ (o _ fun c => by unfold HdW at c; omega) (w32 _ (by omega) (by omega)) (w32 _ (by omega) (by omega))
    (fun j hj => o _ fun c => by have := pxA_nat (k := j) (by omega); unfold HdW at c; omega) (fun q q1 q2 => o q fun c => by unfold HdW at c; omega), t1, t2⟩

/-- The constants of the input's loop, `m` the memory at its start. -/
def RdC.inp {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (S' : Sm) (K : W → Expr → Prop) (x0 y0 : Nat) (l : List UInt8) (m : W → W) : RdC σ C X :=
  R.next (LineOf l) 5 x0 y0 (PreV C m R.f S'.nn K x0 y0) PreV.keep m 69793218560 ⟨Nat.le_refl _, by decide⟩ S'.nn (Trc (Smre S' 1) l) Trc.step Trc.line

set_option maxRecDepth 8000 in
/-- **The input is read**: all of it but a header, or as much as there was when the process was told to stop. -/
theorem PreE.run (h : PreE R S K s0 s S' slot B P nn ty I fs x0 y0) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {l : List UInt8} (hl : s.mem 68719476736 = nw l.length) (hi : l.length + 1024 ≤ 17179869184) (ht : Ats (Bt s.mem 69793218560) 0 l) (hz : Bt s.mem 69793218560 l.length = 0)
    (hg : Good R.f (Smre S' 1) (bodyL l))
    (hK : ∀ s1 S4 l' st p s' slot B P nn ty I fs NE NL, SameF s.ffi s1.ffi → (∀ q, ¬ HdW q → s1.mem q = s.mem q) → HdOk l → (∃ n, n ≠ 0 ∧ parseLines st l' n = parseLines (stN S'.ix R.f 1) (bodyL l) 1) → (s'.mem 68719484776 = 0 → l' = []) →
      RdI (R.inp S' K x0 y0 (bodyL l) (St.mem s1)) S4 l' st p s' slot B P nn ty I fs NE NL → Q 0 s') : wp (Nm.l_fe_file C 69793218560) Q X s := by
  have hA := R.hA
  have pn : (69793218560 : W).toNat = 69793218560 := rfl
  have hzE := h.z (LineOf (bodyL l)) (stN S'.ix R.f 1) rfl
  obtain ⟨lf, x, e1, e2, e3, e4, e5, e6, e7⟩ := hzE.sv.ex
  have hy : y0 ≤ 317827579904 := by have := hzE.y0; rw [e1, nw64 (by omega)] at this; omega
  have hx : x0 ≤ 33554416 := by have := hzE.x0; rw [e5, nw64 (by omega)] at this; omega
  have fin : s.mem 68719483480 = 69793218560 + nw l.length := by rw [h.fin, hl]
  have hr : RdOk C 69793218560 (l.length + 1024) := RdOk.ofA hA (by decide) (by omega)
  -- the state at the first line that is read as a line
  have start : ∀ (s1 : St σ) (l' : List UInt8) (p' : W), s1.ffi = s.ffi → (∀ q, ¬ HdW q → s1.mem q = s.mem q) → bodyL l = l' → 69793218560 ≤ p'.toNat → p'.toNat + l'.length = 69793218560 + l.length → (∀ k, k ≤ l'.length → Bt s1.mem p' k = Bt s.mem 69793218560 (p'.toNat - 69793218560 + k)) →
      Ats (Bt s1.mem p') 0 l' → RdI (R.inp S' K x0 y0 (bodyL l) s1.mem) (Smre S' 1) l' (stN S'.ix R.f 1) p' s1 slot B { P with fe := s1.mem } nn ty I fs 0 1 := by
    rintro s1 l' p' f1 o rfl p1 p2 b ha
    have ol : ∀ i, i < 134217728 → ld32 C s1.mem (ll1A i) = ld32 C s.mem (ll1A i) := fun i hi => by
      have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
      exact ld32_congr (by omega) (o _ fun c => by unfold HdW at c; omega)
    have ox : ∀ i, i < 2 ^ 30 → ld32 C s1.mem (xiA i) = ld32 C s.mem (xiA i) := fun i hi => by
      have := xiA_nat (i := i) (by omega); have := align8_toNat (xiA i)
      exact ld32_congr (by omega) (o _ fun c => by unfold HdW at c; omega)
    have hT : TxtA s1.mem p' (bodyL l) := ⟨p1, by omega, ha, by rw [b _ (Nat.le_refl _), ← hz]; exact congrArg _ (by omega), (o _ (by unfold HdW; decide)).trans (fin.trans (BitVec.eq_of_toNat_eq (by rw [off_nat (by omega), off_nat (by omega)]; omega))),
      by rw [o _ (by unfold HdW; decide), h.rel]; exact ⟨Nat.le_refl _, p1⟩⟩
    have hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s1.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => o q fun c => by unfold HdW at c; omega) hd
    have hZ : SvZ C (LineOf (bodyL l)) 5 x0 y0 (PreV C s1.mem R.f S'.nn K x0 y0) s1.mem fs.atoms B (stN S'.ix R.f 1) := by
      have cw : ∀ q : W, q.toNat = 68719478368 ∨ q.toNat = 68719478408 ∨ q.toNat = 68719479176 ∨ q.toNat = 68719478376 → s1.mem q = s.mem q := fun q hq => o q fun c => by unfold HdW at c; omega
      have x5 := rkxoA_nat (r := 5) (by omega)
      have a5 := align8_toNat (rkxoA 5)
      refine ⟨⟨(cw _ (.inl rfl)).trans hzE.sv.n, hzE.sv.cap, ?_, lf, x, (cw _ (.inr (.inl rfl))).trans e1, e2, e3, e4, (cw _ (.inr (.inr (.inl rfl)))).trans e5, e6, fun r hr => absurd hr (Nat.not_lt_zero _)⟩,
        by rw [cw _ (.inr (.inr (.inl rfl)))]; exact hzE.x0, by rw [cw _ (.inr (.inl rfl))]; exact hzE.y0, PreV.at hzE.pv hy hx o, by rw [cw _ (.inr (.inr (.inr rfl)))]; exact hzE.nn⟩
      rw [cw _ (.inr (.inr (.inl rfl)))]
      exact (ld32_congr (a := rkxoA 5) (by omega) (o _ fun c => by unfold HdW at c; omega)).trans hzE.sv.bd
    exact h.bs.start (s' := s1) (st' := stN S'.ix R.f 1) (by rw [f1]; exact .refl _) (fun q hq => o q fun c => hq (by unfold HdW at c; unfold StW RkW; omega)) (by decide) (by decide)
      ((o _ (by unfold HdW; decide)).trans h.nie) ((o _ (by unfold HdW; decide)).trans h.nnm) ((o _ (by unfold HdW; decide)).trans h.nlv) (ol 0 (by decide)) ⟨fun i hi => (ox i hi).trans (h.l1.x i hi), fun i i1 i2 => (ol i i2).trans (h.l1.l i i1 i2)⟩ hT (stN_names _ _ _) rfl rfl
      PreV.keep (tlo := 69793218560) ⟨Nat.le_refl _, by decide⟩ (Gd := Trc (Smre S' 1) (bodyL l)) Trc.step Trc.line hZ (by rw [o _ (by unfold HdW; decide), h.rel]; exact Nat.le_refl _) hg ⟨[], .nil _, rfl⟩
  have endK : HdOk l → ∀ s1, SameF s.ffi s1.ffi → (∀ q, ¬ HdW q → s1.mem q = s.mem q) → ∀ S4 l' st p s' n, n ≠ 0 → parseLines st l' n = parseLines (stN S'.ix R.f 1) (bodyL l) 1 → (s'.mem 68719484776 = 0 → l' = []) →
      RdE (R.inp S' K x0 y0 (bodyL l) (St.mem s1)) S4 l' st p s' → Q 0 s' :=
    fun ho s1 f1 o S4 l' st p s' n hn e el ⟨slot, B, P, nn, ty, I, fs, NE, NL, h4⟩ => hK s1 S4 l' st p s' slot B P nn ty I fs NE NL f1 o ho ⟨n, hn, e⟩ el h4
  dsimp only [Nm.l_fe_file, Nm.s_fe_file]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [fin]
  refine wp_ite (fun c => wp_pure ?_) fun c => ?_
  · -- an empty input
    have l0 : l = [] := List.eq_nil_of_length_eq_zero (by have := congrArg BitVec.toNat c; rw [off_nat (by omega), pn] at this; omega)
    subst l0
    have h1 := start s [] _ rfl (fun _ _ => rfl) rfl (Nat.le_refl _) rfl (fun k _ => by rw [pn]; exact congrArg _ (by omega)) ht
    exact endK (.inl rfl) s (.refl _) (fun _ _ => rfl) _ _ _ _ s 1 (by decide) rfl (fun _ => rfl) ⟨_, _, _, _, _, _, _, _, _, h1⟩
  have ln : l.length ≠ 0 := fun c' => c (by rw [c']; rfl)
  rw [Fd_header R.hctx]
  have H : HTx C 69793218560 (l.length + 1024) l.length s.dec := ⟨hr, Nat.le_refl _, by rw [pn]; omega, by omega, hz⟩
  refine wp_retS (wp_call ((H.header R.hctx hA hE).imp (fun w s1 ⟨⟨f1, o⟩, T, e, e8', r1, aT, r2⟩ => ?_) fun _ _ _ x => wp_throw x))
  have f1 : s1.ffi = s.ffi := f1
  have o : ∀ q, ¬ HdW q → s1.mem q = s.mem q := o
  have aT : At (Bt s.mem 69793218560) T e := aT
  have le := aT.le_z hz
  have r2 : w = 69793218560 + nw e ∧ e = l.length ∨ w = 69793218560 + nw (e + 1) ∧ Bt s.mem 69793218560 e = 10 := r2.imp_left fun ⟨a, b⟩ => ⟨a, by
    have b : s.mem 68719483480 = 69793218560 + nw e := b
    rw [fin] at b
    have := congrArg BitVec.toNat b
    rw [off_nat (by omega), off_nat (by omega)] at this; omega⟩
  obtain ⟨ho, k, k1, k2, hb⟩ := hd_text ht hz aT r1 (r2.imp And.right And.right)
  have e8 : 0 < e := by omega
  have hw : w = 69793218560 + nw k := by
    rcases k1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases r2 with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [c1, a]
    · rw [b, hz] at c2; exact absurd c2 (by decide)
    · rw [c2, hz] at b; exact absurd b (by decide)
    · rw [c1, a]
  have k0 : 0 < k := by omega
  subst hw
  have ep : (69793218560 + nw k : W).toNat = 69793218560 + k := off_nat (by omega)
  have ll : (l.drop k).length = l.length - k := List.length_drop
  have bb : ∀ j, j ≤ (l.drop k).length → Bt s1.mem (69793218560 + nw k) j = Bt s.mem 69793218560 (k + j) := fun j hj => by
    unfold Bt
    rw [Txt.nw_add]
    have e1 := off_nat (p := 69793218560) (k := k + j) (by omega)
    have a8 := align8_toNat (69793218560 + nw (k + j))
    unfold byt; rw [o _ fun c => by unfold HdW at c; omega]
  have h1 := start s1 (l.drop k) (69793218560 + nw k) f1 o hb (by omega) (by omega) (fun j hj => by rw [bb j hj]; exact congrArg _ (by omega)) fun i hi => by
    have hi : i < (l.drop k).length := hi
    have := ht (k + i) (by omega)
    rw [Nat.zero_add] at this ⊢
    rw [bb i (by omega), this, List.getElem_drop]
  refine wp_popS ?_
  rw [Fd_fe_run R.hctx]
  refine wp_call (wp.imp (Q := Q) ?_ (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  dsimp only [Nm.l_fe_run, Nm.s_fe_run]
  refine wp_retS (wp_call (wp.imp (Q := Q) ?_ (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))
  show wp (Nd.goLine C (69793218560 + nw k)) Q X s1.dec.dec
  refine rd_all (out := parseLines (stN S'.ix R.f 1) (bodyL l) 1) (indOk (hE 14)) (endK ho s1 (by rw [f1]; exact .refl _) o) (n := 1) (by decide) (fun c => ?_) (by rw [hb]) ⟨_, _, _, _, _, _, _, _, _, h1.at (s0 := s1.dec.dec) rfl rfl⟩
  have := congrArg BitVec.toNat c
  rw [ep] at this; omega
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.PreE.run
