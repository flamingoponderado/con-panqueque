import ConPanqueque.Lift.Trial.PreIn

/-!
# Trial: the input is read

**`PreE.run`**: the input's first line may be its header, which is passed over; the rest is read as con-leche reads it.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The first bytes of a header. -/
def hdB : List UInt8 := [123, 34, 109, 101, 116, 97, 34, 58]

/-- The text without its header, if the first line is one. -/
def bodyL (l : List UInt8) : List UInt8 := if l.take 8 = hdB then (l.dropWhile (· != 10)).tail else l

theorem bodyL_cut {ln l' : List UInt8} (h : (10 : UInt8) ∉ ln) : ((ln ++ 10 :: l').dropWhile (· != 10)).tail = l' := by
  induction ln with
  | nil => rfl
  | cons c ln ih =>
    have hc : (c != 10) = true := by
      rw [bne_iff_ne]; rintro rfl; exact h (.head _)
    rw [List.cons_append, List.dropWhile_cons, hc]
    exact ih fun x => h (.tail _ x)

/-- The first eight bytes, as a word, are a header's. -/
theorem hd_take {m : W → W} {p : W} {l : List UInt8} (ht : Ats (Bt m p) 0 l) (hz : Bt m p l.length = 0) (hw : W8 (Bt m p) 0 = 4189017755953734267) : 8 ≤ l.length ∧ l.take 8 = hdB := by
  have hB := Bt_lt m p
  have b : ∀ k, k < 8 → Bt m p k = 4189017755953734267 / 256 ^ k % 256 := fun k hk => by rw [← hw, W8_byte hB 0 hk, Nat.zero_add]
  have n0 : ∀ k, k < 8 → 4189017755953734267 / 256 ^ k % 256 ≠ 0 := by decide
  have hl : 8 ≤ l.length := Nat.le_of_not_lt fun c => n0 _ c ((b _ c).symm.trans hz)
  refine ⟨hl, List.ext_getElem (by rw [List.length_take]; show min 8 l.length = 8; omega) fun i h1 h2 => ?_⟩
  have i8 : i < 8 := h2
  rw [List.getElem_take]
  have e := (ht i (by omega)).symm.trans ((congrArg (Bt m p) (Nat.zero_add i)).trans (b i i8))
  refine UInt8.toNat_inj.1 (e.trans ?_)
  have : ∀ i (h : i < 8), 4189017755953734267 / 256 ^ i % 256 = (hdB[i]'h).toNat := by decide
  exact this i i8

theorem hd_not {m : W → W} {p : W} {l : List UInt8} (ht : Ats (Bt m p) 0 l) (hw : W8 (Bt m p) 0 ≠ 4189017755953734267) : l.take 8 ≠ hdB := fun c => by
  have hl : 8 ≤ l.length := by have := congrArg List.length c; rw [List.length_take] at this; show 8 ≤ _; have : min 8 l.length = 8 := this; omega
  have g : ∀ i (h : i < 8), Bt m p i = (hdB[i]'h).toNat := fun i hi => by
    have e := ht i (by omega)
    rw [Nat.zero_add] at e
    have : l[i]'(by omega) = hdB[i]'hi := by
      have := List.getElem_take (xs := l) (i := i) (j := 8) (h := by rw [List.length_take]; omega)
      rw [← this]; exact List.getElem_of_eq c _
    rw [e, this]
  apply hw
  unfold W8
  rw [show Bt m p 0 = 123 from g 0 (by decide), show Bt m p (0 + 1) = 34 from g 1 (by decide), show Bt m p (0 + 2) = 109 from g 2 (by decide), show Bt m p (0 + 3) = 101 from g 3 (by decide), show Bt m p (0 + 4) = 116 from g 4 (by decide),
    show Bt m p (0 + 5) = 97 from g 5 (by decide), show Bt m p (0 + 6) = 34 from g 6 (by decide), show Bt m p (0 + 7) = 58 from g 7 (by decide)]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {Q : W → St σ → Prop}

/-- What the header's line changes. -/
def HdW (q : W) : Prop := q.toNat = 68719483496 ∨ q.toNat = 68719483568

set_option maxRecDepth 8000 in
/-- **A header is passed over.** -/
theorem hd_record {l : List UInt8} (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hi : l.length + 1024 ≤ 17179869184) (ht : Ats (Bt s.mem 69793218560) 0 l) (hz : Bt s.mem 69793218560 l.length = 0) (hw : W8 (Bt s.mem 69793218560) 0 = 4189017755953734267)
    (he : s.mem 68719483480 = 69793218560 + nw l.length)
    (hK : ∀ s' ln l', s'.ffi = s.ffi → (∀ q, ¬ HdW q → s'.mem q = s.mem q) → l = ln ++ 10 :: l' → (10 : UInt8) ∉ ln → Q (69793218560 + nw (ln.length + 1)) s') : wp (Nm.l_fe_record C 69793218560) Q X s := by
  have pn : (69793218560 : W).toNat = 69793218560 := rfl
  dsimp only [Nm.l_fe_record, Nm.s_fe_record]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gen (P := fun s1 => s1.mem = upd1 s.mem 68719483496 69793218560 ∧ s1.ffi = s.ffi) ⟨rfl, rfl⟩ fun s1 h1 => ?_
  obtain ⟨m1, f1⟩ := h1
  have b : ∀ k, k ≤ l.length + 8 → Bt s1.mem 69793218560 k = Bt s.mem 69793218560 k := fun k hk => by
    have e := off_nat (p := 69793218560) (k := k) (by omega)
    have a8 := align8_toNat (69793218560 + nw k)
    unfold Bt byt; rw [m1, upd1_ne _ _ (ne_of_toNat (by rw [show (68719483496 : W).toNat = 68719483496 from rfl]; omega))]
  have hr : RdOk C 69793218560 (l.length + 16) := RdOk.ofA hA (by decide) (by omega)
  have q0 : (69793218560 : W) = 69793218560 + nw 0 := (BitVec.add_zero _).symm
  have w8 := hr.win (m := s1.mem) q0 0 8 rfl rfl (by omega)
  rw [show W8 (Bt s1.mem 69793218560) (0 + 0) = 4189017755953734267 from (W8_congr fun k hk => b _ (by omega)).trans hw] at w8
  refine wp_ev (hr.w0 q0 (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg1 69793218560) c)
  refine wp_ev (hr.w q0 8 rfl rfl (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg2 69793218560) c)
  refine wp_retS (wp_seqS (wp_ite (fun _ => ?_) fun c => absurd (BitVec.eq_of_toNat_eq (w8.trans rfl)) c))
  refine wp_ite (fun c => absurd rfl c) fun _ => ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS ?_)
  have ends : s1.mem 68719483480 = 69793218560 + nw l.length := (by rw [m1, upd1_ne _ _ (by decide)]; exact he : s1.mem 68719483480 = _)
  rw [ends]
  refine wp_seqI (fun vs s2 => ∃ k x, vs = (69793218560 + nw k) :: x ∧ k < l.length ∧ (∀ j, j < k → Bt s1.mem 69793218560 j ≠ 10) ∧ Bt s1.mem 69793218560 k = 10 ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi) ?_ ?_
  · refine wp_while (fun vs s2 => ∃ k x, vs = [69793218560 + nw k, 69793218560 + nw l.length, x, 69793218560] ∧ k < l.length ∧ (∀ j, j < k → Bt s1.mem 69793218560 j ≠ 10) ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi) ?_
      ⟨0, _, by rw [show (69793218560 : W) + nw 0 = 69793218560 from BitVec.add_zero _], ?_, fun j hj => absurd hj (Nat.not_lt_zero _), rfl, rfl⟩
    · rintro _ s2 ⟨k, x', rfl, k1, k2, e1, e2⟩
      have hb := hr.b (m := s2.mem) (q := 69793218560 + nw k) (d := k) rfl (by omega)
      have hB := Bt_lt s1.mem 69793218560 k
      rw [e1] at hb
      have cd : ∀ v : W, v = nw (Bt s1.mem 69793218560 k) → (v ≠ 10 ↔ Bt s1.mem 69793218560 k ≠ 10) := fun v hv => by
        rw [hv]; refine not_congr ⟨fun c => ?_, fun c => by rw [c]; rfl⟩
        have := congrArg BitVec.toNat c; rwa [nw64 (by omega)] at this
      refine ⟨if nw (Bt s1.mem 69793218560 k) ≠ 10 then 1 else 0, ?_, fun c => ?_, fun c => ?_⟩
      · show (ld8 C s2.mem (69793218560 + nw k)).bind _ = _
        rw [e1, hb]; rfl
      · by_cases x : nw (Bt s1.mem 69793218560 k) ≠ 10
        · rw [ite_eq_left x] at c; exact absurd c (by decide)
        · exact ⟨k, _, rfl, k1, k2, Decidable.not_not.1 fun y => x ((cd _ rfl).2 y), e1, e2⟩
      · by_cases x : nw (Bt s1.mem 69793218560 k) ≠ 10
        · refine wp_ite (fun _ => bad_call hA hP _) fun c2 => ?_
          refine wp_pure ⟨k + 1, x', ?_, ?_, fun j hj => ?_, e1, e2⟩
          · show [69793218560 + nw k + nw 1, _, _, _] = _; rw [nw_add _ k 1]
          · have c2 : ¬ (69793218560 + nw l.length ≤ 69793218560 + nw k + nw 1) := c2
            rw [nw_add _ k 1, BitVec.le_def, off_nat (by omega), off_nat (by omega)] at c2; omega
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
            · exact k2 j hj
            · exact (cd _ rfl).1 x
        · rw [ite_eq_right x] at c; exact absurd rfl c
    · have := (hd_take ht hz hw).1; omega
  · rintro _ s2 ⟨k, x, rfl, k1, k2, k3, e1, e2⟩
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    show Q (69793218560 + nw k + 1) _
    have g : ∀ j (hj : j < l.length), Bt s1.mem 69793218560 j = l[j].toNat := fun j hj => by
      have := ht j hj; rw [Nat.zero_add] at this; exact (b j (by omega)).trans this
    have cut : l = l.take k ++ 10 :: l.drop (k + 1) := by
      have e : l[k] = 10 := UInt8.toNat_inj.1 ((g k k1).symm.trans k3)
      rw [← e, List.getElem_cons_drop, List.take_append_drop]
    have hlen : (l.take k).length = k := by rw [List.length_take]; omega
    have := hK { s2 with mem := upd1 s2.mem 68719483568 1 } (l.take k) (l.drop (k + 1)) (e2.trans f1) (fun q hq => ?_) cut fun c => ?_
    · rw [hlen, ← nw_add _ k 1] at this; exact this
    · show upd1 s2.mem 68719483568 1 q = _
      rw [upd1_ne _ _ fun c => hq (.inr (by rw [c]; rfl)), e1, m1, upd1_ne _ _ fun c => hq (.inl (by rw [c]; rfl))]
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem c
      rw [hlen] at hj
      rw [List.getElem_take] at e
      exact k2 j hj ((g j (by omega)).trans (by rw [e]; rfl))

theorem hd_line (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) (hw : W8 (Bt s.mem p) 0 = 4189017755953734267) (hne : p ≠ s.mem 68719483480)
    (hrec : wp (Nm.l_fe_record C p) (fun w s' => (s'.mem 68719484776 ≠ 0 → Q 0 s') ∧ (s'.mem 68719484776 = 0 → wp (Nd.goLine C w) Q X s'.dec)) X s.dec.dec) : wp (Nd.goLine C p) Q X s := by
  have q0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have w8 := hr.win (m := s.mem) q0 0 8 rfl rfl (by omega)
  rw [show W8 (Bt s.mem p) (0 + 0) = 4189017755953734267 from hw] at w8
  have e := BitVec.eq_of_toNat_eq (y := (4189017755953734267 : W)) (w8.trans rfl)
  rw [Fd_line hctx]
  dsimp only [Nm.l_fe_line, Nm.s_fe_line]
  refine wp_ev (hr.w q0 8 rfl rfl (by omega)) (wp_ev (hr.w0 q0 (by omega)) (wp_gg (wp_retS (wp_seqS ?_))))
  refine wp_ite (fun c => absurd (e.symm.trans c) (by decide)) fun _ => ?_
  refine wp_pure ?_
  refine wp_ite (fun c => absurd ((congrArg (· &&& 281474976710655) e).symm.trans c) (by decide)) fun _ => ?_
  refine wp_ite (fun c => absurd (e.symm.trans c) (by decide)) fun _ => ?_
  refine wp_ite (fun c => absurd ((congrArg (· &&& 281474976710655) e).symm.trans c) (by decide)) fun _ => ?_
  show wp ((Fd C Nm.prog (nm [102, 101, 95, 111, 116, 104, 101, 114]) [p]).call _ _) _ _ _
  rw [Fd_other hctx]
  refine wp_call (wp.imp (Q := Q) ?_ (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  dsimp only [Nm.l_fe_other, Nm.s_fe_other]
  refine wp_ev (hr.w0 q0 (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg1 p) c)
  refine wp_ev (hr.w q0 8 rfl rfl (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg2 p) c)
  refine wp_ite (fun c => absurd (e.symm.trans c) (by decide)) fun _ => ?_
  refine wp_ite (fun c => absurd (e.symm.trans c) (by decide)) fun _ => ?_
  refine wp_ite (fun c => absurd ((congrArg (· &&& 281474976710655) e).symm.trans c) (by decide)) fun _ => ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun c => absurd c hne) fun _ => ?_)
  refine wp_ite (fun c => absurd (e.symm.trans c) (by decide)) fun _ => ?_
  rw [Fd_record hctx]
  refine wp_retS (wp_call ((hrec).imp (fun w s' ⟨h1, h2⟩ => ?_) fun _ _ _ x => wp_throw x))
  refine wp_ev (glb hA s'.mem 68719484776 (by decide) (by decide) (by decide)) (wp_ite (fun c => wp_pure (h1 c)) fun c => ?_)
  exact wp_popS (wp_call ((h2 (Decidable.not_not.mp c)).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S S' : Sm} {s0 s : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {K : W → Expr → Prop} {x0 y0 : Nat} {Q : W → St σ → Prop}

theorem PreV.at {C : Ctx} {m m' : W → W} {f : Nat → Name} {n0 : Nat} {A : Atoms} {B : Nat} (h : PreV C m f n0 K x0 y0 m A B) (hy : y0 ≤ 317827579904) (hx : x0 ≤ 33554416) (o : ∀ q, ¬ HdW q → m' q = m q) : PreV C m' f n0 K x0 y0 m' A B := by
  have hd : ∀ w e, Den C m A B w e → Den C m' A B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => o q fun c => by unfold HdW at c; omega) hd
  refine ⟨fun w e hk => hd _ _ (h.1 w e hk), fun r hr => ?_⟩
  obtain ⟨t, b, t1, t2⟩ := h.2 r hr
  have w32 : ∀ q : W, q.toNat % 4 = 0 → 68719483584 ≤ q.toNat → ld32 C m' q = ld32 C m q := fun q q4 hq => by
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
theorem PreE.run (h : PreE R S K s0 s S' slot B P nn ty I fs x0 y0) (hF : ∀ s, X (nm [69, 114, 114]) 14 s) {l : List UInt8} (hl : s.mem 68719476736 = nw l.length) (hi : l.length + 1024 ≤ 17179869184) (ht : Ats (Bt s.mem 69793218560) 0 l) (hz : Bt s.mem 69793218560 l.length = 0)
    (hg : Good R.f (Smre S' 1) (bodyL l))
    (hK : ∀ s1 S4 l' st p s' slot B P nn ty I fs NE NL, SameF s.ffi s1.ffi → (∀ q, ¬ HdW q → s1.mem q = s.mem q) → (∃ n, n ≠ 0 ∧ parseLines st l' n = parseLines (stN (fun i => R.f (S'.ix i)) 1) (bodyL l) 1) → (s'.mem 68719484776 = 0 → l' = []) →
      RdI (R.inp S' K x0 y0 (bodyL l) (St.mem s1)) S4 l' st p s' slot B P nn ty I fs NE NL → Q 0 s') : wp (Nm.l_fe_run C 69793218560) Q X s := by
  have hA := R.hA
  have pn : (69793218560 : W).toNat = 69793218560 := rfl
  have hzE := h.z (LineOf (bodyL l)) (stN (fun i => R.f (S'.ix i)) 1) rfl
  obtain ⟨lf, x, e1, e2, e3, e4, e5, e6, e7⟩ := hzE.sv.ex
  have hy : y0 ≤ 317827579904 := by have := hzE.y0; rw [e1, nw64 (by omega)] at this; omega
  have hx : x0 ≤ 33554416 := by have := hzE.x0; rw [e5, nw64 (by omega)] at this; omega
  have fin : s.mem 68719483480 = 69793218560 + nw l.length := by rw [h.fin, hl]
  have hr : RdOk C 69793218560 (l.length + 1024) := RdOk.ofA hA (by decide) (by omega)
  -- the state at the first line that is read as a line
  have start : ∀ (s1 : St σ) (l' : List UInt8) (p' : W), s1.ffi = s.ffi → (∀ q, ¬ HdW q → s1.mem q = s.mem q) → bodyL l = l' → 69793218560 ≤ p'.toNat → p'.toNat + l'.length = 69793218560 + l.length → (∀ k, k ≤ l'.length → Bt s1.mem p' k = Bt s.mem 69793218560 (p'.toNat - 69793218560 + k)) →
      Ats (Bt s1.mem p') 0 l' → RdI (R.inp S' K x0 y0 (bodyL l) s1.mem) (Smre S' 1) l' (stN (fun i => R.f (S'.ix i)) 1) p' s1 slot B { P with fe := s1.mem } nn ty I fs 0 1 := by
    rintro s1 l' p' f1 o rfl p1 p2 b ha
    have ou : ∀ q : W, q.toNat ≠ 68719483496 → q.toNat ≠ 68719483568 → s1.mem q = s.mem q := fun q q1 q2 => o q fun c => c.elim q1 q2
    have ol : ∀ i, i < 134217728 → ld32 C s1.mem (ll1A i) = ld32 C s.mem (ll1A i) := fun i hi => by
      have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
      exact ld32_congr (by omega) (ou _ (by omega) (by omega))
    have hT : TxtA s1.mem p' (bodyL l) := ⟨p1, by omega, ha, by rw [b _ (Nat.le_refl _), ← hz]; exact congrArg _ (by omega), (ou _ (by decide) (by decide)).trans (fin.trans (BitVec.eq_of_toNat_eq (by rw [off_nat (by omega), off_nat (by omega)]; omega))),
      by rw [ou _ (by decide) (by decide), h.rel]; exact ⟨Nat.le_refl _, p1⟩⟩
    have hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s1.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => ou q (by omega) (by omega)) hd
    have hZ : SvZ C (LineOf (bodyL l)) 5 x0 y0 (PreV C s1.mem R.f S'.nn K x0 y0) s1.mem fs.atoms B (stN (fun i => R.f (S'.ix i)) 1) := by
      have cw : ∀ q : W, q.toNat = 68719478368 ∨ q.toNat = 68719478408 ∨ q.toNat = 68719479176 ∨ q.toNat = 68719478376 → s1.mem q = s.mem q := fun q hq => ou q (by omega) (by omega)
      have x5 := rkxoA_nat (r := 5) (by omega)
      have a5 := align8_toNat (rkxoA 5)
      refine ⟨⟨(cw _ (.inl rfl)).trans hzE.sv.n, hzE.sv.cap, ?_, lf, x, (cw _ (.inr (.inl rfl))).trans e1, e2, e3, e4, (cw _ (.inr (.inr (.inl rfl)))).trans e5, e6, fun r hr => absurd hr (Nat.not_lt_zero _)⟩,
        by rw [cw _ (.inr (.inr (.inl rfl)))]; exact hzE.x0, by rw [cw _ (.inr (.inl rfl))]; exact hzE.y0, PreV.at hzE.pv hy hx o, by rw [cw _ (.inr (.inr (.inr rfl)))]; exact hzE.nn⟩
      rw [cw _ (.inr (.inr (.inl rfl)))]
      exact (ld32_congr (a := rkxoA 5) (by omega) (ou _ (by omega) (by omega))).trans hzE.sv.bd
    exact h.bs.start (s' := s1) (st' := stN (fun i => R.f (S'.ix i)) 1) (by rw [f1]; exact .refl _) (fun q hq => o q fun c => hq (by unfold HdW at c; unfold StW RkW; omega)) (by decide) (by decide)
      ((ou _ (by decide) (by decide)).trans h.nie) ((ou _ (by decide) (by decide)).trans h.nnm) ((ou _ (by decide) (by decide)).trans h.nlv) (ol 0 (by decide)) (fun i i1 i2 => (ol i i2).trans (h.l1 i i1 i2)) hT (stN_names _ _) rfl rfl
      PreV.keep (tlo := 69793218560) ⟨Nat.le_refl _, by decide⟩ (Gd := Trc (Smre S' 1) (bodyL l)) Trc.step Trc.line hZ (by rw [ou _ (by decide) (by decide), h.rel]; exact Nat.le_refl _) hg ⟨[], .nil _, rfl⟩
  dsimp only [Nm.l_fe_run, Nm.s_fe_run]
  refine wp_retS (wp_call (wp.imp (Q := Q) ?_ (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))
  show wp (Nd.goLine C 69793218560) Q X s.dec
  have endK : ∀ s1, SameF s.ffi s1.ffi → (∀ q, ¬ HdW q → s1.mem q = s.mem q) → ∀ S4 l' st p s' n, n ≠ 0 → parseLines st l' n = parseLines (stN (fun i => R.f (S'.ix i)) 1) (bodyL l) 1 → (s'.mem 68719484776 = 0 → l' = []) →
      RdE (R.inp S' K x0 y0 (bodyL l) (St.mem s1)) S4 l' st p s' → Q 0 s' :=
    fun s1 f1 o S4 l' st p s' n hn e el ⟨slot, B, P, nn, ty, I, fs, NE, NL, h4⟩ => hK s1 S4 l' st p s' slot B P nn ty I fs NE NL f1 o ⟨n, hn, e⟩ el h4
  by_cases cw : W8 (Bt s.mem 69793218560) 0 = 4189017755953734267
  · obtain ⟨l8, tk⟩ := hd_take ht hz cw
    refine hd_line (s := s.dec) R.hctx hA hr (by omega) cw ?_ ?_
    · show (69793218560 : W) ≠ s.mem 68719483480
      rw [fin]; intro c
      have := congrArg BitVec.toNat c
      rw [off_nat (by omega)] at this; omega
    refine hd_record (s := s.dec.dec.dec) hA R.hP hi ht hz cw fin fun s1 ln l' f1 o e hn => ?_
    have o : ∀ q, ¬ HdW q → s1.mem q = s.mem q := o
    refine ⟨fun c => absurd ((o _ (by unfold HdW; decide)).trans h.stp) c, fun _ => ?_⟩
    have hb : bodyL l = l' := by unfold bodyL; rw [ite_eq_left tk, e]; exact bodyL_cut hn
    have el : l.length = ln.length + (l'.length + 1) := by rw [e, List.length_append]; rfl
    have ep : (69793218560 + nw (ln.length + 1) : W).toNat = 69793218560 + (ln.length + 1) := off_nat (by omega)
    have bb : ∀ k, k ≤ l'.length → Bt s1.mem (69793218560 + nw (ln.length + 1)) k = Bt s.mem 69793218560 (ln.length + 1 + k) := fun k hk => by
      unfold Bt
      rw [Txt.nw_add]
      have e1 := off_nat (p := 69793218560) (k := ln.length + 1 + k) (by omega)
      have a8 := align8_toNat (69793218560 + nw (ln.length + 1 + k))
      unfold byt; rw [o _ fun c => by unfold HdW at c; omega]
    have h1 := start s1 l' (69793218560 + nw (ln.length + 1)) f1 o hb (by omega) (by omega) (fun k hk => by rw [bb k hk]; exact congrArg _ (by omega)) fun i hi => by
      have hi : i < l'.length := hi
      have := ht (ln.length + 1 + i) (by omega)
      rw [Nat.zero_add] at this ⊢
      rw [bb i (by omega), this]
      have : l[ln.length + 1 + i]'(by omega) = l'[i] := by
        simp only [e]
        rw [List.getElem_append_right (by omega)]
        simp only [show ln.length + 1 + i - ln.length = i + 1 from by omega, List.getElem_cons_succ]
      rw [this]
    refine rd_all (out := parseLines (stN (fun i => R.f (S'.ix i)) 1) (bodyL l) 1) (indOk hF) (endK s1 (by rw [f1]; exact .refl _) o) (n := 1) (by decide) (fun c => ?_) (by rw [hb]) ⟨_, _, _, _, _, _, _, _, _, h1.at (s0 := s1.dec) rfl rfl⟩
    have := congrArg BitVec.toNat c
    rw [ep] at this; omega
  · have hb : bodyL l = l := by unfold bodyL; rw [ite_eq_right (hd_not ht cw)]
    have h1 := start s l _ rfl (fun _ _ => rfl) hb (Nat.le_refl _) rfl (fun k _ => by rw [pn]; exact congrArg _ (by omega)) ht
    have hN : Nxt (R.inp S' K x0 y0 (bodyL l) s.mem) Q l (stN (fun i => R.f (S'.ix i)) 1) 1 := fun S4 l' st' p' s' n' _ hn' hp' e hE =>
      rd_all (out := parseLines (stN (fun i => R.f (S'.ix i)) 1) (bodyL l) 1) (indOk hF) (endK s (.refl _) fun _ _ => rfl) hn' hp' (by rw [hb]; exact e) hE
    refine h1.line hN (by decide) (s0 := s.dec) rfl rfl (fun s' m' f' c => ?_) fun s' m' f' c => ?_
    · subst c
      exact endK s (.refl _) (fun _ _ => rfl) _ _ _ _ s' 1 (by decide) (by rw [hb]) (fun _ => rfl) ⟨_, _, _, _, _, _, _, _, _, h1.at m' f'⟩
    · exact (h1.at (s0 := s') m' f').record c (fun _ => by rw [m']; exact cw) (by decide) hN (fun S4 l' st' p' s2 n' q1 q2 q3 q4 => endK s (.refl _) (fun _ _ => rfl) S4 l' st' p' s2 n' q1 (by rw [q2, hb]) (fun c => absurd c q3) q4) (indOk hF)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.PreE.run
