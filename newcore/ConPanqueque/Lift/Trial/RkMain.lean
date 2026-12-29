import ConPanqueque.Lift.Trial.PinLoad
import ConPanqueque.Lift.Trial.InRun
import ConPanqueque.Lift.Trial.Rk3Main

/-!
# Trial: `rk_main`

**`rk_main_wp`**: once the pins are loaded, `rk_main` returns only when every declaration of the input is in a run of the checker that starts from the environment it was given.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Rec2 Ty2 Snap Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S S' : Sm} {s0 s : St σ} {slot : Nat → Nat → Nat} {B0 B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs0 fs : State} {pl : List UInt8}

theorem Fd_rk_pre (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [114, 107, 95, 112, 114, 101]) [] : PM σ W) = Nm.l_rk_pre C := by unfold Fd; rw [Nm.F_rk_pre hctx]; rfl

theorem PinA.kp {q : W} (h : PinA q) : KpW q ∧ q.toNat ≠ 68719478448 := by unfold PinA at h; unfold KpW; omega

set_option maxRecDepth 8000 in
/-- **`rk_main`**, for an input whose lines need no other spelling.  A process that was told to stop has read a part of it (`l'` is left). -/
theorem rk_main_wp {Q : W → St σ → Prop} (h : PlE R S pl s0 B0 fs0 s S' slot B P nn ty I fs)
    (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hPr : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : R.cmp.OK) (hz : ∀ (a b : Atoms) (l : Nat), R.cmp.zero (mix a b) l = R.cmp.zero a l) (hof : OfI R.env)
    (hcell : ∀ a n, (a, n) ∈ pinCells → ∃ i, i < S'.nn ∧ ld64 C s.mem a = some (nw i) ∧ R.f i = n) (hT : ∃ f, T64.Map64 C s.mem 68719482176 224145702912 24 f) (hX0 : Tx0 C s.mem) (hrs : s.mem 68719477960 = 0)
    {l : List UInt8} (hl : s.mem 68719476736 = nw l.length) (hi : l.length + 1024 ≤ 17112760320) (ht : Ats (Bt s.mem 69793218560) 0 l) (hz0 : Bt s.mem 69793218560 l.length = 0)
    (hg1 : Good R.f (Smre S' 260000001) preT) (hg2 : Good R.f (Smre (endS (Smre S' 260000001) preT) 1) (bodyL l)) (hst0 : R.env = Env.empty ∧ ∃ f : Nat → Name, (∀ i j, f i = f j → i = j) ∧ R.g = fsI f)
    (hQ : ∀ s' st l' n (R3 : Tb3 σ C X) f T m Dx, HdOk l → n ≠ 0 → parseLines st l' n = parseLines StateD.init (bodyL l) 1 → (s'.mem 68719484776 = 0 → l' = []) → R3.cmp = R.cmp → Rdy R3 f T 5 m Dx st s' → Q 0 s') :
    wp (Nm.l_rk_main C) Q X s := by
  have hA := R.hA
  dsimp only [Nm.l_rk_main, Nm.s_rk_main]
  rw [Fd_rk_pre R.hctx]
  refine wp_retS (wp_seqS (wp_call ((rk_pre_wp (R := R.nlw P.nm) (Q := fun _ s1 => ∃ S3 sl B1 P1 nn ty I fs1 x0 y0, PreE (R.nlw P.nm) S' (Den C s.mem fs.atoms B) s.dec s1 S3 sl B1 P1 nn ty I fs1 x0 y0) (h.bs.frame (s' := s.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) hE h.l1 hg1
    (fun _ _ x => x) fun s1 S3 slot B P1 nn ty I fs1 x0 y0 q => ⟨S3, slot, B, P1, nn, ty, I, fs1, x0, y0, q⟩).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro _ s1 ⟨S3, slot1, B1, P1, nn1, ty1, I1, fs1, x0, y0, E⟩
  refine wp_pure ?_
  have k1 : ∀ q, KpW q → q.toNat ≠ 68719478448 → s1.mem q = s.mem q := E.kw
  have t1 : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86956310528 → s1.mem q = s.mem q := E.kt
  have hr1 : s1.mem 68719477960 = 0 := (k1 _ (by unfold KpW; decide) (by decide)).trans hrs
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_seqS (wp_ite (fun c => absurd hr1 c) fun _ => wp_pure ?_))
  have b1 : ∀ k, k ≤ l.length → Bt s1.mem 69793218560 k = Bt s.mem 69793218560 k := fun k hk => by
    have e := off_nat (p := 69793218560) (k := k) (by rw [show (69793218560 : W).toNat = 69793218560 from rfl]; omega)
    rw [show (69793218560 : W).toNat = 69793218560 from rfl] at e
    have a8 := align8_toNat (69793218560 + nw k)
    unfold Bt byt; rw [t1 _ (by omega) (by omega)]
  rw [Fd_fe_file R.hctx]
  refine wp_seqS (wp_call (wp.imp (PreE.run (Q := fun _ s4 => wp (rkTl C []) (retQ Q) X s4) (R := R.nlw P.nm) (S' := S3) (s := s1.dec) (l := l) (P := { P1 with fe := s1.mem })
    ⟨E.bs.frame (s' := s1.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl, E.tab, E.l1, E.z, E.nb, E.fin, E.rel, E.mta, E.nie, E.nnm, E.nlv, E.stp, E.kw, E.kt⟩ (hE 14)
    ((k1 _ (by unfold KpW; decide) (by decide)).trans hl) (by omega) (fun i hi => ?_) ((b1 _ (Nat.le_refl _)).trans hz0) (by rw [E.tab]; exact hg2) ?_) (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x))
  · have := ht i hi
    rw [← this]; exact b1 _ (by omega)
  -- the rest
  rintro s2 S4 l' st p s4 slot4 B4 P4 nn4 ty4 I4 fs4 NE NL - o2 hhd ⟨n, n0, hn⟩ hl' hR
  have o2 : ∀ q, ¬ HdW q → s2.mem q = s1.mem q := o2
  have k2 : ∀ q, KpW q → q.toNat ≠ 68719478448 → s2.mem q = s.mem q := fun q q1 q2 => (o2 q fun c => by unfold HdW at c; unfold KpW at q1; omega).trans (k1 q q1 q2)
  have kp : ∀ q, PinA q → s2.mem q = s.mem q := fun q hq => k2 q hq.kp.1 hq.kp.2
  have hle : S'.nn ≤ S3.nn := by rw [E.tab]; exact (endS_le (Smre S' 260000001) preT).1
  have one : stN (fun i => R.f (S3.ix i)) 1 = StateD.init := stN_one (by rw [E.bs.z]; exact E.bs.nd.z)
  have same : ∀ x : W, x.toNat % 4 = 0 → 300647841792 ≤ x.toNat → x.toNat < 300647849984 → ld32 C s2.mem x = ld32 C s.mem x := fun x x4 x1 x2 => by
    have := align8_toNat x
    exact ld32_congr x4 (kp _ (by unfold PinA; omega))
  have row : ∀ a q, (a, q) ∈ cvPins → ∃ k i, a = pcvA k ∧ k < 24 ∧ i < S3.nn ∧ R.f i = q.name ∧ PinAt C P.nm s.mem fs.atoms B k i q.levelParams q.type ∧ (∀ o, o < 16 → o % 4 = 0 → ld32 C s2.mem (a + nw o) = ld32 C s.mem (a + nw o)) := fun a q hx => by
    obtain ⟨k, i, rfl, e2, e3, e4, e5⟩ := h.pins a q hx
    refine ⟨k, i, rfl, e2, Nat.lt_of_lt_of_le e3 hle, e4, e5, fun o o1 o2 => ?_⟩
    have p0 := (pcvA_nat (k := k) (by omega)).1
    have p1 := off_nat (p := pcvA k) (k := o) (by omega)
    exact same _ (by omega) (by omega) (by omega)
  have z0 : ∀ a : W, a + nw 0 = a := fun a => BitVec.add_zero a
  refine RdI.tail (R := (R.nlw P.nm).inp S3 (Den C s.mem fs.atoms B) x0 y0 (bodyL l) s2.mem) (hE := hE) (hPr := hPr) (hcmp := hcmp) (hz := hz) hR hof ⟨fun a c hx => ?_, fun a q hx => ?_, fun a q hx => ?_, fun a q hx => ?_⟩ (fun m A B' pv => ?_) ?_ (fun m A B' pv r hr => ?_) ?_ ?_ ?_ hst0
    fun s' R3 f T m Dx a0 a1 a2 => hQ s' st l' n R3 f T m Dx hhd n0 (by rw [← one]; exact hn) (fun c => hl' (a0.symm.trans c)) a1 a2
  · obtain ⟨i, i1, i2, i3⟩ := hcell a c hx
    exact ⟨i, Nat.lt_of_lt_of_le i1 hle, (ld64_congr' (kp _ (pinCells_at _ hx))).trans i2, i3⟩
  · obtain ⟨k, i, rfl, -, e3, e4, e5, o⟩ := row a q hx
    have := o 0 (by decide) rfl
    rw [z0] at this
    exact ⟨i, e3, this.trans e5.name, e4⟩
  · obtain ⟨k, i, rfl, -, e3, e4, e5, o⟩ := row a q hx
    obtain ⟨w, w1, w2, w3⟩ := e5.lps
    exact ⟨w, (o 4 (by decide) rfl).trans w1, w2, w3⟩
  · obtain ⟨k, i, rfl, -, e3, e4, e5, o⟩ := row a q hx
    exact (o 12 (by decide) rfl).trans e5.nlps
  · have pv : PreV C s2.mem R.f S3.nn (Den C s.mem fs.atoms B) x0 y0 m A B' := pv
    have k4 : kinds.length = 4 := rfl
    refine ⟨fun a q hx => ?_, (kp _ (by unfold PinA; decide)).trans h.nblk, fun j hj => ?_, h.pa.keep (fun w e x => ⟨pv.1 w e x.1, x.2⟩) fun q hq => kp q (by unfold PaW at hq; unfold PinA; omega),
      h.v0.imp fun w x => ⟨(same _ (by decide) (by decide) (by decide)).trans x.1, pv.1 _ _ x.2⟩, h.v1.imp fun w x => ⟨(same _ (by decide) (by decide) (by decide)).trans x.1, pv.1 _ _ x.2⟩⟩
    · obtain ⟨k, i, rfl, -, e3, e4, e5, o⟩ := row a q hx
      obtain ⟨w, w1, w2⟩ := e5.type
      exact ⟨w, (o 8 (by decide) rfl).trans w1, pv.1 _ _ w2⟩
    · exact ((h.pb j hj).keep (by unfold pbP; omega) (by unfold pbP; omega) (fun _ _ x => x) pv.1 fun q q1 q2 => kp q (by unfold pbP at q1 q2; unfold PinA; omega)).map hle (fun _ _ x => x) (fun _ _ x _ => x) (kinds_cl j hj)
  · exact (o2 _ fun c => absurd c (by unfold HdW; decide)).trans E.nb
  · have pv : PreV C s2.mem R.f S3.nn (Den C s.mem fs.atoms B) x0 y0 m A B' := pv
    exact (pv.2 r hr).imp fun _ x => x.1
  · obtain ⟨f, hf⟩ := hT
    refine ⟨f, hf.frame (layXO hA) fun q hq => ?_⟩
    have := ownXO hq
    exact k2 q (by unfold KpW; omega) (by omega)
  · exact hX0.keep hA fun q hq => k2 q (by unfold TxQ at hq; unfold KpW; omega) (by unfold TxQ at hq; omega)
  · intro u w hu hw
    obtain ⟨a1, a2⟩ := E.bs.ix u hu
    have e := nmxA_nat (i := u) (by omega); have a8 := align8_toNat (nmxA u)
    have n1 := E.bs.inv.nam.bd
    have a1 : ld32 C s1.mem (nmxA u) = some (nw (S3.ix u)) := a1
    rw [Option.some.inj (hw.symm.trans ((ld32_congr (by omega) (o2 _ fun c => by unfold HdW at c; omega)).trans a1)), nw64 (by omega)]; exact a2
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rk_main_wp
