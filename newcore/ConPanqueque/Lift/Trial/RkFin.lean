import ConPanqueque.Lift.Trial.RkRow
import ConPanqueque.Lift.Trial.RcP2

/-!
# Trial: the loop's invariant after a record

**`RdI.saved`**: when the text is copied and the row is written, the invariant holds for the rest of the input and con-leche's state with one more declaration.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The text that is left does not see the words before it. -/
theorem TxtA.after {m m' : W → W} {p : W} {l : List UInt8} (h : TxtA m p l) (o : ∀ q : W, p.toNat ≤ q.toNat + 7 → q.toNat < 86973087744 → m' q = m q) (oe : m' 68719483480 = m 68719483480) (rel : 69793218560 ≤ (m' 68719483616).toNat ∧ (m' 68719483616).toNat ≤ p.toNat) : TxtA m' p l := by
  have h1 := h.lo; have h2 := h.hi
  have b : ∀ k, k ≤ l.length → Bt m' p k = Bt m p k := fun k hk => by
    have e := off_nat (p := p) (k := k) (by omega)
    have a := align8_toNat (p + nw k)
    unfold Bt byt; rw [o _ (by omega) (by omega)]
  exact ⟨h1, h2, fun i hi => by rw [b _ (by omega)]; exact h.txt i hi, (b _ (Nat.le_refl _)).trans h.z, oe.trans h.e, rel⟩

/-- The words that change when a record is saved. -/
def SaF (L r : Nat) (p : W) (lf n : Nat) (t : W) : Prop := RwF L r p t ∨ t = 68719478408 ∨ (lf ≤ t.toNat ∧ t.toNat < lf + n + 32)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l' ln : List UInt8} {st : StateD} {p : W} {s s1 t : St σ} {d : DeclRec} {D : Declaration}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL x lf lf' : Nat}

theorem RdI.saved (h : RdI R S (ln ++ 10 :: l') st p s slot B P nn ty I fs NE NL) (hl : LnAt s.mem p ln (.decl d)) (hD : declOf st.lk d = .ok (.inl D)) (h8 : 7 ≤ ln.length) (ex : s.mem 68719479176 = nw x) (x2 : x + (dcEs d).length ≤ 33554416)
    (px : ∀ j (h : j < (dcEs d).length), ∃ w e, s.mem (pxA (x + j)) = pairW (dcEs d)[j] w ∧ st.exprs.get? (dcEs d)[j] = some e ∧ Den C s.mem fs.atoms B w e) (el : s.mem 68719478408 = nw lf) (hnt : (s.mem 68719478392).toNat ≤ 134217728) (l3 : lf + (ln.length + 1) + 32 < 317827579904)
    (hf1 : s1.ffi = s.ffi) (o1 : ∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + (ln.length + 1) + 32) → q ≠ 68719478408 → s1.mem q = s.mem q) (b1 : ∀ k, k < ln.length + 1 → Bt s1.mem (nw lf) k = Bt s.mem p k) (z1 : Bt s1.mem (nw lf) (ln.length + 1) = 0)
    (e1 : s1.mem 68719478408 = nw lf') (e2 : lf' % 8 = 0) (e3 : lf + (ln.length + 1) + 9 ≤ lf') (e4 : lf' ≤ lf + (ln.length + 1) + 32) (hr : R.nb + st.decls.size < 33554431) (H : RwP C ((s.mem 68719483616).toNat / 8 * 8) (R.nb + st.decls.size) x (x + (dcEs d).length) (nw lf) p s1 t) :
    RdE R S l' (pushDecl st D) (p + nw (ln.length + 1)) t := by
  obtain ⟨l2, el2, hT⟩ := h.txt.line hl
  obtain rfl : l2 = l' := by have := List.append_cancel_left el2; exact (List.cons.inj this).2.symm
  have t1 := h.txt.lo; have t2 := h.txt.hi; have t0 := h.txt.rel.1
  rw [List.length_append, List.length_cons] at t2
  have hp' : (p + nw (ln.length + 1)).toNat = p.toNat + (ln.length + 1) := off_nat (by omega)
  obtain ⟨lf0, x0, f1, f2, f3, f4, f5, f6, -⟩ := h.z.sv.ex
  obtain rfl : lf0 = lf := nw_inj' (by omega) (by omega) (f1.symm.trans el)
  obtain rfl : x0 = x := nw_inj' (by omega) (by omega) (f5.symm.trans ex)
  have k0 : (68719478408 : W).toNat = 68719478408 := rfl
  have o : ∀ q : W, ¬ SaF ((s.mem 68719483616).toNat / 8 * 8) (R.nb + st.decls.size) p lf0 (ln.length + 1) q → t.mem q = s.mem q := fun q hq => (H.out q fun c => hq (.inl c)).trans (o1 q (fun c => hq (.inr (.inr c))) fun c => hq (.inr (.inl c)))
  have o : ∀ q : W, ¬ ((68719478368 ≤ q.toNat ∧ q.toNat < 68719478400) ∧ q.toNat ≠ 68719478392 ∨ q.toNat = 68719478408 ∨ q.toNat = 68719479176 ∨ q.toNat = 68719483160 ∨ q.toNat = 68719483616 ∨ (68719484752 ≤ q.toNat ∧ q.toNat < 68719484784) ∨ ((s.mem 68719483616).toNat / 8 * 8 ≤ q.toNat ∧ q.toNat < p.toNat) ∨
      (309237645312 + 32 * (R.nb + st.decls.size) ≤ q.toNat ∧ q.toNat < 309237645312 + 32 * (R.nb + st.decls.size) + 32) ∨ (313398394880 ≤ q.toNat ∧ 313398394880 + 4 * (R.nb + st.decls.size) < q.toNat + 8 ∧ q.toNat < 313532612608) ∨ (lf0 ≤ q.toNat ∧ q.toNat < 317827579904)) → t.mem q = s.mem q := fun q hq => o q fun c => hq (by
    rcases c with (c | c | c | c | c | c | c | c) | rfl | c
    · unfold ClF at c; omega
    all_goals omega)
  have hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C t.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => o q (by omega)) hd
  have hφ : SameF s.ffi t.ffi := by rw [← hf1]; exact H.ffi
  have hnam : NamC C t.mem fs.atoms S.nn := by
    refine ⟨h.inv.nam.inj, h.inv.nam.bd, fun i hi => ?_⟩
    have w := watch_nat (c := i) (by have := h.inv.nam.bd; omega)
    obtain ⟨w1, a1, a2⟩ := h.inv.nam.watch i hi
    refine ⟨w1, ?_, a2⟩
    rw [← a1]
    exact ld64_congr' (o _ (by rw [w]; have := h.inv.nam.bd; omega))
  have opx : ∀ j, j < 33554432 → t.mem (pxA j) = s.mem (pxA j) := fun j hj => o _ (by have := pxA_nat (k := j) (by omega); omega)
  have oxo : ∀ r, r ≤ R.nb + st.decls.size → ld32 C t.mem (rkxoA r) = ld32 C s.mem (rkxoA r) := fun r hr' => (Nat.lt_or_eq_of_le hr').elim (fun hr' => (H.xos r hr').trans (by
    have r2 := rkxoA_nat (r := r) (by omega)
    have r3 := align8_toNat (rkxoA r)
    exact ld32_congr (by omega) (o1 _ (by omega) (ne_of_toNat (by omega))))) fun e => by rw [e]; exact H.xo.trans (h.z.sv.bd.trans (congrArg some f5)).symm
  have hN : NmRd C t.mem S R.f (ln ++ 10 :: l2) (pushDecl st D) := h.nms.congr R.hA rfl fun q hq => o q (by
    rcases hq with ⟨y, y1, y2⟩ | rfl
    · rcases y with (y | y | y | y) | y | y | y | y
      · omega
      · omega
      · have := Txt.ownN y; omega
      all_goals omega
    · have : (68719483488 : W).toNat = 68719483488 := rfl
      omega)
  have hrow : SvRow C R.Ok t.mem fs.atoms B (pushDecl st D) lf' (x0 + (dcEs d).length) (R.nb + st.decls.size) D := by
    have nl : (nw lf0).toNat = lf0 := nw64 (by omega)
    have b2 : ∀ k, k < ln.length + 2 → Bt t.mem (nw lf0) k = Bt s1.mem (nw lf0) k := fun k hk => by
      have e := off_nat (p := nw lf0) (k := k) (by omega)
      have a8 := align8_toNat (nw lf0 + nw k)
      unfold Bt byt; rw [H.out _ (by unfold RwF ClF; omega)]
    refine ⟨lf0, x0, ln, d, st, R.hOk _ _ _ h.gd hl.nl, H.fl, H.row, f3, f2, by omega, { hl with ats := fun i hi => ?_ }, (b2 _ (by omega)).trans z1, ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, hD, H.xo, H.xo1, Nat.le_refl _, fun j hj => ?_⟩
    · have := hl.ats i hi
      rw [List.length_append, List.length_singleton] at hi
      rw [Nat.zero_add] at this ⊢
      rw [b2 _ (by omega), b1 _ hi]; exact this
    · obtain ⟨w, e, a1, a2, a3⟩ := px j hj
      exact ⟨w, e, (opx _ (by omega)).trans a1, a2, hd _ _ a3⟩
  have hs : StLe st (pushDecl st D) := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨slot, B, _, nn, ty, I, fs, NE, NL, h.inv.namesU hφ (fun q hq => o q fun c => hq (by unfold NmU NmV RkW; omega)) hnam, h.name, { hN with good := ?_ }, h.ex.congr hd fun q hq => o q ?_, h.lv.congr (.refl _) fun q hq => o q ?_, clsT_congr h.cls fun q q1 q2 => o q (by omega),
    hT.after (fun q q1 q2 => o q (by omega)) (o _ (by have : (68719483480 : W).toNat = 68719483480 := rfl; omega)) ⟨Nat.le_trans (by omega) H.rel.1, by have := H.rel.2; omega⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun q hq => ?_, h.nl, hi_congr h.hi fun q q1 q2 => o q (by omega), h.le, Nat.le_trans (by have := h.rl; have := R.tl0; omega) H.rel.1, fun q q1 q2 => (o q (by have := h.rl; have := R.tl0; have := h.txt.rel.2; omega)).trans (h.kt q q1 q2), R.hGd _ _ _ _ h.gd hl.rc hl.nl⟩
  · have := hN.good.step hl.rc hl.nl; exact this
  · rcases hq with hq | rfl
    · omega
    · have : (68719483136 : W).toNat = 68719483136 := rfl
      omega
  · rcases hq with hq | rfl
    · omega
    · have : (68719483152 : W).toNat = 68719483152 := rfl
      omega
  · refine h.z.sv.push (D := D) f1 f4 f5 (by omega) hd H.n (by omega) e2 (by omega) ((H.out _ (by unfold RwF ClF; omega)).trans e1) (Nat.le_add_right _ _) x2 H.xn (fun r hr' => ?_) (fun r hr' => ?_) oxo H.xo1 (fun j hj => opx j (by omega)) (fun q q1 q2 => o q (by omega)) hs rfl hrow
    · have r1 := rkrA_nat (r := r) (by omega)
      have r4 : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
      have r5 := align8_toNat (rkrA r + 28)
      exact ld32_congr (by omega) (o _ (by omega))
    · have r1 := rkrA_nat (r := r) (by omega)
      exact o _ (by omega)
  · rw [H.xn, nw64 (by omega)]; have := h.z.x0; rw [f5, nw64 (by omega)] at this; omega
  · rw [(H.out _ (by unfold RwF ClF; omega)).trans e1, nw64 (by omega)]; have := h.z.y0; rw [f1, nw64 (by omega)] at this; omega
  · exact R.hPv _ _ _ _ _ _ (.refl _) hd ⟨fun q q1 q2 => o q (by omega), fun r hr' => oxo r (by omega), fun j hj => opx j (by have := h.z.x0; rw [f5, nw64 (by omega)] at this; omega), fun q q1 q2 => o q (by have := h.z.y0; rw [f1, nw64 (by omega)] at this; omega)⟩ h.z.pv
  · rw [H.nn, o1 _ (by have : (68719478392 : W).toNat = 68719478392 := rfl; omega) (by decide)]; exact hnt
  · exact (o q (by unfold KpW at hq; omega)).trans (h.kw q hq)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.saved
