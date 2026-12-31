import ConPanqueque.Lift.Trial.BsEnd
import ConPanqueque.Lift.Trial.Rk3Main

/-!
# Trial: the built-in records are read

**`rk_pre_wp`**: `rk_pre` reads the prelude; its records stay, as the first five.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- **What is known of the built-in records while the input is read**: the terms `K` are still there, and so are the records. -/
def PreV (C : Ctx) (m0 : W → W) (f : Nat → Name) (n0 : Nat) (K : W → Expr → Prop) (x0 y0 : Nat) (m : W → W) (A : Atoms) (B : Nat) : Prop :=
  (∀ w e, K w e → Den C m A B w e) ∧ ∀ r, r < 5 → ∃ t, Br0 C m0 f n0 m A B r t ∧ t.a + t.l.length + 9 ≤ y0 ∧ t.k + (dcEs t.d).length ≤ x0

section
variable {C : Ctx} {m0 m0' m m' : W → W} {f : Nat → Name} {n0 r : Nat} {A A' : Atoms} {B B' : Nat} {t : RowD}

/-- A built-in record is about its words. -/
theorem Br0.move (h : Br0 C m0 f n0 m A B r t) (_hr : r < 33554431) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (o0 : ∀ u, u < 268435456 → ld32 C m0' (nmxA u) = ld32 C m0 (nmxA u)) (hfl : ∃ fl, ld32 C m' (rkrA r + 28) = some fl)
    (h1 : m' (rkrA r) = m (rkrA r)) (hx0 : ld32 C m' (rkxoA r) = ld32 C m (rkxoA r)) (hx1 : ld32 C m' (rkxoA (r + 1)) = ld32 C m (rkxoA (r + 1))) (px : ∀ j, j < t.k + (dcEs t.d).length → m' (pxA j) = m (pxA j))
    (tx : ∀ q : W, 314606354432 ≤ q.toNat → q.toNat < t.a + t.l.length + 9 → m' q = m q) : Br0 C m0' f n0 m' A' B' r t := by
  have lo := h.lo; have hi := h.hi; have al := h.al
  have nl : (nw t.a).toNat = t.a := nw64 (by omega)
  have b : ∀ k, k < t.l.length + 2 → Bt m' (nw t.a) k = Bt m (nw t.a) k := fun k hk => by
    have e := off_nat (p := nw t.a) (k := k) (by omega)
    have a8 := align8_toNat (nw t.a + nw k)
    unfold Bt byt; rw [tx _ (by omega) (by omega)]
  refine ⟨hfl, h1.trans h.adr, lo, al, hi, { h.ln with ats := fun i hi => ?_ }, (b _ (by omega)).trans h.z, h.dc, fun cv hc u hu => ?_, hx0.trans h.x0, hx1.trans h.x1, h.cap, h.idx, fun j hj => ?_, h.nmk, fun u n hu hn => (h.nmj u n hu hn).imp id fun ⟨c, c1, c2, c3⟩ => ⟨c, c1, (o0 u (h.nmj u n hu hn).1).trans c2, c3⟩⟩
  · have := h.ln.ats i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [Nat.zero_add] at this ⊢
    rw [b _ (by omega)]; exact this
  · obtain ⟨u1, u2, c, c1, c2, c3⟩ := h.nms cv hc u hu
    exact ⟨u1, u2, c, c1, (o0 u u2).trans c2, c3⟩
  · obtain ⟨w, e, a1, a2, a3, a4⟩ := h.prs j hj
    exact ⟨w, e, (px _ (by omega)).trans a1, a2, a3, hd _ _ a4⟩

/-- The loop keeps what is known of them. -/
theorem PreV.keep {K : W → Expr → Prop} {x0 y0 : Nat} : ∀ m m' A A' B B', A.Ext A' → (∀ w e, Den C m A B w e → Den C m' A' B' w e) → PvW C 5 x0 y0 m m' → PreV C m0 f n0 K x0 y0 m A B → PreV C m0 f n0 K x0 y0 m' A' B' := by
  intro m m' A A' B B' _ hd w ⟨h1, h2⟩
  refine ⟨fun w e hk => hd _ _ (h1 w e hk), fun r hr => ?_⟩
  obtain ⟨t, b, t1, t2⟩ := h2 r hr
  have r1 := rkrA_nat (r := r) (by omega)
  have r4 : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
  have r5 := align8_toNat (rkrA r + 28)
  obtain ⟨fl, hf⟩ := b.fl
  exact ⟨t, b.move (by omega) hd (fun _ _ => rfl) ⟨fl, (ld32_congr (by omega) (w.row _ (by omega) (by omega))).trans hf⟩ (w.row _ (by omega) (by omega)) (w.xo r (by omega)) (w.xo (r + 1) (by omega)) (fun j hj => w.px j (by omega)) fun q q1 q2 => w.txt q q1 (by omega), t1, t2⟩

end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S S' : Sm} {s s' : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {NE NL N : Nat} {et : IdTable Expr} {lt : IdTable Level} {st' : StateD} {Pv : (W → W) → Atoms → Nat → Prop} {p : W}

/-- **A saved record of the prelude is a built-in one.** -/
theorem AxE.br0 (h : AxE R Pv S N preT p s s' S' st' slot B P nn ty I fs NE NL) {lf x r : Nat} {D : Declaration} (hx : x ≤ 33554416) (hlf : lf ≤ 317827579904) (hr : SvRow C (LineOf preT) s'.mem fs.atoms B st' lf x r D) :
    ∃ t, Br0 C s'.mem R.f S'.nn s'.mem fs.atoms B r t ∧ t.a + t.l.length + 9 ≤ lf ∧ t.k + (dcEs t.d).length ≤ x := by
  obtain ⟨a, k, l0, d, st0, h0, ⟨fl, f1, -⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hr
  obtain ⟨g, hg, hgx⟩ := h.bs.ex.ex
  have ex : ∀ (j : Nat) (hj : j < (dcEs d).length), ∃ w e, s'.mem (pxA (k + j)) = pairW (dcEs d)[j] w ∧ st0.exprs.get? (dcEs d)[j] = some e ∧ Den C s'.mem fs.atoms B w e ∧ (dcEs d)[j] < NE ∧ e.hasFvar = false := fun j hj => by
    obtain ⟨w, e, a1, a2, a3⟩ := h12 j hj
    obtain ⟨b1, b2⟩ := idR_lt hg (h7.exprs _ _ a2)
    obtain ⟨-, -, -, c3⟩ := hgx _ b1
    exact ⟨w, e, a1, a2, a3, b1, b2 ▸ c3⟩
  refine ⟨⟨D, a, k, l0, d, st0⟩, ⟨⟨fl, f1⟩, h1, h2, h3, by show a + l0.length + 9 ≤ _; omega, h5, h6, h8, fun cv hc u hu => ?_, h9, h10, by show k + (dcEs d).length ≤ _; omega, fun i hi => ?_, fun j hj => ?_, fun x y z e => pre_mn h0 (e ▸ h5.rc), fun u n hu hn => ?_⟩, h4, h11⟩
  · obtain ⟨c, hc'⟩ := declOf_cv h8 hc
    obtain ⟨n, hn⟩ := cvOf_names hc' u hu
    obtain ⟨b1, b2⟩ := idR_lt h.nms (h7.names _ _ (name_get hn))
    have := h.lim
    obtain ⟨a1, a2⟩ := h.bs.ix u (by omega)
    exact ⟨pre_hi h0 h5.rc hc u hu, by omega, S'.ix u, a2, a1, hn.trans (congrArg Except.ok b2.symm)⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨_, _, -, -, -, b1, -⟩ := ex j hj
    have := h.bs.ex.lim; exact Nat.lt_of_lt_of_le b1 this
  · obtain ⟨w, e, a1, a2, a3, -, a5⟩ := ex j hj
    exact ⟨w, e, a1, by unfold StateD.expr; rw [a2]; rfl, a5, a3⟩
  · obtain ⟨b1, b2⟩ := idR_lt h.nms (h7.names _ _ (name_get hn))
    have := h.lim
    obtain ⟨a1, a2⟩ := h.bs.ix u (by omega)
    exact ⟨by omega, S'.ix u, a2, a1, b2.symm⟩

/-- Only the words of `Z` have changed. -/
structure Och (Z : W → Prop) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  out : ∀ q, ¬ Z q → s'.mem q = s.mem q

theorem Och.trans {Z : W → Prop} {s s' s2 : St σ} (h : Och Z s s') (h' : Och Z s' s2) : Och Z s s2 := ⟨h'.ffi.trans h.ffi, fun q hq => (h'.out q hq).trans (h.out q hq)⟩

/-- A word is copied to a cell. -/
theorem cp_step {Z : W → Prop} {s s1 : St σ} {a b : W} {k : PM σ SR} {Q : SR → St σ → Prop} (hA : DomAll C) (h : Och Z s s1) (a4 : a.toNat % 4 = 0) (a1 : 2 ^ 31 ≤ a.toNat) (a2 : a.toNat < 335007449088)
    (b8 : b.toNat % 8 = 0) (b1 : 2 ^ 31 ≤ b.toNat) (b2 : b.toNat < 335007449088) (hb : Z b) (hK : ∀ s2, Och Z s s2 → wp k Q X s2) :
    wp (PM.ev (fun s => ld32 C s.mem a) fun v => PM.upd (fun m => st64 C m b v) k) Q X s1 := by
  obtain ⟨v, hv, -⟩ := rd32 hA s1.mem a4 a1 a2
  exact wp_ev hv (wp_st64 (hA _ b8 (by omega) b2) (hK _ (h.trans ⟨rfl, fun q hq => upd1_ne _ _ fun c => hq (c ▸ hb)⟩)))

/-- What `rk_pre` writes after its text has been read. -/
def PrW (q : W) : Prop := q.toNat = 68719478448 ∨ (68719479040 ≤ q.toNat ∧ q.toNat < 68719479160) ∨ ∃ r, r < 5 ∧ q.toNat = 309237645312 + 32 * r + 24

theorem PrW.num {q : W} (h : PrW q) : q.toNat = 68719478448 ∨ (68719479040 ≤ q.toNat ∧ q.toNat < 68719479160) ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 309237645472 ∧ q.toNat % 32 = 24) := by
  rcases h with h | h | ⟨r, h1, h2⟩ <;> omega

/-- **What `rk_pre` leaves.** -/
structure PreE (R : RdC σ C X) (S : Sm) (K : W → Expr → Prop) (s s' : St σ) (S' : Sm) (slot : Nat → Nat → Nat) (B : Nat) (P : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs : State) (x0 y0 : Nat) : Prop where
  bs : Bs R S' s' slot B P nn ty I fs 0 1 {} (IdTable.singleton .zero)
  tab : S' = endS (Smre S 260000001) preT
  l1 : L1z C s'.mem
  z : ∀ (Ok : List UInt8 → Prop) (st : StateD), st.decls = #[] → SvZ C Ok 5 x0 y0 (PreV C s'.mem R.f S'.nn K x0 y0) s'.mem fs.atoms B st
  nb : s'.mem 68719478448 = 5
  fin : s'.mem 68719483480 = 69793218560 + s'.mem 68719476736
  rel : s'.mem 68719483616 = 69793218560
  mta : s'.mem 68719483568 = 0
  nie : s'.mem 68719483136 = 0
  nnm : s'.mem 68719483144 = 1
  nlv : s'.mem 68719483152 = 1
  stp : s'.mem 68719484776 = 0
  kw : ∀ q, KpW q → q.toNat ≠ 68719478448 → s'.mem q = s.mem q
  kt : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86956310528 → s'.mem q = s.mem q

set_option maxRecDepth 8000 in
theorem rk_pre_wp {Q : W → St σ → Prop} (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hl1 : L1z C s.mem) (hg : Good R.f (Smre S 260000001) preT)
    {K : W → Expr → Prop} (hv0 : ∀ w e, K w e → Den C s.mem fs.atoms B w e) (hK : ∀ s' S' slot B P nn ty I fs x0 y0, PreE R S K s s' S' slot B P nn ty I fs x0 y0 → Q 0 s') : wp (Nm.l_rk_pre C) Q X s := by
  have hA := R.hA
  dsimp only [Nm.l_rk_pre, Nm.s_rk_pre]
  refine wp_retS (wp_call (pre_load_wp hA fun s1 a => ?_))
  have pb : (86956310528 : W).toNat = 86956310528 := rfl
  have pl : preT.length = 10780 := by decide +kernel
  have a2 : ∀ q : W, ¬ (86956310528 ≤ q.toNat ∧ q.toNat < 86956321316) → s1.mem q = s.mem q := fun q hq => a.out q (by rw [pb, pl]; omega)
  have h1 : Bs R S s1 slot B { P with fe := s1.mem } nn ty I fs NE NL et lt := h.frame (s' := s1) (by rw [a.ffi]; exact .refl _) (fun q hq => a2 q fun x => hq (by unfold StW RkW; omega)) fun q hq => a2 q (by omega)
  have hl1' : ∀ i, 1 ≤ i → i < 134217728 → ld32 C s1.mem (ll1A i) = some 0 := fun i i1 i2 => by
    have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
    exact (ld32_congr (by omega) (a2 _ (by omega))).trans (hl1 i i1 i2)
  refine wp_popS (wp_seqS ?_)
  rw [Fd_aux_read R.hctx, show (10780 : W) = nw preT.length from by rw [pl]; rfl, show (260000000 + 1 : W) = nw 260000001 from rfl]
  refine wp_call ((aux_read_wp (Q := fun _ s2 => ∃ S' st' slot B P nn ty I fs NE NL, AxE R (fun m A B => ∀ w e, K w e → Den C m A B w e) S 260000001 preT 86956310528 s1.dec s2 S' st' slot B P nn ty I fs NE NL)
    (fun m m' A A' B B' _ hd q w e hk => hd _ _ (q w e hk)) (h1.frame (s' := s1.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) (hE 14) hl1' (by decide) (by decide) (by decide) (by decide) (by rw [pb, pl]; decide) a.txt a.z hg
    (fun w e hk => Nd.den_mem (fun q q1 q2 => a2 q (by omega)) (hv0 w e hk)) fun s' S' st' slot B P nn ty I fs NE NL E => ⟨S', st', slot, B, P, nn, ty, I, fs, NE, NL, E⟩).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨S', st', slot, B, P, nn, ty, I, fs, NE, NL, E⟩
  refine wp_pure ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hE _ _)) fun c => ?_)
  have c5 : s2.mem 68719478368 = 5 := by simpa using c
  have cap := E.z.sv.cap
  have hsz : st'.decls.size = 5 := by
    have := congrArg BitVec.toNat (E.z.sv.n.symm.trans c5)
    rw [nw64 (by omega)] at this; exact (Nat.zero_add _).symm.trans this
  rw [c5]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  have o0 : Och PrW s2 { s2 with mem := upd1 s2.mem 68719478448 5 } := ⟨rfl, fun q hq => upd1_ne _ _ fun c => hq (.inl (c ▸ rfl))⟩
  have nb0 : upd1 s2.mem 68719478448 5 68719478448 = 5 := upd1_self _ _ _
  refine wp_popS (wp_seqI (fun _ s3 => Och PrW s2 s3 ∧ s3.mem 68719478448 = 5) (wp_popS (wp_for (fun i vs s3 => (∃ x, vs = nw i :: 5 :: x) ∧ Och PrW s2 s3 ∧ s3.mem 68719478448 = 5) 5 (by decide) ?_ ?_ ?_ ⟨⟨_, rfl⟩, o0, nb0⟩)) ?_)
  · rintro i _ s3 ⟨⟨x, rfl⟩, -⟩; rfl
  · rintro i _ s3 hi ⟨⟨x, rfl⟩, o, nb⟩
    have r1 := rkrA_nat (r := i) (by omega)
    have r4 : (rkrA i + 28).toNat = 309237645312 + 32 * i + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
    have r5 := align8_toNat (rkrA i + 28)
    obtain ⟨v, hv, -⟩ := rd32 hA s3.mem (a := rkrA i + 28) (by omega) (by omega) (by omega)
    refine wp_ev hv ?_
    obtain ⟨m4, b0, b1, b2, b3⟩ := st32_frame (C := C) (m := s3.mem) (a := rkrA i + 28) (v ||| 256) (by omega) (hA _ (by omega) (by omega) (by omega))
    refine wp_upd (m := m4) b0 (wp_pure ⟨⟨x, ?_⟩, o.trans ⟨rfl, fun q hq => b3 q fun c => hq (.inr (.inr ⟨i, hi, by rw [c]; omega⟩))⟩, (b3 _ fun c => ?_).trans nb⟩)
    · show (nw i + 1) :: 5 :: x = _; rw [Txt.nw_succ i]
    · have := congrArg BitVec.toNat c; rw [show (68719478448 : W).toNat = 68719478448 from rfl] at this; omega
  · rintro _ s3 ⟨⟨x, rfl⟩, o⟩; exact o
  rintro vs s3 ⟨o3, nb3⟩
  have o3' : Och (fun q => PrW q ∧ q.toNat ≠ 68719478448) s3 s3 := ⟨rfl, fun _ _ => rfl⟩
  iterate 15 refine cp_step (Z := fun q => PrW q ∧ q.toNat ≠ 68719478448) hA (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨.inr (.inl (by decide)), by decide⟩ fun _ _ => ?_
  rename_i s4 o4
  have o : Och PrW s2 s4 := o3.trans ⟨o4.ffi, fun q hq => o4.out q fun c => hq c.1⟩
  have nb4 : s4.mem 68719478448 = 5 := (o4.out _ fun c => c.2 rfl).trans nb3
  have h4 : Bs R S' s4.dec slot B { P with fe := s4.mem } nn ty I fs NE NL st'.exprs st'.levels := E.bs.frame (s' := s4.dec) (by show SameF s2.ffi s4.ffi; rw [o.ffi]; exact .refl _) (fun q hq => o.out q fun c => hq (by have := c.num; unfold StW RkW; omega)) fun q hq => o.out q fun c => by have := c.num; omega
  refine wp_seqS (wp_call ((h4.fin (Q := fun _ s5 => AeP C s4.dec s5 ∧ L1z C s5.mem ∧ Bs R S' s5 slot B { P with fe := s5.mem } nn ty I fs 0 1 {} (IdTable.singleton .zero)) fun s5 a5 l5 b5 => ⟨a5, l5, b5⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s5 ⟨a5, l5, b5⟩
  refine wp_pure (wp_pure ?_)
  have w5 : ∀ q, ¬ AeW q → ¬ PrW q → s5.mem q = s2.mem q := fun q q1 q2 => (a5.out q q1).trans (o.out q q2)
  have w32 : ∀ q : W, q.toNat % 4 = 0 → (309237645472 ≤ q.toNat ∧ q.toNat < 317827579904) → ld32 C s5.mem q = ld32 C s2.mem q := fun q q4 hq => by
    have := align8_toNat q
    exact ld32_congr q4 (w5 _ (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega)
  have hden : ∀ w e, Den C s2.mem fs.atoms B w e → Den C s5.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => w5 q (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega) hd
  obtain ⟨lf, x, e1, e2, e3, e4, e5, e6, e7⟩ := E.z.sv.ex
  have k1 : (68719478368 : W).toNat = 68719478368 := rfl
  have k2 : (68719478408 : W).toNat = 68719478408 := rfl
  have k3 : (68719479176 : W).toNat = 68719479176 := rfl
  have k4 : (68719478376 : W).toNat = 68719478376 := rfl
  have cw : ∀ q : W, q.toNat = 68719478368 ∨ q.toNat = 68719478408 ∨ q.toNat = 68719479176 ∨ q.toNat = 68719478376 → s5.mem q = s2.mem q := fun q hq => w5 q (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega
  have hz0 : ∀ r, r < 5 → ∃ t, Br0 C s5.mem R.f S'.nn s5.mem fs.atoms B r t ∧ t.a + t.l.length + 9 ≤ lf ∧ t.k + (dcEs t.d).length ≤ x := fun r hr => by
    have hr' := e7 r (by omega)
    rw [Nat.zero_add] at hr'
    obtain ⟨t, b, t1, t2⟩ := E.br0 e6 e4 hr'
    have r1 := rkrA_nat (r := r) (by omega)
    have r4 : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
    have x1 := rkxoA_nat (r := r) (by omega)
    have x2 := rkxoA_nat (r := r + 1) (by omega)
    obtain ⟨v, hv, -⟩ := rd32 hA s5.mem (a := rkrA r + 28) (by omega) (by omega) (by omega)
    refine ⟨t, b.move (by omega) hden (fun u hu => ?_) ⟨v, hv⟩ (w5 _ (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega) (w32 _ (by omega) (by omega)) (w32 _ (by omega) (by omega)) (fun j hj => ?_)
      (fun q q1 q2 => w5 q (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega), t1, t2⟩
    · have := nmxA_nat (i := u) (by omega); have := align8_toNat (nmxA u)
      exact ld32_congr (by omega) (w5 _ (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega)
    · have := pxA_nat (k := j) (by omega)
      exact w5 _ (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega
  refine hK s5 S' slot B _ nn ty I fs x lf ⟨b5, E.tab, l5, fun Ok st hD => ?_, (a5.out _ (by unfold AeW; decide)).trans nb4, ?_, a5.rel, a5.mta, a5.nie, a5.nnm, a5.nlv, (w5 _ (by unfold AeW; decide) fun c => absurd c.num (by decide)).trans E.stp, fun q hq hn => ?_, fun q q1 q2 => ?_⟩
  · have sz : st.decls.size = 0 := by rw [hD]; rfl
    have x5 := rkxoA_nat (r := 5) (by omega)
    have bd := E.z.sv.bd
    rw [hsz] at bd
    refine ⟨⟨by rw [sz, cw _ (.inl k1), c5]; rfl, by omega, by rw [sz, cw _ (.inr (.inr (.inl k3)))]; exact (w32 (rkxoA 5) (by omega) (by omega)).trans bd, lf, x, (cw _ (.inr (.inl k2))).trans e1, e2, e3, e4, (cw _ (.inr (.inr (.inl k3)))).trans e5, e6, fun r hr => absurd hr (by omega)⟩,
      by rw [cw _ (.inr (.inr (.inl k3))), e5, nw64 (by omega)]; exact Nat.le_refl _, by rw [cw _ (.inr (.inl k2)), e1, nw64 (by omega)]; exact Nat.le_refl _, ⟨fun w e hk => hden _ _ (E.z.pv w e hk), hz0⟩, by rw [cw _ (.inr (.inr (.inr k4)))]; exact E.z.nn⟩
  · rw [a5.fin, a5.out 68719476736 (by unfold AeW; decide)]
  · refine (w5 q (fun c => by unfold KpW at hq; unfold AeW at c; omega) fun c => ?_).trans ((E.kw q hq).trans (a2 q fun c => by unfold KpW at hq; omega))
    have := c.num; unfold KpW at hq; omega
  · exact (w5 q (fun c => by unfold AeW at c; omega) fun c => by have := c.num; omega).trans ((E.kt q q1 q2).trans (a2 q (by omega)))
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rk_pre_wp
