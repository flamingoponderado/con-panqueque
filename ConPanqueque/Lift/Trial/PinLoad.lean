import ConPanqueque.Lift.Trial.PinBlk
import ConPanqueque.Lift.Trial.PinFill

/-!
# Trial: the pins are loaded

**`pin_load_wp`**: `pin_load` reads the Nat operations' pins (`pl`, the text at `AUXT`) and the basis text.  Afterwards the table of the Nat operations' pins holds terms (`PaI`), the rows of the basis pins are con-leche's constants, and the four pinned blocks are packed at their places.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConPanqueque.Lift.EvalJ
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S S' : Sm} {s s' : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level}

theorem PinAt.keep {nl nl' : Nat → List Name → Prop} {m m' : W → W} {A A' : Atoms} {B B' k i : Nat} {ls : List Name} {t : Expr} (h : PinAt C nl m A B k i ls t) (hk : k < 24) (hn : ∀ p ps, nl p ps → nl' p ps) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e)
    (o : ∀ q : W, 300647841792 ≤ q.toNat → q.toNat < 300647849984 → m' q = m q) : PinAt C nl' m' A' B' k i ls t := by
  obtain ⟨r1, ⟨q, r2, r3, r4⟩, ⟨w', r5, r6⟩, r7⟩ := h
  obtain ⟨p0, p4, p8, p12⟩ := pcvA_nat (k := k) (by omega)
  have same : ∀ x : W, x.toNat % 4 = 0 → 300647841792 ≤ x.toNat → x.toNat < 300647849984 → ld32 C m' x = ld32 C m x := fun x x4 x1 x2 => by
    have := align8_toNat x
    exact ld32_congr x4 (o _ (by omega) (by omega))
  exact ⟨(same _ (by omega) (by omega) (by omega)).trans r1, ⟨q, (same _ (by omega) (by omega) (by omega)).trans r2, r3, hn _ _ r4⟩, ⟨w', (same _ (by omega) (by omega) (by omega)).trans r5, hd _ _ r6⟩, (same _ (by omega) (by omega) (by omega)).trans r7⟩

/-- The kept words that `pin_load` fills. -/
def PldW (q : W) : Prop := q.toNat = 68719478848 ∨ q.toNat = 68719478856 ∨ q.toNat = 68719478864 ∨ (300647841792 ≤ q.toNat ∧ q.toNat < 302795194368)

/-- The text of the Nat operations' pins. -/
def auxT : W := 86905978880

/-- **What `pin_load` leaves.** -/
structure PlE (R : RdC σ C X) (S : Sm) (pl : List UInt8) (s0 : St σ) (B0 : Nat) (fs0 : State) (s : St σ) (S' : Sm) (slot : Nat → Nat → Nat) (B : Nat) (P : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs : State) : Prop where
  bs : Bs (R.nlw P.nm) S' s slot B P nn ty I fs 0 1 {} (IdTable.singleton .zero)
  tab : S' = endS (Smre (endS (Smre S 1) pl) 1) basT
  l1 : L1z C s.mem
  den : ∀ w e, Den C s0.mem fs0.atoms B0 w e → Den C s.mem fs.atoms B w e
  pins : ∀ a p, (a, p) ∈ cvPins → ∃ k i, a = pcvA k ∧ k < 24 ∧ i < S'.nn ∧ R.f i = p.name ∧ PinAt C P.nm s.mem fs.atoms B k i p.levelParams p.type
  v0 : ∃ w, ld32 C s.mem 300647845888 = some w ∧ Den C s.mem fs.atoms B w reduceNatDeclPin
  v1 : ∃ w, ld32 C s.mem 300647845892 = some w ∧ Den C s.mem fs.atoms B w reduceBoolDeclPin
  pa : PaI C s.mem (DenK C s.mem fs.atoms B)
  nset : s.mem 68719478848 ≠ 0
  nblk : s.mem 68719478856 = 4
  pb : ∀ j (h : j < kinds.length), PbAt C P.nm R.f S'.nn s.mem (Den C s.mem fs.atoms B) (pbP j) kinds[j].decls
  kw : ∀ q, KpW q → ¬ PldW q → s.mem q = s0.mem q
  kt : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86905978880 → s.mem q = s0.mem q

theorem Fd_fe_r_ind (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : (Fd C Nm.prog (nm [102, 101, 95, 114, 95, 105, 110, 100]) [a] : PM σ W) = Nm.l_fe_r_ind C a := by unfold Fd; rw [Nm.F_fe_r_ind hctx]; rfl

/-- The words that change between the two texts and after them. -/
theorem AeW.num {q : W} (h : AeW q) : (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ q.toNat = 68719483480 ∨ q.toNat = 68719483616 ∨ q.toNat = 68719483568 ∨ q.toNat = 68719483136 ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483152 ∨
  q.toNat = 68719483192 ∨ q.toNat = 68719483160 ∨ q.toNat = 68719478816 := h

set_option maxRecDepth 8000 in
/-- **The four blocks.** -/
theorem blk_loop {st : StateD} (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : BkL R S s slot B P nn ty I fs NE NL st.exprs lt 0 s P fs) (hp : parseLines StateD.init basT 1 = some st) (cnt : s.mem 68719483144 = nw S.N) (hN : S.N ≤ 268435456) (hi : IdR st.names S.N fun i => R.f (S.ix i))
    (hm : s.mem 68719479168 = 0) (ph : s.mem 68719478344 = 1) (sv : Saved C (LineOf basT) 0 s.mem fs.atoms B st) {x : List W} {Q : SR → St σ → Prop} (hK : ∀ s' P' fs', BkL R S s slot B P nn ty I fs NE NL st.exprs lt 4 s' P' fs' → Q (SR.norm x) s') :
    wp (PM.popS List.tail (PM.while (fun x1 _ => some (if x1.getD 0 0 < 4 then 1 else 0)) (fun x => PM.ev (fun s => ld64 C s.mem (309237645312 + x.getD 0 0 <<< (5 : Nat))) fun v =>
      ((Fd C Nm.prog (nm [102, 101, 95, 114, 95, 105, 110, 100]) [v]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        ((Nm.l_pb_pack C (300647710720 + 1073741824 + x.getD 0 0 <<< (28 : Nat))).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: x))) Q X s := by
  have hA := R.hA
  have k4 : kinds.length = 4 := rfl
  refine wp_popS (wp_for (fun i vs s1 => vs = nw i :: x ∧ ∃ P1 fs1, BkL R S s slot B P nn ty I fs NE NL st.exprs lt i s1 P1 fs1) 4 (by decide) (by rintro i _ s1 ⟨rfl, -⟩; rfl) ?_ ?_ ⟨rfl, P, fs, h⟩)
  · rintro i _ s1 i4 ⟨rfl, P1, fs1, h1⟩
    have r1 := rkrA_nat (r := i) (by omega)
    have e1 : s1.mem (rkrA i) = s.mem (rkrA i) := h1.out _ fun c => by have := c.num; omega
    refine wp_ev (a := s.mem (rkrA i)) ((ld64_at hA s1.mem (a := rkrA i) (by omega) (by omega) (by omega)).trans (congrArg some e1)) ?_
    rw [Fd_fe_r_ind R.hctx]
    refine wp_seqS (wp_call ((BkL.rd (Q := fun _ s2 => ∃ P2 fs2 ts cs rs N, BkL R S s slot B P nn ty I fs NE NL st.exprs lt i s2 P2 fs2 ∧ SrcBlk C R.f S.nn s2.mem fs2.atoms B ts cs rs N ∧ (ts ++ cs ++ rs).map noCaps = kinds[i].decls.map noCaps)
      hE (h1.frame (s' := s1.dec.dec) (.refl _) (fun _ _ => rfl) h1.nt) (by omega) hp cnt hN hi hm ph sv fun r s2 ts cs rs N a1 a2 a3 => ⟨_, _, ts, cs, rs, N, a1, a2, a3⟩).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s2 ⟨P2, fs2, ts, cs, rs, N, h2, hs, e2⟩
    refine wp_pure ?_
    have ea : (300647710720 + 1073741824 + nw i <<< (28 : Nat) : W) = nw (pbP i) := by
      rw [show (300647710720 + 1073741824 : W) = nw 301721452544 from rfl, adr0]; unfold pbP; congr 1; omega
    show wp (PM.seqS (PM.call (Nm.l_pb_pack C (300647710720 + 1073741824 + nw i <<< (28 : Nat))) _ _) _) _ _ _
    rw [ea]
    refine wp_seqS (wp_call ((BkL.pk (Q := fun _ s3 => ∃ P3 fs3, BkL R S s slot B P nn ty I fs NE NL st.exprs lt (i + 1) s3 P3 fs3) (h2.frame (s' := s2.dec) (.refl _) (fun _ _ => rfl) h2.nt) (by omega) hs e2 fun s3 P3 fs3 h3 => ⟨P3, fs3, h3⟩).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s3 ⟨P3, fs3, h3⟩
    refine wp_pure (wp_pure ⟨?_, P3, fs3, h3⟩)
    show (nw i + 1) :: x = _; rw [Txt.nw_succ i]
  · rintro _ s1 ⟨rfl, P1, fs1, h1⟩
    exact hK s1 P1 fs1 h1

/-- The cells that the loop is given. -/
def T4W (q : W) : Prop := q.toNat = 68719483480 ∨ q.toNat = 68719479168 ∨ q.toNat = 68719478344 ∨ q.toNat = 68719478392

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pin_load`.** -/
theorem pin_load_wp {Q : W → St σ → Prop} (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hl1 : L1z C s.mem) {pl : List UInt8} (len : s.mem 68719478784 = nw pl.length) (pl2 : pl.length ≤ 50331648)
    (ht : Ats (Bt s.mem auxT) 0 pl) (hz : Bt s.mem auxT pl.length = 0) (hg1 : Good R.f (Smre S 1) pl) (hg2 : Good R.f (Smre (endS (Smre S 1) pl) 1) basT) (hpa : PaI C s.mem (DenK C s.mem fs.atoms B))
    (hK : ∀ s' S' slot' B' P' nn' ty' I' fs', PlE R S pl s B fs s' S' slot' B' P' nn' ty' I' fs' → Q 0 s') : wp (Nm.l_pin_load C) Q X s := by
  have hA := R.hA
  have ka : auxT.toNat = 86905978880 := rfl
  have kb : (86964699136 : W).toNat = 86964699136 := rfl
  have bl : basT.length = 15878 := by decide +kernel
  dsimp only [Nm.l_pin_load, Nm.s_pin_load]
  refine wp_ev (a := nw pl.length) ((glb hA s.mem 68719478784 (by decide) (by decide) (by decide)).trans (congrArg some len)) (wp_retS ?_)
  rw [Fd_aux_read R.hctx]
  -- the Nat operations' pins
  refine wp_seqS (wp_call ((aux_read_wp (Q := fun _ s1 => ∃ S1 st1 slot B1 P nn ty I fs1 NE NL, AxE R (fun m A B' => ∀ w e, Den C s.mem fs.atoms B w e → Den C m A B' w e) S 1 pl auxT s.dec s1 S1 st1 slot B1 P nn ty I fs1 NE NL)
    (fun m m' A A' B B' _ hd q w e hk => hd _ _ (q w e hk)) (h.frame (s' := s.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) (hE 14) hl1 (by decide) (by decide) (by decide) (by decide) (by rw [ka]; omega) ht hz hg1
    (fun w e hk => hk) fun s' S' st' slot B P nn ty I fs NE NL E => ⟨S', st', slot, B, P, nn, ty, I, fs, NE, NL, E⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨S1, st1, slot1, B1, P1, nn1, ty1, I1, fs1, NE1, NL1, E1⟩
  refine wp_pure ?_
  have pa1 : PaI C s1.mem (DenK C s1.mem fs1.atoms B1) := hpa.keep (fun w e x => ⟨E1.z.pv w e x.1, x.2⟩) fun q hq => E1.kw q (by unfold PaW at hq; unfold KpW; omega)
  refine wp_seqS (wp_call ((pins_fill_wp (Q := fun _ s2 => s2.ffi = s1.ffi ∧ (∀ q, ¬ PaW q → s2.mem q = s1.mem q) ∧ PaI C s2.mem (DenK C s2.mem fs1.atoms B1)) (s := s1.dec) hA (hE 1) E1.z.sv E1.bs.ex pa1 fun s2 a b c => ⟨a, b, c⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s2 ⟨f2, o2, pa2⟩
  refine wp_pure ?_
  have h2 := E1.bs.frame (s' := s2.dec) (by show SameF s1.ffi s2.ffi; rw [f2]; exact .refl _) (fun q hq => o2 q fun c => hq (by unfold PaW at c; unfold StW RkW; omega)) fun q hq => o2 q fun c => by unfold PaW at c; omega
  refine wp_seqS (wp_call ((h2.fin (Q := fun _ s3 => AeP C s2.dec s3 ∧ L1z C s3.mem ∧ Bs R S1 s3 slot1 B1 { P1 with fe := s3.mem } nn1 ty1 I1 fs1 0 1 {} (IdTable.singleton .zero)) fun s3 a b c => ⟨a, b, c⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s3 ⟨a3, l3, b3⟩
  refine wp_pure (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hE _ _)) fun cs => ?_))
  -- the basis text
  refine wp_call (bas_load_wp hA fun s4 a4 => ?_)
  have o4 : ∀ q : W, ¬ (86964699136 ≤ q.toNat ∧ q.toNat < 86964715024) → s4.mem q = s3.mem q := fun q hq => a4.out q (by rw [kb, bl]; omega)
  have h4 : Bs R S1 s4 slot1 B1 { P1 with fe := s4.mem } nn1 ty1 I1 fs1 0 1 {} (IdTable.singleton .zero) := b3.frame (s' := s4) (by rw [a4.ffi]; exact .refl _) (fun q hq => o4 q fun x => hq (by unfold StW RkW; omega)) fun q hq => o4 q (by omega)
  have hl4 : L1z C s4.mem := fun i i1 i2 => by
    have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
    exact (ld32_congr (by omega) (o4 _ (by omega))).trans (l3 i i1 i2)
  -- from the first text to here
  have w41 : ∀ q : W, ¬ (86964699136 ≤ q.toNat ∧ q.toNat < 86964715024) → ¬ AeW q → ¬ PaW q → s4.mem q = s1.mem q := fun q q1 q2 q3 => (o4 q q1).trans ((a3.out q q2).trans (o2 q q3))
  have w42 : ∀ q : W, ¬ (86964699136 ≤ q.toNat ∧ q.toNat < 86964715024) → ¬ AeW q → s4.mem q = s2.mem q := fun q q1 q2 => (o4 q q1).trans (a3.out q q2)
  have d4 : ∀ w e, Den C s.mem fs.atoms B w e → Den C s4.mem fs1.atoms B1 w e := fun w e x =>
    Nd.den_mem (fun q q1 q2 => w41 q (by omega) (fun c => by have := c.num; omega) fun c => by unfold PaW at c; omega) (E1.z.pv w e x)
  have pa4 : PaI C s4.mem (DenK C s4.mem fs1.atoms B1) := pa2.keep (fun w e x => ⟨Nd.den_mem (fun q q1 q2 => w42 q (by omega) fun c => by have := c.num; omega) x.1, x.2⟩) fun q hq => w42 q (by unfold PaW at hq; omega) fun c => by have := c.num; unfold PaW at hq; omega
  refine wp_popS (wp_seqS ?_)
  rw [Fd_aux_read R.hctx, show (15878 : W) = nw basT.length from by rw [bl]; rfl]
  refine wp_call ((aux_read_wp (Q := fun _ s5 => ∃ S2 st2 slot B2 P nn ty I fs2 NE NL, AxE R (fun m A B' => ∀ w e, Den C s4.mem fs1.atoms B1 w e → Den C m A B' w e) S1 1 basT 86964699136 s4.dec s5 S2 st2 slot B2 P nn ty I fs2 NE NL)
    (fun m m' A A' B B' _ hd q w e hk => hd _ _ (q w e hk)) (h4.frame (s' := s4.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) (hE 14) hl4
    (by decide) (by decide) (by decide) (by decide) (by rw [kb, bl]; decide) a4.txt a4.z (by rw [E1.tab]; exact hg2)
    (fun w e hk => hk) fun s' S' st' slot B P nn ty I fs NE NL E => ⟨S', st', slot, B, P, nn, ty, I, fs, NE, NL, E⟩).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s5 ⟨S2, st2, slot2, B2, P2, nn2, ty2, I2, fs2, NE2, NL2, E2⟩
  refine wp_pure ?_
  have hp : parseLines StateD.init basT 1 = some st2 := by
    have := E2.rd
    rwa [stN_one (by rw [b3.z]; exact b3.nd.z)] at this
  obtain ⟨T, hT, hb, hr, hv⟩ := bas_req hp
  refine wp_seqS (wp_call ((bas_fill_wp (Q := fun _ s6 => ∃ P6 fs6, BasI R S2 s5.dec slot2 B2 { P2 with fe := s5.mem } nn2 ty2 I2 fs2 NE2 NL2 st2.exprs st2.levels basR.reverse basVs s6 P6 fs6)
    (E2.bs.frame (s' := s5.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) hr hv fun s6 P6 fs6 q => ⟨P6, fs6, q⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s6 ⟨P6, fs6, q6⟩
  refine wp_pure (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hE _ _)) fun _ => ?_))
  -- the blocks
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)))
  show wp _ _ _ (⟨upd1 (upd1 (upd1 (upd1 s6.mem 68719483480 (0 - 1)) 68719479168 0) 68719478344 1) 68719478392 0, s6.clock, s6.ffi⟩ : St σ)
  generalize hm7 : upd1 (upd1 (upd1 (upd1 s6.mem 68719483480 (0 - 1)) 68719479168 0) 68719478344 1) 68719478392 0 = m7
  have o7 : ∀ q, ¬ T4W q → m7 q = s6.mem q := fun q hq => by
    rw [← hm7, upd1_ne _ _ fun c => hq (by rw [c]; unfold T4W; decide), upd1_ne _ _ fun c => hq (by rw [c]; unfold T4W; decide), upd1_ne _ _ fun c => hq (by rw [c]; unfold T4W; decide), upd1_ne _ _ fun c => hq (by rw [c]; unfold T4W; decide)]
  have m1 : m7 68719479168 = 0 := by rw [← hm7, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
  have m2 : m7 68719478344 = 1 := by rw [← hm7, upd1_ne _ _ (by decide), upd1_self]
  have m3 : m7 68719478392 = 0 := by rw [← hm7, upd1_self]
  have o65 : ∀ q, ¬ PcW q → s6.mem q = s5.mem q := q6.out
  have pc : ∀ q : W, PcW q → (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ (300647841792 ≤ q.toNat ∧ q.toNat < 300647849984) := fun q c => by
    rcases c with c | c | c
    · omega
    · have := llNum c; omega
    · omega
  have o75 : ∀ q, ¬ PcW q → ¬ T4W q → m7 q = s5.mem q := fun q q1 q2 => (o7 q q2).trans (o65 q q1)
  have d6 : ∀ w e, Den C s5.mem fs2.atoms B2 w e → Den C s6.mem fs6.atoms B2 w e := den_more q6.atoms fun q q1 q2 => o65 q fun c => by have := pc q c; omega
  have d7 : ∀ w e, Den C s6.mem fs6.atoms B2 w e → Den C m7 fs6.atoms B2 w e := den_more (.refl _) fun q q1 q2 => o7 q fun c => by unfold T4W at c; omega
  have z7 : SvZ C (LineOf basT) 0 0 0 (fun _ _ _ => True) m7 fs6.atoms B2 st2 := by
    have z5 : SvZ C (LineOf basT) 0 0 0 (fun _ _ _ => True) s5.mem fs2.atoms B2 st2 := ⟨E2.z.sv, E2.z.x0, E2.z.y0, trivial, E2.z.nn⟩
    exact z5.keep (fun _ _ _ _ _ _ _ _ _ _ => trivial) q6.atoms (.refl _) rfl (fun w e x => d7 w e (d6 w e x)) fun q hq => o75 q (fun c => by have := pc q c; unfold ZW SvW at hq; omega) fun c => by unfold ZW SvW at hq; unfold T4W at c; omega
  have b7 : Bs (R.nlw P6.nm) S2 ⟨m7, s6.clock, s6.ffi⟩ slot2 B2 { P6 with fe := m7 } nn2 ty2 I2 fs6 NE2 NL2 st2.exprs st2.levels :=
    q6.bs.frame (s' := ⟨m7, s6.clock, s6.ffi⟩) (.refl _) (fun q hq => o7 q fun c => hq (by unfold T4W at c; unfold StW RkW; omega)) fun q hq => o7 q fun c => by
      unfold T4W at c; omega
  have k7 : BkL R S2 ⟨m7, s6.clock, s6.ffi⟩ slot2 B2 { P6 with fe := m7 } nn2 ty2 I2 fs6 NE2 NL2 st2.exprs st2.levels 0 ⟨m7, s6.clock, s6.ffi⟩ { P6 with fe := m7 } fs6 :=
    ⟨b7, fun _ _ x => x, fun _ _ x => x, .refl _, fun _ _ => rfl, .refl _, by show (m7 _).toNat ≤ _; rw [m3]; decide, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  refine wp_seqS (blk_loop hE k7 hp ((o75 _ (fun c => absurd (pc _ c) (by decide)) (by unfold T4W; decide)).trans E2.cnt) E2.lim E2.nms m1 m2 z7.sv fun s8 P8 fs8 h8 => ?_)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  have k9 : (68719478856 : W).toNat = 68719478856 := rfl
  have h9 := h8.bs.frame (s' := St.dec ⟨upd1 s8.mem 68719478856 4, s8.clock, s8.ffi⟩) (.refl _) (fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; unfold StW RkW; decide)) fun q hq => upd1_ne _ _ fun c => by
    have := congrArg BitVec.toNat c; omega
  refine wp_seqS (wp_call ((h9.fin (Q := fun _ s9 => AeP C (St.dec ⟨upd1 s8.mem 68719478856 4, s8.clock, s8.ffi⟩) s9 ∧ L1z C s9.mem ∧ Bs (R.nlw P8.nm) S2 s9 slot2 B2 { P8 with fe := s9.mem } nn2 ty2 I2 fs8 0 1 {} (IdTable.singleton .zero)) fun s9 a b c => ⟨a, b, c⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s9 ⟨a9, l9, b9⟩
  refine wp_pure (wp_pure (hK s9 S2 slot2 B2 { P8 with fe := s9.mem } nn2 ty2 I2 fs8 ?_))
  -- the last part
  have w98 : ∀ q : W, ¬ AeW q → q.toNat ≠ 68719478856 → s9.mem q = s8.mem q := fun q q1 q2 => (a9.out q q1).trans (upd1_ne _ _ (ne_of_toNat (by rw [k9]; exact q2)))
  have w87 : ∀ q, ¬ BlW q → s8.mem q = m7 q := h8.out
  have w95 : ∀ q : W, ¬ AeW q → q.toNat ≠ 68719478856 → ¬ BlW q → ¬ T4W q → ¬ PcW q → s9.mem q = s5.mem q := fun q q1 q2 q3 q4 q5 => (w98 q q1 q2).trans ((w87 q q3).trans (o75 q q5 q4))
  have d9 : ∀ w e, Den C s8.mem fs8.atoms B2 w e → Den C s9.mem fs8.atoms B2 w e := den_more (.refl _) fun q q1 q2 => w98 q (fun c => by have := c.num; omega) (by omega)
  have d96 : ∀ w e, Den C s6.mem fs6.atoms B2 w e → Den C s9.mem fs8.atoms B2 w e := fun w e x => d9 w e (h8.den w e (d7 w e x))
  have w96 : ∀ q : W, 300647841792 ≤ q.toNat → q.toNat < 300647849984 → s9.mem q = s6.mem q := fun q q1 q2 => (w98 q (fun c => by have := c.num; omega) (by omega)).trans ((w87 q fun c => by have := c.num; omega).trans (o7 q fun c => by unfold T4W at c; omega))
  refine ⟨b9, by rw [E2.tab, E1.tab], l9, fun w e x => d96 w e (d6 w e (E2.z.pv w e (d4 w e x))), fun a p hap => ?_, ?_, ?_, ?_, ?_, (a9.out _ (by unfold AeW; decide)).trans (show upd1 s8.mem 68719478856 4 68719478856 = 4 from upd1_self _ _ _), fun j hj => ?_, fun q hq hn => ?_, fun q q1 q2 => ?_⟩
  · obtain ⟨k, i, e1, e2, e3, e4, e5⟩ := q6.pins E2.nms hT hb hap
    exact ⟨k, i, e1, e2, e3, e4, e5.keep e2 h8.nms d96 w96⟩
  · obtain ⟨t, w, e1, e2, e3⟩ := q6.vals (0, 229) (by decide)
    obtain rfl := Option.some.inj (e1.symm.trans (bas_vals hT hb).1)
    exact ⟨w, (ld32_congr (by decide) (w96 _ (by decide) (by decide))).trans e2, d96 _ _ e3⟩
  · obtain ⟨t, w, e1, e2, e3⟩ := q6.vals (1, 230) (by decide)
    obtain rfl := Option.some.inj (e1.symm.trans (bas_vals hT hb).2)
    exact ⟨w, (ld32_congr (by decide) (w96 _ (by decide) (by decide))).trans e2, d96 _ _ e3⟩
  · refine pa4.keep (fun w e x => ⟨d96 w e (d6 w e (E2.z.pv w e x.1)), x.2⟩) fun q hq => (w95 q (fun c => ?_) ?_ (fun c => ?_) (fun c => ?_) fun c => ?_).trans (E2.kw q (by unfold PaW at hq; unfold KpW; omega))
    · have := c.num; unfold PaW at hq; omega
    · unfold PaW at hq; omega
    · have := c.num; unfold PaW at hq; omega
    · unfold T4W at c; unfold PaW at hq; omega
    · have := pc q c; unfold PaW at hq; omega
  · rw [w95 _ (by unfold AeW; decide) (by decide) (fun c => absurd c.num (by decide)) (by unfold T4W; decide) fun c => absurd (pc _ c) (by decide), E2.kw _ (by unfold KpW; decide)]
    show s4.mem _ ≠ 0
    rw [o4 _ (by decide)]; exact cs
  · have k4 : kinds.length = 4 := rfl
    exact (h8.pb j hj (by omega)).keep (by unfold pbP; omega) (by unfold pbP; omega) (fun _ _ x => x) d9 fun q q1 q2 => w98 q (fun c => by have := c.num; unfold pbP at q1 q2; omega) (by unfold pbP at q1; omega)
  · refine (w95 q (fun c => ?_) ?_ (fun c => ?_) (fun c => ?_) fun c => ?_).trans ((E2.kw q hq).trans ((w41 q ?_ (fun c => ?_) fun c => ?_).trans (E1.kw q hq)))
    · have := c.num; unfold KpW at hq; omega
    · unfold PldW at hn; omega
    · have := c.num; unfold KpW at hq; unfold PldW at hn; omega
    · unfold T4W at c; unfold KpW at hq; omega
    · have := pc q c; unfold KpW at hq; unfold PldW at hn; omega
    · unfold KpW at hq; omega
    · have := c.num; unfold KpW at hq; omega
    · unfold PaW at c; unfold PldW at hn; omega
  · refine (w95 q (fun c => ?_) ?_ (fun c => ?_) (fun c => ?_) fun c => ?_).trans ((E2.kt q q1 (by omega)).trans ((w41 q ?_ (fun c => ?_) fun c => ?_).trans (E1.kt q q1 q2)))
    · have := c.num; omega
    · omega
    · have := c.num; omega
    · unfold T4W at c; omega
    · have := pc q c; omega
    · omega
    · have := c.num; omega
    · unfold PaW at c; omega
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.blk_loop
#print axioms ConPanqueque.Lift.Front.pin_load_wp
