import ConPanqueque.Lift.Checker.LnBind

/-!
# the let lines, after decoding

**`fe_letn_wp`**: `fe_letn` makes the node of a `let`, or finds it, notes it for its line, and goes on with the next line; as `fe_bind_wp`.  When the table is full, `fe_misc` does the work.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

theorem Fd_misc6 {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 a5 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 109, 105, 115, 99]) [a0, a1, a2, a3, a4, a5] = Nm.l_fe_misc C a0 a1 a2 a3 a4 a5 := by
  unfold Fd; rw [Nm.F_fe_misc h]; rfl

theorem wop_and4 (a b c d : W) : wordOpHOL .and [a, b, c, d] = some (a &&& b &&& c &&& d) := by
  have h : wordOpHOL .and [a, b, c, d] = some (a &&& (b &&& (c &&& (d &&& BitVec.allOnes 64)))) := by
    simp [wordOpHOL, wordOp]; rfl
  rw [h, BitVec.and_allOnes, BitVec.and_assoc, BitVec.and_assoc]

/-- The flags of a `let`, as `NVal.letE` puts them. -/
def fl3 (f1 f2 f3 : W) : W := ((f1 ||| (((f2 ||| f3) &&& 5) ||| (f2 &&& f3 &&& 2))) &&& 5) ||| (f1 &&& (((f2 ||| f3) &&& 5) ||| (f2 &&& f3 &&& 2)) &&& 2)

theorem fl3_eq (p o p' o' p'' o'' : Bool) : fl3 (flw p o false) (flw p' o' false) (flw p'' o'' false) = flw (p || (p' || p'')) (o && (o' && o'')) false := by
  unfold fl3; rw [flw_join, flw_join]; rfl

/-- **The flags of a node with three parts**, from the second words of the parts. -/
theorem flags3 {x y z : W} {p o p' o' p'' o'' : Bool} (hx : x >>> (40 : Nat) &&& 255 = flw p o false) (hy : y >>> (40 : Nat) &&& 255 = flw p' o' false) (hz : z >>> (40 : Nat) &&& 255 = flw p'' o'' false) :
    ((x ||| y ||| z) &&& (1 : W) <<< (40 : Nat)) ||| (x &&& y &&& z &&& (2 : W) <<< (40 : Nat)) = fl3 (flw p o false) (flw p' o' false) (flw p'' o'' false) <<< (40 : Nat) := by
  obtain ⟨x0, x1⟩ := fl_bits hx; obtain ⟨y0, y1⟩ := fl_bits hy; obtain ⟨z0, z1⟩ := fl_bits hz
  rw [flw_b0] at x0 y0 z0; rw [flw_b1] at x1 y1 z1
  rw [show (2 : W) <<< (40 : Nat) = (1 : W) <<< (41 : Nat) from by decide, bit_if _ 40 (by decide), bit_if _ 41 (by decide), BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, x0, x1, y0, y1, z0, z1, fl3_eq]
  clear x0 x1 y0 y1 z0 z1 hx hy hz
  revert p o p' o' p'' o''; decide

/-- **The second word of a `let`.** -/
theorem let_word {x y z b : W} {k1 k2 k3 r1 r2 r3 : Nat} {p o p' o' p'' o'' : Bool} {c1 c2 c3 : W} (hx : WdOf x k1 r1 (flw p o false) c1) (hy : WdOf y k2 r2 (flw p' o' false) c2) (hz : WdOf z k3 r3 (flw p'' o'' false) c3) {R : Nat} :
    ((x ||| y ||| z) &&& (1 : W) <<< (40 : Nat)) ||| (x &&& y &&& z &&& (2 : W) <<< (40 : Nat)) ||| (b ||| (7 : W) <<< (32 : Nat)) ||| nw R <<< (48 : Nat) =
      b ||| nw 7 <<< (32 : Nat) ||| fl3 (flw p o false) (flw p' o' false) (flw p'' o'' false) <<< (40 : Nat) ||| nw R <<< (48 : Nat) := by
  rw [flags3 hx.fl hy.fl hz.fl, BitVec.or_comm (fl3 _ _ _ <<< (40 : Nat))]; rfl

/-- **The mask of a node whose last part is under a binder**, the others together. -/
theorem let_fit {E : Expr} {M1 M2 : W} {r1 : Nat} (f1 : (ow M1).clip r1 = ow M1) (h2 : ow M2 = NM.nmask E) (F2 : W) :
    (M2.toNat < 2 ^ 63 → ow (M2 >>> (1 : Nat) ||| M1) = (ow (M1 ||| M2 >>> (1 : Nat))).clip (max r1 (dr (NM.rng E)))) ∧
    (2 ^ 63 ≤ M2.toNat →
      (max r1 (dr (NM.rng E)) < 64 → ow (shM M2 F2 &&& ((1 : W) <<< max r1 (dr (NM.rng E)) - 1) ||| M1) = (ow (M1 ||| shM M2 F2)).clip (max r1 (dr (NM.rng E)))) ∧
      (¬ max r1 (dr (NM.rng E)) < 64 → ow (shM M2 F2 ||| M1) = (ow (M1 ||| shM M2 F2)).clip (max r1 (dr (NM.rng E))))) := by
  have f2 : (ow M2).clip (NM.rng E) = ow M2 := by rw [h2]; exact NM.nmask_fit E
  have rb := NM.rng_le E
  constructor
  · intro lt
    have d := ow_down1 lt 0
    rw [BitVec.or_comm M1, ow_or, d]
    have fd : ((ow M2).down 0).clip (dr (NM.rng E)) = (ow M2).down 0 := NM.Mask.fit_down f2 (by show decide (2 ^ 63 ≤ M2.toNat) = false; exact decide_eq_false (by omega)) (Nat.mod_lt _ (Nat.two_pow_pos 63)) (by unfold dr; omega) 0
    rw [Nat.max_comm]; exact (NM.Mask.fit_or fd f1).symm
  · intro ge
    refine ⟨fun lt => ?_, fun nlt => ?_⟩
    · rw [ow_or, ow_clip1 (by omega), ow_or M1]
      exact NM.Mask.clip_half f1 (Nat.le_max_left _ _) (by omega)
    · rw [BitVec.or_comm M1]; exact ow_clip2 (by omega) _

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {env : Env} {cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12800000 in
/-- **`fe_letn`.** -/
theorem fe_letn_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) (h : NdM C s.mem A env cnt ps n P sl hn) {t v b : W} {T V E : Expr}
    (hT : Den C s.mem A (2 ^ 31 + 16 * cnt) t T) (hV : Den C s.mem A (2 ^ 31 + 16 * cnt) v V) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) b E) (cT : T.hasFvar = false) (cV : V.hasFvar = false) (cE : E.hasFvar = false) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P 7 t v b (.letE T V E) i s s' → wp (goLine C q) Q X s') (hfull : ∀ s', Still s s' → wp (Nm.l_fe_misc C q (nw i) 7 t v b) Q X s') :
    wp (Nm.l_fe_letn C q (nw i) t v b) Q X s := by
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := by have := h.t.tab.cap; exact nw_toNat (by omega)
  have hcap := h.t.tab.cap; have hpos := h.t.pos; have h28 := h.t.hn28
  obtain ⟨_, _, _, _, rt, -⟩ := hT.view
  obtain ⟨_, _, _, _, rv, -⟩ := hV.view
  obtain ⟨_, _, _, _, rb, -⟩ := hE.view
  have t1 := rt.lo; have t2 := rt.hi; have t3 := rt.bd; have v1 := rv.lo; have v2 := rv.hi; have v3 := rv.bd; have b1 := rb.lo; have b2 := rb.hi; have b3 := rb.bd
  have hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) t v b 7 (.letE T V E) := .letE (by omega) (by omega) (by omega) hT hV hE
  have hkc := view_kch hv (by decide) t2 v2 b2
  rw [hNB] at hkc
  have hkv := mkey_kch (k := 7) (a := t) (b := v) (c := b) (by decide) t2 v2 b2
  rw [ite_eq_left ⟨by decide, by decide⟩, ite_eq_left rfl] at hkv
  have hKA := mkey_keyA (a := t) (b := v) (k := 7) (c := b) (by decide) b2
  have hky : mkey 7 t v b = (t ||| v <<< (32 : Nat), b ||| (7 : W) <<< (32 : Nat)) := by
    unfold mkey; rw [ite_eq_right (by decide)]; rfl
  rw [hky] at hkc hkv hKA
  dsimp only [Nm.l_fe_letn, Nm.s_fe_letn]
  simp only [hsh_eq, htg_eq]
  generalize hkk : ((t ||| v <<< (32 : Nat), b ||| (7 : W) <<< (32 : Nat)) : W × W) = ky at hky hkc hkv hKA ⊢
  have k1 : ky.1 = t ||| v <<< (32 : Nat) := by rw [← hkk]
  have k2 : ky.2 = b ||| (7 : W) <<< (32 : Nat) := by rw [← hkk]
  have hz : kch ky ≠ 0 := by omega
  have hr := hkc.resolve_left hz
  have hl : loc ky + 16 < 2 ^ 29 := by unfold loc; omega
  refine wp_retS ?_
  -- where the probe starts
  refine wp_seqI (fun vs s1 => vs = [hsh ky >>> (32 : Nat), htg ky, slA (loc ky), b ||| (7 : W) <<< (32 : Nat), t ||| v <<< (32 : Nat), q, nw i, t, v, b] ∧ Still s s1) ?_ ?_
  · refine wp_popS (wp_seqI (fun vs s1 => ∃ M : W, M.toNat = max t.toNat v.toNat ∧ vs = [M, hsh ky >>> (32 : Nat), htg ky, hsh ky, b ||| (7 : W) <<< (32 : Nat), t ||| v <<< (32 : Nat), q, nw i, t, v, b] ∧ Still s s1) ?_ ?_)
    · refine wp_ite (fun g => wp_pure ⟨v, ?_, rfl, rfl, rfl⟩) fun g => wp_pure ⟨t, ?_, rfl, rfl, rfl⟩ <;> rw [BitVec.lt_def] at g <;> omega
    rintro vs s1 ⟨M0, hM0, rfl, st⟩
    nrm
    refine wp_seqI (fun vs s1 => ∃ M : W, M.toNat = kch ky ∧ vs = [M, hsh ky >>> (32 : Nat), htg ky, hsh ky, b ||| (7 : W) <<< (32 : Nat), t ||| v <<< (32 : Nat), q, nw i, t, v, b] ∧ Still s s1) ?_ ?_
    · refine wp_ite (fun g => wp_pure ⟨b, ?_, rfl, st⟩) fun g => wp_pure ⟨M0, ?_, rfl, st⟩ <;> rw [BitVec.lt_def] at g <;> omega
    rintro vs s2 ⟨M, hM, rfl, st⟩
    nrm
    refine wp_pure ?_
    rw [loc_slot hM hr.1 (by omega) hr.2.2]
    exact ⟨rfl, st⟩
  rintro vs s1 ⟨rfl, m1, g1⟩
  nrm
  have p0 : path ky hn 0 = loc ky := (path_kid hz (Nat.zero_lt_succ 15)).trans (Nat.add_zero _)
  have p1 : endA ky 0 = slA (loc ky + 16) := by unfold endA; rw [ite_eq_right hz, ite_eq_left (Nat.zero_lt_succ 15)]
  rw [slA_end hl, ← p1, ← p0]
  -- the probe
  have TT : NdT C s1.mem sl cnt hn := by rw [m1]; exact h.t.toNdT
  refine wp_popS (wp_seqS (probe_wp (k0 := ky.1) (k1 := ky.2) (R := [b ||| (7 : W) <<< (32 : Nat), t ||| v <<< (32 : Nat), q, nw i, t, v, b]) hA TT hpos (by show kch ky < _; omega)
    (fun _ _ _ q => absurd (show ktg ky = 4 from q.1) (by rw [← hky, mkey_tag (by decide) b2]; decide)) ?_ ?_))
  · intro j s2 e x j0 j1 ⟨m2, g2⟩
    have c27 : j < 2 ^ 27 := by omega
    have hid := nid_nat c27
    obtain ⟨w1, w2⟩ := slot_rd c27 (keyOf s1.mem j)
    nrm
    rw [w1]
    obtain ⟨d1, d0⟩ := dom_w1 (C := C) hA (N := nid j) (by omega) (by omega) (by omega)
    have r12 := (row_rd (C := C) s2.mem (N := nid j) (by omega) (by omega) d1).2.2.2.2
    refine wp_ite (fun g => ?_) fun g => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g (by rw [x])⟩
    have e0 : enc j (keyOf s1.mem j) - htg (ky.1, ky.2) = nid j := by rw [← g]; exact w2
    rw [e0]
    refine wp_ev (a := s1.mem (nid j)) (by show ld64 C s2.mem _ = _; rw [m2]; exact ld64_dom d0) (wp_ite (fun g2' => ?_) fun g2' => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g2' (((Prod.mk.inj x).1).trans k1)⟩)
    have ke := key_eq hKA (m := s1.mem) (n := j) (g2'.trans k1.symm)
    rw [ite_eq_right (by decide)] at ke
    refine wp_ev r12 (wp_ite (fun g4 => ?_) fun g4 => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g4 ?_⟩)
    · -- it is there
      rw [m2] at g4
      have hk' := ke.2 (g4.trans k2.symm)
      have ms : s2.dec.mem = s.mem := m2.trans m1
      have gs : s2.dec.ffi = s.ffi := g2.trans g1
      have hd : Den C s.mem A (2 ^ 31 + 16 * cnt) (nid j) (.letE T V E) := by
        obtain ⟨t', ht'⟩ := h.d j j0 j1
        obtain ⟨k', a', b', c', r', hq', v'⟩ := ht'.view
        have rl := (row_rd (C := C) s.mem r'.hi r'.al (dom_w1 hA r'.lo r'.hi r'.al).1).2.2.1
        rw [m1] at hk'
        have e := (r'.key hA (by omega) hq').symm.trans (hk'.trans hky.symm)
        have aN := (node_ad (N := nid j) r'.hi)
        have a4 := aN 4 (by decide); have a8 := aN 8 (by decide)
        rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8
        obtain ⟨rfl, rfl, rfl, e4'⟩ := mkey_inj hq' (by decide) (ld32_lt (by omega) r'.a) (ld32_lt (by omega) r'.b) (ld32_lt (by omega) r'.c) t2 v2 b2 e
        exact .of_view r' (view_mv v' (view_c hv e4'))
      rw [Fd_hit hctx]
      refine wp_popS (wp_call ((fe_hit_wp (s := s2.dec) (Q := Q) hA (by rw [ms]; exact h) j0 j1 (by rw [ms]; exact hd) hi fun s' q' => hK s' (.src ⟨ms, gs⟩ q')).imp ?_ fun _ _ _ x => wp_throw x))
      intro w s3 q'
      exact wp_pure ⟨w, rfl, q'⟩
    · rw [m2]; exact (ke.1 x).trans k2
  intro ix e s2 i1 i2 i3 ⟨m2, g2⟩
  replace m2 := m2.trans m1; replace g2 := g2.trans g1
  rw [m1] at i3
  clear TT m1 g1
  show wp _ _ _ _
  nrm
  refine wp_ev (a := nw (2 ^ 31 + 16 * cnt)) (by show ld64 C s2.mem _ = _; rw [m2, glb hA _ _ (by decide) (by decide) (by decide), h.t.nd]) (wp_ev (a := nw (2 ^ 31 + 16 * limF hn)) (by show ld64 C s2.mem _ = _; rw [m2, glb hA _ _ (by decide) (by decide) (by decide), h.t.lim]) (wp_ite (fun g => ?_) fun g => ?_))
  · -- the table is full
    rw [Fd_misc6 hctx]
    exact wp_popS (wp_call ((hfull s2.dec ⟨m2, g2⟩).imp (fun w s' q' => wp_pure q') fun _ _ _ x => wp_throw x))
  have hr' : cnt < limF hn := by
    have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
    rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g; omega
  have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
  have hlim8 : limF hn ≤ hn := by unfold limF; split <;> omega
  have c27 : cnt < 2 ^ 27 := by omega
  have enB : nw (2 ^ 31 + 16 * cnt) = nid cnt := BitVec.eq_of_toNat_eq (by rw [hNB, nid_nat c27])
  have hbd := h.t.tab.bound hpos (k := ky) (by omega) i1
  have hj : path ky hn ix < 2 ^ 29 := by omega
  obtain ⟨m3, m4, w1, w2, hrest⟩ := mid_writes hA h.t c27 (ix := ix) hi hj t v
  obtain ⟨kt, l1, M1, Fr1, j1, ct, pt⟩ := h.e.part hA hT
  obtain ⟨kv, l2, M2, Fr2, j2, cv, pv⟩ := h.e.part hA hV
  obtain ⟨kb, l3, M3, Fr3, j3, cb, pb⟩ := h.e.part hA hE
  obtain ⟨p1', o1, rfl⟩ := fl_closed pt.val.fl cT
  obtain ⟨p2', o2, rfl⟩ := fl_closed pv.val.fl cV
  obtain ⟨p3', o3, rfl⟩ := fl_closed pb.val.fl cE
  refine wp_upd (m := m3) (by show st32 C s2.mem _ _ = _; rw [m2, enB]; exact (congrArg _ (enc_eq cnt ky)).trans w1) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  rw [show nw (2 ^ 31 + 16 * cnt) + 16 = nw (2 ^ 31 + 16 * cnt + 16) from (BitVec.ofNat_add _ _).symm]
  refine wp_upd (m := m4) (by exact w2) (xnext_pop hA hi fun m5 hx5 => ?_)
  nrm
  obtain ⟨mA, w3, frA, hmid⟩ := hrest m5 hx5
  have rw1 : ∀ {N : W} {t : Expr}, Den C s.mem A (2 ^ 31 + 16 * cnt) N t → ld64 C mA (N + 8) = some (s.mem (w1A N)) := fun {N t} hd => by
    obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd; have r4 := r.al
    have aw := w1A_toNat (N := N) (by omega)
    rw [(row_rd (C := C) mA r2 r4 (dom_w1 hA r1 r2 r4).1).2.2.2.2, frA _ (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega)]
  refine wp_st64 (hA _ (by omega) (by omega) (by omega)) ?_
  refine wp_ev (a := s.mem (w1A t)) (by show ld64 C (upd1 m5 _ _) _ = _; rw [← w3]; exact rw1 hT) (wp_ev (a := s.mem (w1A v)) (by show ld64 C (upd1 m5 _ _) _ = _; rw [← w3]; exact rw1 hV)
    (wp_ev (a := s.mem (w1A b)) (by show ld64 C (upd1 m5 _ _) _ = _; rw [← w3]; exact rw1 hE) (wp_ev (wop_and4 _ _ _ _) ?_)))
  -- the second word
  have rt' := NM.rng_le T; have rv' := NM.rng_le V; have rb' := NM.rng_le E; have rd := dr_le rb'
  have hR16 : max (max (NM.rng T) (NM.rng V)) (dr (NM.rng E)) ≤ 65535 := by omega
  have hch : Ch C s.mem 7 t b b := ⟨fun _ => rfl, fun x => absurd x (by decide)⟩
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = max (NM.rng T) (NM.rng V) := ⟨_, rfl⟩
  obtain ⟨RR, hRR⟩ : ∃ RR, RR = max r1 (dr (NM.rng E)) := ⟨_, rfl⟩
  have hRR' : max (NM.rng T) (max (NM.rng V) (dr (NM.rng E))) = RR := by omega
  have hR16 : RR ≤ 65535 := by rw [hRR, hr1]; exact hR16
  have hRn : (nw RR).toNat = RR := nw_toNat (Nat.lt_of_le_of_lt hR16 (by decide))
  have fitA : (ow (M1 ||| M2)).clip r1 = ow (M1 ||| M2) := by rw [hr1]; exact (app_fit pt.val.mask.1 pv.val.mask.1).symm
  obtain ⟨n1, n2, n3⟩ := pb.val.mask.no
  have n4 := pt.val.mask.no; have n5 := pv.val.mask.no
  refine wp_seqI (fun vs s3 => vs = [nw (2 ^ 31 + 16 * cnt), e, hsh ky >>> (32 : Nat), htg ky, slA (path ky hn ix), b ||| (7 : W) <<< (32 : Nat), t ||| v <<< (32 : Nat), q, nw i, t, v, b] ∧
    ∃ s2', Mid C s.mem s2'.mem (fun j => if j = path ky hn ix then enc cnt ky else sl j) cnt i 7 t v b (fl3 (flw p1' o1 false) (flw p2' o2 false) (flw p3' o3 false)) RR ∧ SameF s.ffi s2'.ffi ∧
      ∃ M Fr M' F', Cm M' F' ((ow M3).down Fr3.toNat, (ow M3).fdown Fr3.toNat) ∧ ow M = (ow (M1 ||| (M2 ||| M'))).clip RR ∧
        Fcut M Fr (min Fr1.toNat (min Fr2.toNat F'.toNat)) ∧ MRes C (nw (2 ^ 31 + 16 * cnt)) M Fr s2' s3) ?_ ?_
  · let TL : List W := [nw (2 ^ 31 + 16 * cnt), e, hsh ky >>> (32 : Nat), htg ky, slA (path ky hn ix), b ||| (7 : W) <<< (32 : Nat), t ||| v <<< (32 : Nat), q, nw i, t, v, b]
    let FW : W := ((s.mem (w1A t) ||| s.mem (w1A v) ||| s.mem (w1A b)) &&& (1 : W) <<< (40 : Nat)) ||| (s.mem (w1A t) &&& s.mem (w1A v) &&& s.mem (w1A b) &&& (2 : W) <<< (40 : Nat)) ||| (b ||| (7 : W) <<< (32 : Nat))
    let R5 : List W := FW :: s.mem (w1A b) :: s.mem (w1A v) :: s.mem (w1A t) :: TL
    refine wp_popS (wp_seqI (fun vs s3 => vs = nw (dr (NM.rng E)) :: R5 ∧ s3.mem = mA ∧ s3.ffi = s.ffi) ?_ ?_)
    · rw [pb.wo.rg]
      refine wp_ite (fun g => wp_pure ⟨?_, w3.symm, g2⟩) fun g => wp_ite (fun g3 => wp_pure ⟨?_, w3.symm, g2⟩) fun g3 => wp_pure ⟨?_, w3.symm, g2⟩
      · have : NM.rng E = 0 := nw_inj (by omega) (by decide) g
        rw [this]; rfl
      · have h0 : NM.rng E ≠ 0 := fun c => g (by rw [c]; rfl)
        have h1 : NM.rng E ≠ 65535 := fun c => g3 (by rw [c]; rfl)
        have : nw (NM.rng E) - 1 = nw (dr (NM.rng E)) := BitVec.eq_of_toNat_eq (by
          unfold dr; rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
        rw [this]
      · have : NM.rng E = 65535 := nw_inj (by omega) (by decide) (Decidable.byContradiction g3)
        rw [this]; rfl
    rintro vs s3 ⟨rfl, m5, g5⟩
    dsimp only [R5, TL]
    nrm
    refine wp_seqI (fun vs s4 => vs = nw (max (dr (NM.rng E)) (NM.rng T)) :: R5 ∧ s4.mem = mA ∧ s4.ffi = s.ffi) ?_ ?_
    · rw [pt.wo.rg]
      have mx := nw_max rd rt'
      refine wp_ite (fun g => wp_pure ⟨?_, m5, g5⟩) fun g => wp_pure ⟨?_, m5, g5⟩
      · rw [mx, ite_eq_left g]
      · rw [mx, ite_eq_right g]
    rintro vs s4 ⟨rfl, m6, g6⟩
    dsimp only [R5, TL]
    nrm
    refine wp_seqI (fun vs s4 => vs = nw RR :: R5 ∧ s4.mem = mA ∧ s4.ffi = s.ffi) ?_ ?_
    · rw [pv.wo.rg]
      have mx := nw_max (a := max (dr (NM.rng E)) (NM.rng T)) (by omega) rv'
      rw [show max (max (dr (NM.rng E)) (NM.rng T)) (NM.rng V) = RR by omega] at mx
      refine wp_ite (fun g => wp_pure ⟨?_, m6, g6⟩) fun g => wp_pure ⟨?_, m6, g6⟩
      · rw [mx, ite_eq_left g]
      · rw [mx, ite_eq_right g]
    rintro vs s5 ⟨rfl, m7, g7⟩
    dsimp only [R5, TL, FW]
    nrm
    rw [let_word pt.wo pv.wo pb.wo]
    refine wp_st64 (dom_w1 (N := nw (2 ^ 31 + 16 * cnt)) hA (by omega) (by omega) (by omega)).1 ?_
    generalize hs3 : (⟨upd1 s5.mem (nw (2 ^ 31 + 16 * cnt) + 8) _, s5.clock, s5.ffi⟩ : St σ) = s3
    have hm : Mid C s.mem s3.mem (fun j => if j = path ky hn ix then enc cnt ky else sl j) cnt i 7 t v b (fl3 (flw p1' o1 false) (flw p2' o2 false) (flw p3' o3 false)) RR := by
      rw [← hs3]
      show Mid C s.mem (upd1 s5.mem _ _) _ _ _ _ _ _ _ _ _
      rw [m7]; exact hmid 7 _ _ _
    have hφ : SameF s.ffi s3.ffi := by rw [← hs3]; show SameF s.ffi s5.ffi; rw [g7]; exact .refl _
    clear hs3
    -- the mask
    have wm3 := hm.wm h c27
    have mt := hm.msk h c27 t1 t2 pt.al pt.msk; have mv := hm.msk h c27 v1 v2 pv.al pv.msk; have mb := hm.msk h c27 b1 b2 pb.al pb.msk
    obtain ⟨wt, x1, x2⟩ := mt.two hA wm3
    obtain ⟨wv, y1, y2⟩ := mv.two hA wm3
    obtain ⟨wb, z1, z2⟩ := mb.two hA wm3
    obtain ⟨fit1, fit2⟩ := let_fit (E := E) (M2 := M3) (r1 := r1) fitA pb.val.mask.1 Fr3
    rw [← hRR] at fit1 fit2
    refine wp_ev (a := wt) (by exact x1) (wp_ev (a := wv) (by exact y1) (wp_ev (a := wb) (by exact z1) ?_))
    refine wp_ite (fun g => ?_) fun g => ?_
    · -- one of them is wide
      refine wp_popS (wp_seqI (fun vs s4 => ∃ M'' M' F0 F', Cm M' F' ((ow M3).down Fr3.toNat, (ow M3).fdown Fr3.toNat) ∧ ow (M'' ||| (M1 ||| M2)) = (ow (M1 ||| M2 ||| M')).clip RR ∧ (2 ^ 63 ≤ (M'' ||| (M1 ||| M2)).toNat → F0.toNat = F'.toNat) ∧
        (M''.toNat < 2 ^ 63 → F0 = 4294967295) ∧ vs = wb :: F0 :: M'' :: wv :: wt :: nw RR :: R5 ∧ Still s3 s4) ?_ ?_)
      · have nar : M3.toNat < 2 ^ 63 → ∀ s4, Still s3 s4 → ∃ M'' M' F0 F', Cm M' F' ((ow M3).down Fr3.toNat, (ow M3).fdown Fr3.toNat) ∧ ow (M'' ||| (M1 ||| M2)) = (ow (M1 ||| M2 ||| M')).clip RR ∧ (2 ^ 63 ≤ (M'' ||| (M1 ||| M2)).toNat → F0.toNat = F'.toNat) ∧
            (M''.toNat < 2 ^ 63 → F0 = 4294967295) ∧ wb :: 4294967295 :: M3 >>> (1 : Nat) :: wv :: wt :: nw RR :: R5 = wb :: F0 :: M'' :: wv :: wt :: nw RR :: R5 ∧ Still s3 s4 := fun lt s4 st =>
          ⟨_, _, _, _, Cm.down1 lt, fit1 lt, fun _ => rfl, fun _ => rfl, rfl, st⟩
        refine wp_ite (fun gb => ?_) fun gb => ?_
        · rcases z2 with ⟨u1, rfl⟩ | ⟨-, -, -, u3, -⟩
          · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at gb; omega
          refine wp_ev (a := M3) (by exact u3) (wp_ite (fun gc => ?_) fun gc => wp_pure (nar (by rw [BitVec.le_def, show (9223372036854775808 : W).toNat = 2 ^ 63 by decide] at gc; omega) _ ⟨rfl, rfl⟩))
          rw [BitVec.le_def, show (9223372036854775808 : W).toNat = 2 ^ 63 by decide] at gc
          obtain ⟨b4, b5⟩ := fit2 gc
          have cm := Cm.down2 (F := Fr3) gc n2
          obtain ⟨wb', f1, f2, -⟩ := mb.farAt wm3 gc
          obtain rfl := Option.some.inj (z1.symm.trans f1)
          refine wp_ev (a := Fr3) (by exact f2) (wp_ite (fun gd => ?_) fun gd => ?_) <;> rw [BitVec.lt_def, hRn, show (64 : W).toNat = 64 from rfl] at gd
          · refine wp_ite (fun g3 => wp_pure ?_) fun g3 => absurd (by rw [hRn]; exact gd) g3
            have b4 := b4 gd
            refine ⟨shM M3 Fr3 &&& ((1 : W) <<< RR - 1), _, _, _, cm, b4, fun q => ?_, fun _ => rfl, by rw [hRn]; rfl, rfl, rfl⟩
            have := ow_ovf.2 q
            rw [b4] at this
            unfold NM.Mask.clip at this
            rw [ite_eq_left (by omega)] at this
            exact nomatch this
          · refine wp_pure ⟨_, _, _, _, cm, b5 gd, fun _ => rfl, fun q => ?_, rfl, rfl, rfl⟩
            have := shM_nat M3 Fr3; omega
        · rcases z2 with ⟨u1, rfl⟩ | ⟨-, -, u2, -, -⟩
          · exact wp_pure (nar (by omega) _ ⟨rfl, rfl⟩)
          · exact absurd u2 gb
      rintro vs s4 ⟨M'', M', F0, F', d1, d2, d3, d4, rfl, m8, g8⟩
      have hF0 : F0.toNat ≤ 4294967295 := by
        by_cases c : M''.toNat < 2 ^ 63
        · rw [d4 c]; decide
        · have o1 := Nat.left_le_or (n := M''.toNat) (m := (M1 ||| M2).toNat)
          rw [d3 (by rw [BitVec.toNat_or]; omega), d1.2]
          show (ow M3).fdown Fr3.toNat ≤ _
          unfold NM.Mask.fdown NM.Mask.nofar
          by_cases c1 : (ow M3).ovf = true
          · rw [ite_eq_left c1]; split <;> omega
          · rw [ite_eq_right c1]; exact Nat.le_refl _
      dsimp only [R5, TL]
      nrm
      -- the bound and the mask of the type
      refine wp_seqI (fun vs s4 => ∃ F1 : W, F1.toNat = min F0.toNat Fr1.toNat ∧ vs = wb :: F1 :: M'' :: wv :: M1 :: nw RR :: R5 ∧ Still s3 s4) ?_ ?_
      · refine wp_ite (fun ga => ?_) fun ga => ?_
        · rcases x2 with ⟨u1, rfl⟩ | ⟨-, -, -, u3, -⟩
          · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at ga; omega
          refine wp_seqI (fun vs s4 => ∃ F1 : W, F1.toNat = min F0.toNat Fr1.toNat ∧ vs = wb :: F1 :: M'' :: wv :: wt :: nw RR :: R5 ∧ Still s3 s4) ?_ ?_
          · obtain ⟨wx, f1, f2, -⟩ := mt.bits wm3
            obtain rfl := Option.some.inj (x1.symm.trans f1)
            refine wp_ite (fun gc => ?_) fun gc => wp_pure ⟨F0, ?_, rfl, m8, g8⟩
            · obtain ⟨wy, f3, f4, -⟩ := mt.farAt wm3 (f2.1 gc)
              obtain rfl := Option.some.inj (x1.symm.trans f3)
              refine wp_ev (a := Fr1) (by show ld32 C s4.mem _ = _; rw [m8]; exact f4) (wp_ite (fun gd => wp_pure ⟨Fr1, ?_, rfl, m8, g8⟩) fun gd => wp_pure ⟨F0, ?_, rfl, m8, g8⟩) <;> (rw [BitVec.lt_def] at gd; omega)
            · have := n4.1 (Nat.lt_of_not_le fun q => gc (f2.2 q))
              rw [this, show (4294967295 : W).toNat = 4294967295 from rfl]; omega
          rintro vs s5 ⟨F1, e1, rfl, m9, g9⟩
          dsimp only [R5, TL]
          nrm
          exact wp_ev (a := M1) (by show ld64 C s5.mem _ = _; rw [m9]; exact u3) (wp_pure ⟨F1, e1, rfl, m9, g9⟩)
        · rcases x2 with ⟨u1, rfl⟩ | ⟨-, -, u2, -, -⟩
          · exact wp_pure ⟨F0, by rw [n4.1 (by omega), show (4294967295 : W).toNat = 4294967295 from rfl]; omega, rfl, m8, g8⟩
          · exact absurd u2 ga
      rintro vs s5 ⟨F1, e1, rfl, m9, g9⟩
      have hF1 : F1.toNat ≤ 4294967295 := by omega
      dsimp only [R5, TL]
      nrm
      -- the bound and the mask of the value
      refine wp_seqI (fun vs s4 => ∃ F2 : W, F2.toNat = min F1.toNat Fr2.toNat ∧ vs = wb :: F2 :: M'' :: M2 :: M1 :: nw RR :: R5 ∧ Still s3 s4) ?_ ?_
      · refine wp_ite (fun ga => ?_) fun ga => ?_
        · rcases y2 with ⟨u1, rfl⟩ | ⟨-, -, -, u3, -⟩
          · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at ga; omega
          refine wp_seqI (fun vs s4 => ∃ F2 : W, F2.toNat = min F1.toNat Fr2.toNat ∧ vs = wb :: F2 :: M'' :: wv :: M1 :: nw RR :: R5 ∧ Still s3 s4) ?_ ?_
          · obtain ⟨wx, f1, f2, -⟩ := mv.bits wm3
            obtain rfl := Option.some.inj (y1.symm.trans f1)
            refine wp_ite (fun gc => ?_) fun gc => wp_pure ⟨F1, ?_, rfl, m9, g9⟩
            · obtain ⟨wy, f3, f4, -⟩ := mv.farAt wm3 (f2.1 gc)
              obtain rfl := Option.some.inj (y1.symm.trans f3)
              refine wp_ev (a := Fr2) (by show ld32 C s5.mem _ = _; rw [m9]; exact f4) (wp_ite (fun gd => wp_pure ⟨Fr2, ?_, rfl, m9, g9⟩) fun gd => wp_pure ⟨F1, ?_, rfl, m9, g9⟩) <;> (rw [BitVec.lt_def] at gd; omega)
            · have := n5.1 (Nat.lt_of_not_le fun q => gc (f2.2 q))
              rw [this, show (4294967295 : W).toNat = 4294967295 from rfl]; omega
          rintro vs s6 ⟨F2, e2, rfl, m10, g10⟩
          dsimp only [R5, TL]
          nrm
          exact wp_ev (a := M2) (by show ld64 C s6.mem _ = _; rw [m10]; exact u3) (wp_pure ⟨F2, e2, rfl, m10, g10⟩)
        · rcases y2 with ⟨u1, rfl⟩ | ⟨-, -, u2, -, -⟩
          · exact wp_pure ⟨F1, by rw [n5.1 (by omega), show (4294967295 : W).toNat = 4294967295 from rfl]; omega, rfl, m9, g9⟩
          · exact absurd u2 ga
      rintro vs s6 ⟨F2, e2, rfl, m10, g10⟩
      dsimp only [R5, TL]
      nrm
      have hcut : Fcut (M'' ||| (M1 ||| M2)) F2 (min Fr1.toNat (min Fr2.toNat F'.toNat)) := by
        refine ⟨fun q => by rw [e2, e1, d3 q]; omega, fun q => ?_⟩
        have o1 := Nat.left_le_or (n := M''.toNat) (m := (M1 ||| M2).toNat); have o2 := Nat.right_le_or (n := M''.toNat) (m := (M1 ||| M2).toNat)
        have o3 := Nat.left_le_or (n := M1.toNat) (m := M2.toNat); have o4 := Nat.right_le_or (n := M1.toNat) (m := M2.toNat)
        rw [BitVec.toNat_or] at q; rw [BitVec.toNat_or] at o1 o2 q
        have w1 := d4 (by omega); have w2 := n4.1 (by omega); have w3 := n5.1 (by omega)
        refine BitVec.eq_of_toNat_eq ?_
        rw [e2, e1, w1, w2, w3]; rfl
      rw [show M'' ||| M1 ||| M2 = M'' ||| (M1 ||| M2) from BitVec.or_assoc _ _ _]
      refine wp_call ((nd_setmask_wp (s := s6.dec) (M := M'' ||| (M1 ||| M2)) (F := F2) hA hX ⟨hcut.2, by omega⟩ (by omega) (by omega) (by omega) (by show WmN s6.mem; rw [m10]; exact wm3) (.inr ⟨M3, Fr3, by show MW C s6.mem _ _ _; rw [m10]; exact mb⟩)
        (.inr ⟨M1, Fr1, by show MW C s6.mem _ _ _; rw [m10]; exact mt⟩) (.inr ⟨M2, Fr2, by show MW C s6.mem _ _ _; rw [m10]; exact mv⟩)).imp ?_ fun _ _ _ x => wp_throw x)
      intro _ s7 r
      refine wp_pure ⟨rfl, s3, hm, hφ, _, _, _, _, d1, by rw [d2, BitVec.or_assoc], hcut, ?_⟩
      have m4' : s6.dec.mem = s3.mem := m10
      exact ⟨r.ffi.trans g10, r.mw, fun N' M' F' n1 n2 na n3 hh => r.old N' M' F' n1 n2 na n3 (by rw [m4']; exact hh), by have := r.fr; rw [m4'] at this; exact this, r.n⟩
    · -- all are narrow
      rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl, BitVec.toNat_or, BitVec.toNat_or] at g
      have o1 := Nat.left_le_or (n := wt.toNat) (m := wv.toNat); have o2 := Nat.right_le_or (n := wt.toNat) (m := wv.toNat)
      have o3 := Nat.left_le_or (n := wt.toNat ||| wv.toNat) (m := wb.toNat); have o4 := Nat.right_le_or (n := wt.toNat ||| wv.toNat) (m := wb.toNat)
      obtain ⟨x3, rfl⟩ := x2.resolve_right fun c => by have := c.1; omega
      obtain ⟨y3, rfl⟩ := y2.resolve_right fun c => by have := c.1; omega
      obtain ⟨z3, rfl⟩ := z2.resolve_right fun c => by have := c.1; omega
      have f := fit1 (by omega)
      have e0 : wb >>> (1 : Nat) ||| wt ||| wv = wb >>> (1 : Nat) ||| (wt ||| wv) := BitVec.or_assoc _ _ _
      have lt : (wb >>> (1 : Nat) ||| (wt ||| wv)).toNat < 2 ^ 31 := by
        rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.or_lt_two_pow (by omega) (Nat.or_lt_two_pow x3 y3)
      rw [e0]
      obtain ⟨m', e1, e2⟩ := mst (C := C) (s := s3) (N := nw (2 ^ 31 + 16 * cnt)) (w := wb >>> (1 : Nat) ||| (wt ||| wv)) (M := wb >>> (1 : Nat) ||| (wt ||| wv)) (F := 4294967295) hA ⟨fun _ => rfl, by decide⟩ (by omega) (by omega) (by omega) (by omega) wm3 (.inl ⟨lt, rfl⟩)
      exact wp_upd (m := m') e1 (wp_pure ⟨rfl, s3, hm, hφ, _, _, _, _, Cm.down1 (by omega), by rw [f, BitVec.or_assoc], ⟨fun q => by omega, fun _ => rfl⟩, e2 _⟩)
  rintro vs s4 ⟨rfl, s3, hm, hφ, M, Fr, M', F', d1, d2, d3, hM⟩
  nrm
  -- the parameter sets
  have R := hm.rdy hA h c27 hφ hM hT hV pt pv
  have R' := hm.rdy hA h c27 hφ hM hV hE pv pb
  have fl8 : (fl3 (flw p1' o1 false) (flw p2' o2 false) (flw p3' o3 false)).toNat < 8 := by rw [fl3_eq]; exact flw_lt _ _ _
  refine wp_ev (a := nw j1) (by exact R.rf) (wp_ev (a := nw j2) (by exact R.ra) ?_)
  refine wp_call ((pun_wp (s := s4.dec) hA hX (hf.same R.ffi) R.sets R.pun R.la R.lb).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s5 ⟨u, ps', n', P', rfl, k1', hP, u1, u2⟩
  have hP : PuRes C ps n P s4 s5 ps' n' P' := ⟨hP.ffi, hP.fr, hP.nn, hP.pp, hP.ext, hP.sets, hP.pun⟩
  have rb5 : ld32 C s5.mem (118648471552 + b >>> (2 : Nat)) = some (nw j3) := by
    have a0 := pb.al; have a5 := psA_nat (N := b) (by omega); have a6 := align8_toNat (psA b)
    exact (ld32_congr (a := psA b) (by omega) (hP.fr _ fun c => by have := c.num; omega)).trans R'.ra
  refine wp_ev (a := nw j3) (by exact rb5) (wp_popS (wp_seqS ?_))
  refine wp_call ((pun_wp (s := s5.dec) hA hX (hf.same (R.ffi.trans hP.ffi)) hP.sets hP.pun k1' (Nat.lt_of_lt_of_le R'.lb hP.nn)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s6 ⟨u', ps2, n2', P2, rfl, k2', hP2, u3, u4⟩
  have hP2 : PuRes C ps' n' P' s5 s6 ps2 n2' P2 := ⟨hP2.ffi, hP2.fr, hP2.nn, hP2.pp, hP2.ext, hP2.sets, hP2.pun⟩
  rw [hP.ext j3 R'.lb] at u4
  have hval : NVal A env (ps2 u') (.letE T V E) (fl3 (flw p1' o1 false) (flw p2' o2 false) (flw p3' o3 false)) RR M Fr := by
    have q := pt.val.letE pv.val pb.val (fun x hx => u3 x (u1 x hx)) (fun x hx => u3 x (u2 x hx)) u4 d1 (M := M) (F := Fr) (by rw [hRR']; exact d2) d3
    rw [hRR'] at q; exact q
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  obtain ⟨m6, e1, e2⟩ := Mid.done hA h hr' (by decide) (by decide) t2 v2 b2 b2 fl8 hv hch (by rw [hky]; exact .inl ⟨ix, i1, i2, rfl⟩) (by rw [hky]; exact i3) hm hφ hM (hP.trans hP2) k2' hval
  exact wp_upd (m := m6) (by exact e1) (line_call (Q := Q) (hK _ (e2 s6.clock).dec) fun _ _ q => q)
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.fe_letn_wp
