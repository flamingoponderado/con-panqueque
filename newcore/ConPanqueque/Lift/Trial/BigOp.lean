import ConPanqueque.Lift.Trial.BigPow

/-!
# Trial: the operation table

`bg_binop`: the 14 binary operations in the order of `G_P_OPS`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

/-- What operation `op` computes (`beq` and `ble` give 0 or 1). -/
def binF (op a b : Nat) : Nat :=
  match op with
  | 0 => a + b
  | 1 => a - b
  | 2 => a * b
  | 3 => a ^ b
  | 4 => if a = b then 1 else 0
  | 5 => if a ≤ b then 1 else 0
  | 6 => a / b
  | 7 => a % b
  | 8 => Nat.gcd a b
  | 9 => a &&& b
  | 10 => a ||| b
  | 11 => a ^^^ b
  | 12 => a * 2 ^ b
  | _ => a / 2 ^ b

theorem Fd_bg_mul (h : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 109, 117, 108]) [a, b, c] = Nm.l_bg_mul C a b c := by
  unfold Fd; rw [Nm.F_bg_mul h]; rfl
theorem Fd_bg_limbs (h : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 108, 105, 109, 98, 115]) [a, b, c, d] = Nm.l_bg_limbs C a b c d := by
  unfold Fd; rw [Nm.F_bg_limbs h]; rfl
theorem Fd_bg_pow (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 112, 111, 119]) [a, b] = Nm.l_bg_pow C a b := by
  unfold Fd; rw [Nm.F_bg_pow h]; rfl

/-- The operations whose operands may lie in scratch slots. -/
def LinOp (op : Nat) : Prop := op = 0 ∨ op = 2 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 13

/-- **`bg_limbs`** -/
theorem bg_limbs_wp (hctx : CtxOK C Nm.prog Nm.exns) (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hR : Ref X) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep)
    {op : Nat} (ho : LinOp op) {x y d : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b) (hd : Dst C (off N) R d)
    (h7 : d.toNat + 4 * 33555456 ≤ 139720683520 ∨ 139854905344 ≤ d.toNat) : wp (Nm.l_bg_limbs C (nw op) x y d) (LPost C d (binF op a b) s) X s := by
  show wp (Nm.s_bg_limbs C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_limbs]
  simp only [Fd_bg_mul hctx]
  have go : ∀ {n : Nat} {M : PM σ W}, wp M (LPost C d n s) X s.dec → wp ((M.call (fun w => PM.pure (SR.retv w)) PM.throw).retS) (LPost C d n s) X s := fun h =>
    wp_retS (wp_call (h.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
  have T : ∀ {P : Prop} [Decidable P] {A B : PM σ W} {Q : W → St σ → Prop}, P → wp A Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_left hp]; exact h
  have F : ∀ {P : Prop} [Decidable P] {A B : PM σ W} {Q : W → St σ → Prop}, ¬ P → wp B Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_right hp]; exact h
  have hd' : BigC C s.dec.mem N off L keep := h
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · exact T (by decide) (go (bg_add_wp hC hB hR hd' hx hy hd))
  · exact F (by decide) (T (by decide) (go (bg_mul_wp hctx hC hB hD hR hd' hx hy hd h7)))
  · exact F (by decide) (F (by decide) (F (by decide) (go (bg_bitop_wp hC hB hd' 0 hx hy hd))))
  · exact F (by decide) (F (by decide) (F (by decide) (go (bg_bitop_wp hC hB hd' 1 hx hy hd))))
  · exact F (by decide) (F (by decide) (F (by decide) (go (bg_bitop_wp hC hB hd' 2 hx hy hd))))
  · exact F (by decide) (F (by decide) (T (by decide) (go (bg_shr_wp hC hB hd' hx hy hd))))

/-- A linear operation of the table: the limbs are made at the end of the pool. -/
theorem lin_wp (hctx : CtxOK C Nm.prog Nm.exns) (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {op : Nat} (ho : LinOp op) {x y : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b) :
    wp (Nm.l_bg_binop C (nw op) x y) (NPost C N off L keep (binF op a b) s) X s := by
  show wp (Nm.s_bg_binop C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_binop]
  simp only [Fd_bg_limbs hctx]
  have ho2 : (nw op).toNat = op ∧ op < 64 ∧ ¬ (11781 : W) >>> op &&& 1 = 0 := by rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [ite_eq_left (by rw [ho2.1]; exact ho2.2.1), ite_eq_right (by rw [ho2.1]; exact ho2.2.2)]
  refine wp_retS (wp_seqS (wp_call ((bg_out_wp (R := R) (s := s.dec) hC hB hD h).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro d s1 ⟨rfl, hd, h7⟩
  refine wp_popS (wp_call ((bg_limbs_wp hctx hC hB hD hR (s := St.dec s.dec) h ho hx hy hd h7).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s2 p
  exact wp_popS (wp_call ((LPost.mk (s := s) (s2 := s2.dec) hC hB hX p hd h hf rfl fun _ _ => rfl).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

/-- What `bg_opnd` leaves: a small number, or a scratch slot. -/
structure OPost (C : Ctx) (N : Nat) (off : Nat → Nat) (L : Nat → List Nat) (keep j r : Nat) (s : St σ) (w : W) (s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q, ¬ SOwn q → s'.mem q = s.mem q
  big : BigC C s'.mem N off L keep
  rep : (r < 2 ^ 32 ∧ w = nw r) ∨ (w = 1099511627776 ||| nw j ∧ RawAt C s'.mem j r)
  other : ∀ i n, i < 2 → i ≠ j → RawAt C s.mem i n → RawAt C s'.mem i n

/-- **`bg_opnd`** -/
theorem bg_opnd_wp (hctx : CtxOK C Nm.prog Nm.exns) (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    {op : Nat} (ho : LinOp op) {x y : W} {a b j : Nat} (hj : j < 2) (hx : NRep N L x a) (hy : NRep N L y b) :
    wp (Nm.l_bg_opnd C (nw op) x y (nw j)) (OPost C N off L keep j (binF op a b) s) X s := by
  show wp (Nm.s_bg_opnd C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_opnd]
  simp only [Fd_bg_limbs hctx]
  obtain ⟨r0, r1, r2, r3, r4⟩ := raw_nat hj
  have hd : Dst C (off N) False (139318018048 + nw j * 134221824) := .opnd hD hj
  generalize hdd : (139318018048 : W) + nw j * 134221824 = d at r3 hd ⊢
  refine wp_retS (wp_call ((bg_limbs_wp hctx hC hB hD hR (R := False) (s := s.dec) h ho (.inl hx) (.inl hy) hd (.inl (by omega))).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w ⟨m1, c1, f1⟩ p
  have hb1 := p.big hC hd h
  obtain ⟨e1, o1, out, n, g1, g2, g3, rfl, g5, g6⟩ := p
  have e1 : f1 = s.ffi := e1
  subst e1
  have o1 : ∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → ¬ (139720683520 ≤ q.toNat ∧ q.toNat < 139854905344) → ¬ (d.toNat ≤ q.toNat ∧ q.toNat < d.toNat + 4 * 33555456) → m1 q = s.mem q := o1
  have g1 : Src C m1 d out := g1
  have hb1 : BigC C m1 N off L keep := hb1
  have oS : ∀ q, ¬ SOwn q → m1 q = s.mem q := fun q hq => o1 q (fun c => hq (.inl (by omega))) (fun c => hq (.inr (.inl (by omega)))) (fun c => hq (.inr (.inl (by omega))))
  have oR : ∀ i n, i < 2 → i ≠ j → RawAt C s.mem i n → RawAt C m1 i n := fun i n hi hne hr => hr.frame hi fun q hq => o1 q (by omega) (by omega) (by omega)
  refine wp_popS (wp_seqI (fun vs s' => ∃ n', vs = [nw n', d, nw op, x, y, nw j] ∧ s'.mem = m1 ∧ s'.ffi = s.ffi ∧ n' ≤ n ∧ Top (out.take n') ∧ val (out.take n') = val (out.take n)) ?_ ?_)
  · exact wp_strip g1 g2 (by omega) (fun w => [w, d, nw op, x, y, nw j]) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 => ⟨n', rfl, rfl, rfl, h1, h2, h3⟩
  rintro vs ⟨m2, c2, f2⟩ ⟨n', rfl, z1, z2, z3, z4, z5⟩
  obtain rfl : m2 = m1 := z1
  obtain rfl : f2 = s.ffi := z2
  rw [g6] at z5
  have hl : (out.take n').length = n' := by rw [List.length_take]; omega
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun q => wp_pure ⟨rfl, oS, hb1, .inl ?_, oR⟩) fun q0 => wp_ite (fun q => ?_) fun q1 => ?_
  · obtain rfl : n' = 0 := nw_inj (by omega) (by decide) q
    rw [← z5]; exact ⟨by simp [val], by simp only [List.take_zero, val]; rfl⟩
  · obtain rfl : n' = 1 := nw_inj (by omega) (by decide) q
    obtain ⟨v, hv⟩ := get_of (l := out) (j := 0) (by omega)
    have r := g1.rd hv
    rw [at0] at r
    have h1 := val_take_succ hv
    have hvl := g1.lim.get hv
    refine wp_ev (a := nw v) (by exact r) (wp_pure ⟨rfl, oS, hb1, .inl ?_, oR⟩)
    rw [show 0 + 1 = 1 from rfl, z5] at h1
    simp [val] at h1
    rw [h1]; exact ⟨hvl, rfl⟩
  · have n2 : 2 ≤ n' := by
      have a1 : n' ≠ 0 := fun e => q0 (by rw [e]; rfl)
      have a2 : n' ≠ 1 := fun e => q1 (by rw [e]; rfl)
      omega
    rw [show (68719479424 : W) + nw j <<< (3 : Nat) = 68719479424 + nw (8 * j) by rw [shl3]]
    refine wp_st64 (hC.glob _ (by omega) (by omega) (by omega)) (wp_pure ?_)
    have u : ∀ q : W, q.toNat ≠ 68719479424 + 8 * j → upd1 m2 (68719479424 + nw (8 * j)) (nw n') q = m2 q := fun q hq => upd1_ne _ _ (ne_of_toNat (by omega))
    refine ⟨rfl, fun q hq => (u q fun c => hq (.inr (.inr (by omega)))).trans (oS q hq), hb1.frame hC fun q hq => u q (by have := bigOwn_range hq; omega),
      .inr ⟨rfl, out.take n', by rw [hl]; exact upd1_self _ _ _, ?_, z4, z5, by rw [hl]; exact n2, by rw [hl]; omega⟩, fun i n hi hne hr => (oR i n hi hne hr).frame hi fun q hq => u q (by omega)⟩
    rw [hdd]
    exact (g1.take n').congr fun q a1 a2 a3 => ld32_congr a1 (u _ (by have := align8_toNat q; omega))

/-- **`bg_nlimbs`** -/
theorem bg_nlimbs_wp (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : NRep N L x a) :
    wp (Nm.l_bg_nlimbs C x) (fun w s' => s' = s ∧ ∃ n, w = nw n ∧ n ≤ 2 ^ 25 ∧ a < 2 ^ (32 * n)) X s := by
  show wp (Nm.s_bg_nlimbs C _).1 _ _ _
  dsimp only [Nm.s_bg_nlimbs]
  rcases hx with ⟨h1, rfl⟩ | ⟨i, i1, i2, rfl, rfl⟩
  · refine wp_ite (fun q => absurd q (by rw [BitVec.le_def, nwT h1, show (4294967296 : W).toNat = 2 ^ 32 from rfl]; omega)) fun _ => wp_ite (fun q => wp_pure ⟨rfl, 0, rfl, by decide, ?_⟩) fun _ => wp_pure ⟨rfl, 1, rfl, by decide, h1⟩
    rw [nw_inj h1 (by decide) q]; decide
  · have hN := h.rep.n1
    have rB := rowB_toNat (i := i) (by omega)
    have rB8 := rowB_8 (i := i) (by omega)
    have rBs : 138512695296 + nw i <<< (4 : Nat) = rowB i := by rw [shl4]; rfl
    obtain ⟨z1, z2, z3⟩ := h.sz i i1 i2
    refine wp_ite (fun _ => ?_) fun q => absurd (by rw [BitVec.le_def, big_nat (by omega), show (4294967296 : W).toNat = 2 ^ 32 from rfl]; omega) q
    rw [big_low (by omega), rBs]
    refine wp_ev (a := nw (L i).length) (by
      show ld32 C s.mem _ = _
      rw [ld32_lo C _ _ (by omega), ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)), h.rep.r1 i i1 i2]
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      rw [lo32, bw_toNat (show (bhash (L i)).toNat < 2 ^ 32 from bhash_lt _) (by omega), BitVec.toNat_ofNat, nw_toNat (by omega)]; omega) (wp_pure ⟨rfl, _, rfl, z2, val_lt (h.lim i1 i2)⟩)

/-- One of the two products is added. -/
theorem mac_step (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x y d : W} {a b n1 n2 : Nat} (hx : NRep N L x a) (hy : NRep N L y b) (hd : Dst C (off N) False d)
    (ha : a < 2 ^ (32 * n1)) (hb : b < 2 ^ (32 * n2)) {out : List Nat} (hs : Src C s.mem d out) (hl : out.length ≤ 33555456) (hn : n1 + n2 ≤ out.length) (hT : val out + a * b < 2 ^ (32 * out.length))
    {V : List W} {f : List W → W} (hfv : f V = y) {g : List W → W} (hg : g V = d) {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hQ : ∀ s' out', s'.ffi = s.ffi → (∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → ¬ (d.toNat ≤ q.toNat ∧ q.toNat < d.toNat + 4 * 33555456) → s'.mem q = s.mem q) → Src C s'.mem d out' →
      out'.length = out.length → val out' = val out + a * b → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS fun x =>
      ((Nm.l_bg_ld C (f x) 1).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        PM.ev (fun s => ld64 C s.mem 68719478048) fun v => PM.ev (fun s => ld64 C s.mem 68719478056) fun v1 => PM.ev (fun s => ld64 C s.mem 68719478064) fun v2 => PM.ev (fun s => ld64 C s.mem 68719478072) fun v3 =>
          ((Nm.l_bg_mac C v v1 v2 v3 (g x)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X s := by
  refine wp_ldP (R := False) hC hB h (.inl hx) (.inl hy) hfv fun s1 pa pb la lb t hB1 => ?_
  have dl : 68719478096 ≤ d.toNat := by
    rcases hd.own with o | ⟨rfl, o⟩
    · omega
    · have := BLA_toNat (o := off N) (by omega); omega
  have hs1 : Src C s1.mem d out := hs.congr fun q q1 q2 q3 => ld32_congr q1 (t.same _ (by have := align8_toNat q; have := hd.slot.al; omega))
  have l1 := t.ta.le_len (N := n1) (by rw [t.va]; exact ha)
  have l2 := t.tb.le_len (N := n2) (by rw [t.vb]; exact hb)
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) ?_)))
  rw [hg]
  refine wp_seqS (wp_call ((bg_mac_wp (s := s1.dec) (m0 := s1.mem) hd.slot (by decide) ⟨hs1, fun _ _ => rfl⟩ hl (by decide) t.sa t.sb (hd.ap _ _ t.pla).dis (hd.ap _ _ t.plb).dis t.a8 t.b8 (by omega)
    (by rw [t.va, t.vb]; exact hT)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s2 ⟨e2, out', o1, o2, o3⟩
  exact wp_pure (hQ s2 out' (e2.trans t.ffi) (fun q q1 q2 => (o1.same q (by omega)).trans (t.same q q1)) o1.src o2 (by rw [o3, t.va, t.vb]))

/-- **`bg_mul2`** -/
theorem bg_mul2_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y z u : W} {a b c e : Nat} (hx : NRep N L x a) (hy : NRep N L y b) (hz : NRep N L z c) (hu : NRep N L u e) :
    wp (Nm.l_bg_mul2 C x y z u) (NPost C N off L keep (a * b + c * e) s) X s := by
  show wp (Nm.s_bg_mul2 C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_mul2]
  refine wp_retS (wp_call ((bg_nlimbs_wp (s := s.dec) hB h hx).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨rfl, n1, rfl, k1, v1⟩
  refine wp_popS (wp_call ((bg_nlimbs_wp (s := St.dec s.dec) hB h hy).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨rfl, n2, rfl, k2, v2⟩
  refine wp_popS (wp_call ((bg_nlimbs_wp (s := St.dec (St.dec s.dec)) hB h hz).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨rfl, n3, rfl, k3, v3⟩
  refine wp_popS (wp_seqI (fun vs s' => (∃ n4, vs = [nw n3, nw n4, nw n1 + nw n2, x, y, z, u] ∧ n4 ≤ 2 ^ 25 ∧ e < 2 ^ (32 * n4)) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
  · refine wp_call ((bg_nlimbs_wp (s := St.dec (St.dec (St.dec s.dec))) hB h hu).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s1 ⟨rfl, n4, rfl, k4, v4⟩
    exact wp_pure ⟨⟨n4, rfl, k4, v4⟩, rfl, rfl⟩
  rintro _ ⟨m1, c1, f1⟩ ⟨⟨n4, rfl, k4, v4⟩, e1, e2⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  rw [show nw n1 + nw n2 = nw (n1 + n2) from (BitVec.ofNat_add _ _).symm, show nw n3 + nw n4 = nw (n3 + n4) from (BitVec.ofNat_add _ _).symm]
  obtain ⟨M, hM⟩ : ∃ M, M = max (n1 + n2) (n3 + n4) := ⟨_, rfl⟩
  refine wp_seqI (fun vs s' => vs = [nw (n3 + n4), nw n4, nw M, x, y, z, u] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨?_, rfl, rfl⟩) fun q => wp_pure ⟨?_, rfl, rfl⟩
    · have q : (nw (n1 + n2)).toNat < (nw (n3 + n4)).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q
      rw [show M = n3 + n4 by omega]
    · have q : ¬ (nw (n1 + n2)).toNat < (nw (n3 + n4)).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q
      rw [show M = n1 + n2 by omega]
  rintro _ ⟨m1, c2, f1⟩ ⟨rfl, e1, e2⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_ite (fun _ => wp_throw (hR _)) fun q => ?_
  have q : ¬ ((33554432 : W) + 1).toNat < (nw M).toNat := q
  rw [show ((33554432 : W) + 1).toNat = 33554433 from rfl, nwT (by omega)] at q
  rw [show nw M + 1 = nw (M + 1) from (BitVec.ofNat_add _ _).symm]
  refine wp_call ((bg_out_wp (R := False) (s := St.dec ⟨s.mem, c2, s.ffi⟩) hC hB hD h).imp ?_ fun _ _ _ x => wp_throw x)
  rintro d s1 ⟨rfl, hd, -⟩
  have l0 : (List.replicate ((M + 1 + 1) / 2 * 2) 0).length = (M + 1 + 1) / 2 * 2 := List.length_replicate
  -- everything written so far lies at the place of the result, or in the cells of the operands
  let O : St σ → Prop := fun s' => s'.ffi = s.ffi ∧ ∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → ¬ (d.toNat ≤ q.toNat ∧ q.toNat < d.toNat + 4 * 33555456) → s'.mem q = s.mem q
  have big : ∀ {s' : St σ}, O s' → BigC C s'.mem N off L keep := fun {s'} o => h.frame' hC fun q hq hn => by
    have := bigOwn_range hq
    refine o.2 q (by omega) fun c => ?_
    rcases hd.own with o | ⟨rfl, o⟩
    · omega
    · have := BLA_toNat (o := off N) (by omega); omega
  let V : List W := [d, nw (n3 + n4), nw n4, nw (M + 1), x, y, z, u]
  refine wp_popS (wp_seqI (fun vs s' => vs = V ∧ O s' ∧ Src C s'.mem d (List.replicate ((M + 1 + 1) / 2 * 2) 0)) ?_ ?_)
  · refine wp_call ((bg_zero_wp (s := St.dec (St.dec ⟨s.mem, c2, s.ffi⟩)) hd.slot (by omega) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
    exact fun _ s1 ⟨e1, e2⟩ => wp_pure ⟨rfl, ⟨e1, fun q _ q2 => e2.same q (by omega)⟩, e2.src⟩
  rintro _ s1 ⟨rfl, o1, hs1⟩
  have pM : ∀ {i j : Nat}, i + j ≤ M → 2 ^ (32 * i) * 2 ^ (32 * j) ≤ 2 ^ (32 * M) := fun hij => by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have b1 : a * b < 2 ^ (32 * M) := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' v1 v2) (pM (by omega))
  have b2 : c * e < 2 ^ (32 * M) := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' v3 v4) (pM (by omega))
  have bM : 2 ^ (32 * M) * 2 ≤ 2 ^ (32 * ((M + 1 + 1) / 2 * 2)) := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  refine mac_step hC hB (big o1) (V := V) (f := fun x => x.getD 5 0) (g := fun x => x.getD 0 0) hx hy hd v1 v2 hs1 (by rw [l0]; omega) (by rw [l0]; omega) (by rw [l0, val_zeros]; omega) rfl rfl fun s2 out2 e2 o2 hs2 l2 vv2 => ?_
  rw [l0] at l2
  rw [val_zeros, Nat.zero_add] at vv2
  have o2 : O s2 := ⟨e2.trans o1.1, fun q q1 q2 => (o2 q q1 q2).trans (o1.2 q q1 q2)⟩
  refine mac_step hC hB (big o2) (V := V) (f := fun x => x.getD 7 0) (g := fun x => x.getD 0 0) hz hu hd v3 v4 hs2 (by omega) (by omega) (by rw [l2, vv2]; omega) rfl rfl fun s3 out3 e3 o3 hs3 l3 vv3 => ?_
  rw [l2] at l3
  rw [vv2] at vv3
  have o3 : O s3 := ⟨e3.trans o2.1, fun q q1 q2 => (o3 q q1 q2).trans (o2.2 q q1 q2)⟩
  -- the limbs above the sum are zero
  have vt : val (out3.take (M + 1)) = a * b + c * e := by
    have h3 := val_split out3 (M + 1) (by omega)
    rw [vv3] at h3
    have b3 : 2 ^ (32 * M) * 2 ≤ 2 ^ (32 * (M + 1)) := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rcases Nat.eq_zero_or_pos (val (out3.drop (M + 1))) with c | c
    · rw [c] at h3; omega
    · have : 2 ^ (32 * (M + 1)) * 1 ≤ 2 ^ (32 * (M + 1)) * val (out3.drop (M + 1)) := Nat.mul_le_mul_left _ c
      omega
  obtain ⟨m3, c3, f3⟩ := s3
  refine wp_seqI (fun vs s' => (∃ n', vs = [d, nw (n3 + n4), nw n4, nw n', x, y, z, u] ∧ n' ≤ M + 1 ∧ val (out3.take n') = a * b + c * e) ∧ s'.mem = m3 ∧ s'.ffi = f3) ?_ ?_
  · exact wp_strip hs3 (n := M + 1) (by omega) (by omega) (fun w => [d, nw (n3 + n4), nw n4, w, x, y, z, u]) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 => ⟨⟨n', rfl, h1, h3.trans vt⟩, rfl, rfl⟩
  rintro _ ⟨m4, c4, f4⟩ ⟨⟨n', rfl, w1, w2⟩, e4, e5⟩
  obtain rfl : m4 = m3 := e4
  obtain rfl : f4 = f3 := e5
  refine wp_ite (fun _ => wp_throw (hR _)) fun q3 => ?_
  have q3 : ¬ (33554432 : W).toNat < (nw n').toNat := q3
  rw [show (33554432 : W).toNat = 33554432 from rfl, nwT (by omega)] at q3
  have p : LPost C d (a * b + c * e) s (nw n') (St.dec ⟨m4, c4, f4⟩) := ⟨o3.1, fun q q1 _ q3 => o3.2 q q1 q3, out3, n', hs3, by omega, by omega, rfl, by omega, w2⟩
  exact wp_call ((p.mk hC hB hX hd h hf rfl fun _ _ => rfl).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)

/-- **`bg_binop`** -/
theorem bg_binop_wp (hctx : CtxOK C Nm.prog Nm.exns) (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {op : Nat} (ho : op < 14) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) :
    wp (Nm.l_bg_binop C (nw op) x y) (NPost C N off L keep (binF op a b) s) X s := by
  have lin : LinOp op → wp (Nm.l_bg_binop C (nw op) x y) (NPost C N off L keep (binF op a b) s) X s := fun lo => lin_wp (R := False) hctx hC hB hD hX hR h hf lo (.inl hx) (.inl hy)
  by_cases lo : LinOp op
  · exact lin lo
  clear lin
  show wp (Nm.s_bg_binop C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_binop]
  simp only [Fd_bg_pow hctx]
  have sm : ∀ {p : Prop} [Decidable p] {s' : St σ}, BigC C s'.mem N off L keep → s'.ffi = s.ffi → (∀ q, ¬ SOwn q → s'.mem q = s.mem q) →
      NPost C N off L keep (if p then 1 else 0) s (if p then 1 else 0) s' := fun {p} _ {s'} h1 h2 h3 =>
    ⟨by rw [h2]; exact .refl _, fun q _ q2 => h3 q q2, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h1, by split <;> exact .inl ⟨by decide, rfl⟩⟩
  have go : ∀ {n : Nat} {M : PM σ W}, wp M (NPost C N off L keep n s) X s.dec → wp (M.call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (NPost C N off L keep n s)) X s := fun h =>
    wp_call (h.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)
  have hd : BigC C s.dec.mem N off L keep := h
  have hf' : DropOk s.dec.ffi relName := hf
  have T : ∀ {P : Prop} [Decidable P] {A B : PM σ SR} {Q : SR → St σ → Prop}, P → wp A Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_left hp]; exact h
  have F : ∀ {P : Prop} [Decidable P] {A B : PM σ SR} {Q : SR → St σ → Prop}, ¬ P → wp B Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_right hp]; exact h
  have T0 : ∀ {P : Prop} [Decidable P] {A B : PM σ W} {Q : W → St σ → Prop}, P → wp A Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_left hp]; exact h
  have st : ∀ {P P' : Prop} [Decidable P] [Decidable P'] {V : List W} {B : PM σ SR} {K : List W → PM σ SR} {Q : W → St σ → Prop}, P → P' → wp (K V) (retQ Q) X s →
      wp (if P then ((if P' then PM.pure (SR.norm V) else B).seqS K).retS else PM.fault) Q X s := fun hp hp' h => by
    rw [ite_eq_left hp, ite_eq_left hp']; exact wp_retS (wp_seqS (wp_pure h))
  match op, ho with
  | 0, _ => exact absurd (.inl rfl) lo
  | 1, _ => exact st (by decide) (by decide) (T (by simp only [List.getD_cons_zero]; decide) (T (by simp only [List.getD_cons_zero]; decide) (go (bg_sub_wp hC hB hD hX hd hf' hx hy))))
  | 2, _ => exact absurd (.inr (.inl rfl)) lo
  | 3, _ => exact st (by decide) (by decide) (T (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (T (by simp only [List.getD_cons_zero]; decide) (go (bg_pow_wp hctx hC hB hD hX hR hd hf' hx hy)))))
  | 4, _ =>
    refine st (by decide) (by decide) (T (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (T (by simp only [List.getD_cons_zero]; decide) (wp_pure ?_)))))
    have : (if x = y then (1 : W) else 0) = if a = b then 1 else 0 := by simp only [hx.eq h hy]
    show NPost C N off L keep _ s (if x = y then (1 : W) else 0) s
    rw [this]; exact sm h rfl fun _ _ => rfl
  | 5, _ =>
    refine st (by decide) (by decide) (T (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (wp_call ((bg_cmp_wp (s := s.dec) hC hB h hx hy).imp ?_ fun _ _ _ x => wp_throw x))))))
    rintro w s1 ⟨e1, e2, rfl⟩
    have : (if cmpW a b < 2 then (1 : W) else 0) = if a ≤ b then 1 else 0 := by
      rcases Nat.lt_trichotomy a b with c | c | c
      · rw [cmpW_lt c, ite_eq_left (show a ≤ b by omega)]; rfl
      · rw [cmpW_eq c, ite_eq_left (show a ≤ b by omega)]; rfl
      · rw [cmpW_gt c, ite_eq_right (show ¬ a ≤ b by omega)]; rfl
    refine wp_pure ?_
    show NPost C N off L keep _ s (if cmpW a b < 2 then (1 : W) else 0) s1
    rw [this]; exact sm (h.frame hC fun q hq => e2 q fun c => c.out hq) e1 e2
  | 6, _ => exact st (by decide) (by decide) (F (by simp only [List.getD_cons_zero]; decide) (T (by simp only [List.getD_cons_zero]; decide) (go (bg_divmod_wp hC hB hD hX hd hf' hx hy 0))))
  | 7, _ => exact st (by decide) (by decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (T (by simp only [List.getD_cons_zero]; decide) (go (bg_divmod_wp hC hB hD hX hd hf' hx hy 1)))))
  | 8, _ => exact st (by decide) (by decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (T (by simp only [List.getD_cons_zero]; decide) (go (bg_gcd_wp hC hB hD hX hd hf' hx hy))))))
  | 9, _ => exact absurd (.inr (.inr (.inl rfl))) lo
  | 10, _ => exact absurd (.inr (.inr (.inr (.inl rfl)))) lo
  | 11, _ => exact absurd (.inr (.inr (.inr (.inr (.inl rfl))))) lo
  | 12, _ => exact st (by decide) (by decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (F (by simp only [List.getD_cons_zero]; decide) (go (bg_shl_wp hC hB hD hX hR hd hf' hx hy))))))
  | 13, _ => exact absurd (.inr (.inr (.inr (.inr (.inr rfl))))) lo

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_binop_wp
#print axioms ConPanqueque.Lift.Big.bg_opnd_wp
#print axioms ConPanqueque.Lift.Big.bg_mul2_wp
