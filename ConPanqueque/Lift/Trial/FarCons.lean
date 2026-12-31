import ConPanqueque.Lift.Trial.LvlStart

/-!
# Trial: `far_cons`

The slots of a frame beyond the 63rd are a list of cells, shared through the table `T_FAR`.  `FarTab`: the table and the counter of the cells.
**`far_cons_wp`**: the program's `far_cons` gives the cell of `v` over `next`: the stored one, or a new one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell FarOK farL newCell farJump farSame)

variable {σ : Type}

def GFC : W := 68719477792

/-- The key of a cell in `T_FAR`. -/
def farK (I : IdMap) (v next : Nat) : W := pair (I.V v + 1) (nw next)

/-- **The table and the counter of the cells.** -/
structure FarTab (C : Ctx) (m : W → W) (I : IdMap) (cells : Array FCell) : Prop where
  cnt : m GFC = nw cells.size
  tab : ∃ f, T64.Map64 C m nFAR.d nFAR.p 25 f ∧
    (∀ k, f k ≠ 0 → ∃ c x, 0 < c ∧ cells[c]? = some x ∧ k = farK I x.v x.next ∧ f k = nw c) ∧
    ∀ c x, 0 < c → cells[c]? = some x → f (farK I x.v x.next) = nw c

/-- What `far_cons` may write. -/
def FcOwn (q : W) : Prop := AreaFC q ∨ q = GFC ∨ T64.Own nFAR.d nFAR.p 25 q

/-- The words `dv` are the depths of the values. -/
structure DvOK (C : Ctx) (m : W → W) (I : IdMap) (nv : Nat) (dv : Nat → Nat) : Prop where
  z : dv 0 = 0
  lt : ∀ v, v < nv → dv v < 2 ^ 32
  rd : ∀ v, v ≠ 0 → v < nv → ld32 C m (I.V v <<< (5 : Nat) + 12) = some (nw (dv v))

/-- What is needed of the ids of the values. -/
structure VIds (I : IdMap) (nv : Nat) : Prop where
  z : I.V 0 = 0
  lt : ∀ v, v < nv → (I.V v).toNat < 2 ^ 28
  inj : ∀ u v, u < nv → v < nv → I.V u = I.V v → u = v

theorem layFAR {C : Ctx} (hG : Region.Dom C) : T64.Lay C nFAR.d nFAR.p 25 := lay16 hG (by decide)

theorem VIds.succ {I : IdMap} {nv v : Nat} (h : VIds I nv) (hv : v < nv) : (I.V v + 1).toNat = (I.V v).toNat + 1 := by
  have := h.lt v hv
  exact addK _ 1 (by omega)

theorem VIds.key {I : IdMap} {nv : Nat} (h : VIds I nv) {v v' n n' : Nat} (hv : v < nv) (hv' : v' < nv) (hn : n < 2 ^ 32) (hn' : n' < 2 ^ 32)
    (e : farK I v n = farK I v' n') : v = v' ∧ n = n' := by
  have h1 := h.succ hv; have h2 := h.succ hv'; have h3 := h.lt v hv; have h4 := h.lt v' hv'
  obtain ⟨q1, q2⟩ := pair_inj (by omega) (by rw [nw_toNat hn]; exact hn) (by omega) (by rw [nw_toNat hn']; exact hn') e
  refine ⟨h.inj v v' hv hv' (BitVec.eq_of_toNat_eq ?_), nw_inj hn hn' q2⟩
  have := congrArg BitVec.toNat q1; omega

theorem rowC_words {c : Nat} (h : c < 2 ^ 25) : (rowC c).toNat = 142807662592 + 32 * c ∧ (rowC c + 4).toNat = 142807662592 + 32 * c + 4 ∧
    (rowC c + 8).toNat = 142807662592 + 32 * c + 8 ∧ (rowC c + 12).toNat = 142807662592 + 32 * c + 12 ∧ (rowC c + 16).toNat = 142807662592 + 32 * c + 16 := by
  have e := rowC_toNat h
  exact ⟨e, by rw [← e]; exact addK _ 4 (by omega), by rw [← e]; exact addK _ 8 (by omega), by rw [← e]; exact addK _ 12 (by omega),
    by rw [← e]; exact addK _ 16 (by omega)⟩

theorem FarRow.same {C : Ctx} {m m' : W → W} {I : IdMap} {nv c : Nat} {x : FCell} (h : FarRow C m I nv c x) (hc : c < 2 ^ 25)
    (e : ∀ q : W, q.toNat % 4 = 0 → 142807662592 + 32 * c ≤ q.toNat → q.toNat < 142807662592 + 32 * c + 32 → ld32 C m' q = ld32 C m q) :
    FarRow C m' I nv c x := by
  obtain ⟨r0, r4, r8, r12, r16⟩ := rowC_words hc
  obtain ⟨d, hd⟩ := h.vd
  exact ⟨(e _ (by omega) (by omega) (by omega)).trans h.v, (e _ (by omega) (by omega) (by omega)).trans h.next,
    (e _ (by omega) (by omega) (by omega)).trans h.jump, (e _ (by omega) (by omega) (by omega)).trans h.len,
    ⟨d, (e _ (by omega) (by omega) (by omega)).trans hd⟩, h.lt⟩

/-- The test on the lengths, in words. -/
theorem lens_eq {a b c : Nat} (ha : a < 2 ^ 32) (hb : b ≤ a) (hc : c ≤ b) : (nw a - nw b = nw b - nw c) ↔ (a - b == b - c) = true := by
  have e1 : (nw a - nw b).toNat = a - b := by rw [BitVec.toNat_sub, nw_toNat ha, nw_toNat (by omega)]; omega
  have e2 : (nw b - nw c).toNat = b - c := by rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega)]; omega
  rw [beq_iff_eq]
  exact ⟨fun q => by rw [← e1, ← e2, q], fun q => BitVec.eq_of_toNat_eq (by rw [e1, e2, q])⟩

set_option maxHeartbeats 1000000 in
/-- **`far_cons`.** -/
theorem far_cons_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true)
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {I : IdMap} {nv : Nat} {cells : Array FCell} (hI : VIds I nv) (hR : FarRep C s.mem I nv cells)
    (hO : FarOK cells) (hT : FarTab C s.mem I cells) (hf : DropOk s.ffi relName) {v next : Nat} (hv : v < nv) (hn : next < cells.size)
    (hd : v ≠ 0 → ∃ d, ld32 C s.mem (I.V v <<< (5 : Nat) + 12) = some d) :
    wp (Nm.l_far_cons C (I.V v) (nw next)) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ c cells', w = nw c ∧ 0 < c ∧ c < cells'.size ∧
      farL cells' c = v :: farL cells next ∧ cells.size ≤ cells'.size ∧ (∀ i, i < cells.size → farL cells' i = farL cells i) ∧
      FarOK cells' ∧ FarRep C s'.mem I nv cells' ∧ FarTab C s'.mem I cells' ∧
      (∀ dv, DvOK C s.mem I nv dv → FarD C s.mem cells nv dv → FarD C s'.mem cells' nv dv) ∧ ∀ q, ¬ FcOwn q → s'.mem q = s.mem q) X s := by
  have hsz := hR.sz
  have hvl := hI.lt v hv; have hv1 := hI.succ hv
  have nl : ∀ {i : Nat}, i < 2 ^ 25 → (nw i).toNat = i := fun hi => nw_toNat (by omega)
  have hnl : (nw next).toNat = next := nl (by omega)
  obtain ⟨hcnt, f, t1, t2, t3⟩ := hT
  have cl : ∀ {c : Nat} {x : FCell}, cells[c]? = some x → c < 2 ^ 25 := fun hx => Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hx).1 hsz
  have xn : ∀ {c : Nat} {x : FCell}, 0 < c → cells[c]? = some x → x.next < 2 ^ 32 := fun hc hx => by
    have := hO.dec _ _ hx hc; have := cl hx; omega
  have k0 : farK I v next ≠ 0 := fun q => by
    have := congrArg BitVec.toNat q
    rw [farK, pair_toNat (by omega) (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  unfold Nm.l_far_cons
  show wp (Nm.s_far_cons C _ _).1 _ _ _
  dsimp only [Nm.s_far_cons]
  refine wp_retS (wp_call ((T64.tab_get_wp (s := s.dec) (layFAR hG) t1 k0).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w ⟨m0, c0, f0⟩ ⟨rfl, e1, e2⟩
  obtain rfl : m0 = s.mem := e1
  obtain rfl : f0 = s.ffi := e2
  refine wp_ite (fun hw => ?_) fun hw => wp_pure ?_
  case refine_2 =>
    obtain ⟨c, x, c1, c2, c3, c4⟩ := t2 _ hw
    obtain ⟨rfl, rfl⟩ := hI.key hv (hR.row c x c1 c2).lt (by omega) (xn c1 c2) c3
    exact ⟨.refl _, c, cells, c4, c1, (Array.getElem?_eq_some_iff.mp c2).1, NM.L2.farL_cell hO.dec c2 c1, Nat.le_refl _, fun _ _ => rfl, hO, hR,
      ⟨hcnt, f, t1, t2, t3⟩, fun _ _ q => q, fun _ _ => rfl⟩
  have hw : f (farK I v next) = 0 := hw
  have hnone : ∀ (c : Nat) (x : FCell), cells[c]? = some x → 0 < c → ¬ (x.v = v ∧ x.next = next) := by
    rintro c x hx hc ⟨rfl, rfl⟩
    have := (t3 c x hc hx).symm.trans hw
    have hc32 : c < 2 ^ 32 := by have := cl hx; omega
    have e0 : c = 0 := nw_inj hc32 (by decide) this
    omega
  have hdG : C.dom GFC = true := hG.glob _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw cells.size) (by show ld64 C s.mem GFC = _; rw [ld64, ite_eq_left hdG, hcnt]) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hs25 : cells.size < 2 ^ 25 := by
    have q : ¬ (33554432 : W).toNat ≤ (nw cells.size).toNat := q
    rw [nw_toNat (by omega), show (33554432 : W).toNat = 33554432 from rfl] at q; omega
  clear q
  rw [hw]
  generalize hy : newCell cells v next = y
  have hyv : y.v = v := by rw [← hy]; rfl
  have hyn : y.next = next := by rw [← hy]; rfl
  let dO : W → Prop := fun d => (next = 0 → d = 0) ∧ (next ≠ 0 → ld32 C s.mem (rowC next + 16) = some d)
  refine wp_popS (wp_seqI (fun vs s' => (⟨s.mem, c0, s.ffi⟩ : St σ) = s' ∧ ∃ d len, dO d ∧ y.len = len + 1 ∧ len < 2 ^ 25 ∧
    vs = [d, nw y.jump, nw len, nw cells.size, 0, farK I v next, I.V v, nw next]) ?_ ?_)
  · -- length and jump of the new cell
    refine wp_ite (fun q => wp_pure ⟨rfl, 0, 0, ⟨fun _ => rfl, fun c => absurd (nw_inj (by omega) (by decide) q) c⟩, ?_, by decide, ?_⟩) fun q => ?_
    · obtain rfl : next = 0 := nw_inj (by omega) (by decide) q
      rw [← hy]; rfl
    · obtain rfl : next = 0 := nw_inj (by omega) (by decide) q
      rw [← hy]; rfl
    have hn0 : next ≠ 0 := fun e => q (by rw [e]; rfl)
    obtain ⟨nx, hnx⟩ := NM.L2.get_of_lt hn
    have hr := hR.row next nx (Nat.pos_of_ne_zero hn0) hnx
    obtain ⟨dn, hdn⟩ := hr.vd
    have hdO : dO dn := ⟨fun c => absurd c hn0, fun _ => hdn⟩
    have ln := hO.len next nx hnx (Nat.pos_of_ne_zero hn0)
    have ln2 := farL_len (cells := cells) next
    have hylen : y.len = nx.len + 1 := by rw [← hy]; simp [newCell, hn0, hnx]
    have hyj : y.jump = farJump cells next := by rw [← hy]; simp [newCell, hn0]
    refine wp_ev (a := nw nx.len) (by exact hr.len) (wp_ev (a := dn) (by exact hdn) (wp_ev (a := nw nx.jump) (by exact hr.jump) ?_))
    have hj := hO.jump next nx hnx (Nat.pos_of_ne_zero hn0)
    have hjl : nx.jump < 2 ^ 25 := by rcases hj with h | h <;> omega
    refine wp_ite (fun q => wp_pure ⟨rfl, dn, nx.len, hdO, hylen, by omega, ?_⟩) fun q => ?_
    · have : nx.jump = 0 := nw_inj (by omega) (by decide) q
      have ej : y.jump = next := by rw [hyj]; simp [farJump, hnx, this]
      rw [ej]; rfl
    have hj0 : nx.jump ≠ 0 := fun e => q (by rw [e]; rfl)
    rcases hj with h | ⟨j1, d1, j2, j3⟩
    · exact absurd h hj0
    obtain ⟨jc, hjc⟩ := NM.L2.get_of_lt (show nx.jump < cells.size by omega)
    have hrj := hR.row nx.jump jc (Nat.pos_of_ne_zero hj0) hjc
    have lj := hO.len _ jc hjc (Nat.pos_of_ne_zero hj0)
    have lj2 : jc.len ≤ nx.len := by rw [lj, ln, j3, List.length_drop]; omega
    refine wp_ev (a := nw jc.len) (by exact hrj.len) (wp_ev (a := nw jc.jump) (by exact hrj.jump) (wp_popS ?_))
    have hjj := hO.jump _ jc hjc (Nat.pos_of_ne_zero hj0)
    have hjjl : jc.jump < 2 ^ 25 := by rcases hjj with h | h <;> omega
    refine wp_seqI (fun vs s' => (⟨s.mem, c0, s.ffi⟩ : St σ) = s' ∧ ∃ l3, l3 ≤ jc.len ∧
      l3 = (if jc.jump = 0 then 0 else ((cells[jc.jump]?).map (·.len)).getD 0) ∧
      vs = [nw l3, nw jc.jump, nw jc.len, nw nx.jump, dn, nw next, nw nx.len, nw cells.size, 0, farK I v next, I.V v, nw next]) ?_ ?_
    · refine wp_ite (fun q => wp_pure ⟨rfl, 0, Nat.zero_le _, ?_, rfl⟩) fun q => ?_
      · rw [ite_eq_left (nw_inj (by omega) (by decide) q)]
      · have hjj0 : jc.jump ≠ 0 := fun e => q (by rw [e]; rfl)
        rcases hjj with h | ⟨i1, d2, i2, i3⟩
        · exact absurd h hjj0
        obtain ⟨jj, hjjc⟩ := NM.L2.get_of_lt (show jc.jump < cells.size by omega)
        have hrjj := hR.row jc.jump jj (Nat.pos_of_ne_zero hjj0) hjjc
        have ljj := hO.len _ jj hjjc (Nat.pos_of_ne_zero hjj0)
        exact wp_ev (a := nw jj.len) (by exact hrjj.len) (wp_pure ⟨rfl, jj.len, by rw [ljj, lj, i3, List.length_drop]; omega,
          by rw [ite_eq_right hjj0, hjjc]; rfl, rfl⟩)
    · rintro vs s' ⟨rfl, l3, l4, l5, rfl⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
      have hsame : (nw nx.len - nw jc.len = nw jc.len - nw l3) ↔ farSame cells nx jc = true := by
        unfold farSame; rw [← l5]; exact lens_eq (by omega) lj2 l4
      have hjump : y.jump = if farSame cells nx jc then jc.jump else next := by
        rw [hyj]; simp [farJump, hnx, hj0, hjc]
      refine wp_ite (fun q => wp_pure ⟨rfl, dn, nx.len, hdO, hylen, by omega, ?_⟩) fun q => wp_pure ⟨rfl, dn, nx.len, hdO, hylen, by omega, ?_⟩
      · rw [hjump, ite_eq_left (hsame.mp q)]; rfl
      · rw [hjump, ite_eq_right fun e => q (hsame.mpr e)]; rfl
  rintro vs s' ⟨rfl, d0, len, hd0, hlen, hl25, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_seqI (fun vs s' => (⟨s.mem, c0, s.ffi⟩ : St σ) = s' ∧ ∃ d,
    ((v = 0 ∧ d = d0) ∨ (v ≠ 0 ∧ ∃ d', ld32 C s.mem (I.V v <<< (5 : Nat) + 12) = some d' ∧ d = if d0 < d' then d' else d0)) ∧
    vs = [d, nw y.jump, nw len, nw cells.size, 0, farK I v next, I.V v, nw next]) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, d0, .inl ⟨hI.inj v 0 hv (by omega) (Eq.trans q hI.z.symm), rfl⟩, rfl⟩) fun q => ?_
    have hv0 : v ≠ 0 := fun e => q (by rw [e]; exact hI.z)
    obtain ⟨d', hd'⟩ := hd hv0
    exact wp_ev (a := d') (by exact hd') (wp_ite (fun c => wp_pure ⟨rfl, d', .inr ⟨hv0, d', hd', (ite_eq_left c).symm⟩, rfl⟩)
      fun c => wp_pure ⟨rfl, d0, .inr ⟨hv0, d', hd', (ite_eq_right c).symm⟩, rfl⟩)
  rintro vs s' ⟨rfl, d, hdd, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨r0, r4, r8, r12, r16⟩ := rowC_words hs25
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have G : GFC.toNat = 68719477792 := rfl
  have dA : ∀ q : W, 142807662592 ≤ q.toNat → q.toNat < 142807662592 + 2 ^ 30 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hF _ (by omega) ⟨by omega, by omega⟩
  obtain ⟨n1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s.mem) (a := rowC cells.size) (I.V v) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := n1) (a := rowC cells.size + 4) (nw next) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n3, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := n2) (a := rowC cells.size + 8) (nw y.jump) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n4, x1, x2, x3, x4⟩ := st32_frame (C := C) (m := n3) (a := rowC cells.size + 12) (nw len + 1) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n5, y1, y2, y3, y4⟩ := st32_frame (C := C) (m := n4) (a := rowC cells.size + 16) d (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n6, z1, z2, z3, z4⟩ := st64_frame (C := C) (m := n5) (a := GFC) (nw cells.size + 1) hdG
  refine wp_upd (m := n1) (by exact u1) (wp_upd (m := n2) (by exact v1) (wp_upd (m := n3) (by exact w1) (wp_upd (m := n4) (by exact x1)
    (wp_upd (m := n5) (by exact y1) (wp_upd (m := n6) (by exact z1) (wp_popS (wp_seqS ?_)))))))
  have a0 := hal (rowC cells.size); have a4 := hal (rowC cells.size + 4); have a8 := hal (rowC cells.size + 8)
  have a12 := hal (rowC cells.size + 12); have a16 := hal (rowC cells.size + 16)
  have o64 : ∀ q : W, q ≠ GFC → ¬ AreaFC q → n6 q = s.mem q := fun q q1 q2 => by
    unfold AreaFC at q2
    rw [z4 q q1, y4 q (ne_of_toNat (by omega)), x4 q (ne_of_toNat (by omega)), w4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega)),
      u4 q (ne_of_toNat (by omega))]
  have g6 : ∀ q : W, q.toNat % 4 = 0 → 142807662592 ≤ q.toNat → ld32 C n6 q = ld32 C n5 q := fun q q1 q2 =>
    z3 q q1 (ne_of_toNat (by rw [hal]; omega))
  have o32 : ∀ c, c < cells.size → ∀ q : W, q.toNat % 4 = 0 → 142807662592 + 32 * c ≤ q.toNat → q.toNat < 142807662592 + 32 * c + 32 →
      ld32 C n6 q = ld32 C s.mem q := fun c hc q q1 q2 q3 => by
    rw [g6 q q1 (by omega), y3 q q1 (ne_of_toNat (by omega)), x3 q q1 (ne_of_toNat (by omega)), w3 q q1 (ne_of_toNat (by omega)),
      v3 q q1 (ne_of_toNat (by omega)), u3 q q1 (ne_of_toNat (by omega))]
  have tN : ∀ q, T64.Own nFAR.d nFAR.p 25 q → q ≠ GFC ∧ ¬ AreaFC q := fun q hq => by
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    unfold T64.Own at hq
    exact ⟨fun e => by rw [e, G] at hq; omega, fun e => by unfold AreaFC at e; omega⟩
  have lo : ∀ k, k < 2 ^ 32 → lo32 (nw k) = nw k := fun k hk => lo32_small (by rw [nw_toNat hk]; exact hk)
  refine wp_call ((T64.tab_put_wp (s := St.dec ⟨n6, c0, s.ffi⟩) hX (layFAR hG)
    (t1.frame (layFAR hG) fun q hq => o64 q (tN q hq).1 (tN q hq).2) k0 hf).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s4 ⟨p1, p2, p3⟩
  have p3 : ∀ q, ¬ T64.Own nFAR.d nFAR.p 25 q → s4.mem q = n6 q := p3
  rw [lo _ (by omega)] at p2
  have hold : ∀ q : W, q.toNat % 4 = 0 → 142807662592 ≤ q.toNat → q.toNat < 142807662592 + 2 ^ 30 → ld32 C s4.mem q = ld32 C n6 q :=
    fun q q1 q2 q3 => ld32_congr q1 (p3 _ fun c => (tN _ c).2 ⟨by rw [hal]; omega, by rw [hal]; omega⟩)
  obtain ⟨k1, k2, k3⟩ := hO.cons hn hnone
  rw [hy] at k1 k2 k3
  have hnew : (cells.push y)[cells.size]? = some y := by simp
  have hyjl : y.jump < 2 ^ 32 := by
    rcases k1.jump _ y hnew hO.pos with h | h <;> omega
  refine wp_pure (wp_pure ⟨p1, cells.size, cells.push y, rfl, hO.pos, by simp, k2, by simp, k3, k1, ⟨by rw [Array.size_push]; omega, fun c x hc hx => ?_⟩,
    ⟨?_, _, p2, fun k hk => ?_, fun c x hc hx => ?_⟩, fun dv hdv hfd => ?_, fun q hq => ?_⟩)
  rotate_right 2
  · have hsw : ld32 C s4.mem (rowC cells.size + 16) = some (lo32 d) := by
      rw [hold _ (by omega) (by omega) (by omega), g6 _ (by omega) (by omega), y2]
    have hcs : (cells.push y).size = cells.size + 1 := Array.size_push ..
    have bnd : ∀ c, c < cells.size → depL dv (farL cells c) < 2 ^ 32 := fun c hc =>
      Nat.lt_of_le_of_lt (depL_le (n := 2 ^ 32 - 1) fun x hx => by have := hdv.lt x (hfd.lt c hc x hx); omega) (by decide)
    have e0 : d0 = nw (depL dv (farL cells next)) := by
      by_cases h0 : next = 0
      · rw [hd0.1 h0, h0]; rfl
      · exact Option.some.inj ((hd0.2 h0).symm.trans (hfd.rd next (Nat.pos_of_ne_zero h0) hn))
    have ed : d = nw (max (dv v) (depL dv (farL cells next))) := by
      rcases hdd with ⟨rfl, rfl⟩ | ⟨h0, d', k1, rfl⟩
      · rw [hdv.z, Nat.max_eq_right (Nat.zero_le _)]; exact e0
      · have e1 : d' = nw (dv v) := Option.some.inj (k1.symm.trans (hdv.rd v h0 hv))
        rw [e0]
        have := mstep_nw (g := fun _ => d') (x := 0) (bnd next hn) (hdv.lt v hv) e1
        rw [Nat.max_comm]; exact this
    refine ⟨by omega, fun c hc x hx => ?_, fun c c0 hc => ?_⟩
    · by_cases e : c = cells.size
      · rw [e, k2] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hv
        · exact hfd.lt next hn x hx
      · rw [k3 c (by omega)] at hx; exact hfd.lt c (by omega) x hx
    · by_cases e : c = cells.size
      · rw [e, hsw, k2, ed]
        exact congrArg some (lo32_small (by
          have := bnd next hn; have := hdv.lt v hv
          rw [nw_toNat (by omega)]; omega))
      · obtain ⟨-, -, -, -, s16⟩ := rowC_words (c := c) (by omega)
        rw [k3 c (by omega), ← hfd.rd c c0 (by omega)]
        exact (hold _ (by omega) (by omega) (by omega)).trans (o32 c (by omega) _ (by omega) (by omega) (by omega))
  rotate_left
  · rcases NM.L2.get_push_cases hx with hx | ⟨rfl, rfl⟩
    · have hcl := (Array.getElem?_eq_some_iff.mp hx).1
      exact (hR.row c x hc hx).same (by omega) fun q q1 q2 q3 => (hold q q1 (by omega) (by omega)).trans (o32 c hcl q q1 q2 q3)
    · refine ⟨?_, ?_, ?_, ?_, ⟨lo32 d, ?_⟩, by rw [hyv]; exact hv⟩
      · rw [hold _ (by omega) (by omega) (by omega), g6 _ (by omega) (by omega), y3 _ (by omega) (ne_of_toNat (by omega)), x3 _ (by omega) (ne_of_toNat (by omega)),
          w3 _ (by omega) (ne_of_toNat (by omega)), v3 _ (by omega) (ne_of_toNat (by omega)), u2, lo32_small (by omega), hyv]
      · rw [hold _ (by omega) (by omega) (by omega), g6 _ (by omega) (by omega), y3 _ (by omega) (ne_of_toNat (by omega)), x3 _ (by omega) (ne_of_toNat (by omega)),
          w3 _ (by omega) (ne_of_toNat (by omega)), v2, lo _ (by omega), hyn]
      · rw [hold _ (by omega) (by omega) (by omega), g6 _ (by omega) (by omega), y3 _ (by omega) (ne_of_toNat (by omega)), x3 _ (by omega) (ne_of_toNat (by omega)),
          w2, lo _ hyjl]
      · have e : nw len + 1 = nw (len + 1) := ConPanqueque.Lift.Lvl.nw_succ (by omega)
        rw [hold _ (by omega) (by omega) (by omega), g6 _ (by omega) (by omega), y3 _ (by omega) (ne_of_toNat (by omega)), x2, e, lo _ (by omega), hlen]
      · rw [hold _ (by omega) (by omega) (by omega), g6 _ (by omega) (by omega), y2]
  · rw [p3 _ fun c => (tN _ c).1 rfl, z2, Array.size_push]; exact ConPanqueque.Lift.Lvl.nw_succ (by omega)
  · unfold T64.fset at hk ⊢
    split at hk
    · rename_i e
      rw [ite_eq_left e]
      exact ⟨cells.size, y, hO.pos, hnew, by rw [e, hyv, hyn], rfl⟩
    · rename_i e
      rw [ite_eq_right e]
      obtain ⟨c, x, c1, c2, c3, c4⟩ := t2 k hk
      exact ⟨c, x, c1, NM.L2.get_push_old c2, c3, c4⟩
  · unfold T64.fset
    rcases NM.L2.get_push_cases hx with hx | ⟨rfl, rfl⟩
    · rw [ite_eq_right, t3 c x hc hx]
      intro e
      obtain ⟨e1, e2⟩ := hI.key (hR.row c x hc hx).lt hv (xn hc hx) (by omega) e
      exact hnone c x hx hc ⟨e1, e2⟩
    · rw [hyv, hyn]; exact ite_eq_left rfl
  · simp only [FcOwn, not_or] at hq
    rw [p3 q hq.2.2, o64 q hq.2.1 hq.1]

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.far_cons_wp
