import ConPanqueque.Lift.Trial.BkKf

/-!
# Trial: the inductive hypotheses of a constructor

**`Kx.genIhs`** (`ind_gen_ihs`): one hypothesis per recursive field, of a minor premise (types over the motives) or of a rule (values over the recursors).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- A telescope that is long enough has domains at every spine. -/
theorem doms_some : ∀ (as : List Expr) {e : Expr}, (e.stripPis as.length).isSome = true → ∃ ds B, instMax as e = some (ds, B)
  | [], e, _ => ⟨[], e, rfl⟩
  | a :: as, .forallE d b, h => by
    have h' : (b.stripPis as.length).isSome = true := by simpa [Expr.stripPis] using h
    obtain ⟨ds, B, e⟩ := doms_some as (e := b.instantiate1 a) (ConLeche.Expr.stripPis_instantiate1_isSome _ 0 h')
    exact ⟨d :: ds, B, by unfold instMax; rw [e]; rfl⟩

theorem recL_le (ks : List ClassField) (n : Nat) : (recL ks n).length ≤ n := by
  unfold recL; exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)

theorem recL_ord {ks : List ClassField} (h : ∀ j (hj : j < ks.length), ks[j] = .ordinary) (n : Nat) : recL ks n = [] := by
  unfold recL
  refine List.filterMap_eq_nil_iff.2 fun i _ => ?_
  have : ks.getD i .ordinary = .ordinary := by
    rw [List.getD_eq_getElem?_getD]
    by_cases c : i < ks.length
    · rw [List.getElem?_eq_getElem c]; exact h i c
    · rw [List.getElem?_eq_none (by omega)]; rfl
  rw [this]

/-- The hypotheses `Rs` of the first recursive fields. -/
def IhL (lam : Bool) (Ms : List TargetMajor) (hd : Nat → Option Expr) (ws fvs : List Expr) (d : Nat) (L : List (Nat × Nat × Nat)) (Rs : List Expr) : Prop :=
  Rs.length = L.length ∧ ∀ l (h : l < L.length) (h' : l < Rs.length), ∃ Hd, hd L[l].2.1 = some Hd ∧ IhOk lam (Ms.getD L[l].2.1 default).nPc (Ms.getD L[l].2.1 default).nIdx L[l].2.2 Hd (ws.getD L[l].1 default) (fvs.getD L[l].1 default) (if lam then d else d + l) Rs[l]

theorem IhL.snoc {lam : Bool} {Ms : List TargetMajor} {hd : Nat → Option Expr} {ws fvs : List Expr} {d : Nat} {L : List (Nat × Nat × Nat)} {Rs : List Expr} (h : IhL lam Ms hd ws fvs d L Rs) {i t tele : Nat} {Hd R : Expr} (h1 : hd t = some Hd)
    (h2 : IhOk lam (Ms.getD t default).nPc (Ms.getD t default).nIdx tele Hd (ws.getD i default) (fvs.getD i default) (if lam then d else d + Rs.length) R) : IhL lam Ms hd ws fvs d (L ++ [(i, t, tele)]) (Rs ++ [R]) := by
  obtain ⟨a, b⟩ := h
  refine ⟨by rw [List.length_append, List.length_append, a]; rfl, fun l hl hl' => ?_⟩
  by_cases c : l < L.length
  · rw [List.getElem_append_left c, List.getElem_append_left (by omega)]; exact b l c (by omega)
  · rw [List.length_append, List.length_singleton] at hl
    obtain rfl : l = L.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, a, List.getElem_cons_zero]
    exact ⟨Hd, h1, a ▸ h2⟩

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_gen_ihs (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 105, 104, 115]) [a, b, c, d, e, f] = Nm.l_ind_gen_ihs C a b c d e f := by unfold Fd; rw [Nm.F_ind_gen_ihs hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}
variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

/-- An array stays where its half words do. -/
theorem Kx.Ts.keepR {x : Kx V G g0 s} {y : Kx V G g0 s'} {p : W} {ts : List Expr} (h : x.Ts p ts) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hf : ∀ j, j < ts.length → ld32 C s'.mem (ad4 p j) = ld32 C s.mem (ad4 p j)) : y.Ts p ts := by
  obtain ⟨ws, h1, h2⟩ := h
  refine ⟨ws, fun j hj => ?_, hl.dens h2⟩
  obtain ⟨⟨a, b, c⟩, d⟩ := h1 j hj
  exact ⟨⟨a, b, Nat.le_trans c hl.top⟩, (hf j (h2.1 ▸ hj)).trans d⟩

/-- Two arrays, one after the other. -/
theorem Kx.Ts.append {x : Kx V G g0 s} {p : W} {as bs : List Expr} (ha : x.Ts p as) (hb : x.Ts (ad4 p as.length) bs) (hB : x.Buf p (as.length + bs.length)) (hn : as.length + bs.length < 2 ^ 32) : x.Ts p (as ++ bs) := by
  obtain ⟨u, u1, u2, u3⟩ := ha
  obtain ⟨v, v1, v2, v3⟩ := hb
  refine ⟨u ++ v, fun j hj => ?_, by rw [List.length_append, List.length_append, u2, v2], fun j hj hj' => ?_⟩
  · rw [List.length_append] at hj ⊢
    refine ⟨⟨hB.1, hB.2.1, by rw [u2, v2]; exact hB.2.2⟩, ?_⟩
    by_cases c : j < u.length
    · rw [List.getElem_append_left c]; exact (u1 j c).2
    · rw [List.getElem_append_right (by omega)]
      have := (v1 (j - u.length) (by omega)).2
      rw [ad4_ad4 p (by omega) (by omega) (by omega), show as.length + (j - u.length) = j by omega] at this
      exact this
  · rw [List.length_append] at hj
    by_cases c : j < u.length
    · rw [List.getElem_append_left c, List.getElem_append_left (by omega)]; exact u3 j c (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [u2]
      exact v3 (j - as.length) (by omega) (by omega)

/-- **The heads of the hypotheses**: the motives' variables, or the recursors at the rule prefix. -/
def Kx.IhM (x : Kx V G g0 s) (Ms : List TargetMajor) (js : List Nat) (nP : Nat) (recof rlvls : W) : Bool → (Nat → Option Expr) → Prop
  | false, hd => recof = 0 ∧ ∀ t, t < Ms.length → hd t = some (slV nP (js.getD t 0))
  | true, hd => recof ≠ 0 ∧ ∃ (rl : List Level) (PV : List Expr) (rf : Nat → Option Name), x.Ls rlvls rl ∧ s.mem 292057776512 = nw PV.length ∧ PV.length < 2 ^ 32 ∧ x.Ts (s.mem 292057776552) PV ∧
      ∀ t, t < Ms.length → (∃ w, ld32 C s.mem (ad4 recof t) = some w ∧ (w ≠ 0 → ∃ r, x.Nm (w - 1) r ∧ rf t = some r)) ∧ (283467841536 ≤ (ad4 recof t).toNat ∧ (ad4 recof t).toNat % 4 = 0 ∧ (ad4 recof t).toNat < x.top) ∧ hd t = (rf t).map fun r => (Expr.const r rl).mkAppN PV

theorem Kx.IhM.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {recof rlvls : W} {lam : Bool} {hd : Nat → Option Expr} (h : x.IhM Ms js nP recof rlvls lam hd) (hl : x.Le x.top NoW y) : y.IhM Ms js nP recof rlvls lam hd := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776800 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) id
  cases lam with
  | false => exact h
  | true =>
    obtain ⟨h0, rl, PV, rf, h1, h2, h3, h4, h5⟩ := h
    refine ⟨h0, rl, PV, rf, hl.lvs h1, (c _ (by decide)).trans h2, h3, by rw [c _ (by decide)]; exact hl.ts h4 (Nat.le_refl _), fun t ht => ?_⟩
    obtain ⟨⟨w, w1, w2⟩, ⟨b1, b2, b3⟩, w3⟩ := h5 t ht
    exact ⟨⟨w, (hl.hw (Nat.le_refl _) b2 b1 b3).trans w1, fun q => (w2 q).imp fun _ q => ⟨hl.nm q.1, q.2⟩⟩, ⟨b1, b2, Nat.lt_of_lt_of_le b3 hl.top⟩, w3⟩

/-- **The half words below `o` are kept.** -/
def Blw (C : Ctx) (m m' : W → W) (o : Nat) : Prop := ∀ a : W, a.toNat % 4 = 0 → 283467841536 ≤ a.toNat → a.toNat < o → ld32 C m' a = ld32 C m a

theorem Blw.trans {m m' m'' : W → W} {o : Nat} (h : Blw C m m' o) (h' : Blw C m' m'' o) : Blw C m m'' o := fun a a1 a2 a3 => (h' a a1 a2 a3).trans (h a a1 a2 a3)

theorem Kx.Le.blw {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) {o : Nat} (ho : o ≤ x.top) : Blw C s.mem s'.mem o := fun a a1 a2 a3 => hl.hw hk a1 a2 (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_gen_ihs`.** -/
theorem Kx.genIhs (x : Kx V G g0 s) {x0 : Kx V G g0 s0} (h : x0.GnS Ms js ty nP el) (hl : x0.Le x0.top NoW x) {i0 : Nat} (hi0 : i0 < 2 ^ 20) {Y : ClassCtor} {n : Nat} (hY : x0.CcR (ccN i0) Y n) (hkt : ∀ i (h : i < Y.kinds.length) t n, Y.kinds[i] = .recursive t n → t < Ms.length)
    {fv : W} {ds : List (Nat × Expr)} (hf : x0.Ts fv (fvL ds)) (hdl : ds.length = Y.nF) {recof rlvls : W} {lam : Bool} {hd : Nat → Option Expr} (hM : x0.IhM Ms js nP recof rlvls lam hd) {dn : Nat} (hdn : dn + Y.nF < 2 ^ 30) {out : W} (hb : x.Buf out Y.nF) (hk : x0.top ≤ out.toNat / 8 * 8) :
    wp (Nm.l_ind_gen_ihs C (ccN i0) fv (nw dn) recof rlvls out) (fun w s' => ∃ y : Kx V G g0 s', x.Le x0.top NoW y ∧ Blw C s.mem s'.mem out.toNat ∧ ∃ ws Rs, targetPiDomsWith (fvL ds) Y.tyN = some ws ∧ w = nw Rs.length ∧ y.Ts out Rs ∧ IhL lam Ms hd ws (fvL ds) dn (recL Y.kinds Y.nF) Rs) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨d', fvs', R', hop⟩ := hY.op
  obtain ⟨D, BD, hD⟩ := doms_some (fvL ds) (e := Y.tyN) (by rw [fvL_len, hdl]; exact ConLeche.Sem.stripPis_isSome_of_openPisAtFvars _ hop)
  have hD' := instMax_doms hD
  have x8 := x.t8
  have hnF := hY.nF.2
  have hkl := hY.kl
  have hkx : x0.top ≤ x.top := hl.top
  -- the row in a later state
  have row : ∀ {s2 : St σ} {z : Kx V G g0 s2}, x0.Le x0.top NoW z → z.CcR (ccN i0) Y n := fun l => hY.keep hi0 l (Nat.le_refl _) fun _ _ _ q => q
  have hrx := row hl
  dsimp only [Nm.l_ind_gen_ihs, Nm.s_ind_gen_ihs]
  refine wp_ev (by exact hrx.nr) (wp_ite (fun q => wp_pure ?_) fun _ => ?_)
  · have hk0 : kdN Y.kinds = 0 := nw_inj (a := kdN Y.kinds) (b := 0) (by have := kdN_le Y.kinds; omega) (by decide) q
    refine ⟨x, .refl _, fun _ _ _ _ => rfl, D, [], hD', rfl, .nil, ?_⟩
    rw [recL_ord (kdN_zero hk0)]
    exact ⟨rfl, fun l h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨tN, tN1, tN2⟩ := hY.tN
  have cc0 : ∀ {s2 : St σ} {z : Kx V G g0 s2}, x0.Le x0.top NoW z → ld64 C s2.mem (ccN i0) = some (s0.mem (ccN i0)) := fun {s2 z} l => by
    have e := ccN_nat hi0 (o := 0) (by decide)
    rw [show ccN i0 + 0 = ccN i0 from BitVec.add_zero _, show (0 : W).toNat = 0 from rfl] at e
    exact (ld64_dom (G.hA _ (by omega) (by omega) (by omega))).trans (congrArg some (l.ps _ (by unfold Pst; omega) id))
  refine wp_ev (by exact hrx.nF.1) (wp_ev (by exact cc0 hl) (wp_retS (wp_call ((x.dec.room1 (n := Y.nF) (by omega)).imp (fun q s1 ⟨y, y1', q1, q2⟩ => ?_) fun _ _ _ q => wp_throw q))))
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have q1 : q.toNat = x.top := q1
  clear y1'
  have x0y : x0.Le x0.top NoW y := hl.trans (y1.mono hkx fun _ q => q) (Nat.le_refl _)
  have x0yd := x0y.trans (y.le_dec (k := x0.top) (Z := NoW)) (Nat.le_refl _)
  obtain ⟨tN', tNa, tNb⟩ := (row x0y).tN
  refine wp_ev (by exact tNa) (wp_popS (wp_seqS ?_))
  rw [Fd_ix_inst_pis G.hctx, show nw Y.nF = nw (fvL ds).length by rw [fvL_len, hdl]]
  have hfB := hf
  refine wp_call ((y.dec.instPis (as := fvL ds) (T := Y.tyN) (by rw [fvL_len, hdl]; omega) (fun a ha => ?_) ((y.le_dec (k := 0) (Z := NoW)).den tNb) (x0yd.ts hf (Nat.le_refl _)) (out := q) (.inr ⟨q2.1, q2.2.1, by rw [fvL_len, hdl]; have := q2.2.2; show _ ≤ y.top; omega⟩) (fun _ i j hi hj e => ?_) (k := x.top) (.inr (by omega)) y1.top).imp (fun w s2 ⟨z, z1', z2⟩ => ?_) fun _ _ _ q => wp_throw q)
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha; rfl
  · rw [fvL_len, hdl] at hi hj
    have b1 := hf.bd (by rw [fvL_len, hdl]; omega)
    rw [fvL_len, hdl] at b1
    have e2 := congrArg BitVec.toNat e
    have hy := y.th; have q3 := q2.2.2
    rw [ad4_toNat (by omega), ad4_toNat (by omega)] at e2
    omega
  have z1 : x.Le x.top NoW z := (y1.trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans z1' (Nat.le_refl _)
  have hzy : y.top ≤ z.top := z1'.top
  clear z1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_pure ?_
  obtain ⟨-, D2, B2, c1, c2, -, c4⟩ := z2.resolve_left fun h => w0 h.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hD.symm.trans c1))
  have c4 := c4 fun h => by have := congrArg BitVec.toNat h; rw [q1] at this; have : (0 : W).toNat = 0 := rfl; have := q2.2.1; omega
  have hDl : D.length = Y.nF := by rw [c2, fvL_len, hdl]
  have oB := hb.2.2
  have x0z := hl.trans (z1.mono hkx fun _ q => q) (Nat.le_refl _)
  rw [show nw (fvL ds).length = nw Y.nF by rw [fvL_len, hdl]]
  refine wp_popS (wp_seqS ?_)
  generalize hkp : s0.mem (ccN i0) = kp
  refine wp_count (a := 1) (b := 4) (n := Y.nF) (by omega) (fun i vs s5 => i ≤ Y.nF ∧ ∃ (Rs : List Expr) (z : Kx V G g0 s5), vs = [nw Rs.length, nw i, q, kp, nw Y.nF, ccN i0, fv, nw dn, recof, rlvls, out] ∧ x.Le x0.top NoW z ∧ Blw C s.mem s5.mem out.toNat ∧ x.top + 4 * (Y.nF + 1) ≤ z.top ∧ z.Ts q D ∧ z.Ts out Rs ∧ IhL lam Ms hd D (fvL ds) dn (recL Y.kinds i) Rs)
    (fun i vs s2 ⟨h, _, _, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, [], z, rfl, z1.mono hkx fun _ q => q, z1.blw (Nat.le_refl _) (by omega), ?_, c4, .nil, rfl, fun l h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, Rs, z, rfl, z1, z2, -, -, z5, z6⟩
    exact wp_pure ⟨z, z1, z2, D, Rs, hD', rfl, z5, z6⟩
  · have := z1.top; have := q2.2.2; omega
  rintro i vs s5 hi ⟨-, Rs, u, rfl, u1, u2, u3, u4, u5, u6⟩
  have x0u := hl.trans u1 (Nat.le_refl _)
  have ud := u.le_dec (k := u.top) (Z := NoW)
  have x0ud := x0u.trans (u.le_dec (k := x0.top) (Z := NoW)) (Nat.le_refl _)
  obtain ⟨kf, kf1, kf2⟩ := hY.kd
  rw [hkp] at kf1
  have kf1 := x0ud.wa kf1 (Nat.le_refl _)
  have hik : i < Y.kinds.length := by omega
  obtain ⟨k1, k2, k3, k4⟩ := kf2 i hik
  obtain ⟨a1, a2⟩ := ad8 (p := kp) (i := i) (by omega)
  have hRl : Rs.length ≤ i := by rw [u6.1]; exact recL_le _ _
  have eks : Y.kinds.getD i .ordinary = Y.kinds[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hik]; rfl
  refine wp_ev (a := nw (kdC Y.kinds[i])) (by show ld32 C s5.dec.mem (kp + nw i <<< (3 : Nat)) = _; rw [a1, ← k1]; exact kf1.2 _ (by omega)) (wp_popS (wp_seqS ?_))
  have hxu := u1.top
  have hBu : u.Buf out Y.nF := ⟨hb.1, hb.2.1, by omega⟩
  have eq1 : (nw (0 + 1) : W) = 1 := rfl
  cases hki : Y.kinds[i] with
  | ordinary =>
    refine wp_ite (fun _ => wp_pure (wp_pure ?_)) fun q => absurd rfl q
    refine ⟨hi, Rs, u.dec, ?_, u1.trans u.le_dec (by omega), u2, u3, u4, u5, ?_⟩
    · show [nw Rs.length, nw i + 1, _, _, _, _, _, _, _, _, _] = _
      rw [e1]
    · rw [recL_succ, eks, hki]; exact (List.append_nil _).symm ▸ u6
  | recursive t tele =>
    rw [hki] at k1 k2 k3 k4
    have k1 : kf (2 * i) = nw (t + 1) := k1
    have k2 : kf (2 * i + 1) = nw tele := k2
    have k3 : t + 1 < 2 ^ 32 := k3
    have k4 : tele < 2 ^ 32 := k4
    have ht := hkt i hik t tele hki
    have et : nw (t + 1) - 1 = nw t := by rw [← nwA]; exact BitVec.add_sub_cancel ..
    have eM : Ms.getD t default = Ms[t] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
    show wp (ite (nw (t + 1) = 0) _ _) _ _ _
    refine wp_ite (fun q => absurd (nw_inj (a := t + 1) (b := 0) k3 (by decide) q) (Nat.succ_ne_zero _)) fun _ => ?_
    obtain ⟨wt, wt1, wt2⟩ := u4.ld (j := i) (by omega)
    obtain ⟨fw, fw1, fw2⟩ := (x0u.ts hf (Nat.le_refl _)).ld (j := i) (by rw [fvL_len]; omega)
    rw [getDE (d := default)] at wt2 fw2
    refine wp_ev (a := nw tele) (by show ld32 C s5.dec.mem (kp + nw i <<< (3 : Nat) + 4) = _; rw [a2, ← k2]; exact kf1.2 _ (by omega)) (wp_ev (a := wt) (by exact wt1) (wp_ev (a := fw) (by exact fw1) (wp_popS (wp_seqS ?_))))
    refine wp.imp (Q := fun r s6 => ∃ (v : Kx V G g0 s6) (ih : W) (R Hd : Expr), u.Le u.top NoW v ∧ r = SR.norm [fw, wt, ih, nw tele, nw (t + 1), nw Rs.length, nw i, q, kp, nw Y.nF, ccN i0, fv, nw dn, recof, rlvls, out] ∧ v.D ih R ∧ hd t = some Hd ∧
      IhOk lam (Ms.getD t default).nPc (Ms.getD t default).nIdx tele Hd (D.getD i default) ((fvL ds).getD i default) (if lam then dn else dn + Rs.length) R) ?_ ?_ fun _ _ _ q => q
    · have hMu := hM.no x0ud
      have hu := h.no x0ud
      have ud0 := u.le_dec (k := u.top) (Z := NoW)
      rw [eM]
      cases lam with
      | false =>
        obtain ⟨m1, m2⟩ := hMu
        refine wp_ite (fun _ => ?_) fun q => absurd m1 q
        obtain ⟨H, r, -, -⟩ := hu.row ht
        refine wp_ev (u.dec.dm _ _ (by decide)) (wp_ev (a := nw (js.getD t 0)) (by show ld32 C _ (_ + (nw (t + 1) - 1) <<< (7 : Nat) + 60) = _; rw [et]; exact r.sl) ?_)
        rw [Fd_ind_slot_var G.hctx]
        refine u.dec.call (u.dec.dec.slotVar (hu.no u.dec.le_dec) (h.jl t)) fun w s6 v v1 v2 => wp_popS ?_
        have uv : u.Le u.top NoW v := ud0.trans v1 (Nat.le_refl _)
        show wp (PM.call (Fd C Nm.prog _ [6, w, nw (t + 1) - 1, nw tele, wt, nw dn + nw Rs.length, fw]) _ _) _ _ _
        rw [Fd_ind_gen_ih G.hctx, et, nwA]
        have g := v.dec.genIh ((hu.no v1).no v.le_dec) false ht k4 (d := dn + Rs.length) (by omega) ((v.le_dec (k := 0) (Z := NoW)).den v2) ((v.le_dec (k := 0) (Z := NoW)).den (uv.den wt2)) ((v.le_dec (k := 0) (Z := NoW)).den (uv.den fw2))
        exact v.call (Z := NoW) (Φ := fun r _ y => ∃ R, y.D r R ∧ IhOk false Ms[t].nPc Ms[t].nIdx tele (slV nP (js.getD t 0)) (D.getD i default) ((fvL ds).getD i default) (dn + Rs.length) R) g fun ih s7 v' g1 ⟨R, g2, g3⟩ => wp_pure ⟨v', ih, R, _, uv.then g1, rfl, g2, m2 t ht, g3⟩
      | true =>
        obtain ⟨m1, rl, PV, rf, m2, m3, m4, m5, m6⟩ := hMu
        refine wp_ite (fun q => absurd q m1) fun _ => ?_
        obtain ⟨⟨w6, b1, b2⟩, -, b3⟩ := m6 t ht
        refine wp_ev (a := w6) (by show ld32 C _ (recof + (nw (t + 1) - 1) <<< (2 : Nat)) = _; rw [et]; exact b1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun w60 => wp_popS ?_)
        obtain ⟨r, b4, b5⟩ := b2 w60
        rw [b5] at b3
        rw [Fd_ndmk G.hctx]
        have udd := u.dec.le_dec (k := 0) (Z := NoW)
        refine u.dec.call (u.dec.dec.const (udd.nm b4) (udd.lvs m2)) fun w s6 v v1 v2 => ?_
        have uv : u.Le u.top NoW v := ud0.trans v1 (Nat.le_refl _)
        have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776800 → s6.mem q = s5.dec.mem q := fun q hq => v1.ps _ (by unfold Pst; omega) id
        refine wp_ev ((v.dm _ _ (by decide)).trans (congrArg some (c _ (by decide)))) (wp_ev ((v.dm _ _ (by decide)).trans (congrArg some ((c _ (by decide)).trans m3))) (wp_popS (wp_seqS ?_)))
        rw [Fd_xo_apps' G.hctx]
        refine v.call (v.dec.apps ((v.le_dec (k := 0) (Z := NoW)).den v2) ((v.le_dec (k := v.top) (Z := NoW)).ts (v1.ts m5 (Nat.le_refl _)) (Nat.le_refl _)) m4) fun w' s7 a a1' a2' => wp_pure ?_
        show wp (PM.call (Fd C Nm.prog _ [5, w', nw (t + 1) - 1, nw tele, wt, nw dn, fw]) _ _) _ _ _
        rw [Fd_ind_gen_ih G.hctx, et]
        have ua := uv.then a1'
        have ad' := a.le_dec (k := 0) (Z := NoW)
        have g := a.dec.genIh (((hu.no v1).no a1').no a.le_dec) true ht k4 (d := dn) (by omega) (ad'.den a2') (ad'.den (ua.den wt2)) (ad'.den (ua.den fw2))
        exact a.call (Z := NoW) (Φ := fun r' _ y => ∃ R, y.D r' R ∧ IhOk true Ms[t].nPc Ms[t].nIdx tele ((Expr.const r rl).mkAppN PV) (D.getD i default) ((fvL ds).getD i default) dn R) g fun ih s8 v' g1 ⟨R, g2, g3⟩ => wp_pure ⟨v', ih, R, _, ua.then g1, rfl, g2, b3, g3⟩
    rintro _ s6 ⟨v, ih, R, Hd, v1, rfl, v2, v3, v4⟩
    have hBv : v.Buf out Y.nF := ⟨hb.1, hb.2.1, Nat.le_trans hBu.2.2 v1.top⟩
    have hvt := v.th; have hvt1 := v1.top
    have oa : ∀ {j}, j < Y.nF → (ad4 out j).toNat = out.toNat + 4 * j := fun hj => ad4_toNat (by omega)
    obtain ⟨m', p1, w', w1, w2, w3⟩ := (v1.ts u5 (Nat.le_refl _)).push hBv (by omega) v2
    obtain ⟨m'', p1', -, p3, -⟩ := v.wst hBv (j := Rs.length) (by omega) v2.w32
    obtain rfl : m' = m'' := Option.some.inj (p1.symm.trans p1')
    refine wp_upd (m := m') (by exact p1) (wp_pure (wp_pure (X := X) ⟨hi, Rs ++ [R], w', ?_, (u1.trans v1 (by omega)).trans ((w1 NoW).mono hk fun _ q => q) (Nat.le_refl _), (u2.trans (v1.blw (Nat.le_refl _) (by omega))).trans fun a a1 a2 a3 => p3 a a1 fun e => ?_, by have := v1.top; rw [w2]; omega, (v1.ts u4 (Nat.le_refl _)).keepR (w1 NoW) fun j hj => p3 _ ?_ fun e => ?_, w3, ?_⟩))
    · show [nw Rs.length + 1, nw i + 1, _, _, _, _, _, _, _, _, _] = _
      rw [e1, e1, List.length_append]; rfl
    · have := congrArg BitVec.toNat e; rw [oa (by omega)] at this; omega
    · rw [ad4_toNat (by omega)]; omega
    · have := congrArg BitVec.toNat e; rw [oa (by omega), ad4_toNat (by omega)] at this; omega
    · rw [recL_succ, eks, hki]; exact u6.snoc v3 v4

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genIhs
