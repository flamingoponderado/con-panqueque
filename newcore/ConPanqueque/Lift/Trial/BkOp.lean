import ConPanqueque.Lift.Trial.BkTl
import ConPanqueque.Lift.Trial.GtAb
import ConPanqueque.NM.Blk.Open

/-!
# Trial: telescopes are opened, instantiated and closed

**`Kx.apps`** (`xo_apps` = `mkAppN`), **`Kx.absr`** (`xo_absr`), **`Kx.dropVars`**, **`Kx.fvTypes`**, **`Kx.openMax`**,
**`Kx.openPis`** (`openPisAtFvars`), **`Kx.instPis`** (`instPisWith`, `targetPiDomsWith`), **`Kx.close`**
(`closeTelescope`, `closeLams`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (openMax openMax_zero openMax_not openMax_step openMax_open openMax_len instMax instMax_not instMax_step instMax_with instMax_doms closeB closeB' closeB_eq closeB'_snoc dropVars_eq)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem nwA (a b : Nat) : nw a + nw b = nw (a + b) := (BitVec.ofNat_add ..).symm
theorem nwS {a b : Nat} (h : b ≤ a) : nw a - nw b = nw (a - b) := by
  rw [show nw a = nw (a - b) + nw b by rw [nwA, Nat.sub_add_cancel h], BitVec.add_sub_cancel]
theorem nwZ {a : Nat} (h : a < 2 ^ 32) : nw a = 0 ↔ a = 0 := ⟨fun e => nwInj (b := 0) (by omega) (by decide) e, fun e => by rw [e]; rfl⟩
theorem sh2 {a : Nat} (h : a < 2 ^ 32) : nw a <<< (2 : Nat) = nw (4 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, nw_toNat h, Nat.shiftLeft_eq]
  unfold nw; rw [BitVec.toNat_ofNat]; omega

theorem ad4_z (p : W) : ad4 p 0 = p := by show p + nw 0 <<< (2 : Nat) = p; rw [show nw 0 <<< (2 : Nat) = 0 from by decide]; exact BitVec.add_zero _

theorem ad4_ad4 (p : W) {a b : Nat} (h1 : a < 2 ^ 32) (h2 : b < 2 ^ 32) (h3 : a + b < 2 ^ 32) : ad4 (ad4 p a) b = ad4 p (a + b) := by
  show p + nw a <<< (2 : Nat) + nw b <<< (2 : Nat) = p + nw (a + b) <<< (2 : Nat)
  rw [BitVec.add_assoc, sh2 h1, sh2 h2, sh2 h3, nwA, Nat.mul_add]

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-! ### Arrays in parts -/

theorem Kx.Fil.re {x : Kx V G g0 s} {p : W} {n : Nat} {S S' : Nat → Prop} {f f' : Nat → Expr} (h : x.Fil p n S f) (hs : ∀ j, j < n → S' j → S j ∧ f' j = f j) : x.Fil p n S' f' :=
  ⟨h.1, fun j hj q => by obtain ⟨a, b⟩ := hs j hj q; rw [b]; exact h.2 j hj a⟩

/-- **A part of an array.** -/
theorem Kx.Fil.part {x : Kx V G g0 s} {p : W} {n : Nat} {S : Nat → Prop} {f : Nat → Expr} (h : x.Fil p n S f) (hn : n < 2 ^ 32) {a : Nat} {l : List Expr} (hl : a + l.length ≤ n) (hS : ∀ j, j < l.length → S (a + j)) (hf : ∀ j (h : j < l.length), l[j] = f (a + j)) : x.Ts (ad4 p a) l := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hx := x.th
  have ea := ad4_toNat (p := p) (i := a) (by omega)
  have e : x.Fil (ad4 p a) (n - a) (fun j => S (a + j)) (fun j => f (a + j)) := ⟨⟨by omega, by omega, by omega⟩, fun j hj q => by
    rw [ad4_ad4 p (by omega) (by omega) (by omega)]; exact h4 (a + j) (by omega) q⟩
  exact e.ts (by omega) (fun j hj => hS j hj) hf

/-- New room. -/
theorem Kx.room (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C (nw n <<< (2 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ y.Buf p n) X s := by
  rw [sh2 hn]
  have := x.t8; have := x.tl
  exact (xalloc_wp x (n := 4 * n) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; have y3 : x.top + 4 * n ≤ y.top := y3; omega⟩) fun _ _ _ q => q

/-! ### Applications and abstractions -/

/-- **`xo_apps`**. -/
theorem Kx.apps (x : Kx V G g0 s) {f p : W} {F : Expr} {ts : List Expr} (hd : x.D f F) (hp : x.Ts p ts) (hl : ts.length < 2 ^ 32) : wp (Nm.l_xo_apps C f p (nw ts.length)) (x.Ret NoW (IsN (F.mkAppN ts))) X s := by
  dsimp only [Nm.l_xo_apps, Nm.s_xo_apps]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat) (f' : W) (F' : Expr), vs = [nw i, f', p, nw ts.length] ∧ i ≤ ts.length ∧ x.Le x.top NoW y ∧ y.D f' F' ∧ F.mkAppN ts = F'.mkAppN (ts.drop i)) ?_ ⟨x, 0, f, F, rfl, Nat.zero_le _, .refl _, hd, rfl⟩))
  rintro vs s2 ⟨y, i, f', F', rfl, hi, y1, y2, y3⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < ts.length := fun h => if1.1 z ((nw_ltI (by omega) hl).2 h)
    refine wp_pure ⟨y, y1, ?_⟩
    show y.D f' _
    rw [y3, List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)]; exact y2
  · have hlt : i < ts.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) hl).1 h'))
    obtain ⟨u, u1, u2⟩ := (y1.ts hp (Nat.le_refl _)).ld hlt
    refine wp_ev (a := u) u1 (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog (nm [110, 100, 95, 109, 107]) [4, f', u, 0]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    refine y.dec.call ((y.dec.dec).app ((y.le_dec.trans y.dec.le_dec (Nat.le_refl 0) : y.Le 0 NoW _).den y2) ((y.le_dec.trans y.dec.le_dec (Nat.le_refl 0) : y.Le 0 NoW _).den u2)) fun w s3 z z1 z2 => wp_pure (wp_pure ⟨z, i + 1, w, _, ?_, hlt, y1.trans (y.le_dec.trans z1 (Nat.le_refl y.top)) y1.top, z2, ?_⟩)
    · show [nw i + nw 1, _, _, _] = _
      rw [nwA] <;> rfl
    · rw [y3, List.drop_eq_getElem_cons hlt]; rfl

/-- **`xo_absr`** is `abstractRange`. -/
theorem Kx.absr (x : Kx V G g0 s) {N c : W} {t : Expr} {d k : Nat} (hdk : d + k ≤ 2 ^ 30) (hd : x.D N t) : wp (Nm.l_xo_absr C N (nw d) (nw k) c) (x.Ret NoW (IsN (t.abstractRange d k c.toNat))) X s :=
  (xo_absr_wp (Z := XaW) (R := NoR) (fun _ h => h) hdk (x.via (one_mem hd)) (.head _)).imp (fun w s2 h => by
    obtain ⟨y, y1, y2, -, -⟩ := x.back h (fun _ h => h) (fun _ _ _ h => h.2)
    exact ⟨y, y1 _, y2 _ (.head _)⟩) fun _ _ _ q => q

/-! ### Fresh variables -/

theorem Fd_xo_fvar (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 102, 118, 97, 114]) [a, b] = Nm.l_xo_fvar C a b := by unfold Fd; rw [Nm.F_xo_fvar hctx]; rfl

/-- **`xo_fvar`**. -/
theorem Kx.xfvarN (x : Kx V G g0 s) {i : Nat} (hi : i < 2 ^ 40) {b : W} {T : Expr} (h : x.D b T) : wp (Nm.l_xo_fvar C (nw i) b) (x.Ret NoW fun w _ y => y.D w (.fvar i T) ∧ i < 65536) X s := by
  dsimp only [Nm.l_xo_fvar, Nm.s_xo_fvar]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun h1 => wp_retS ?_
  have h1 : i < 65536 := by
    refine Nat.lt_of_not_le fun q => h1 (BitVec.le_def.2 ?_)
    unfold nw; rw [BitVec.toNat_ofNat, show (65536 : W).toNat = 65536 from rfl]; omega
  rw [Fd_ndmk G.hctx]
  exact x.call (x.dec.fvar (by omega) ((x.le_dec (k := 0) (Z := NoW)).den h)) fun w s2 y y1 y2 => wp_pure ⟨y, y1, y2, h1⟩

theorem Kx.xfvar (x : Kx V G g0 s) {i : Nat} (hi : i < 2 ^ 40) {b : W} {T : Expr} (h : x.D b T) : wp (Nm.l_xo_fvar C (nw i) b) (x.Ret NoW (IsN (.fvar i T))) X s :=
  (x.xfvarN hi h).imp (fun _ _ ⟨y, y1, y2, _⟩ => ⟨y, y1, y2⟩) fun _ _ _ q => q

theorem getDE {l : List Expr} {i : Nat} {d : Expr} (h : i < l.length) : l[i] = l.getD i d := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_snoc (l : List Expr) (a d : Expr) (j : Nat) : (l ++ [a]).getD j d = if j < l.length then l.getD j d else if j = l.length then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : j < l.length
  · rw [ite_eq_left h, List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (by omega)]
    by_cases h2 : j = l.length
    · rw [ite_eq_left h2, h2, Nat.sub_self]; rfl
    · rw [ite_eq_right h2, List.getElem?_eq_none (by show 1 ≤ _; omega)]; rfl

/-- The state between two passes of `ix_open_max`. -/
def Kx.OpS (x : Kx V G g0 s) (k : Nat) (out : W) (n i : Nat) (T : Expr) (dn n' : Nat) (t : W) (T' : Expr) (pre : List Expr) {s2 : St σ} (y : Kx V G g0 s2) : Prop :=
  x.Le k NoW y ∧ y.D t T' ∧ dn + n' = n ∧ pre.length = dn ∧ openMax n T i = (pre ++ (openMax n' T' (i + dn)).1, (openMax n' T' (i + dn)).2) ∧ y.Fil out n (fun j => j < dn) (fun j => pre.getD j (.sort .zero)) ∧ (dn = 0 ∨ i + dn ≤ 65536)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ix_open_max`**, with the bound of the variables. -/
theorem Kx.opMaxB (x : Kx V G g0 s) {n i : Nat} (hn : n < 2 ^ 32) (hi : i < 2 ^ 32) {N out : W} {T : Expr} (hd : x.D N T) (hb : x.Buf out n) {k : Nat} (hk : k ≤ out.toNat / 8 * 8) :
    wp (Nm.l_ix_open_max C (nw n) N (nw i) out) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ y.D w (openMax n T i).2 ∧ s'.mem 68719478576 = nw (openMax n T i).1.length ∧ y.Ts out (openMax n T i).1 ∧ ((openMax n T i).1.length = 0 ∨ i + (openMax n T i).1.length ≤ 65536)) X s := by
  have hkt : k ≤ x.top := by have := hb.2.2; omega
  dsimp only [Nm.l_ix_open_max, Nm.s_ix_open_max]
  refine wp_retS (wp_seqM (fun vs s2 => ∃ (y : Kx V G g0 s2) (dn : Nat) (t a b c : W) (pre : List Expr) (B : Expr), vs = [nw dn, a, t, b, c] ∧ x.Le k NoW y ∧ y.D t B ∧ pre.length = dn ∧ dn ≤ n ∧ openMax n T i = (pre, B) ∧ y.Fil out n (fun j => j < dn) (fun j => pre.getD j (.sort .zero)) ∧ (dn = 0 ∨ i + dn ≤ 65536)) ?_ ?_)
  case refine_2 =>
    rintro vs s2 ⟨y, dn, t, a, b, c, pre, B, rfl, y1, y2, y3, y4, y5, y6, y7⟩
    obtain ⟨e1, z, z1, -, -⟩ := y.st64 (Z := NoW) (k := y.top) (a := 68719478576) (v := nw dn) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun h => absurd h (by unfold Pst; decide)
    refine wp_upd e1 (wp_pure ⟨z, y1.trans z1 (Nat.le_trans hkt y1.top), ?_, ?_, ?_, by rw [y5, y3]; exact y7⟩)
    · rw [y5]; exact z1.den y2
    · rw [y5, y3]; exact upd1_self s2.mem 68719478576 (nw dn)
    · rw [y5]
      show z.Ts out pre
      exact z1.ts (y6.ts (by omega) (fun j hj => by omega) fun j hj => getDE hj) (Nat.le_refl _)
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (dn n' : Nat) (t : W) (T' : Expr) (pre : List Expr), vs = [nw dn, nw n', t, nw (i + dn), ad4 out dn] ∧ x.OpS k out n i T dn n' t T' pre y) ?_
    ⟨x, 0, n, N, T, [], by rw [ad4_z]; rfl, .refl _, hd, Nat.zero_add _, rfl, rfl, .start hb fun j _ => Nat.not_lt_zero j, .inl rfl⟩
  rintro vs s2 ⟨y, dn, n', t, T', pre, rfl, y1, y2, y3, y4, y5, y6, y7⟩
  refine ⟨_, rfl, fun z => absurd z (by decide), fun _ => ?_⟩
  refine wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => wp_pure ?_)
  · obtain rfl : n' = 0 := (nwZ (by omega)).1 e
    exact ⟨y.dec, dn, t, _, _, _, pre, T', rfl, y1.trans y.le_dec (Nat.le_trans hkt y1.top), y.le_dec (k := 0) (Z := NoW) |>.den y2, y4, by omega, by rw [y5, openMax_zero, List.append_nil], y6.move (k := y.top) (Z := NoW) y.le_dec (Nat.le_refl _), y7⟩
  have hn0 : n' ≠ 0 := fun q => e ((nwZ (by omega)).2 q)
  show wp _ _ _ _
  nrm
  refine wp_call ((y.dec.dec.room (n := n') (by omega)).imp (fun rv s3 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have u2 : rv.toNat = y.top := u2
  have yu : y.Le y.top NoW u := (y.le_dec.trans y.dec.le_dec (Nat.le_refl _)).trans u1 (Nat.le_refl y.top)
  have hyt := y.t8
  have hky : k ≤ y.top := Nat.le_trans hkt y1.top
  refine wp_popS (wp_seqM (fun vs s4 => ∃ (v : Kx V G g0 s4) (j : Nat) (tj : W) (Tj : Expr) (ws : List Expr), vs = [tj, nw j, rv, nw dn, nw n', t, nw (i + dn), ad4 out dn] ∧ x.Le k NoW v ∧ v.D t T' ∧ v.D tj Tj ∧ (j = 0 → Tj = T') ∧ j ≤ n' ∧ ws.length = j ∧ (j < n' → ∀ d b, Tj ≠ .forallE d b) ∧
    openMax n' T' (i + dn) = (ws.reverse ++ (openMax (n' - j) (Tj.instantiateLift ws) (i + dn + j)).1, (openMax (n' - j) (Tj.instantiateLift ws) (i + dn + j)).2) ∧
    v.Fil out n (fun m => m < dn + j) (fun m => (pre ++ ws.reverse).getD m (.sort .zero)) ∧ v.Fil rv n' (fun m => n' - j ≤ m) (fun m => ws.getD (m - (n' - j)) (.sort .zero)) ∧ (j = 0 ∨ i + dn + j ≤ 65536)) ?_ ?_)
  · -- the pass
    refine wp_while (fun vs s4 => ∃ (v : Kx V G g0 s4) (j : Nat) (tj : W) (Tj : Expr) (ws : List Expr), vs = [tj, nw j, rv, nw dn, nw n', t, nw (i + dn), ad4 out dn] ∧ x.Le k NoW v ∧ v.D t T' ∧ v.D tj Tj ∧ (j = 0 → Tj = T') ∧ j ≤ n' ∧ ws.length = j ∧
      openMax n' T' (i + dn) = (ws.reverse ++ (openMax (n' - j) (Tj.instantiateLift ws) (i + dn + j)).1, (openMax (n' - j) (Tj.instantiateLift ws) (i + dn + j)).2) ∧
      v.Fil out n (fun m => m < dn + j) (fun m => (pre ++ ws.reverse).getD m (.sort .zero)) ∧ v.Fil rv n' (fun m => n' - j ≤ m) (fun m => ws.getD (m - (n' - j)) (.sort .zero)) ∧ (j = 0 ∨ i + dn + j ≤ 65536)) ?_
      ⟨u, 0, t, T', [], rfl, y1.trans yu hky, yu.den y2, yu.den y2, fun _ => rfl, Nat.zero_le _, rfl, by rw [Expr.instantiateLift_nil]; rfl, by rw [List.reverse_nil, List.append_nil]; exact y6.move yu (Nat.le_refl _), .start u3 fun j hj => by omega, .inl rfl⟩
    rintro vs s4 ⟨v, j, tj, Tj, ws, rfl, v1, v2, v3, vz, v4, v5, v6, v7, v8, v9⟩
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · have hge : ¬ j < n' := fun h => if1.1 z ((nw_ltI (by omega) (by omega)).2 h)
      exact ⟨v, j, tj, Tj, ws, rfl, v1, v2, v3, vz, v4, v5, fun h => absurd h hge, v6, v7, v8, v9⟩
    have hlt : j < n' := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have vd : ∀ {k'}, v.Le k' NoW v.dec := v.le_dec
    obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := v.vPi v3
    refine wp_ev (a := tg) l1 (wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => wp_pure ?_))
    · rcases hv with ⟨q, -⟩ | ⟨-, hv⟩
      · exact absurd q e
      · exact ⟨v.dec, j, tj, Tj, ws, rfl, v1.trans vd (Nat.le_trans hkt v1.top), (vd (k' := 0)).den v2, (vd (k' := 0)).den v3, vz, v4, v5, fun _ => hv, v6, v7.move vd (Nat.le_refl _), v8.move vd (Nat.le_refl _), v9⟩
    rcases hv with ⟨-, A, B, rfl, d1, d2, -⟩ | ⟨q, -⟩
    rotate_left
    · exact absurd q e
    show wp _ _ _ _
    nrm
    refine wp_ev (a := a) l2 ?_
    rw [Fd_xo_instl G.hctx, nwS v4]
    have hrv : v.dec.Ts (ad4 rv (n' - j)) ws := (vd.ts (v8.part (by omega) (by omega) (fun m hm => by omega) fun m hm => by rw [show n' - j + m - (n' - j) = m by omega]; exact getDE hm) (Nat.le_refl v.top))
    have ew : nw j = nw ws.length := by rw [v5]
    rw [ew]
    refine v.dec.call (v.dec.dec.instl ((v.dec.le_dec (k := 0) (Z := NoW)).den ((vd (k' := 0)).den d1)) ((v.dec.le_dec (Z := NoW)).ts hrv (Nat.le_refl _)) (by omega)) fun ty s5 z1 z2 z3 => ?_
    have v1z : v.Le v.top NoW z1 := vd.trans z2 (Nat.le_refl _)
    rw [← ew, Fd_xo_fvar G.hctx, nwA]
    refine wp_popS (z1.call (z1.dec.xfvarN (i := i + dn + j) (by omega) ((z1.le_dec (k := 0) (Z := NoW)).den z3)) fun fv s6 z4 z5 ⟨z6, z7⟩ => ?_)
    have v1w : v.Le v.top NoW z4 := v1z.trans z5 v1z.top
    have hkv : k ≤ v.top := Nat.le_trans hkt v1.top
    have xz4 : x.Le k NoW z4 := v1.trans v1w hkv
    -- the new entries
    have hoL : (pre ++ ws.reverse).length = dn + j := by rw [List.length_append, List.length_reverse, y4, v5]
    have f1 := (v7.move v1w (Nat.le_refl _)).re (S' := fun m => m < dn + j) (f' := fun m => (pre ++ (Expr.fvar (i + dn + j) (A.instantiateLift ws) :: ws).reverse).getD m (.sort .zero)) fun m _ hm => ⟨hm, by
      show (pre ++ (_ :: ws).reverse).getD m _ = _
      rw [List.reverse_cons, ← List.append_assoc, getD_snoc, ite_eq_left (by rw [hoL]; exact hm)]⟩
    obtain ⟨m1, p1, q1, c1, c2, c3, c4⟩ := f1.put (j := dn + j) (by omega) (w := fv) (by
      show z4.D fv ((pre ++ (_ :: ws).reverse).getD (dn + j) _)
      rw [List.reverse_cons, ← List.append_assoc, getD_snoc, ite_eq_right (by rw [hoL]; exact Nat.lt_irrefl _), ite_eq_left hoL.symm]; exact z6) (Z := NoW)
    refine wp_upd (m := m1) (by show ConPanqueque.Lift.st32 C s6.mem (ad4 (ad4 out dn) j) fv = _; rw [ad4_ad4 out (by omega) (by omega) (by omega)]; exact p1) ?_
    -- the first array is below the second
    have ho := hb.2.2; have hot := y1.top; have hyu := yu.top; have hob := hb.2.1; have hom := hb.1; have xth := x.th
    have rth : rv.toNat + 4 * n' ≤ 287762808832 := by have := v8.1.2.2; have := v.th; omega
    have ar : ∀ {m}, m < n' → (ad4 rv m).toNat = rv.toNat + 4 * m := fun hm => ad4_toNat (by omega)
    have ao : ∀ {m}, m < n → (ad4 out m).toNat = out.toNat + 4 * m := fun hm => ad4_toNat (by omega)
    have dj : ∀ {m m'}, m < n' → m' < n → ad4 rv m ≠ ad4 out m' := fun hm hm' q => by have := congrArg BitVec.toNat q; rw [ar hm, ao hm'] at this; omega
    have f2 : c1.Fil rv n' (fun m => n' - j ≤ m) (fun m => (Expr.fvar (i + dn + j) (A.instantiateLift ws) :: ws).getD (m - (n' - (j + 1))) (.sort .zero)) :=
      ((v8.move v1w (Nat.le_refl _)).keep c2 fun m hm => q1 _ (by rw [ar hm]; omega) (dj hm (by omega))).re fun m _ hm => ⟨hm, by
        show (_ :: ws).getD (m - (n' - (j + 1))) _ = _
        rw [show m - (n' - (j + 1)) = (m - (n' - j)) + 1 by omega]; rfl⟩
    obtain ⟨m2, p2, q2, c5, c6, c7, c8⟩ := f2.put (j := n' - (j + 1)) (by omega) (w := fv) (by
      show c1.D fv ((_ :: ws).getD (n' - (j + 1) - (n' - (j + 1))) _)
      rw [Nat.sub_self]; exact c2.den z6) (Z := NoW)
    have en : nw n' - 1 - nw j = nw (n' - (j + 1)) := by
      rw [show nw n' - 1 = nw (n' - 1) from nwS (a := n') (b := 1) (by omega), nwS (by omega), show n' - 1 - j = n' - (j + 1) by omega]
    refine wp_upd (m := m2) (by rw [en]; exact p2) ?_
    have vc5 : v.Le k NoW c5 := ((v1w.mono hkv fun _ h => h).trans (c2.mono hk fun _ h => h) (Nat.le_refl _)).trans (c6.mono (by omega) fun _ h => h) (Nat.le_refl _)
    obtain ⟨tg', a', b', -, -, l3', hv'⟩ := c5.vPi (vc5.den v3)
    rcases hv' with ⟨-, A', B', e3, -, d2', -⟩ | ⟨-, hv'⟩
    rotate_left
    · exact absurd rfl (hv' _ _)
    injection e3 with e3 e4; subst e3 e4
    refine wp_ev (a := b') l3' (wp_pure ⟨c5, j + 1, b', B, .fvar (i + dn + j) (A.instantiateLift ws) :: ws, ?_, v1.trans vc5 (Nat.le_refl _), vc5.den v2, d2', fun h => absurd h (Nat.succ_ne_zero _), hlt, by rw [List.length_cons, v5], ?_, ?_, ?_, .inr (by omega)⟩)
    · show [b', nw j + nw 1, _, _, _, _, _, _] = _
      rw [nwA]
    · rw [v6, show n' - j = (n' - (j + 1)) + 1 by omega, openMax_step, List.reverse_cons, List.append_assoc]; rfl
    · exact (c4.keep c6 fun m hm => q2 _ (by rw [ao hm]; omega) fun q => dj (by omega) hm q.symm).re fun m _ hm => ⟨by omega, rfl⟩
    · exact c8.re fun m _ hm => ⟨by omega, rfl⟩
  · -- after the pass
    rintro vs s4 ⟨v, j, tj, Tj, ws, rfl, v1, v2, v3, vz, v4, v5, v0, v6, v7, v8, v9⟩
    have hkv : k ≤ v.top := Nat.le_trans hkt v1.top
    refine wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => wp_pure ?_)
    · obtain rfl : j = 0 := (nwZ (by omega)).1 e
      obtain rfl : ws = [] := List.length_eq_zero_iff.1 v5
      obtain rfl := vz rfl
      have e0 := openMax_not (v0 (by omega)) n' (i + dn)
      refine ⟨v, dn, t, _, _, _, pre, Tj, rfl, v1, v2, y4, by omega, by rw [y5, e0, List.append_nil], v7.re fun m _ hm => ⟨hm, ?_⟩, y7⟩
      show _ = (pre ++ [].reverse).getD m _
      rw [List.reverse_nil, List.append_nil]
    show wp _ _ _ _
    nrm
    have hj0 : j ≠ 0 := fun q => e (by rw [q]; rfl)
    have hrv : v.Ts (ad4 rv (n' - j)) ws := v8.part (by omega) (by omega) (fun m hm => by omega) fun m hm => by rw [show n' - j + m - (n' - j) = m by omega]; exact getDE hm
    rw [Fd_xo_instl G.hctx, nwS v4]
    have ew : nw j = nw ws.length := by rw [v5]
    refine wp_seqS ?_
    rw [ew]
    refine v.call (v.dec.instl ((v.le_dec (k := 0) (Z := NoW)).den v3) ((v.le_dec (Z := NoW)).ts hrv (Nat.le_refl _)) (by omega)) fun ty s5 z1 z2 z3 => wp_pure (wp_pure ?_)
    refine ⟨z1, dn + j, n' - j, ty, Tj.instantiateLift ws, pre ++ ws.reverse, ?_, v1.trans z2 hkv, z3, by omega, by rw [List.length_append, List.length_reverse, y4, v5], ?_, v7.move z2 (Nat.le_refl _), .inr (by omega)⟩
    · show [nw dn + nw ws.length, nw n' - nw ws.length, ty, nw (i + dn) + nw ws.length, ad4 out dn + nw ws.length <<< (2 : Nat)] = _
      rw [v5, nwA, nwS v4, nwA, Nat.add_assoc]
      show [_, _, _, _, ad4 (ad4 out dn) j] = _
      rw [ad4_ad4 out (by omega) (by omega) (by omega)]
    · rw [y5, v6, List.append_assoc, Nat.add_assoc]

/-- **`ix_open_max`.** -/
theorem Kx.opMax (x : Kx V G g0 s) {n i : Nat} (hn : n < 2 ^ 32) (hi : i < 2 ^ 32) {N out : W} {T : Expr} (hd : x.D N T) (hb : x.Buf out n) {k : Nat} (hk : k ≤ out.toNat / 8 * 8) :
    wp (Nm.l_ix_open_max C (nw n) N (nw i) out) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ y.D w (openMax n T i).2 ∧ s'.mem 68719478576 = nw (openMax n T i).1.length ∧ y.Ts out (openMax n T i).1) X s :=
  (x.opMaxB hn hi hd hb hk).imp (fun _ _ ⟨y, y1, y2, y3, y4, _⟩ => ⟨y, y1, y2, y3, y4⟩) fun _ _ _ q => q

theorem Fd_ix_open_max (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 111, 112, 101, 110, 95, 109, 97, 120]) [a, b, c, d] = Nm.l_ix_open_max C a b c d := by unfold Fd; rw [Nm.F_ix_open_max hctx]; rfl

/-- **`ix_open_pis`** is `openPisAtFvars`; the variables are below 65536. -/
theorem Kx.openPisB (x : Kx V G g0 s) {n i : Nat} (hn : n < 2 ^ 32) (hi : i < 2 ^ 32) {N out : W} {T : Expr} (hd : x.D N T) (hb : x.Buf out n) {k : Nat} (hk : k ≤ out.toNat / 8 * 8) :
    wp (Nm.l_ix_open_pis C (nw n) N (nw i) out) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ ((w = 0 ∧ openPisAtFvars n T i = none) ∨ (w ≠ 0 ∧ ∃ fvs B, openPisAtFvars n T i = some (fvs, B) ∧ fvs.length = n ∧ y.D w B ∧ y.Ts out fvs ∧ (n = 0 ∨ i + n ≤ 65536)))) X s := by
  have hkt : k ≤ x.top := by have := hb.2.2; omega
  dsimp only [Nm.l_ix_open_pis, Nm.s_ix_open_pis]
  rw [Fd_ix_open_max G.hctx]
  refine wp_retS (wp_call ((x.dec.opMaxB hn hi ((x.le_dec (k := 0) (Z := NoW)).den hd) hb hk).imp (fun w s2 ⟨y, y1, y2, y3, y4, y5⟩ => ?_) fun _ _ _ q => wp_throw q))
  have xy : x.Le k NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have hl := openMax_len n T i
  refine wp_ev (a := nw (openMax n T i).1.length) (by rw [← y3]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_ite (fun e => wp_pure ⟨y, xy, .inl ⟨rfl, ?_⟩⟩) fun e => wp_pure ⟨y, xy, .inr ⟨y.ne0 y2, _, _, ?_, ?_, y2, y4, ?_⟩⟩)
  · rw [openMax_open, ite_eq_right fun q => e (by rw [q])]
  all_goals have e : (openMax n T i).1.length = n := nwInj (by omega) (by omega) (Classical.not_not.1 e)
  · rw [openMax_open, ite_eq_left e]
  · exact e
  · rw [e] at y5; exact y5

/-- **`ix_open_pis`** is `openPisAtFvars`. -/
theorem Kx.openPis (x : Kx V G g0 s) {n i : Nat} (hn : n < 2 ^ 32) (hi : i < 2 ^ 32) {N out : W} {T : Expr} (hd : x.D N T) (hb : x.Buf out n) {k : Nat} (hk : k ≤ out.toNat / 8 * 8) :
    wp (Nm.l_ix_open_pis C (nw n) N (nw i) out) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ ((w = 0 ∧ openPisAtFvars n T i = none) ∨ (w ≠ 0 ∧ ∃ fvs B, openPisAtFvars n T i = some (fvs, B) ∧ fvs.length = n ∧ y.D w B ∧ y.Ts out fvs))) X s :=
  (x.openPisB hn hi hd hb hk).imp (fun _ _ ⟨y, y1, y2⟩ => ⟨y, y1, y2.imp id fun ⟨a, f, B, b, c, d, e, _⟩ => ⟨a, f, B, b, c, d, e⟩⟩) fun _ _ _ q => q
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.apps
#print axioms ConPanqueque.Lift.Front.Kx.absr
#print axioms ConPanqueque.Lift.Front.Kx.openPis
