import ConPanqueque.Lift.Checker.BkTm

/-!
# free variables are replaced

The leaves of `rw_go` for `replaceFVars f` (**`lf_fv_wp`**) in its three uses: a stretch of variables given by an
array (`MapR`), every variable with its type erased (`S0R`), and the holes of a nested block read back (`HimR`);
**`Kx.refv`**, **`Kx.erase`**, **`Kx.himg`**: `ix_refv`, `ix_erase`, `nest_img`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opFv opFv_cut opFv_des)

set_option maxRecDepth 8000

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- The node `Sort 0`. -/
def S0R (g : State) (s : St σ) (Q : Bst G g s) : Prop := Q.D (s.mem 68719478616) (.sort .zero)

instance : Kept (TbW tXO) (S0R (G := G)) := ⟨fun {_ _ s s'} Q Q' h r => by
  have e : s'.mem 68719478616 = s.mem 68719478616 := keepW h (by unfold BvW; decide) (by decide)
  have := h.den _ _ r
  unfold S0R; rw [e]; exact this⟩

/-- The type of every variable is erased. -/
def eraF (i : Nat) : Option Expr := some (.fvar i (.sort .zero))

/-- **The map of a stretch of variables**: `f (lo + j)` is the node `p[j]`, or nothing where that is 0. -/
structure MapR (p : W) (n lo : Nat) (f : Nat → Option Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  c1 : s.mem 68719478288 = p
  c2 : s.mem 68719478296 = nw n
  c3 : s.mem 68719478304 = nw lo
  pl : p.toNat % 4 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 287762808832
  lt : lo + n < 2 ^ 32
  cell : ∀ j, j < n → ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ (w = 0 → f (lo + j) = none) ∧ (w ≠ 0 → ∃ t, f (lo + j) = some t ∧ Q.D w t)
  no : ∀ i, i < lo ∨ lo + n ≤ i → f i = none

instance {p : W} {n lo : Nat} {f : Nat → Option Expr} : Kept (TbW tXO) (MapR (G := G) p n lo f) := ⟨fun Q Q' h r => by
  have k := fun (a : W) (h1 : 68719478272 ≤ a.toNat) (h2 : a.toNat < 68719478336) => keepW h (q := a) (by unfold BvW; omega) (by omega)
  have pl := r.pl
  refine ⟨(k _ (by decide) (by decide)).trans r.c1, (k _ (by decide) (by decide)).trans r.c2, (k _ (by decide) (by decide)).trans r.c3, r.pl, r.lt, fun j hj => ?_, r.no⟩
  obtain ⟨w, h1, h2, h3⟩ := r.cell j hj
  have e := ad4_toNat (p := p) (i := j) (by omega)
  have a8 := align8_toNat (ad4 p j)
  exact ⟨w, (ld32_congr (by omega) (keepW h (by unfold BvW; omega) (by omega))).trans h1, h2, fun w0 => (h3 w0).imp fun _ q => ⟨q.1, h.den _ _ q.2⟩⟩⟩

/-- The cell of an image in a record of 32 bytes. -/
def imA (p : W) (j : Nat) : W := p + nw j <<< (5 : Nat) + 24

theorem imA_nat {p : W} {j : Nat} (h : p.toNat + 32 * j + 32 ≤ 2 ^ 63) : (imA p j).toNat = p.toNat + 32 * j + 24 := by
  have e : (nw j <<< (5 : Nat)).toNat = 32 * j := by
    rw [BitVec.toNat_shiftLeft, show (nw j).toNat = j from by unfold nw; rw [BitVec.toNat_ofNat]; omega, Nat.shiftLeft_eq]; omega
  unfold imA
  rw [BitVec.toNat_add, BitVec.toNat_add, e, show (24 : W).toNat = 24 from rfl]; omega

/-- **The images of the holes**: `f (np + j)` is the node `root[j]` for `j < k`, `f (np + k + j)` the image in the record `j` at `p`. -/
structure HimR (np k : Nat) (root p : W) (m : Nat) (f : Nat → Option Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  c1 : s.mem 292057776168 = nw np
  c2 : s.mem 292057776128 = nw k
  c3 : s.mem 292057776296 = root
  c4 : s.mem 68719478288 = p
  c5 : s.mem 68719478296 = nw m
  rl : root.toNat % 4 = 0 ∧ 283467841536 ≤ root.toNat ∧ root.toNat + 4 * k ≤ 287762808832
  pl : p.toNat % 8 = 0 ∧ 293265735680 ≤ p.toNat ∧ p.toNat + 32 * m ≤ 293332844544
  lt : np + k + m < 2 ^ 32
  root : ∀ j, j < k → ∃ w t, ld32 C s.mem (ad4 root j) = some w ∧ f (np + j) = some t ∧ Q.D w t
  prog : ∀ j, j < m → ∃ w t, ld32 C s.mem (imA p j) = some w ∧ f (np + k + j) = some t ∧ Q.D w t
  no : ∀ i, i < np ∨ np + k + m ≤ i → f i = none

instance {np k m : Nat} {root p : W} {f : Nat → Option Expr} : Kept (TbW tXO) (HimR (G := G) np k root p m f) := ⟨fun Q Q' h r => by
  have k1 := fun (a : W) (h1 : (68719478272 ≤ a.toNat ∧ a.toNat < 68719478336) ∨ (292057776128 ≤ a.toNat ∧ a.toNat < 295279001600)) => keepW h (q := a) (by unfold BvW; omega) (by omega)
  have rl := r.rl; have pl := r.pl
  refine ⟨(k1 _ (by decide)).trans r.c1, (k1 _ (by decide)).trans r.c2, (k1 _ (by decide)).trans r.c3, (k1 _ (by decide)).trans r.c4, (k1 _ (by decide)).trans r.c5, r.rl, r.pl, r.lt, fun j hj => ?_, fun j hj => ?_, r.no⟩
  · obtain ⟨w, t, h1, h2, h3⟩ := r.root j hj
    have e := ad4_toNat (p := root) (i := j) (by omega)
    have a8 := align8_toNat (ad4 root j)
    exact ⟨w, t, (ld32_congr (by omega) (keepW h (by unfold BvW; omega) (by omega))).trans h1, h2, h.den _ _ h3⟩
  · obtain ⟨w, t, h1, h2, h3⟩ := r.prog j hj
    have e := imA_nat (p := p) (j := j) (by omega)
    have a8 := align8_toNat (imA p j)
    exact ⟨w, t, (ld32_congr (by omega) (keepW h (by unfold BvW; omega) (by omega))).trans h1, h2, h.den _ _ h3⟩⟩

theorem nw_subI {i j : Nat} (h : j ≤ i) (hi : i < 2 ^ 32) : nw i - nw j = nw (i - j) :=
  BitVec.eq_of_toNat_eq (by rw [nw_toNat (by omega), BitVec.toNat_sub, nw_toNat hi, nw_toNat (by omega)]; omega)

theorem nw_add' {i j : Nat} (h : i + j < 2 ^ 32) : nw i + nw j = nw (i + j) :=
  BitVec.eq_of_toNat_eq (by rw [nw_toNat h, BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega)]; omega)

theorem nw_ltI {i j : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) : nw i < nw j ↔ i < j := by rw [BitVec.lt_def, nw_toNat hi, nw_toNat hj]

theorem if1 {p : Prop} [Decidable p] : ((if p then (1 : W) else 0) = 0 ↔ ¬ p) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun e => absurd e (by decide), fun e => absurd h e⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- **A loop that counts from `i` to `n`.** -/
theorem wp_count {n a b : Nat} (hn : n < 2 ^ 32) (I : Nat → List W → St σ → Prop) {body : List W → PM σ SR} {Q : SR → St σ → Prop} {L : List W} {s : St σ}
    (hc : ∀ i vs s, I i vs s → i ≤ n ∧ vs.getD a 0 = nw i ∧ vs.getD b 0 = nw n) (step : ∀ i vs s, i < n → I i vs s → wp (body vs) (loopQ (I (i + 1)) Q) X s.dec) (fin : ∀ vs s, I n vs s → Q (.norm vs) s) {i0 : Nat} (h0 : I i0 L s) :
    wp (PM.while (fun x1 _ => some (if x1.getD a 0 < x1.getD b 0 then 1 else 0)) body L) Q X s := by
  refine wp_while (fun vs s => ∃ i, I i vs s) ?_ ⟨i0, h0⟩
  rintro vs s2 ⟨i, h⟩
  obtain ⟨h1, h2, h3⟩ := hc i vs s2 h
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · rw [h2, h3] at q
    have hge : ¬ i < n := fun h => if1.1 q ((nw_ltI (by omega) hn).2 h)
    obtain rfl : i = n := by omega
    exact fin vs s2 h
  · rw [h2, h3] at q
    have hlt : i < n := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) hn).1 h'))
    refine (step i vs s2 hlt h).imp (fun r s3 h => ?_) fun _ _ _ h => h
    cases r with
    | norm vs => exact ⟨i + 1, h⟩
    | cont vs => exact ⟨i + 1, h⟩
    | brk vs => exact h
    | retv w => exact h

theorem nw_leI {i j : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) : nw i ≤ nw j ↔ i ≤ j := by rw [BitVec.le_def, nw_toNat hi, nw_toNat hj]

section
variable {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)} [hR : Kept (TbW tXO) R]

/-- The three uses. -/
def FvOp (op : W) (f : Nat → Option Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  (op = 5 ∧ ∃ p n lo, MapR p n lo f g s Q) ∨ (op = 6 ∧ S0R g s Q ∧ f = eraF) ∨ (op = 7 ∧ ∃ np k root p m, HimR np k root p m f g s Q)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`rw_lf_fv`**: the leaves of a replacement of free variables. -/
theorem lf_fv_wp {op : W} {f : Nat → Option Expr} (hI : ∀ g s Q, R g s Q → FvOp op f g s Q) {N : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) (c : Nat) :
    wp (Fd C Nm.prog (nm [114, 119, 95, 108, 102, 95, 102, 118]) [op, N]) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des (opFv f) 0 c t) ∨ (w ≠ 0 ∧ ∃ t', opFv f c t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  have old : opFv f c t t → (N ≠ 0 ∧ ∃ t', opFv f c t t' ∧ Wlt V Z R F Q0 P ((N, t') :: L) s') := fun h2 => ⟨h.ne0 hm, _, h2, h.sub (mem1 hm fun _ hp => hp)⟩
  obtain ⟨fl, rg, r1, r2, -, fv, -⟩ := h.inf hm
  obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, htg, v, hnm, u1, u2⟩ := h.view hm
  unfold Fd
  rw [Nm.F_rw_lf_fv G.hctx]
  show wp (Nm.l_rw_lf_fv C op N) _ _ _
  dsimp only [Nm.l_rw_lf_fv, Nm.s_rw_lf_fv]
  refine wp_ev r1 (wp_ite (fun e1 => wp_pure (.inr (old (opFv_cut f c t (fv.1 e1))))) fun _ => wp_ev r.tg (wp_ite (fun e => wp_pure (.inl ⟨rfl, h, opFv_des f c t fun i T hi => ?_⟩)) fun e => ?_))
  · subst hi; cases v; exact e rfl
  have tag : ∃ i T, t = .fvar i T ∧ a = nw i ∧ i < 2 ^ 32 := by
    have e := Classical.not_not.1 e
    cases v with
    | fvar e1 e2 => exact ⟨_, _, rfl, e1, e2⟩
    | lit e1 e2 j1 j2 => exfalso; have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (13 : W).toNat = 13 from rfl] at this; omega
    | sort | const | app | lam | pi | letE | proj | bvar => exact absurd e (by decide)
  obtain ⟨i, T, rfl, rfl, hi⟩ := tag
  have non : f i = none → opFv f c (.fvar i T) (.fvar i T) := fun e => by show _ = (f i).getD _; rw [e]; rfl
  obtain ⟨g1, Q, hr, hx⟩ := h.say
  have new : ∀ {w : W} {t' : Expr}, f i = some t' → Q.D w t' → (w ≠ 0 ∧ ∃ t', opFv f c (.fvar i T) t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s') := fun e hd => ⟨(hx _ _ hd).ne0 (.head _), _, by show _ = (f i).getD _; rw [e]; rfl, hx _ _ hd⟩
  refine wp_ev r.a ?_
  rcases hI _ _ _ hr with ⟨rfl, p, n, lo, hM⟩ | ⟨rfl, hS, rfl⟩ | ⟨rfl, np, k, root, p, m, hH⟩
  · -- a stretch of variables
    have ld : ∀ {a v : W}, s'.mem a = v → a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → ld64 C s'.mem a = some v := fun e a1 a2 a3 => by rw [← e]; exact ld64_dom (G.hA _ a1 (by omega) (by omega))
    have l1 := ld hM.c1 (by decide) (by decide) (by decide)
    have l2 := ld hM.c2 (by decide) (by decide) (by decide)
    have l3 := ld hM.c3 (by decide) (by decide) (by decide)
    have lt := hM.lt
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_ev l3 (wp_ite (fun q => ?_) fun q => ?_)
    · exact wp_pure (.inr (old (non (hM.no i (.inl ((nw_ltI hi (by omega)).1 q))))))
    have q : lo ≤ i := Nat.le_of_not_lt fun x => q ((nw_ltI hi (by omega)).2 x)
    rw [nw_subI q hi]
    refine wp_ev l2 (wp_ite (fun q2 => ?_) fun q2 => ?_)
    · have := (nw_leI (by omega) (by omega)).1 q2
      exact wp_pure (.inr (old (non (hM.no i (.inr (by omega))))))
    have q2 : i - lo < n := Nat.lt_of_not_le fun x => q2 ((nw_leI (by omega) (by omega)).2 x)
    obtain ⟨w, w1, w2, w3⟩ := hM.cell _ q2
    rw [Nat.add_sub_cancel' q] at w2 w3
    refine wp_ev l1 (wp_ev (by exact w1) (wp_ite (fun q3 => ?_) fun q3 => ?_))
    · exact wp_pure (.inr (old (non (w2 q3))))
    · obtain ⟨t', w4, w5⟩ := w3 q3
      exact wp_pure (.inr (new w4 w5))
  · -- the types are erased
    have l1 : ld64 C s'.mem 68719478616 = some (s'.mem 68719478616) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    refine wp_ite (fun _ => wp_ev l1 (wp_retS ?_)) fun x => absurd rfl x
    rw [Fd_ndmk G.hctx]
    exact wp_call ((((hx _ _ hS).dec.fvar hi (.head _))).imp (fun w s2 h2 => wp_pure (.inr ⟨h2.ne0 (.head _), _, rfl, h2.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))⟩)) fun _ _ _ x => wp_throw x)
  · -- the holes are read back
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun _ => wp_retS (wp_call ?_)) fun x => absurd rfl x
    have ld : ∀ {a v : W}, s'.mem a = v → a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → (a.toNat < 68719484928 ∨ (292057776128 ≤ a.toNat ∧ a.toNat < 295279001600)) → ld64 C s'.dec.mem a = some v := fun e a1 a2 a3 => by rw [← e]; exact ld64_dom (G.hA _ a1 (by omega) (by omega))
    have l1 := ld hH.c1 (by decide) (by decide) (by decide)
    have l2 := ld hH.c2 (by decide) (by decide) (by decide)
    have l3 := ld hH.c3 (by decide) (by decide) (by decide)
    have l4 := ld hH.c4 (by decide) (by decide) (by decide)
    have l5 := ld hH.c5 (by decide) (by decide) (by decide)
    have lt := hH.lt
    refine (?_ : wp _ (fun w s2 => s2.mem = s'.mem ∧ s2.ffi = s'.ffi ∧ ((w = N ∧ f i = none) ∨ ∃ t', f i = some t' ∧ Q.D w t')) X _).imp (fun w s2 ⟨e1, e2, q⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x
    · dsimp only [Nm.l_nest_hole_img, Nm.s_nest_hole_img]
      refine wp_ev l1 (wp_ev l2 (wp_ite (fun q => ?_) fun q => ?_))
      · exact wp_pure ⟨rfl, rfl, .inl ⟨rfl, hH.no i (.inl ((nw_ltI hi (by omega)).1 q))⟩⟩
      have q : np ≤ i := Nat.le_of_not_lt fun x => q ((nw_ltI hi (by omega)).2 x)
      rw [nw_add' (by omega)]
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · have q2 := (nw_ltI hi (by omega)).1 q2
        obtain ⟨w, t, w1, w2, w3⟩ := hH.root (i - np) (by omega)
        rw [nw_subI q hi]
        rw [Nat.add_sub_cancel' q] at w2
        exact wp_ev l3 (wp_ev (by exact w1) (wp_pure ⟨rfl, rfl, .inr ⟨t, w2, w3⟩⟩))
      have q2 : np + k ≤ i := Nat.le_of_not_lt fun x => q2 ((nw_ltI hi (by omega)).2 x)
      rw [nw_subI q2 hi]
      refine wp_ev l5 (wp_ite (fun q3 => ?_) fun q3 => ?_)
      · have q3 := (nw_ltI (by omega) (by omega)).1 q3
        obtain ⟨w, t, w1, w2, w3⟩ := hH.prog (i - (np + k)) q3
        rw [Nat.add_sub_cancel' q2] at w2
        exact wp_ev l4 (wp_ev (by exact w1) (wp_pure ⟨rfl, rfl, .inr ⟨t, w2, w3⟩⟩))
      · have q3 : ¬ i - (np + k) < m := fun x => q3 ((nw_ltI (by omega) (by omega)).2 x)
        exact wp_pure ⟨rfl, rfl, .inl ⟨rfl, hH.no i (.inr (by omega))⟩⟩
    · have mv : ∀ {L' : List (W × Expr)}, Wlt V Z R F Q0 P L' s' → Wlt V Z R F Q0 P L' s2 := fun q => Blt.still (R := And2 R (Wk F [])) q e1 e2
      rcases q with ⟨rfl, q⟩ | ⟨t', q, hd⟩
      · obtain ⟨h1, t', h2, h3⟩ := old (non q)
        exact .inr ⟨h1, t', h2, mv h3⟩
      · obtain ⟨h1, t', h2, h3⟩ := new q hd
        exact .inr ⟨h1, t', h2, mv h3⟩

/-- **The walk.** -/
theorem go_fv (hz : ∀ q, TbW tXO q → Z q) {op : W} (ho : op = 5 ∨ op = 6 ∨ op = 7) {f : Nat → Option Expr} (hF : F op.toNat = some (opFv f)) (hI : ∀ g s Q, R g s Q → FvOp op f g s Q) : GoOk V Z R F Q0 P op (opFv f) := fun h hm hc =>
  rw_go_wp hz hF (by rcases ho with rfl | rfl | rfl <;> decide) (.inr ⟨rfl, by rcases ho with rfl | rfl | rfl <;> decide⟩) (fun h hm hc => by
    haveI : Kept NoW R := hR.no
    rw [Fd_rwLf G.hctx]
    dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
    have k1 : ¬ op ≤ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≤ 7 := by rcases ho with rfl | rfl | rfl <;> decide
    exact wp_ite (fun x => absurd x k1.1) fun _ => wp_ite (fun x => absurd x k1.2.1) fun _ => wp_ite (fun x => absurd x k1.2.2.1) fun _ => wp_ite (fun _ => wp_retS (wp_call ((lf_fv_wp hI h.dec hm _).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) fun x => absurd k1.2.2.2 x) _ rfl h hm hc
end

section
variable {g0 : State} {s s' : St σ}

/-- The node `Sort 0` of the block. -/
def Kx.S0 (x : Kx V G g0 s) : Prop := S0R x.g s x.Q

theorem Kx.Le.s0 {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) (hZ : ¬ Z 68719478616) (hs : x.S0) : y.S0 := by
  have e : s'.mem 68719478616 = s.mem 68719478616 := h.ps _ (by unfold Pst; decide) hZ
  have := h.q.den _ _ hs
  unfold Kx.S0 S0R; rw [e]; exact this

/-- A map in the arena. -/
def Kx.Map (x : Kx V G g0 s) (p : W) (n lo : Nat) (f : Nat → Option Expr) : Prop :=
  (p.toNat % 4 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * n ≤ x.top) ∧ lo + n < 2 ^ 32 ∧
    (∀ j, j < n → ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ (w = 0 → f (lo + j) = none) ∧ (w ≠ 0 → ∃ t, f (lo + j) = some t ∧ x.D w t)) ∧ ∀ i, i < lo ∨ lo + n ≤ i → f i = none

theorem Kx.Le.map {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {n lo : Nat} {f : Nat → Option Expr} (hd : x.Map p n lo f) (hk : x.top ≤ k) : y.Map p n lo f := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hd
  refine ⟨⟨h1, h2, Nat.le_trans h3 h.top⟩, h4, fun j hj => ?_, h6⟩
  obtain ⟨w, w1, w2, w3⟩ := h5 j hj
  obtain ⟨-, a2, a3, a4, -⟩ := ar_at h1 h2 h3 x.th x.t8 hj
  exact ⟨w, (ld32_congr a2 (h.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans w1, w2, fun w0 => (w3 w0).imp fun _ q => ⟨q.1, h.den q.2⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`ix_refv`**. -/
theorem Kx.refv (x : Kx V G g0 s) {e p : W} {t : Expr} {n lo : Nat} {f : Nat → Option Expr} (hd : x.D e t) (hM : x.Map p n lo f) : wp (Nm.l_ix_refv C e p (nw n) (nw lo)) (x.Ret NoW (IsN (t.replaceFVars f))) X s := by
  dsimp only [Nm.l_ix_refv, Nm.s_ix_refv]
  obtain ⟨fl, rg, r1, -, -, fv, -⟩ := (x.via (Z := NoW) (one_mem hd)).inf (.head _)
  refine wp_ev r1 (wp_ite (fun e1 => wp_pure ⟨x, .refl _, ?_⟩) fun _ => ?_)
  · have := opFv_cut f 0 t (fv.1 e1)
    show x.D e _
    rw [← show t = t.replaceFVars f from this]; exact hd
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  obtain ⟨e1, z, z1, z2, z3⟩ := y.par 68719478288 p (by decide) (by decide) (by decide) y3
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2, u3⟩ := z.par 68719478296 (nw n) (by decide) (by decide) (by decide) z3
  refine wp_upd e2 ?_
  obtain ⟨e3, v, v1, v2, v3⟩ := u.par 68719478304 (nw lo) (by decide) (by decide) (by decide) u3
  refine wp_upd e3 ?_
  have xv : ∀ k, x.Le k NoW v := fun k => (((xy k).trans (z1 k) (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)).trans (v1 k) (Nat.le_refl _)
  have c1 : upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw n)) 68719478304 (nw lo) 68719478288 = p := by rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
  have c2 : upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw n)) 68719478304 (nw lo) 68719478296 = nw n := by rw [upd1_ne _ _ (by decide), upd1_self]
  have c3 := upd1_self (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw n)) 68719478304 (nw lo)
  have hM' := ((xv x.top).trans v.le_dec (Nat.le_refl _)).map hM (Nat.le_refl _)
  have hR : MapR p n lo f v.g _ v.dec.Q := ⟨c1, c2, c3, ⟨hM'.1.1, hM'.1.2.1, Nat.le_trans hM'.1.2.2 v.dec.th⟩, hM'.2.1, hM'.2.2.1, hM'.2.2.2⟩
  exact (v.walk (R := MapR p n lo f) hR (F := fun n => if n = 5 then some (opFv f) else none) v3 ((xv 0).den hd) (by decide) (go_fv (fun _ q => q) (.inl rfl) rfl fun _ _ _ q => .inl ⟨rfl, _, _, _, q⟩) fun w s3 z t' w1 _ h1 h2 => wp_pure ⟨z, (xv _).trans (w1 _) (Nat.le_refl _), (show t' = _ from h1) ▸ h2⟩)

/-- **`ix_erase`**. -/
theorem Kx.erase (x : Kx V G g0 s) {e : W} {t : Expr} (hd : x.D e t) (hS : x.S0) : wp (Nm.l_ix_erase C e) (x.Ret NoW (IsN (t.replaceFVars eraF))) X s := by
  dsimp only [Nm.l_ix_erase, Nm.s_ix_erase]
  obtain ⟨fl, rg, r1, -, -, fv, -⟩ := (x.via (Z := NoW) (one_mem hd)).inf (.head _)
  refine wp_ev r1 (wp_ite (fun e1 => wp_pure ⟨x, .refl _, ?_⟩) fun _ => ?_)
  · have := opFv_cut eraF 0 t (fv.1 e1)
    show x.D e _
    rw [← show t = t.replaceFVars eraF from this]; exact hd
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  have hR : S0R y.g _ y.dec.Q := ((xy 0).trans y.le_dec (Nat.le_refl _)).s0 (fun h => h) hS
  exact (y.walk (R := S0R) hR (F := fun n => if n = 6 then some (opFv eraF) else none) y3 ((xy 0).den hd) (by decide) (go_fv (fun _ q => q) (.inr (.inl rfl)) rfl fun _ _ _ q => .inr (.inl ⟨rfl, q, rfl⟩)) fun w s3 z t' w1 _ h1 h2 => wp_pure ⟨z, (xy _).trans (w1 _) (Nat.le_refl _), (show t' = _ from h1) ▸ h2⟩)

/-- The images of the holes, but for the two parameters of the walk. -/
def Kx.Him (x : Kx V G g0 s) (np k : Nat) (p : W) (m : Nat) (f : Nat → Option Expr) : Prop :=
  s.mem 292057776168 = nw np ∧ s.mem 292057776128 = nw k ∧ np + k + m < 2 ^ 32 ∧
    (∃ root, s.mem 292057776296 = root ∧ (root.toNat % 4 = 0 ∧ 283467841536 ≤ root.toNat ∧ root.toNat + 4 * k ≤ x.top) ∧ ∀ j, j < k → ∃ w t, ld32 C s.mem (ad4 root j) = some w ∧ f (np + j) = some t ∧ x.D w t) ∧
    (p.toNat % 8 = 0 ∧ 293265735680 ≤ p.toNat ∧ p.toNat + 32 * m ≤ 293332844544) ∧ (∀ j, j < m → ∃ w t, ld32 C s.mem (imA p j) = some w ∧ f (np + k + j) = some t ∧ x.D w t) ∧ ∀ i, i < np ∨ np + k + m ≤ i → f i = none

theorem Kx.Le.him {k' : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k' Z y) {np k : Nat} {p : W} {m : Nat} (hZ : ∀ q, Z q → ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776304) ∧ ¬ (p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 32 * m)) {f : Nat → Option Expr} (hd : x.Him np k p m f) (hk : x.top ≤ k') : y.Him np k p m f := by
  obtain ⟨c1, c2, lt, ⟨root, c3, ⟨r1, r2, r3⟩, r4⟩, ⟨p1, p2, p3⟩, p4, no⟩ := hd
  have cel : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776304 → s'.mem q = s.mem q := fun q h1 h2 => h.ps q (by unfold Pst; omega) fun x => (hZ q x).1 ⟨h1, h2⟩
  have t8 := x.t8; have th := x.th
  refine ⟨(cel _ (by decide) (by decide)).trans c1, (cel _ (by decide) (by decide)).trans c2, lt, ⟨root, (cel _ (by decide) (by decide)).trans c3, ⟨r1, r2, Nat.le_trans r3 h.top⟩, fun j hj => ?_⟩, ⟨p1, p2, p3⟩, fun j hj => ?_, no⟩
  · obtain ⟨w, t, w1, w2, w3⟩ := r4 j hj
    obtain ⟨-, a2, a3, a4, -⟩ := ar_at r1 r2 r3 th t8 hj
    exact ⟨w, t, (ld32_congr a2 (h.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans w1, w2, h.den w3⟩
  · obtain ⟨w, t, w1, w2, w3⟩ := p4 j hj
    have e := imA_nat (p := p) (j := j) (by omega)
    have a8 := align8_toNat (imA p j)
    exact ⟨w, t, (ld32_congr (by omega) (h.ps _ (by unfold Pst; omega) fun z => (hZ _ z).2 (by omega))).trans w1, w2, h.den w3⟩

set_option maxHeartbeats 1000000 in
/-- **`nest_img`**. -/
theorem Kx.himg (x : Kx V G g0 s) {e p : W} {t : Expr} {np k m : Nat} {f : Nat → Option Expr} (hd : x.D e t) (hM : x.Him np k p m f) : wp (Nm.l_nest_img C e p (nw m)) (x.Ret NoW (IsN (t.replaceFVars f))) X s := by
  dsimp only [Nm.l_nest_img, Nm.s_nest_img]
  obtain ⟨fl, rg, r1, -, -, fv, -⟩ := (x.via (Z := NoW) (one_mem hd)).inf (.head _)
  refine wp_ev r1 (wp_ite (fun e1 => wp_pure ⟨x, .refl _, ?_⟩) fun _ => ?_)
  · have := opFv_cut f 0 t (fv.1 e1)
    show x.D e _
    rw [← show t = t.replaceFVars f from this]; exact hd
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  obtain ⟨e1, z, z1, z2, z3⟩ := y.par 68719478288 p (by decide) (by decide) (by decide) y3
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2, u3⟩ := z.par 68719478296 (nw m) (by decide) (by decide) (by decide) z3
  refine wp_upd e2 ?_
  have xu : ∀ k, x.Le k NoW u := fun k => ((xy k).trans (z1 k) (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)
  have c1 : upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw m) 68719478288 = p := by rw [upd1_ne _ _ (by decide), upd1_self]
  have c2 := upd1_self (upd1 s2.mem 68719478288 p) 68719478296 (nw m)
  obtain ⟨d1, d2, lt, ⟨root, d3, ⟨r1, r2, r3⟩, r4⟩, ⟨p1, p2, p3⟩, p4, no⟩ := ((xu x.top).trans u.le_dec (Nat.le_refl _)).him (fun _ h => h.elim) hM (Nat.le_refl _)
  have th := u.dec.th
  have hR : HimR np k root p m f u.g _ u.dec.Q := ⟨d1, d2, d3, c1, c2, ⟨r1, r2, Nat.le_trans r3 th⟩, ⟨p1, p2, p3⟩, lt, r4, p4, no⟩
  exact (u.walk (R := HimR np k root p m f) hR (F := fun n => if n = 7 then some (opFv f) else none) u3 ((xu 0).den hd) (by decide) (go_fv (fun _ q => q) (.inr (.inr rfl)) rfl fun _ _ _ q => .inr (.inr ⟨rfl, _, _, _, _, _, q⟩)) fun w s3 z t' w1 _ h1 h2 => wp_pure ⟨z, (xu _).trans (w1 _) (Nat.le_refl _), (show t' = _ from h1) ▸ h2⟩)
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.lf_fv_wp
#print axioms ConPanqueque.Lift.Front.Kx.himg
#print axioms ConPanqueque.Lift.Front.Kx.refv
#print axioms ConPanqueque.Lift.Front.Kx.erase
