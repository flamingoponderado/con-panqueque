import ConPanqueque.Lift.Trial.BkKey

/-!
# Trial: the walk of the rewriters

**`rw_go_wp`**: `rw_go(op, e, c)` answers with a term `t'` with `Φ c t t'`, where `Φ` is the relation of the
operation, if its leaves (`rw_lf`) do and an answer is put together from the answers for the parts (`Des`).
**`Kx.clear`**, **`Kx.viaR`**, **`Kx.backR`**: the walk while a block is checked.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

theorem tXO_xa {q : W} (h : TbW tXO q) : XaW q := .inr (.inr h)

section
variable {g0 : State} {s s' : St σ}

/-- **The memo is emptied.** -/
theorem Kx.clear (x : Kx V G g0 s) : wp (Nm.l_tab_clear C 68719482176 8 4) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ T64.Map64 C s2.mem tXO.d tXO.p tXO.cap fun _ => 0) X s := by
  obtain ⟨f, hf⟩ := x.tab _ (.head _)
  refine (T64.tab_clear_wp (layXO G.hA) hf x.Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, -, -⟩ := (MemoT.of G (T := tXO) (.head _)).stp x.Q e1 e3 ⟨_, e2⟩
  obtain ⟨y, h1, -, -, h4⟩ := x.back (Z := TbW tXO) (R := And2 NoR XoT) (P := fun _ => True) (L := []) ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨trivial, _, e2⟩, fun _ h => nomatch h⟩ (fun _ => tXO_xa) fun _ _ _ h => h.2
  exact ⟨y, h1, h4, e2⟩

/-- **To a walk**: the memo is empty, the parameters are as `R` says. -/
theorem Kx.viaR (x : Kx V G g0 s) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} (hR : R x.g s x.Q) (F : Nat → Option (Nat → Expr → Expr → Prop)) (h0 : T64.Map64 C s.mem tXO.d tXO.p tXO.cap fun _ => 0)
    {L : List (W × Expr)} (hL : ∀ p ∈ L, x.D p.1 p.2) : Blt V (TbW tXO) (And2 R (Wk F [])) x.Q (fun _ => True) L s :=
  ⟨x.g, [], x.Q, .nil fun _ => trivial, .refl _, ⟨hR, (fun _ h => nomatch h), _, h0, fun _ hK => absurd rfl hK⟩, hL⟩

/-- **Back from a walk.** -/
theorem Kx.backR (x : Kx V G g0 s) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)}
    (h : Blt V (TbW tXO) (And2 R (Wk F [])) x.Q P L s') : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ (∀ p ∈ L, y.D p.1 p.2) ∧ y.top = x.top := by
  obtain ⟨y, h1, h2, -, h4⟩ := x.back h (fun _ => tXO_xa) fun _ _ _ ⟨_, _, f, a, _⟩ => ⟨f, a⟩
  exact ⟨y, h1, h2, h4⟩
end

section
variable {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)}

theorem prmNil : PrmOk tXO [] := fun _ h => nomatch h

instance : Kept NoW (Wk (G := G) F []) := RwM.keptN (MemoT.of G (.head _)) prmNil

/-- The recursive call. -/
noncomputable def rwGo (C : Ctx) (op N c : W) : PM σ W := Fd C Nm.prog (nm [114, 119, 95, 103, 111]) [op, N, c]

/-- The leaves. -/
noncomputable def rwLf (C : Ctx) (op N c : W) : PM σ W := Fd C Nm.prog (nm [114, 119, 95, 108, 102]) [op, N, c]

/-- **The state in a walk.** -/
abbrev Wlt (V : Type w) [ConLeche.SetTheory V] (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) (F : Nat → Option (Nat → Expr → Expr → Prop)) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (L : List (W × Expr)) (s' : St σ) : Prop :=
  Blt V Z (And2 R (Wk F [])) Q0 P L s'

/-- **What the leaves of an operation do** at the cursors `Cc`: an answer, or 0 and the answer is put together from the parts. -/
def LeafAt (V : Type w) [ConLeche.SetTheory V] (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) (F : Nat → Option (Nat → Expr → Expr → Prop)) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (Cc : Nat → Prop) (op : W) (Φ : Nat → Expr → Expr → Prop) (β : Nat) : Prop :=
  ∀ {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ}, Wlt V Z R F Q0 P L s' → (N, t) ∈ L → c.toNat < 2 ^ 28 → Cc c.toNat →
    wp (rwLf C op N c) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des Φ β c.toNat t) ∨ (w ≠ 0 ∧ ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s'

/-- What the leaves do at any cursor. -/
def LeafOk (V : Type w) [ConLeche.SetTheory V] (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) (F : Nat → Option (Nat → Expr → Expr → Prop)) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (op : W) (Φ : Nat → Expr → Expr → Prop) (β : Nat) : Prop :=
  ∀ {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ}, Wlt V Z R F Q0 P L s' → (N, t) ∈ L → c.toNat < 2 ^ 28 →
    wp (rwLf C op N c) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des Φ β c.toNat t) ∨ (w ≠ 0 ∧ ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s'

variable [hR : Kept (TbW tXO) R] {op : W} {Φ : Nat → Expr → Expr → Prop} {β : Nat}

theorem walk_get (hF : F op.toNat = some Φ) (ho : op.toNat < 16) {L : List (W × Expr)} (h : Wlt V Z R F Q0 P L s') {N c : W} {t : Expr} (hN : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) :
    wp (Nm.l_tab_get C 68719482176 (N ||| c <<< (32 : Nat) ||| op <<< (60 : Nat))) (fun w s2 => Wlt V Z R F Q0 P L s2 ∧ (w ≠ 0 → ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  haveI hW : Kept NoW (RwM (G := G) tXO rkey (· < 2 ^ 32) [] (WkΨ F)) := inferInstanceAs (Kept NoW (Wk F []))
  rw [rkey_eq (h.lt hN) hc ho]
  refine (rw_get (T := tXO) (MemoT.of G (.head _)) rkeyOk h hN (cur_lt ho hc)).imp (fun w s2 ⟨h1, h2⟩ => ⟨h1, fun w0 => ?_⟩) fun _ _ _ x => x
  have h3 := h2 w0
  rw [wkΨ_at hF hc] at h3
  exact h3.ofV

theorem walk_put (hz : ∀ q, TbW tXO q → Z q) (hF : F op.toNat = some Φ) (ho : op.toNat < 16) {L : List (W × Expr)} (h : Wlt V Z R F Q0 P L s') {N c w : W} {t t' : Expr} (hN : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) (hw : (w, t') ∈ L) (hΦ : Φ c.toNat t t') :
    wp (Nm.l_tab_put C 68719482176 (N ||| c <<< (32 : Nat) ||| op <<< (60 : Nat)) w) (fun _ s2 => Wlt V Z R F Q0 P L s2) X s' := by
  rw [rkey_eq (h.lt hN) hc ho]
  have h1 : Blt V Z (And2 (And2 R (Wk F [])) (WkΨ F (cur op.toNat c.toNat) t w)) Q0 P L s' := by rw [wkΨ_at hF hc]; exact h.toV hw hΦ
  exact (rw_put (T := tXO) (MemoT.of G (.head _)) prmNil rkeyOk hz h1 hN (cur_lt ho hc) (h.lt hw)).imp (fun _ s2 q => q.re fun _ _ r => r.1) fun _ _ _ x => x
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The walk.** -/
theorem rw_go_wpC {Cc : Nat → Prop} (hCc : ∀ n, Cc n → Cc (n + β)) (hz : ∀ q, TbW tXO q → Z q) (hF : F op.toNat = some Φ) (ho : op.toNat < 16) (hβ : (β = 1 ∧ op ≤ 3) ∨ (β = 0 ∧ ¬ op ≤ 3)) (hl : LeafAt V Z R F Q0 P Cc op Φ β) :
    ∀ (z : Nat) {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ}, N.toNat = z → Wlt V Z R F Q0 P L s' → (N, t) ∈ L → c.toNat < 2 ^ 28 ∧ Cc c.toNat →
      wp (rwGo C op N c) (fun w s2 => ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2) X s' := by
  haveI : Kept NoW R := hR.no
  intro z
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro N c t L s' hN h hm hc
  have hc0 := hc.1
  have kid : ∀ {x c' : W} {T : Expr} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → c'.toNat < 2 ^ 28 ∧ Cc c'.toNat → Wlt V Z R F Q0 P L' s2 → (x, T) ∈ L' →
      (∀ w s3 T', Φ c'.toNat T T' → Wlt V Z R F Q0 P ((w, T') :: L') s3 → wp (κ w) Q X s3) → wp (PM.call (Fd C Nm.prog (nm [114, 119, 95, 103, 111]) [op, x, c']) κ PM.throw) Q X s2 :=
    fun hx hc' h2 hT hQ => wp_call ((ih _ (by omega) rfl h2.dec hT hc').imp (fun w s3 ⟨T', q1, q2⟩ => hQ w s3 T' q1 q2) fun _ _ _ x => wp_throw x)
  unfold rwGo Fd
  rw [Nm.F_rw_go G.hctx]
  show wp (Nm.l_rw_go C op N c) _ _ _
  dsimp only [Nm.l_rw_go, Nm.s_rw_go]
  refine wp_retS (wp_call ((hl h.dec hm hc.1 hc.2).imp (fun w s2 q => ?_) fun _ _ _ x => wp_throw x))
  rcases q with ⟨rfl, h1, hd⟩ | ⟨w0, t', h1, h2⟩
  case inr => exact wp_ite (fun e => absurd e w0) fun _ => wp_pure ⟨t', h1, h2⟩
  refine wp_ite (fun _ => ?_) fun e => absurd rfl e
  -- the end: the answer is noted
  have fin : ∀ {w : W} {t' : Expr} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, Wlt V Z R F Q0 P ((w, t') :: L') s2 → Φ c.toNat t t' → (∀ p ∈ L, p ∈ L') →
      (∀ w' s3, Wlt V Z R F Q0 P ((w, t') :: L) s3 → wp (κ w') Q X s3) → wp (PM.call (Nm.l_tab_put C 68719482176 (N ||| c <<< (32 : Nat) ||| op <<< (60 : Nat)) w) κ PM.throw) Q X s2 :=
    fun h2 hΦ hL hQ => wp_call ((walk_put hz hF ho h2.dec (.tail _ (hL _ hm)) hc.1 (.head _) hΦ).imp (fun w' s3 q => hQ w' s3 (q.sub fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .head _) fun x => .tail _ (hL _ x))) fun _ _ _ x => wp_throw x)
  have look : ∀ {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, Wlt V Z R F Q0 P L s2 → (∀ w s3, Wlt V Z R F Q0 P L s3 → (w ≠ 0 → ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s3) → wp (κ w) Q X s3) →
      wp (PM.call (Nm.l_tab_get C 68719482176 (N ||| c <<< (32 : Nat) ||| op <<< (60 : Nat))) κ PM.throw) Q X s2 :=
    fun h2 hQ => wp_call ((walk_get hF ho h2.dec hm hc.1).imp (fun w s3 q => hQ w s3 q.1 q.2) fun _ _ _ x => wp_throw x)
  -- the cursor below a binder
  have step : ∀ {f : List W → PM σ SR} {xs : List W} {Q : SR → St σ → Prop} {s3 : St σ}, (∀ c1 : W, c1.toNat = c.toNat + β → c1.toNat < 2 ^ 28 ∧ Cc c1.toNat → (β = 1 → (c.toNat + 1) % 4096 ≠ 0) → wp (f (c1 :: xs)) Q X s3) →
      wp ((if op ≤ 3 then if c + 1 &&& 4095 = 0 then PM.throw (nm [69, 114, 114]) 11 else PM.pure (SR.norm ((c + 1) :: xs)) else PM.pure (SR.norm (c :: xs))).seqS f) Q X s3 := by
    intro f xs Q s3 hQ
    have hc1 : (c + 1).toNat = c.toNat + 1 := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
    have hm4 : (c + 1 &&& 4095).toNat = (c.toNat + 1) % 4096 := by
      rw [BitVec.toNat_and, hc1, show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rcases hβ with ⟨rfl, o3⟩ | ⟨rfl, o3⟩
    · refine wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun h4 => wp_pure (hQ _ hc1 ⟨?_, hc1 ▸ hCc _ hc.2⟩ fun _ => ?_)) fun x => absurd o3 x)
      · have : (c.toNat + 1) % 4096 ≠ 0 := fun e => h4 (BitVec.eq_of_toNat_eq (hm4.trans e))
        rw [hc1]; omega
      · exact fun e => h4 (BitVec.eq_of_toNat_eq (hm4.trans e))
    · exact wp_seqS (wp_ite (fun x => absurd x o3) fun _ => wp_pure (hQ _ rfl hc fun e => nomatch e))
  obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, htg, v, hnm, u1, u2⟩ := h1.view hm
  have same : Wlt V Z R F Q0 P ((N, t) :: L) s2 := h1.sub (mem1 hm fun _ hp => hp)
  refine wp_ev r.tg ?_
  cases v with
  | bvar e h => exact wp_ite (fun _ => wp_pure ⟨_, hd, same⟩) fun x => absurd (by decide) x
  | sort e h h1 => exact wp_ite (fun _ => wp_pure ⟨_, hd, same⟩) fun x => absurd (by decide) x
  | const e e' h h1 h2 => exact wp_ite (fun _ => wp_pure ⟨_, hd, same⟩) fun x => absurd (by decide) x
  | lit e e' j1 j2 h1 h2 =>
    have k1 : ¬ (nw tg : W) < 4 := by rw [BitVec.lt_def, nw_toNat (by omega), show (4 : W).toNat = 4 from rfl]; omega
    have k2 : (8 : W) ≤ nw tg := by rw [BitVec.le_def, nw_toNat (by omega), show (8 : W).toNat = 8 from rfl]; omega
    have k3 : (nw tg : W) ≠ 12 := fun e => by have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (12 : W).toNat = 12 from rfl] at this; omega
    exact wp_ite (fun x => absurd x k1) fun _ => wp_popS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure ⟨_, hd, same⟩) fun x => absurd k3 x) fun x => absurd k2 x))
  | fvar e hi o1 h1 => exact wp_ite (fun x => absurd x (by decide)) fun _ => wp_popS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure ⟨_, hd, same⟩) fun x => absurd (by decide) x) fun x => absurd (by decide) x))
  | @app T1 B1 o1 o2 g1 g2 =>
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_popS (wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (step fun c1 e1 e2 e3 => ?_)
    nrm
    refine wp_popS (look h1 fun w s3 g3 g4 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g4 w0))
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g3.two hm (.inl rfl)
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 hc g5 (.head _) fun w1 s4 T2 f1 g6 => ?_)))
    obtain ⟨a, b, r1, r2, o1, o2, g7⟩ := g6.two (.tail _ (.tail _ (.tail _ hm))) (.inl rfl)
    refine wp_ev r2 (wp_popS (kid o2 hc g7 (.tail _ (.head _)) fun w2 s5 B2 f2 g8 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g8.dec.app (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).imp (fun w3 s6 g9 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g9 (hd _ _ f1 f2) (fun p hp => ?_) fun _ s7 g10 => wp_pure (wp_pure ⟨_, hd _ _ f1 f2, g10⟩))
    simp [hp]
  | @lam T1 B1 o1 o2 g1 g2 =>
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_popS (wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (step fun c1 e1 e2 e3 => ?_)
    nrm
    refine wp_popS (look h1 fun w s3 g3 g4 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g4 w0))
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g3.two hm (.inr (.inl rfl))
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 hc g5 (.head _) fun w1 s4 T2 f1 g6 => ?_)))
    obtain ⟨a, b, r1, r2, o1, o2, g7⟩ := g6.two (.tail _ (.tail _ (.tail _ hm))) (.inr (.inl rfl))
    refine wp_ev r2 (wp_popS (kid o2 e2 g7 (.tail _ (.head _)) fun w2 s5 B2 f2 g8 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g8.dec.lam (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).imp (fun w3 s6 g9 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g9 (hd e3 _ _ f1 (e1 ▸ f2)) (fun p hp => ?_) fun _ s7 g10 => wp_pure (wp_pure ⟨_, hd e3 _ _ f1 (e1 ▸ f2), g10⟩))
    simp [hp]
  | @pi T1 B1 o1 o2 g1 g2 =>
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_popS (wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (step fun c1 e1 e2 e3 => ?_)
    nrm
    refine wp_popS (look h1 fun w s3 g3 g4 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g4 w0))
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g3.two hm (.inr (.inr rfl))
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 hc g5 (.head _) fun w1 s4 T2 f1 g6 => ?_)))
    obtain ⟨a, b, r1, r2, o1, o2, g7⟩ := g6.two (.tail _ (.tail _ (.tail _ hm))) (.inr (.inr rfl))
    refine wp_ev r2 (wp_popS (kid o2 e2 g7 (.tail _ (.head _)) fun w2 s5 B2 f2 g8 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g8.dec.pi (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).imp (fun w3 s6 g9 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g9 (hd e3 _ _ f1 (e1 ▸ f2)) (fun p hp => ?_) fun _ s7 g10 => wp_pure (wp_pure ⟨_, hd e3 _ _ f1 (e1 ▸ f2), g10⟩))
    simp [hp]
  | @letE T1 V1 B1 o1 o2 o3 g1 g2 g3 =>
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_popS (wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (step fun c1 e1 e2 e3 => ?_)
    nrm
    refine wp_popS (look h1 fun w s3 g3 g4 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g4 w0))
    obtain ⟨a, b, d, r1, r2, r3, o1, o2, o3, -, -, -, g5⟩ := g3.three hm
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 hc g5 (.head _) fun w1 s4 T2 f1 g6 => ?_)))
    obtain ⟨a, b, d, r1, r2, r3, o1, o2, o3, -, g7, -, -⟩ := g6.three (.tail _ (.tail _ hm))
    refine wp_ev r2 (wp_popS (kid o2 hc g7 (.head _) fun w2 s5 V2 f2 g8 => ?_))
    obtain ⟨a, b, d, r1, r2, r3, o1, o2, o3, -, -, g9, -⟩ := g8.three (.tail _ (.tail _ (.tail _ (.tail _ hm))))
    refine wp_ev r3 (wp_popS (kid o3 e2 g9 (.head _) fun w3 s6 B2 f3 g10 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g10.dec.letE (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.head _)).imp (fun w4 s7 g11 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g11 (hd e3 _ _ _ f1 f2 (e1 ▸ f3)) (fun p hp => ?_) fun _ s8 g12 => wp_pure (wp_pure ⟨_, hd e3 _ _ _ f1 f2 (e1 ▸ f3), g12⟩))
    simp [hp]
  | @proj s' i' E e e' g1 g2 o1 g3 =>
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_popS (wp_seqS (wp_ite (fun _ => wp_ite (fun x => absurd rfl x) fun _ => wp_pure ?_) fun x => absurd (by decide) x))
    show wp _ _ _ _
    nrm
    refine wp_popS (step fun c1 e1 e2 e3 => ?_)
    nrm
    refine wp_popS (look h1 fun w s3 g3 g4 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g4 w0))
    obtain ⟨j, b, r1, r2, r3, j1, j2, j3, o1, g5⟩ := g3.prj hm
    refine wp_popS (wp_seqS (wp_ev r2 (kid o1 hc g5 (.head _) fun w1 s4 E2 f1 g6 => ?_)))
    obtain ⟨j, b, r1, r2, r3, j1, j2, j3, o1, -⟩ := g6.prj (.tail _ (.tail _ hm))
    refine wp_ev r1 (wp_ev r3 (wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g6.dec.proj j1 j2 (.head _)).imp (fun w3 s6 g7 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    rw [← j3] at g7
    refine wp_seqS (fin g7 (hd _ f1) (fun p hp => ?_) fun _ s7 g8 => wp_pure (wp_pure ⟨_, hd _ f1, g8⟩))
    simp [hp]

set_option maxRecDepth 4000 in
/-- The walk at any cursor. -/
theorem rw_go_wp (hz : ∀ q, TbW tXO q → Z q) (hF : F op.toNat = some Φ) (ho : op.toNat < 16) (hβ : (β = 1 ∧ op ≤ 3) ∨ (β = 0 ∧ ¬ op ≤ 3)) (hl : LeafOk V Z R F Q0 P op Φ β)
    (z : Nat) {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (hN : N.toNat = z) (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) :
    wp (rwGo C op N c) (fun w s2 => ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2) X s' :=
  rw_go_wpC (Cc := fun _ => True) (fun _ h => h) hz hF ho hβ (fun h hm hc _ => hl h hm hc) z hN h hm ⟨hc, trivial⟩
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.walk_put
#print axioms ConPanqueque.Lift.Front.Kx.backR
#print axioms ConPanqueque.Lift.Front.rw_go_wp
