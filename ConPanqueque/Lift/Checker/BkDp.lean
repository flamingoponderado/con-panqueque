import ConPanqueque.Lift.Checker.BkTk
import ConPanqueque.Lift.Checker.BkAdd

/-!
# the depth of a term, and equality up to levels

Both walks note their results in `T_IX2` (**`Kx.Mm`**).  **`Kx.depth`**: `ix_depth` is `Expr.depth`; **`Kx.lvleq`**: when `ix_lvleq` answers 1, `Expr.lvlEq` holds.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### Nodes with two or three parts -/

/-- The parts of an application, a binder or a `let`. -/
def kdE : Expr → Option (Expr × Expr × Option Expr)
  | .app f a => some (f, a, none)
  | .lam f a => some (f, a, none)
  | .forallE f a => some (f, a, none)
  | .letE f a b => some (f, a, some b)
  | _ => none

/-- The tag of such a node. -/
def tgE : Expr → Nat
  | .app _ _ => 4
  | .lam _ _ => 5
  | .forallE _ _ => 6
  | .letE _ _ _ => 7
  | _ => 0

theorem depth_kd {t F Y : Expr} {o : Option Expr} (h : kdE t = some (F, Y, o)) : t.depth = (o.elim (max F.depth Y.depth) fun Z => max (max F.depth Y.depth) Z.depth) + 1 := by
  cases t <;> simp only [kdE, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals (obtain ⟨rfl, rfl, rfl⟩ := h; rfl)

theorem dep_pos : ∀ t : Expr, 0 < t.depth := fun t => by cases t <;> exact Nat.succ_pos _

theorem lvlEq_kd {t t' F Y F' Y' : Expr} {o o' : Option Expr} (h : kdE t = some (F, Y, o)) (h' : kdE t' = some (F', Y', o')) (ht : tgE t = tgE t') (h1 : F.lvlEq F' = true) (h2 : Y.lvlEq Y' = true)
    (h3 : ∀ Z Z', o = some Z → o' = some Z' → Z.lvlEq Z' = true) : t.lvlEq t' = true := by
  cases t <;> simp only [kdE, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    cases t' <;> simp only [kdE, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h' <;> simp only [tgE, Nat.reduceEqDiff] at ht
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := h'
    rw [Expr.lvlEq, h1, h2]
    first
      | (rw [h3 _ _ rfl rfl]; simp)
      | simp

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The parts of a node.** -/
theorem Kx.kid (x : Kx V G g0 s) {N : W} {t F Y : Expr} {o : Option Expr} (hd : x.D N t) (h : kdE t = some (F, Y, o)) : ∃ a b c, ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw (tgE t)) ∧ (tgE t = 4 ∨ tgE t = 5 ∨ tgE t = 6 ∨ tgE t = 7) ∧ (tgE t = 7 ↔ o ≠ none) ∧
    ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ ld32 C s.mem (N <<< (4 : Nat) + 8) = some c ∧
    x.D a F ∧ x.D b Y ∧ a.toNat < N.toNat ∧ b.toNat < N.toNat ∧ ∀ Z, o = some Z → x.D c Z ∧ c.toNat < N.toNat := by
  obtain ⟨k, a, b, c, r, hk, v⟩ := Den.view hd
  cases v with
  | app o1 o2 k1 k2 | lam o1 o2 k1 k2 | pi o1 o2 k1 k2 =>
    simp only [kdE, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨a, b, c, r.tg, by simp [tgE], by simp [tgE], r.a, r.b, r.c, k1, k2, o1, o2, fun _ q => nomatch q⟩
  | letE o1 o2 o3 k1 k2 k3 =>
    simp only [kdE, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨a, b, c, r.tg, by simp [tgE], by simp [tgE], r.a, r.b, r.c, k1, k2, o1, o2, fun _ q => by cases q; exact ⟨k3, o3⟩⟩
  | bvar | sort | const | lit | proj | fvar => simp only [kdE, reduceCtorEq] at h

/-- The part of a projection. -/
theorem Kx.pkid (x : Kx V G g0 s) {N : W} {t E : Expr} {S : Name} {i : Nat} (hd : x.D N t) (h : t = .proj S i E) : ∃ a b c, ld8 C s.mem (N <<< (4 : Nat) + 12) = some 12 ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧
    ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ ld32 C s.mem (N <<< (4 : Nat) + 8) = some c ∧ x.Nm a S ∧ c = nw i ∧ i < 2 ^ 32 ∧ x.D b E ∧ b.toNat < N.toNat := by
  obtain ⟨k, a, b, c, r, hk, v⟩ := Den.view hd
  cases v with
  | proj e1 e2 o1 o2 o3 k1 =>
    simp only [Expr.proj.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨a, b, c, r.tg, r.a, r.b, r.c, ⟨_, e1, o1, rfl⟩, e2, o2, k1, o3⟩
  | bvar | sort | const | lit | app | lam | pi | letE | fvar => simp only [reduceCtorEq] at h

/-- The number of a node is at least the depth of its term. -/
theorem Kx.dep_le (x : Kx V G g0 s) : ∀ (n : Nat) {N : W} {t : Expr}, N.toNat = n → x.D N t → t.depth + 2 ^ 31 ≤ N.toNat + 1 ∧ N.toNat < 2 ^ 32 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro N t hn hd
    obtain ⟨k, a, b, c, r, hk, v⟩ := Den.view hd
    have lo := r.lo
    refine ⟨?_, r.hi⟩
    cases v with
    | app o1 o2 k1 k2 | lam o1 o2 k1 k2 | pi o1 o2 k1 k2 =>
      have h1 := (ih _ (by omega) rfl k1).1; have h2 := (ih _ (by omega) rfl k2).1
      rw [Expr.depth]; omega
    | letE o1 o2 o3 k1 k2 k3 =>
      have h1 := (ih _ (by omega) rfl k1).1; have h2 := (ih _ (by omega) rfl k2).1; have h3 := (ih _ (by omega) rfl k3).1
      rw [Expr.depth]; omega
    | proj e1 e2 o1 o2 o3 k1 =>
      have h1 := (ih _ (by omega) rfl k1).1
      rw [Expr.depth]; omega
    | bvar | sort | const | lit | fvar => show 1 + 2 ^ 31 ≤ _; omega

/-! ### The memo -/

/-- `T_IX2`. -/
def tI2 : T64.Tb := ⟨68719482624, 227232710656, 24⟩

theorem tI2_mem : tI2 ∈ mTabs := .tail _ (.tail _ (.head _))

/-- What is noted for a key. -/
abbrev Nt2 := (W → Expr → Prop) → W → W → Prop

/-- **The notes in `T_IX2` are right.** -/
def Kx.Mm (x : Kx V G g0 s) (Φ : Nt2) : Prop := ∃ f, T64.Map64 C s.mem tI2.d tI2.p tI2.cap f ∧ ∀ K, f K ≠ 0 → Φ x.D K (f K)

/-- Notes stay right. -/
def Nt2.Mono (Φ : Nt2) : Prop := ∀ D D' : W → Expr → Prop, (∀ w t, D w t → D' w t) → ∀ K v, Φ D K v → Φ D' K v

theorem Kx.Mm.move {Φ : Nt2} (hΦ : Φ.Mono) {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Mm Φ) (hl : x.Le 0 NoW y) (hm : ∀ q, TbW tI2 q → s'.mem q = s.mem q) : y.Mm Φ := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1.frame (mLay G.hA _ tI2_mem) hm, fun K hK => hΦ _ _ (fun w t d => hl.den d) K _ (h2 K hK)⟩

theorem Kx.ix2 (x : Kx V G g0 s) (e1 : SameF s.ffi s'.ffi) (e3 : ∀ q, ¬ TbW tI2 q → s'.mem q = s.mem q) (e2 : ∃ f, T64.Map64 C s'.mem tI2.d tI2.p tI2.cap f) : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top := by
  obtain ⟨Q', q1, q2, q3⟩ := (MemoT.of G tI2_mem).stp x.Q e1 e3 e2
  have nu : ∀ q, TbW tI2 q → (68719482624 ≤ q.toNat ∧ q.toNat < 68719482688) ∨ (227232710656 ≤ q.toNat ∧ q.toNat < 227769581568) := fun q hq => by
    have a1 : (68719482624 : W).toNat = 68719482624 := rfl
    have a2 : (227232710656 : W).toNat = 227232710656 := rfl
    unfold TbW T64.Own tI2 at hq; dsimp only at hq; omega
  obtain ⟨y, y1, y2, -⟩ := x.off q1 e3 (fun q hq => by have := nu q hq; unfold BvW; omega) (fun q hq => by have := nu q hq; unfold Arn Pst SeA; omega) fun t ht => by
    by_cases c : t = tI2
    · subst c; exact e2
    · refine (x.tab t ht).imp fun f h => h.frame (mLay G.hA t ht) fun q hq => e3 q fun q' => ?_
      have a1 := nu q q'
      have a2 := mOwn ht hq
      rcases List.mem_cons.1 ht with rfl | ht
      · have b1 : (68719482176 : W).toNat = 68719482176 := rfl
        have b2 : (224145702912 : W).toNat = 224145702912 := rfl
        unfold T64.Own at hq; dsimp only at hq; omega
      rcases List.mem_cons.1 ht with rfl | ht
      · have b1 : (68719482496 : W).toNat = 68719482496 := rfl
        have b2 : (226561622016 : W).toNat = 226561622016 := rfl
        unfold T64.Own at hq; dsimp only at hq; omega
      · exact c (List.mem_singleton.1 ht)
  exact ⟨y, y1, y2⟩

theorem Kx.clear2 (x : Kx V G g0 s) (Φ : Nt2) : wp (Nm.l_tab_clear C 68719482624 8 4) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Mm Φ) X s := by
  obtain ⟨f, hf⟩ := x.tab _ tI2_mem
  refine (T64.tab_clear_wp (mLay G.hA _ tI2_mem) hf x.Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ h => h
  obtain ⟨y, h1, h2⟩ := x.ix2 e1 e3 ⟨_, e2⟩
  exact ⟨y, h1, h2, _, e2, fun _ hK => absurd rfl hK⟩

theorem Kx.Mm.get {Φ : Nt2} {x : Kx V G g0 s} (h : x.Mm Φ) {K : W} (hK : K ≠ 0) : wp (Nm.l_tab_get C 68719482624 K) (x.Rd fun w => w ≠ 0 → Φ x.D K w) X s := by
  obtain ⟨f, h1, h2⟩ := h
  exact (T64.tab_get_wp (mLay G.hA _ tI2_mem) h1 hK).imp (fun w s2 ⟨e1, e2, e3⟩ => ⟨fun q => by rw [e1] at q ⊢; exact h2 K q, e2, e3⟩) fun _ _ _ h => h

theorem Kx.Mm.put {Φ : Nt2} (hΦ : Φ.Mono) {x : Kx V G g0 s} (h : x.Mm Φ) {K v : W} (hK : K ≠ 0) (hv : v.toNat < 2 ^ 32) (hn : Φ x.D K v) :
    wp (Nm.l_tab_put C 68719482624 K v) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Mm Φ) X s := by
  obtain ⟨f, h1, h2⟩ := h
  refine (T64.tab_put_wp (v := v) (G.hE 11) (mLay G.hA _ tI2_mem) h1 hK x.Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ h => h
  obtain ⟨y, y1, y2⟩ := x.ix2 e1 e3 ⟨_, e2⟩
  refine ⟨y, y1, y2, _, e2, fun K' hK' => hΦ _ _ (fun w t d => (y1 0).den d) _ _ ?_⟩
  unfold T64.fset at hK' ⊢
  by_cases c : K' = K
  · subst c; rw [ite_eq_left rfl, lo32_of hv]; exact hn
  · rw [ite_eq_right c] at hK' ⊢; exact h2 K' hK'

/-! ### The depth -/

/-- The note of a depth. -/
def DpN : Nt2 := fun D K v => ∃ N t, K = N ||| 1152921504606846976 ∧ N.toNat < 2 ^ 32 ∧ D N t ∧ v = nw t.depth

theorem DpN.mono : DpN.Mono := fun _ _ h _ _ ⟨N, t, h1, h2, h3, h4⟩ => ⟨N, t, h1, h2, h _ _ h3, h4⟩

theorem dpK {N : W} (h : N.toNat < 2 ^ 32) : (N ||| 1152921504606846976 : W).toNat = 1152921504606846976 + N.toNat := by
  rw [BitVec.toNat_or, Nat.or_comm, show (1152921504606846976 : W).toNat = 2 ^ 60 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- What a walk of the depth leaves. -/
def Kx.DpP (x : Kx V G g0 s) (t : Expr) (w : W) (s' : St σ) : Prop := w = nw t.depth ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Mm DpN

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem depthGo_wp : ∀ (n : Nat) {s : St σ} (x : Kx V G g0 s) {N : W} {t : Expr}, N.toNat = n → x.D N t → x.Mm DpN → wp (Fd C Nm.prog (nm [105, 120, 95, 100, 101, 112, 116, 104, 95, 103, 111]) [N]) (x.DpP t) X s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s x N t hn hd hM
    -- a part
    have sub : ∀ {s1 : St σ} (y : Kx V G g0 s1) {M : W} {u : Expr} {α : Type} {κ : W → PM σ α} {Q : α → St σ → Prop}, M.toNat < n → y.D M u → y.Mm DpN →
        (∀ s2 (z : Kx V G g0 s2), (∀ k, y.Le k NoW z) → z.top = y.top → z.Mm DpN → wp (κ (nw u.depth)) Q X s2) → wp (PM.call (Fd C Nm.prog (nm [105, 120, 95, 100, 101, 112, 116, 104, 95, 103, 111]) [M]) κ PM.throw) Q X s1 := fun y M u α κ Q hM hu hy hk =>
      wp_call ((ih _ hM y.dec rfl ((y.le_dec (k := 0) (Z := NoW)).den hu) (hy.move DpN.mono y.le_dec fun _ _ => rfl)).imp (fun w s2 ⟨e, z, z1, z2, z3⟩ => by subst e; exact hk s2 z (fun k => y.le_dec.trans (z1 k) (Nat.le_refl _)) z2 z3) fun _ _ _ q => wp_throw q)
    have hN := (x.dep_le _ rfl hd)
    have dl : t.depth < 2 ^ 32 := by omega
    have K0 : (N ||| 1152921504606846976 : W) ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [dpK hN.2, show (0 : W).toNat = 0 from rfl] at this; omega
    -- the note is made
    have note : ∀ {s1 : St σ} (y : Kx V G g0 s1) {v : W} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ k, x.Le k NoW y) → y.top = x.top → y.Mm DpN → v = nw t.depth →
        (∀ (w : W) s2, x.DpP t (nw t.depth) s2 → wp (κ w) Q X s2) → wp (PM.call (Nm.l_tab_put C 68719482624 (N ||| 1152921504606846976) v) κ PM.throw) Q X s1 := fun y v κ Q y1 y2 y3 hv hk => by
      subst hv
      exact wp_call (((y3.move DpN.mono (y := y.dec) y.le_dec fun _ _ => rfl).put DpN.mono K0 (by rw [nw_toNat dl]; exact dl) ⟨N, t, rfl, hN.2, ((y1 0).trans y.le_dec (Nat.le_refl _)).den hd, rfl⟩).imp
        (fun w s2 ⟨z, z1, z2, z3⟩ => hk w s2 ⟨rfl, z, fun k => ((y1 k).trans y.le_dec (Nat.le_refl _)).trans (z1 k) (Nat.le_refl _), z2.trans y2, z3⟩) fun _ _ _ q => wp_throw q)
    -- the memo is asked
    have ask : ∀ {κ : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ s2, x.DpP t (nw t.depth) s2 → wp (κ (nw t.depth)) Q X s2) → (∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → y.Mm DpN → wp (κ 0) Q X s2) →
        wp (PM.call (Nm.l_tab_get C 68719482624 (N ||| 1152921504606846976)) κ PM.throw) Q X s := fun {κ Q} h1 h2 =>
      x.callR ((hM.move DpN.mono (y := x.dec) x.le_dec fun _ _ => rfl).get K0) fun w s2 y y1 y2 y3 hw => by
        have yM := hM.move DpN.mono (y1 0 NoW) fun q _ => by rw [y3]
        by_cases w0 : w = 0
        · subst w0; exact h2 s2 y (fun k => y1 k _) y2 yM
        · obtain ⟨N', t', k1, k2, k3, k4⟩ := hw w0
          have e : N' = N := BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat k1; rw [dpK hN.2, dpK k2] at this; omega)
          subst e
          obtain rfl := (Den.uniq (show Den C s.mem x.Q.fs.atoms x.Q.B N' t' from k3) hd)
          subst k4
          exact h1 s2 ⟨rfl, y, fun k => y1 k _, y2, yM⟩
    unfold Fd
    rw [Nm.F_ix_depth_go G.hctx]
    show wp (Nm.l_ix_depth_go C N) _ _ _
    dsimp only [Nm.l_ix_depth_go, Nm.s_ix_depth_go]
    have leaf : t.depth = 1 → x.DpP t 1 s := fun e => ⟨by rw [e]; rfl, x, fun _ => .refl _, rfl, hM⟩
    -- the node is not a leaf: its parts are measured, the note is made
    have big : ∀ {tg : W} {κ : List W → W → PM σ SR}, (tg < 4 → False) → (8 ≤ tg → tg = 12) → tg ≠ 13 → ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg →
        (∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → y.Mm DpN → wp (κ [tg, N] 0)
          (fun r s3 => ∃ m, r = .norm [nw m, 0, N ||| 1152921504606846976, tg, N] ∧ t.depth = m + 1 ∧ ∃ z : Kx V G g0 s3, (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ z.Mm DpN) X s2) →
        wp (PM.ev (fun x => ld8 C x.mem (N <<< (4 : Nat) + 12)) fun v => if v < 4 then PM.pure 1 else ((if 8 ≤ v then if v ≠ 12 then PM.pure (SR.retv 1) else PM.pure (SR.norm [v, N]) else PM.pure (SR.norm [v, N])).seqS fun x =>
          if x.getD 0 0 = 13 then PM.pure (SR.retv 1) else PM.popS List.tail ((Nm.l_tab_get C 68719482624 (x.getD 1 0 ||| 1152921504606846976)).call (fun w => if w = 0 then PM.popS (fun vs => vs.tail.tail) ((κ x w).seqS fun x =>
            ((Nm.l_tab_put C 68719482624 (x.getD 2 0) ((x.set 0 (x.getD 0 0 + 1)).getD 0 0)).call (fun _ => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) else PM.pure (SR.retv w)) PM.throw)).retS)
          (x.DpP t) X s := fun {tg κ} t1 t2 t3 r1 hk => by
      refine wp_ev r1 (wp_ite (fun q => (t1 q).elim) fun _ => wp_retS (wp_seqS ?_))
      refine (?_ : wp _ (fun r s' => r = .norm [tg, N] ∧ s' = s) X s).imp ?_ fun _ _ _ q => q
      · refine wp_ite (fun q => wp_ite (fun q' => absurd (t2 q) q') fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩
      rintro _ s' ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd q t3) fun _ => wp_popS (ask (fun s2 h => wp_ite (fun q => ?_) fun _ => wp_pure h) fun s2 y y1 y2 y3 => wp_ite (fun _ => ?_) fun q => absurd rfl q)
      · exact absurd (congrArg BitVec.toNat q) (by rw [nw_toNat dl, show (0 : W).toNat = 0 from rfl]; exact fun q => absurd (dep_pos t) (by omega))
      refine wp_popS (wp_seqS ((hk s2 y y1 y2 y3).imp ?_ fun _ _ _ q => q))
      rintro _ s3 ⟨m, rfl, em, z, z1, z2, z3⟩
      exact wp_seqS (note z z1 z2 z3 (by show nw m + 1 = _; rw [em]; exact nw_succ m) fun _ s4 h => wp_pure (wp_pure (by show x.DpP t (nw m + 1) s4; rw [nw_succ, ← em]; exact h)))
    cases hk : kdE t with
    | some q =>
      obtain ⟨F, Y, o⟩ := q
      obtain ⟨a, b, c, r1, r2, r3, -⟩ := x.kid hd hk
      have t1 : (nw (tgE t) < 4 → False) ∧ (8 ≤ nw (tgE t) → nw (tgE t) = 12) ∧ nw (tgE t) ≠ 13 ∧ nw (tgE t) ≠ 12 ∧ (nw (tgE t) = 7 ↔ tgE t = 7) := by rcases r2 with e | e | e | e <;> rw [e] <;> decide
      refine big t1.1 t1.2.1 t1.2.2.1 r1 fun s2 y y1 y2 y3 => wp_ite (fun q => absurd q t1.2.2.2.1) fun _ => ?_
      obtain ⟨a, b, c, -, -, -, i1, -, -, i4, -, i6, -⟩ := y.kid ((y1 0).den hd) hk
      refine wp_ev i1 (wp_seqS (sub y (by omega) i4 y3 fun s3 z z1 z2 z3 => wp_pure ?_))
      have xz := fun k => (y1 k).trans (z1 k) (Nat.le_refl _)
      obtain ⟨a', b', c', -, -, -, -, j2, -, j4, j5, -, j7, -⟩ := z.kid ((xz 0).den hd) hk
      have b1 := (z.dep_le _ rfl j4); have b2 := (z.dep_le _ rfl j5)
      refine wp_ev j2 (sub z (by omega) j5 z3 fun s4 u u1 u2 u3 => wp_popS (wp_seqS ?_))
      have xu := fun k => (xz k).trans (u1 k) (Nat.le_refl _)
      have top := (u2.trans z2).trans y2
      have hm : nw (max F.depth Y.depth) = if F.depth < Y.depth then nw Y.depth else nw F.depth := by
        by_cases c : F.depth < Y.depth
        · rw [ite_eq_left c, Nat.max_eq_right (by omega)]
        · rw [ite_eq_right c, Nat.max_eq_left (by omega)]
      refine (?_ : wp _ (fun r s' => r = .norm [nw Y.depth, nw (max F.depth Y.depth), 0, N ||| 1152921504606846976, nw (tgE t), N] ∧ s' = s4) X s4).imp ?_ fun _ _ _ q => q
      · rw [hm]
        refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
        · rw [ite_eq_left ((nw_ltI (by omega) (by omega)).1 q)]; rfl
        · rw [ite_eq_right fun x => q ((nw_ltI (by omega) (by omega)).2 x)]; rfl
      rintro _ s5 ⟨rfl, rfl⟩
      have dk := depth_kd hk
      refine wp_ite (fun q => ?_) fun q => wp_pure ?_
      · obtain ⟨Z, hZ⟩ := Option.ne_none_iff_exists'.1 (r3.1 (t1.2.2.2.2.1 q))
        obtain ⟨a', b', c', -, -, -, -, -, j3, -, -, -, -, j7⟩ := u.kid ((xu 0).den hd) hk
        obtain ⟨j7, j8⟩ := j7 Z hZ
        have b3 := (u.dep_le _ rfl j7)
        refine wp_ev j3 (wp_seqS (sub u (by omega) j7 u3 fun s6 v v1 v2 v3 => wp_pure ?_))
        have xv := fun k => (xu k).trans (v1 k) (Nat.le_refl _)
        subst hZ
        have dk : t.depth = max (max F.depth Y.depth) Z.depth + 1 := dk
        refine wp_ite (fun q => wp_pure ⟨max (max F.depth Y.depth) Z.depth, ?_, dk, v, xv, v2.trans top, v3⟩) fun q => wp_pure ⟨max (max F.depth Y.depth) Z.depth, ?_, dk, v, xv, v2.trans top, v3⟩
        · have := (nw_ltI (by omega) (by omega)).1 q
          rw [Nat.max_eq_right (Nat.le_of_lt this)]; rfl
        · have : ¬ _ := fun x => q ((nw_ltI (by omega) (by omega)).2 x)
          rw [Nat.max_eq_left (Nat.le_of_not_lt this)]; rfl
      · have o0 : o = none := Classical.byContradiction fun x => q (t1.2.2.2.2.2 (r3.2 x))
        subst o0
        exact ⟨_, rfl, dk, u, xu, top, u3⟩
    | none =>
      obtain ⟨k, a, b, c, r, hk13, v⟩ := Den.view hd
      cases v with
      | app | lam | pi | letE => simp only [kdE, reduceCtorEq] at hk
      | proj e1 e2 o1 o2 o3 k1 =>
        rename_i E
        refine big (by decide) (by decide) (by decide) r.tg fun s2 y y1 y2 y3 => wp_ite (fun _ => ?_) fun q => absurd rfl q
        obtain ⟨-, b', -, -, -, l2, -, -, -, -, k2, l3⟩ := y.pkid ((y1 0).den hd) rfl
        exact wp_ev l2 (sub y (by omega) k2 y3 fun s3 z z1 z2 z3 => wp_pure ⟨E.depth, rfl, rfl, z, fun k => (y1 k).trans (z1 k) (Nat.le_refl _), z2.trans y2, z3⟩)
      | bvar | sort | const => exact wp_ev r.tg (wp_ite (fun _ => wp_pure (leaf rfl)) fun q => absurd (by decide) q)
      | fvar => exact wp_ev r.tg (wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure (leaf rfl)) fun q => absurd (by decide) q) fun q => absurd (by decide) q)))
      | lit e1 e2 j1 j2 =>
        have e : (nw k : W).toNat = k := nw_toNat (by omega)
        exact wp_ev r.tg (wp_ite (fun q => absurd (BitVec.lt_def.1 q) (by rw [e, show (4 : W).toNat = 4 from rfl]; omega)) fun _ => wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure (leaf rfl)) fun q => absurd (fun q => by rw [q] at e; rw [show (12 : W).toNat = 12 from rfl] at e; omega) q)
          fun q => absurd (BitVec.le_def.2 (by rw [e, show (8 : W).toNat = 8 from rfl]; omega)) q)))

set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
/-- **`ix_depth`** is `Expr.depth`. -/
theorem Kx.depth (x : Kx V G g0 s) {N : W} {t : Expr} (hd : x.D N t) : wp (Nm.l_ix_depth C N) (fun w s' => w = nw t.depth ∧ t.depth < 2 ^ 32 ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  dsimp only [Nm.l_ix_depth, Nm.s_ix_depth]
  refine wp_retS (wp_seqS (wp_call ((x.dec.clear2 DpN).imp (fun _ s1 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have xy := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  refine wp_call ((depthGo_wp _ y.dec rfl ((y.le_dec (k := 0) (Z := NoW)).den ((xy 0).den hd)) (y3.move DpN.mono y.le_dec fun _ _ => rfl)).imp (fun w s2 ⟨e, z, z1, z2, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  exact ⟨e, by have := x.dep_le _ rfl hd; omega, z, fun k => ((xy k).trans y.le_dec (Nat.le_refl _)).trans (z1 k) (Nat.le_refl _), z2.trans y2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.depth
