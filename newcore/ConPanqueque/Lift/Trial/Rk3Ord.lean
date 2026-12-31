import ConPanqueque.Lift.Trial.OrdFront

/-!
# Trial: the order of the records

`rk_used_go` walks the terms of a record; `rk_targets`, `rk_apply`, `rk_order`.  **`rkord_wp`**: the ordering writes in its own memory only and the order has at most as many positions as there are records.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

section
variable {C : Ctx} {M : W} {K : Nat} {X : MlS → W → St σ → Prop} {s0 s : St σ} {n nb : Nat} {A : Atoms} {B : Nat}

/-- The ordering does not write in the rows of the nodes. -/
theorem OrI.row (h : OrI C M K s0 s) (_hD : DomAll C) {N a b c : W} {k : Nat} (r : Row C s0.mem B N k a b c) : Row C s.mem B N k a b c := by
  have e := node_ad r.hi
  have lo := r.lo; have hi := r.hi
  have nu : ∀ q : W, q.toNat < 68719476736 → s.mem q = s0.mem q := fun q hq => h.same q fun x => by have := x.num; omega
  have key : ∀ j : W, j.toNat < 16 → j.toNat % 4 = 0 → ld32 C s.mem (N <<< (4 : Nat) + j) = ld32 C s0.mem (N <<< (4 : Nat) + j) := fun j j1 j2 => by
    have e2 : (N <<< (4 : Nat) + j).toNat = (N <<< (4 : Nat)).toNat + j.toNat := by rw [BitVec.toNat_add]; omega
    have a8 := align8_toNat (N <<< (4 : Nat) + j)
    exact ld32_congr (by omega) (nu _ (by omega))
  have e12 : (N <<< (4 : Nat) + 12).toNat = (N <<< (4 : Nat)).toNat + 12 := by rw [BitVec.toNat_add, show (12 : W).toNat = 12 from rfl]; omega
  have a12 := align8_toNat (N <<< (4 : Nat) + 12)
  have k0 : ld32 C s.mem (N <<< (4 : Nat)) = ld32 C s0.mem (N <<< (4 : Nat)) := by
    have k1 := key 0 (by decide) (by decide)
    rwa [show N <<< (4 : Nat) + 0 = N <<< (4 : Nat) from BitVec.add_zero _] at k1
  exact ⟨r.lo, r.hi, r.bd, (ld8_congr (nu _ (by omega))).trans r.tg, k0.trans r.a, (key 4 (by decide) (by decide)).trans r.b, (key 8 (by decide) (by decide)).trans r.c⟩

/-- The recursive call. -/
noncomputable def goUsed (C : Ctx) (N i k : W) : PM σ W := Fd C Nm.prog (nm [114, 107, 95, 117, 115, 101, 100, 95, 103, 111]) [N, i, k]

set_option maxRecDepth 8000 in
/-- **The walk over a term.** -/
theorem rkused_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hd : DropOk s0.ffi relName) : ∀ (z : Nat) {N i k : W} {t : Expr} {s : St σ}, N.toNat = z → OrI C M 67108848 s0 s →
    Den C s0.mem A B N t → wp (goUsed C N i k) (fun _ s' => OrI C M 67108848 s0 s') X s := by
  intro z
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro N i k t s hz hS hd1
  have kid : ∀ {s2 : St σ} {x : W} {T : Expr} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → OrI C M 67108848 s0 s2 → Den C s0.mem A B x T → (∀ w s3, OrI C M 67108848 s0 s3 → wp (κ w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [114, 107, 95, 117, 115, 101, 100, 95, 103, 111]) [x, i, k]) κ PM.throw) Q X s2 :=
    fun hx h2 hT hQ => wp_call ((ih _ (by omega) rfl h2.dec hT).imp (fun w s3 q => hQ w s3 q) fun _ _ _ x => wp_throw x)
  -- a name is looked up
  have look : ∀ {s2 : St σ} {c : W} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, c.toNat < 2 ^ 32 → OrI C M 67108848 s0 s2 → (∀ w, wp (κ w) Q X s2) → wp (PM.ev (fun s => ld32 C s.mem (311385128960 + c <<< (2 : Nat))) κ) Q X s2 :=
    fun hc _ hQ => wp_ent hD (by decide) hc fun w _ _ => hQ w
  have push : ∀ {s2 : St σ} {v : W} {vs : List W} {Q : SR → St σ → Prop}, OrI C M 67108848 s0 s2 → (∀ s3, OrI C M 67108848 s0 s3 → Q (.norm vs) s3) →
      wp (if v = 0 then PM.pure (SR.norm vs) else if i < v - 1 then if v - 1 ≠ k then PM.ev (fun x => ld64 C x.mem 68719478304) fun v_1 => if 67108848 ≤ v_1 then PM.throw (nm [69, 114, 114]) 11 else
        PM.upd (fun x => st32 C x (312727306240 + v_1 <<< (2 : Nat)) (v - 1)) (PM.upd (fun x => st64 C x 68719478304 (v_1 + 1)) (PM.pure (SR.norm vs))) else PM.pure (SR.norm vs) else PM.pure (SR.norm vs)) Q X s2 := fun {s2 v vs Q} h2 hQ => by
    refine wp_ite (fun _ => wp_pure (hQ _ h2)) fun _ => wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => wp_pure (hQ _ h2)) fun _ => wp_pure (hQ _ h2)
    refine wp_r64 hD (by decide) (by decide) (by decide) (wp_ite (fun _ => wp_throw (hE _ _)) fun c => ?_)
    have c : ¬ (67108848 : W).toNat ≤ (s2.mem 68719478304).toNat := fun x => c (BitVec.le_def.2 x)
    rw [show (67108848 : W).toNat = 67108848 from rfl] at c
    refine wp_set hD h2 (b := 312727306240) (by decide) ⟨by omega, by rw [b3127]; omega⟩ fun s3 h3 => wp_stk hD h3 ?_ fun s4 h4 _ => wp_pure (hQ _ h4)
    rw [add1 (n := 67108848) (by omega) (by omega)]; omega
  obtain ⟨tg, a, b, c, r, hk, v⟩ := hd1.view
  have rr : ∀ {s2 : St σ}, OrI C M 67108848 s0 s2 → Row C s2.mem B N tg a b c := fun h => h.row hD r
  have nz : N ≠ 0 := fun e => by have := r.lo; rw [e] at this; exact absurd this (by decide)
  unfold goUsed Fd
  rw [Nm.F_rk_used_go hctx]
  show wp (Nm.l_rk_used_go C N i k) _ _ _
  dsimp only [Nm.l_rk_used_go, Nm.s_rk_used_go]
  refine wp_ev (rr hS).tg ?_
  -- the memo
  have memo : ∀ {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, OrI C M 67108848 s0 s2 → (∀ w s3, OrI C M 67108848 s0 s3 → wp (κ w) Q X s3) → wp (PM.call (Nm.l_tab_get C 68719482176 N) κ PM.throw) Q X s2 :=
    fun h2 hQ => wp_call ((xo_get hD h2.dec nz).imp (fun w s3 q => hQ w s3 q) fun _ _ _ x => wp_throw x)
  have mput : ∀ {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, OrI C M 67108848 s0 s2 → (∀ w s3, OrI C M 67108848 s0 s3 → wp (κ w) Q X s3) → wp (PM.call (Nm.l_tab_put C 68719482176 N 1) κ PM.throw) Q X s2 :=
    fun h2 hQ => wp_call ((xo_put hD (hE 11) hd h2.dec nz).imp (fun w s3 q => hQ w s3 q) fun _ _ _ x => wp_throw x)
  cases v with
  | bvar e h => exact wp_ite (fun _ => wp_pure hS) fun c => absurd (by decide) c
  | sort e h h1 => exact wp_ite (fun _ => wp_pure hS) fun c => absurd (by decide) c
  | const e e' h h1 h2 =>
    subst e e'
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_ev (rr hS).a (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine wp_seqS (look (by rw [nw64 (by omega)]; omega) hS fun w => wp_popS (wp_seqS (push hS fun s3 h3 => ?_)))
    show wp _ _ _ _
    nrm
    exact wp_pure h3
  | @app F1 X1 o1 o2 h1 h2 =>
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_seqS (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine memo hS fun w s1 g1 => wp_ite (fun _ => wp_popS (wp_seqS (mput g1 fun w' s2 g2 => wp_pure ?_))) fun _ => wp_pure g1
    show wp _ _ _ _
    nrm
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm; skp
    refine wp_ev (rr g2).a (wp_seqS (kid o1 g2 h1 fun w'' s3 g3 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm; skp
    exact wp_ev (rr g3).b (kid o2 g3 h2 fun _ s4 g4 => wp_pure g4)
  | @lam T1 B1 o1 o2 h1 h2 =>
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_seqS (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine memo hS fun w s1 g1 => wp_ite (fun _ => wp_popS (wp_seqS (mput g1 fun w' s2 g2 => wp_pure ?_))) fun _ => wp_pure g1
    show wp _ _ _ _
    nrm
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm; skp
    refine wp_ev (rr g2).a (wp_seqS (kid o1 g2 h1 fun w'' s3 g3 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm; skp
    exact wp_ev (rr g3).b (kid o2 g3 h2 fun _ s4 g4 => wp_pure g4)
  | @pi T1 B1 o1 o2 h1 h2 =>
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_seqS (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine memo hS fun w s1 g1 => wp_ite (fun _ => wp_popS (wp_seqS (mput g1 fun w' s2 g2 => wp_pure ?_))) fun _ => wp_pure g1
    show wp _ _ _ _
    nrm
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm; skp
    refine wp_ev (rr g2).a (wp_seqS (kid o1 g2 h1 fun w'' s3 g3 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm; skp
    exact wp_ev (rr g3).b (kid o2 g3 h2 fun _ s4 g4 => wp_pure g4)
  | @letE T1 V1 B1 o1 o2 o3 h1 h2 h3 =>
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_seqS (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine memo hS fun w s1 g1 => wp_ite (fun _ => wp_popS (wp_seqS (mput g1 fun w' s2 g2 => wp_pure ?_))) fun _ => wp_pure g1
    show wp _ _ _ _
    nrm
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm; skp
    refine wp_ev (rr g2).a (wp_seqS (kid o1 g2 h1 fun w'' s3 g3 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm
    refine wp_seqS (wp_ev (rr g3).c (kid o3 g3 h3 fun _ s4 g4 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm
    exact wp_ev (rr g4).b (kid o2 g4 h2 fun _ s5 g5 => wp_pure g5)
  | @lit k' j x e e' j1 j2 h1 h2 =>
    subst e
    have k1 := nw64 (k := j + 6) (by omega)
    refine wp_ite (fun _ => wp_pure hS) fun _ => ?_
    refine wp_retS (wp_seqS (wp_ite (fun c => ?_) fun _ => ?_))
    · have := congrArg BitVec.toNat c
      rw [k1, show (3 : W).toNat = 3 from rfl] at this; omega
    refine wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure hS) fun c => ?_) fun c => ?_) fun c => ?_)
    · have := congrArg BitVec.toNat (Classical.not_not.1 c)
      rw [k1, show (13 : W).toNat = 13 from rfl] at this; omega
    · have := congrArg BitVec.toNat (Classical.not_not.1 c)
      rw [k1, show (12 : W).toNat = 12 from rfl] at this; omega
    · exact absurd (BitVec.le_def.2 (by rw [k1]; show 8 ≤ _; omega)) c
  | @proj s' i' E e e' h h1 o1 h2 =>
    subst e e'
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_seqS (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine memo hS fun w s1 g1 => wp_ite (fun _ => wp_popS (wp_seqS (mput g1 fun w' s2 g2 => wp_pure ?_))) fun _ => wp_pure g1
    show wp _ _ _ _
    nrm
    refine wp_ev (rr g2).a (wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (look (by rw [nw64 (by omega)]; omega) g2 fun w => wp_popS (wp_seqS (push g2 fun s3 h3 => ?_)))
    show wp _ _ _ _
    nrm
    exact wp_ev (rr h3).b (kid o1 h3 h2 fun _ s4 g4 => wp_pure g4)
  | @fvar i' T e h o1 h1 =>
    subst e
    refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
    nrm
    refine wp_retS (wp_seqS (wp_seqS (wp_pure ?_)))
    show wp _ _ _ _
    nrm
    refine memo hS fun w s1 g1 => wp_ite (fun _ => wp_popS (wp_seqS (mput g1 fun w' s2 g2 => wp_pure ?_))) fun _ => wp_pure g1
    show wp _ _ _ _
    nrm
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm; skp
    exact wp_ev (rr g2).b (kid o1 g2 h1 fun _ s4 g4 => wp_pure g4)

/-- **What the ordering needs of the first reading**: every record's pairs hold nodes. -/
structure OrH (C : Ctx) (A : Atoms) (B n nb : Nat) (s : St σ) : Prop where
  num : s.mem 68719478368 = nw n
  bas : s.mem 68719478448 = nw nb
  le : nb ≤ n
  cap : n < 33554432
  drop : DropOk s.ffi relName
  prs : ∀ r, r < n → ∃ k0 k1, ld32 C s.mem (rkxoA r) = some (nw k0) ∧ ld32 C s.mem (rkxoA (r + 1)) = some (nw k1) ∧ k0 ≤ 33554416 ∧ k1 ≤ 33554416 ∧ ∀ j, k0 ≤ j → j < k1 → ∃ t, Den C s.mem A B (s.mem (pxA j) &&& 4294967295) t

theorem nw_of (r : W) : nw r.toNat = r := BitVec.eq_of_toNat_eq (nw64 r.isLt)

set_option maxRecDepth 8000 in
/-- **The names used by a record.** -/
theorem rkusd_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : OrH C A B n nb s0) (h : OrI C M 67108848 s0 s) {k i : W} (hk : k.toNat < 2 ^ 32) :
    wp (Fd C Nm.prog (nm [114, 107, 95, 117, 115, 101, 100]) [k, i]) (fun _ s' => OrI C M 67108848 s0 s') X s := by
  have hn := H.cap
  unfold Fd
  rw [Nm.F_rk_used hctx]
  show wp (Nm.l_rk_used C k i) _ _ _
  dsimp only [Nm.l_rk_used, Nm.s_rk_used]
  refine wp_retS (wp_call ((rkat_wp hA hE h.dec H.num hn hk).imp (fun r s1 ⟨hr, h1⟩ => ?_) fun _ _ _ x => wp_throw x))
  refine wp_fld hA (by omega) (by decide) fun f _ _ => wp_ite (fun _ => wp_pure h1) fun _ => ?_
  refine wp_popS (wp_seqI (fun vs s' => vs = [r, k, i] ∧ OrI C M 67108848 s0 s') (wp_call ((xo_clear hA H.drop h1.dec).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s2 ⟨rfl, h2⟩
  nrm
  obtain ⟨k0, k1, e0, e1, l0, l1, hP⟩ := H.prs r.toNat hr
  have a0 := rkxoA_nat (r := r.toNat) (by omega); have a1 := rkxoA_nat (r := r.toNat + 1) (by omega)
  have keep : ∀ a : W, a.toNat % 4 = 0 → 313398394880 ≤ a.toNat → ld32 C s2.mem a = ld32 C s0.mem a := fun a h4 h3 => h2.rd h4 fun x => by have := x.num; have := align8_toNat a; omega
  rw [← keep _ (by omega) (by omega)] at e0 e1
  have x0 : (313398394880 : W) + r <<< (2 : Nat) = rkxoA r.toNat := by unfold rkxoA; rw [nw_of]
  have x1 : (313398394880 : W) + (r + 1) <<< (2 : Nat) = rkxoA (r.toNat + 1) := by unfold rkxoA; rw [← Txt.nw_succ, nw_of]
  rw [x0, x1]
  refine wp_ev e0 (wp_ev e1 ?_)
  have y0 := pxA_nat (k := k0) (by omega); have y1 := pxA_nat (k := k1) (by omega)
  show wp (PM.popS _ (PM.seqS (PM.while _ _ (pxA k1 :: pxA k0 :: _)) _)) _ _ _
  refine wp_popS (wp_seqI (fun _ s' => OrI C M 67108848 s0 s') (wp_while (fun vs s' => ∃ j, vs = [pxA k1, pxA j, r, k, i] ∧ k0 ≤ j ∧ j ≤ 33554416 ∧ OrI C M 67108848 s0 s') ?_ ⟨k0, rfl, Nat.le_refl _, by omega, h2⟩) fun vs s' h' => wp_pure h')
  rintro vs s3 ⟨j, rfl, j0, j1, h3⟩
  refine ⟨_, rfl, fun _ => h3, fun l => ?_⟩
  have yj := pxA_nat (k := j) (by omega)
  have l : (pxA j).toNat < (pxA k1).toNat := ltc l
  nrm
  refine wp_r64 hA (by omega) (by omega) (by omega) ?_
  have ej : s3.dec.mem (pxA j) = s0.mem (pxA j) := h3.same _ fun x => by have := x.num; omega
  rw [ej]
  obtain ⟨t, ht⟩ := hP j j0 (by omega)
  refine wp_seqI (fun vs s' => vs = [pxA k1, pxA j, r, k, i] ∧ OrI C M 67108848 s0 s') (wp_call ((rkused_wp hctx hA hE H.drop _ rfl h3.dec.dec ht).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro vs s4 ⟨rfl, h4⟩
  refine wp_pure ⟨j + 1, ?_, by omega, by omega, h4⟩
  have e : pxA j + 8 = pxA (j + 1) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, yj, pxA_nat (by omega), show (8 : W).toNat = 8 from rfl]; omega)
  show [pxA k1, pxA j + 8, r, k, i] = _
  rw [e]

set_option maxRecDepth 8000 in
/-- **The new order.** -/
theorem rkapp_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : OrH C A B n nb s0) (h : OrI C M K s0 s) {m nv : W} (hm : m.toNat ≤ n) : wp (Nm.l_rk_apply C m nv) (fun _ s' => OrI C M K s0 s') X s := by
  have hn := H.cap
  dsimp only [Nm.l_rk_apply, Nm.s_rk_apply]
  -- the moved positions are sorted
  refine wp_retS (wp_seqI (fun vs s' => ∃ c k : W, vs = [c, k, m, nv] ∧ c.toNat ≤ n ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ c k : W, vs = [c, k, m, nv] ∧ c.toNat ≤ k.toNat ∧ k.toNat ≤ n ∧ OrI C M K s0 s') ?_ ⟨0, 0, rfl, Nat.le_refl _, Nat.zero_le _, h⟩) ?_)
  · rintro vs s1 ⟨c, k, rfl, c1, c2, h1⟩
    refine ⟨_, rfl, fun _ => ⟨c, k, rfl, by omega, h1⟩, fun l => ?_⟩
    have l : k.toNat < m.toNat := ltc l
    have ek := add1 (a := k) (n := n) (by omega) (by omega); have ec := add1 (a := c) (n := n) (by omega) (by omega)
    nrm
    refine wp_ent hA (b := 312458870784) (by decide) (by omega) fun t ht _ => wp_popS (wp_seqI (fun vs s' => ∃ c' : W, vs = [t, c', k, m, nv] ∧ c'.toNat ≤ k.toNat + 1 ∧ OrI C M K s0 s') ?_ ?_)
    · refine wp_ite (fun _ => wp_pure ⟨c, rfl, by omega, h1.dec⟩) fun _ => ?_
      refine wp_popS (wp_seqI (fun vs s' => ∃ j : W, vs = [j, t, c, k, m, nv] ∧ j.toNat ≤ c.toNat ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ j : W, vs = [j, t, c, k, m, nv] ∧ j.toNat ≤ c.toNat ∧ OrI C M K s0 s') ?_ ⟨c, rfl, Nat.le_refl _, h1.dec⟩) ?_)
      · rintro vs s2 ⟨j, rfl, j1, h2⟩
        refine ⟨_, rfl, fun _ => ⟨j, rfl, j1, h2⟩, fun l => ?_⟩
        have l : (0 : W).toNat < j.toNat := ltc l
        rw [show (0 : W).toNat = 0 from rfl] at l
        have ej : (j - 1).toNat = j.toNat - 1 := by rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega
        nrm
        refine wp_ent hA (b := 312727306240) (by decide) (by omega) fun kk hkk _ => wp_ent hA (b := 312458870784) (by decide) hkk fun t' _ _ => wp_popS (wp_seqI (fun vs s' => vs = [kk, j, t, c, k, m, nv] ∧ OrI C M K s0 s')
          (wp_ite (fun _ => wp_pure ⟨j, rfl, j1, h2.dec⟩) fun _ => wp_pure ⟨rfl, h2.dec⟩) ?_)
        rintro vs s3 ⟨rfl, h3⟩
        nrm
        exact wp_set hA h3 (b := 312727306240) (v := j) (by decide) ⟨by omega, by rw [b3127]; omega⟩ fun s4 h4 => wp_pure ⟨j - 1, rfl, by omega, h4⟩
      rintro vs s2 ⟨j, rfl, j1, h2⟩
      nrm
      exact wp_set hA h2 (b := 312727306240) (v := j) (by decide) ⟨by omega, by rw [b3127]; omega⟩ fun s4 h4 => wp_pure ⟨c + 1, rfl, by omega, h4⟩
    rintro vs s2 ⟨c', rfl, c3, h2⟩
    exact wp_pure ⟨c', k + 1, rfl, by omega, by omega, h2⟩
  rintro vs s1 ⟨c, k, rfl, c1, h1⟩
  -- the new order is written
  refine wp_popS (wp_seqI (fun vs s' => ∃ i x o : W, vs = [i, x, o, c, k, m, nv] ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ i x o : W, vs = [i, x, o, c, k, m, nv] ∧ i.toNat ≤ n ∧ x.toNat ≤ n ∧ o.toNat ≤ i.toNat + x.toNat ∧ OrI C M K s0 s') ?_
    ⟨0, 0, 0, rfl, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, h1⟩) ?_)
  · rintro vs s2 ⟨i, x, o, rfl, i1, x1, o1, h2⟩
    refine ⟨_, rfl, fun _ => ⟨i, x, o, rfl, h2⟩, fun l => ?_⟩
    have l : i.toNat < m.toNat := ltc l
    have ei := add1 (a := i) (n := n) (by omega) (by omega)
    refine wp_seqI (fun vs s' => ∃ x o : W, vs = [i, x, o, c, k, m, nv] ∧ x.toNat ≤ n ∧ o.toNat ≤ i.toNat + x.toNat ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ x o : W, vs = [i, x, o, c, k, m, nv] ∧ x.toNat ≤ n ∧ o.toNat ≤ i.toNat + x.toNat ∧ OrI C M K s0 s') ?_
      ⟨x, o, rfl, x1, o1, h2.dec⟩) ?_
    · rintro vs s3 ⟨x, o, rfl, x1, o1, h3⟩
      refine ⟨_, rfl, fun _ => ⟨x, o, rfl, x1, o1, h3⟩, fun l' => ?_⟩
      have l' : x.toNat < c.toNat := ltc l'
      have ex := add1 (a := x) (n := n) (by omega) (by omega); have eo := add1 (a := o) (n := 2 * n) (by omega) (by omega)
      nrm
      refine wp_ent hA (b := 312727306240) (by decide) (by omega) fun kk hkk _ => wp_ent hA (b := 312458870784) (by decide) hkk fun t' _ _ => wp_popS (wp_seqI (fun vs s' => vs = [kk, i, x, o, c, k, m, nv] ∧ OrI C M K s0 s')
        (wp_ite (fun _ => wp_pure ⟨x, o, rfl, x1, o1, h3.dec⟩) fun _ => wp_pure ⟨rfl, h3.dec⟩) ?_)
      rintro vs s4 ⟨rfl, h4⟩
      nrm
      refine wp_call ((rkat_wp hA hE h4.dec H.num hn hkk).imp (fun r s5 ⟨hr, h5⟩ => ?_) fun _ _ _ x => wp_throw x)
      refine wp_set hA h5 (b := 312190435328) (v := o) (by decide) ⟨by omega, by rw [b3121]; omega⟩ fun s6 h6 => wp_fld hA (by omega) (by decide) fun f _ _ => wp_flag hA h6 (by omega) fun s7 h7 =>
        wp_pure ⟨x + 1, o + 1, rfl, by omega, by omega, h7⟩
    rintro vs s3 ⟨x, o, rfl, x1, o1, h3⟩
    have eo := add1 (a := o) (n := 2 * n) (by omega) (by omega)
    nrm
    refine wp_ent hA (b := 312458870784) (by decide) (by omega) fun t _ _ => wp_seqI (fun vs s' => ∃ o : W, vs = [i, x, o, c, k, m, nv] ∧ o.toNat ≤ i.toNat + x.toNat + 1 ∧ OrI C M K s0 s') ?_ ?_
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨o, rfl, by omega, h3⟩
      refine wp_ent hA (b := 311921999872) (by decide) (by omega) fun r _ _ => ?_
      exact wp_set hA h3 (b := 312190435328) (v := o) (by decide) ⟨by omega, by rw [b3121]; omega⟩ fun s6 h6 => wp_pure ⟨o + 1, rfl, by omega, h6⟩
    rintro vs s4 ⟨o', rfl, o2, h4⟩
    exact wp_pure ⟨i + 1, x, o', rfl, by omega, x1, by omega, h4⟩
  rintro vs s2 ⟨i, x, o, rfl, h2⟩
  nrm
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun _ => ?_
  refine wp_seqI (fun vs s' => ∃ i : W, vs = [i, x, o, c, k, m, nv] ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ i : W, vs = [i, x, o, c, k, m, nv] ∧ OrI C M K s0 s') ?_ ⟨0, rfl, h2⟩) ?_
  · rintro vs s3 ⟨i, rfl, h3⟩
    refine ⟨_, rfl, fun _ => ⟨i, rfl, h3⟩, fun l => ?_⟩
    have l : i.toNat < m.toNat := ltc l
    nrm
    refine wp_ent hA (b := 312190435328) (by decide) (by omega) fun v _ _ => ?_
    exact wp_set hA h3.dec (b := 311921999872) (v := i) (by decide) ⟨by omega, by rw [b3119]; omega⟩ fun s4 h4 => wp_set hA h4 (b := 312458870784) (v := i) (by decide) ⟨by omega, by rw [b3124]; omega⟩ fun s5 h5 => wp_pure ⟨i + 1, rfl, h5⟩
  rintro vs s3 ⟨i, rfl, h3⟩
  exact wp_cnt hA h3 (.inl rfl) fun s4 h4 => wp_pure h4

theorem Fd_rk_targets (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [114, 107, 95, 116, 97, 114, 103, 101, 116, 115]) [a] = Nm.l_rk_targets C a := by unfold Fd; rw [Nm.F_rk_targets hctx]; rfl

theorem rkdeps_wp {k : W} : wp (Nm.l_rk_deps C k) (fun _ s' => s' = s) X s := by
  dsimp only [Nm.l_rk_deps, Nm.s_rk_deps]
  repeat (first | exact wp_pure rfl | refine wp_ite (fun _ => wp_pure rfl) fun _ => ?_)

set_option maxRecDepth 8000 in
/-- **The positions to be moved.** -/
theorem rktgt_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : OrH C A B n nb s0) (h : OrI C M K s0 s) {m : W} (hm : m.toNat ≤ n) :
    wp (Nm.l_rk_targets C m) (fun _ s' => ∃ K', OrI C M K' s0 s') X s := by
  have hn := H.cap
  dsimp only [Nm.l_rk_targets, Nm.s_rk_targets]
  refine wp_retS (wp_seqI (fun _ s' => ∃ K', OrI C M K' s0 s') (wp_while (fun vs s' => ∃ (i a : W) (K' : Nat), vs = [i, a, m] ∧ OrI C M K' s0 s') ?_ ⟨0, 0, K, rfl, h⟩) fun vs s' h' => wp_pure h')
  rintro vs s1 ⟨i, a, K1, rfl, h1⟩
  refine ⟨_, rfl, fun _ => ⟨K1, h1⟩, fun l => ?_⟩
  have l : i.toNat < m.toNat := ltc l
  nrm
  refine wp_call ((rkat_wp hA hE h1.dec.dec H.num hn (a := i) (by omega)).imp (fun r s2 ⟨hr, h2⟩ => ?_) fun _ _ _ x => wp_throw x)
  refine wp_fld hA (by omega) (by decide) fun f _ _ => ?_
  refine wp_popS (wp_seqI (fun vs s' => ∃ (a : W) (K' : Nat), vs = [309237645312 + r <<< (5 : Nat), r, i, a, m] ∧ OrI C M K' s0 s') (wp_ite (fun _ => wp_pure ⟨a, K1, rfl, h2⟩) fun _ => ?_) ?_)
  · refine wp_fld hA (by omega) (by decide) fun y hy _ => wp_ent hA (b := 310311387136) (by decide) hy fun c _ _ => wp_call (rkop_wp hA c fun w1 s3 e1 e2 => ?_)
    have h3 : OrI C M K1 s0 s3 := ⟨by rw [e2]; exact h2.ffi, by rw [e1]; exact h2.same, by rw [e1]; exact h2.tab, by rw [e1]; exact h2.len, by rw [e1]; exact h2.stk⟩
    refine wp_popS (wp_call (rkdeps_wp.imp (fun w2 s4 e => ?_) fun _ _ _ x => wp_throw x))
    subst e
    generalize 309237645312 + r <<< (5 : Nat) = row0
    refine wp_popS (wp_while (fun vs s' => ∃ (g a : W) (K' : Nat), vs = [g, w2, w1, row0, r, i, a, m] ∧ OrI C M K' s0 s') ?_ ⟨0, a, K1, rfl, h3.dec⟩)
    rintro vs s5 ⟨g, a, K2, rfl, h5⟩
    refine ⟨_, rfl, fun _ => ⟨a, K2, rfl, h5⟩, fun l => ?_⟩
    have l : g.toNat < (15 : W).toNat := ltc l
    rw [show (15 : W).toNat = 15 from rfl] at l
    nrm
    refine wp_g (by omega) (wp_seqI (fun vs s' => ∃ (a : W) (K' : Nat), vs = [g, w2, w1, row0, r, i, a, m] ∧ OrI C M K' s0 s') (wp_ite (fun _ => wp_pure ⟨a, K2, rfl, h5.dec⟩) fun _ => ?_) ?_)
    · have eg : ((68719479040 : W) + g <<< (3 : Nat)).toNat = 68719479040 + 8 * g.toNat := by rw [BitVec.toNat_add, shl_nat, show (68719479040 : W).toNat = 68719479040 from rfl]; omega
      refine wp_r64 hA (by omega) (by omega) (by omega) (wp_ite (fun _ => wp_throw (hE _ _)) fun cv => ?_)
      generalize s5.dec.mem (68719479040 + g <<< (3 : Nat)) = v at cv ⊢
      have cv : ¬ (134217728 : W).toNat ≤ v.toNat := fun x => cv (BitVec.le_def.2 x)
      rw [show (134217728 : W).toNat = 134217728 from rfl] at cv
      refine wp_ent hA (b := 311385128960) (by decide) (by omega) fun v1 _ _ => wp_popS (wp_seqI (fun vs s' => ∃ go : W, vs = [go, v1, v, g, w2, w1, row0, r, i, a, m] ∧ OrI C M K2 s0 s')
        (wp_ite (fun _ => wp_pure ⟨0, rfl, h5.dec⟩) fun _ => wp_ite (fun _ => wp_pure ⟨1, rfl, h5.dec⟩) fun _ => wp_pure ⟨0, rfl, h5.dec⟩) ?_)
      rintro vs s6 ⟨go, rfl, h6⟩
      nrm
      refine wp_ite (fun _ => wp_pure ⟨a, K2, rfl, h6⟩) fun _ => ?_
      refine wp_o32 hA h6 (a := 312727306240) (by decide) (by decide) (by decide) (orv_tab (by decide) (by decide)) fun s7 h7 => wp_stk (K' := 67108848) hA h7 (by decide) fun s8 h8 _ => ?_
      refine wp_while (fun vs s' => ∃ a : W, vs = [go, v1, v, g, w2, w1, row0, r, i, a, m] ∧ OrI C M 67108848 s0 s') ?_ ⟨a, rfl, h8⟩
      rintro vs s9 ⟨a, rfl, h9⟩
      refine ⟨if s9.mem 68719478304 ≠ 0 then 1 else 0, by rw [ld64_dom (hA _ (by decide) (by decide) (by decide))]; rfl, fun _ => ⟨a, _, rfl, h9⟩, fun l1 => ?_⟩
      have z : (s9.mem 68719478304).toNat ≠ 0 := fun e => l1 (ite_eq_right fun c => c (BitVec.eq_of_toNat_eq e))
      have zk := h9.stk
      nrm
      obtain ⟨y, hy⟩ : ∃ y, y = s9.mem 68719478304 := ⟨_, rfl⟩
      rw [← hy] at z zk
      refine wp_ev (a := y) ((ld64_dom (hA _ (by decide) (by decide) (by decide))).trans (congrArg some hy.symm)) ?_
      have ey : (y - 1).toNat = y.toNat - 1 := by rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega
      refine wp_stk (K' := 67108848) hA h9.dec (by omega) fun s10 h10 _ => wp_ent hA (b := 312727306240) (by decide) (by omega) fun k _ _ => wp_ite (fun _ => wp_throw (hE _ _)) fun ck => ?_
      have ck : ¬ m.toNat ≤ k.toNat := fun x => ck (BitVec.le_def.2 x)
      refine wp_ent hA (b := 312458870784) (by decide) (by omega) fun v2 _ _ => wp_popS (wp_seqI (fun vs s' => ∃ sk : W, vs = [sk, v2, k, y - 1, go, v1, v, g, w2, w1, row0, r, i, a, m] ∧ OrI C M 67108848 s0 s')
        (wp_ite (fun _ => wp_pure ⟨0, rfl, h10⟩) fun _ => wp_ite (fun _ => wp_pure ⟨1, rfl, h10⟩) fun _ => wp_pure ⟨0, rfl, h10⟩) ?_)
      rintro vs s11 ⟨sk, rfl, h11⟩
      nrm
      refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨a, rfl, h11⟩
      refine wp_seqI (fun vs s' => ∃ a : W, vs = [sk, v2, k, y - 1, go, v1, v, g, w2, w1, row0, r, i, a, m] ∧ OrI C M 67108848 s0 s') (wp_ite (fun _ => wp_pure ⟨a + 1, rfl, h11⟩) fun _ => wp_pure ⟨a, rfl, h11⟩) ?_
      rintro vs s12 ⟨a, rfl, h12⟩
      nrm
      refine wp_set hA h12 (b := 312458870784) (v := k) (by decide) ⟨by omega, by rw [b3124]; omega⟩ fun s13 h13 => ?_
      exact wp_call ((rkusd_wp hctx hA hE H h13.dec (k := k) (i := i) (by omega)).imp (fun _ s' q => wp_pure ⟨a, rfl, q⟩) fun _ _ _ x => wp_throw x)
    rintro vs s6 ⟨a, K3, rfl, h6⟩
    exact wp_pure ⟨g + 1, a, K3, rfl, h6⟩
  generalize 309237645312 + r <<< (5 : Nat) = row0
  rintro vs s3 ⟨a', K3, rfl, h3⟩
  exact wp_pure ⟨i + 1, a', K3, rfl, h3⟩

set_option maxRecDepth 8000 in
/-- **The ordering of the records**: only its own memory is written, and there are not more positions than records. -/
theorem rkord_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : OrH C A B n nb s) (hT : ∃ f, T64.Map64 C s.mem 68719482176 224145702912 24 f) :
    wp (Nm.l_rk_order C) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ OrW q → s'.mem q = s.mem q) ∧ (∃ f, T64.Map64 C s'.mem 68719482176 224145702912 24 f) ∧ (s'.mem 68719478424).toNat ≤ n) X s := by
  have hn := H.cap
  have h0 : OrI C (s.mem 68719478424) (2 ^ 64) s s := ⟨.refl _, fun _ _ => rfl, hT, rfl, Nat.le_of_lt (s.mem 68719478304).isLt⟩
  dsimp only [Nm.l_rk_order, Nm.s_rk_order]
  refine wp_r64 hA (by decide) (by decide) (by decide) (wp_r64 hA (by decide) (by decide) (by decide) ?_)
  generalize s.mem 68719478368 = v0; generalize s.mem 68719478448 = v1
  refine wp_retS (wp_seqI (fun vs s' => ∃ w : W, vs = [w, v1, v0] ∧ w.toNat ≤ n ∧ OrI C (s.mem 68719478424) (2 ^ 64) s s') (wp_call ((rkfront_wp hA hE h0.dec H.num H.bas hn H.le).imp (fun w s' q => wp_pure ⟨w, rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s1 ⟨m, rfl, hm, h1⟩
  nrm
  have fin : ∀ {s' : St σ} {K' : Nat}, OrI C m K' s s' → SameF s.ffi s'.ffi ∧ (∀ q, ¬ OrW q → s'.mem q = s.mem q) ∧ (∃ f, T64.Map64 C s'.mem 68719482176 224145702912 24 f) ∧ (s'.mem 68719478424).toNat ≤ n :=
    fun q => ⟨q.ffi, q.same, q.tab, by rw [q.len]; exact hm⟩
  refine wp_len hA h1 fun s2 h2 => wp_popS (wp_seqI (fun vs s' => ∃ o : W, vs = [o, m, v1, v0] ∧ OrI C m (2 ^ 64) s s') (wp_popS (wp_while (fun vs s' => ∃ i o : W, vs = [i, o, m, v1, v0] ∧ OrI C m (2 ^ 64) s s') ?_ ⟨0, 0, rfl, h2⟩)) ?_)
  · rintro vs s3 ⟨i, o, rfl, h3⟩
    refine ⟨_, rfl, fun _ => ⟨o, rfl, h3⟩, fun l => ?_⟩
    have l : i.toNat < m.toNat := ltc l
    nrm
    refine wp_call ((rkat_wp hA hE h3.dec.dec H.num hn (a := i) (by omega)).imp (fun r s4 ⟨hr, h4⟩ => ?_) fun _ _ _ x => wp_throw x)
    refine wp_fld hA (by omega) (by decide) fun f _ _ => wp_popS (wp_seqI (fun vs s' => vs = [r, i, o, m, v1, v0] ∧ OrI C m (2 ^ 64) s s') (wp_ite (fun _ => wp_pure ⟨rfl, h4⟩) fun _ => wp_pure ⟨1, rfl, h4⟩) ?_)
    rintro vs s5 ⟨rfl, h5⟩
    exact wp_pure ⟨i + 1, o, rfl, h5⟩
  rintro vs s3 ⟨o, rfl, h3⟩
  nrm
  refine wp_seqI (fun vs s' => ∃ K', OrI C m K' s s') (wp_ite (fun _ => wp_pure ⟨_, h3⟩) fun _ => ?_) fun vs s' ⟨K', q⟩ => wp_pure (fin q)
  refine wp_seqI (fun vs s' => vs = [o, m, v1, v0] ∧ OrI C m (2 ^ 64) s s') (wp_call ((rkidx_wp hA hE h3.dec H.num hn hm).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro vs s4 ⟨rfl, h4⟩
  nrm
  rw [Fd_rk_targets hctx]
  refine wp_call ((rktgt_wp hctx hA hE H h4.dec hm).imp (fun w s5 ⟨K5, h5⟩ => ?_) fun _ _ _ x => wp_throw x)
  refine wp_popS (wp_seqI (fun vs s' => vs = [w, o, m, v1, v0] ∧ OrI C m K5 s s') (wp_call ((rkidx_wp hA hE h5.dec H.num hn hm).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s6 ⟨rfl, h6⟩
  nrm
  exact wp_ite (fun _ => wp_pure ⟨_, h6⟩) fun _ => wp_call ((rkapp_wp hA hE H h6.dec hm).imp (fun _ s' q => wp_pure ⟨_, q⟩) fun _ _ _ x => wp_throw x)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rkord_wp
