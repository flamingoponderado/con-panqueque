import ConPanqueque.Lift.Checker.BkAa
import ConPanqueque.Lift.Checker.BkRm
import ConPanqueque.Lift.Checker.BkWh
import ConPanqueque.Lift.Checker.BkLq
import ConPanqueque.Lift.Checker.BkCd
import ConPanqueque.Lift.Checker.BkId
import ConPanqueque.Lift.Checker.BkTm
import ConPanqueque.Lift.Checker.BkMk
import ConPanqueque.Lift.Checker.BkLv
import ConPanqueque.Lift.Checker.BkCh
import ConLeche.Verify.Inductives.IotaRead

/-!
# Lean's type annotations

**`Kx.annEq`**: `ind_ann_eq` answers what con-leche's `annEq` says; **`Kx.annAll`**, **`Kx.lvAll`**: two arrays, cell by cell (`listRel`);
**`Kx.annParams`**: the parameters' domains (`paramsAnnEq`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### con-leche's functions -/

/-- A later table has every constant of the environment. -/
def FndG (env : Env) (f : Name → Option ConstantInfo) : Prop := ∀ n ci, env.find? n = some ci → f n = some ci

theorem ann_lv {f : Name → Option ConstantInfo} {s c : Expr} (h : s.lvlEq c = true) : annEq f s c = true := by
  unfold annEq; split <;> simp [h]

theorem ann_two {f : Name → Option ConstantInfo} {s a b : Expr} {n : Name} {l : Level} (hn : n = optParamName ∨ n = autoParamName) (hi : annIdent f n 2 = true) (h : annEq f s a = true) :
    annEq f s (.app (.app (.const n [l]) a) b) = true := by
  rw [annEq]
  rcases hn with rfl | rfl <;> simp [hi, h]

theorem ann_one {f : Name → Option ConstantInfo} {s a : Expr} {n : Name} {l : Level} (hn : n = outParamName ∨ n = semiOutParamName) (hi : annIdent f n 1 = true) (h : annEq f s a = true) :
    annEq f s (.app (.const n [l]) a) = true := by
  rw [annEq]
  rcases hn with rfl | rfl <;> simp [hi, h]

theorem listRel_at {α β : Type} {r : α → β → Bool} : ∀ {as : List α} {bs : List β}, as.length = bs.length → (∀ j (h : j < as.length) (h' : j < bs.length), r as[j] bs[j] = true) → listRel r as bs = true
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    simp only [listRel, Bool.and_eq_true]
    exact ⟨h 0 (Nat.succ_pos _) (Nat.succ_pos _), listRel_at (Nat.succ.inj hl) fun j h1 h2 => h (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
  | [], _ :: _, hl, _ => nomatch hl
  | _ :: _, [], hl, _ => nomatch hl

theorem annIdent_of {f : Name → Option ConstantInfo} {n p : Name} {cv : ConstantVal} {v : Expr} {h : ReducibilityHint} {k : Nat} (hf : f n = some (.defnInfo cv v h)) (hl : cv.levelParams = [p]) (hv : annIdentVal f [p] k v = true) : annIdent f n k = true := by
  unfold annIdent; rw [hf]; dsimp only; rw [hl]; exact hv

/-! ### Rows -/

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem kindOf_defn {o : Option ConstantInfo} (h : nw (kindOf o) = 2) : ∃ cv v r, o = some (.defnInfo cv v r) := by
  cases o with
  | none => exact absurd h (by decide)
  | some ci => cases ci <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd h (by simp only [kindOf]; decide)

theorem kindOf_some {o : Option ConstantInfo} (h : nw (kindOf o) ≠ 0) : ∃ ci, o = some ci := by
  cases o with
  | none => exact absurd rfl h
  | some ci => exact ⟨ci, rfl⟩

/-- **The row of any constant.** -/
theorem Kx.conRow (x : Kx V G g0 s) {c : W} {n : Name} (hc : x.Nm c n) : ∃ w, ld32 C s.mem (98784247808 + c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some (nw (kindOf (G.env.find? n))) ∧
    (∀ ci, G.env.find? n = some ci → (∃ t, ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some t ∧ x.D t ci.toConstantVal.type) ∧ (∃ q, ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧ x.Nms q ci.toConstantVal.levelParams) ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw ci.toConstantVal.levelParams.length) ∧ ci.toConstantVal.levelParams.length < 2 ^ 32) ∧
    ∀ cv v r, G.env.find? n = some (.defnInfo cv v r) → ∃ t, ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 8) = some t ∧ x.D t v := by
  obtain ⟨c, rfl, hc, rfl⟩ := hc
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := x.Q.inv.pre.tab
  obtain ⟨w, w1, r⟩ := hct c hc
  have hk := x.Q.inv.ct.kind c
  refine ⟨w, w1, hk ▸ r.kind.1, fun ci h => ?_, fun cv v u h => ?_⟩
  · have k : (x.Q.fs.ct c).kind ≠ 0 := by rw [hk, h]; cases ci <;> exact Nat.succ_ne_zero _
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := x.Q.inv.ct.gen c _ h
    obtain ⟨-, -, v1, v2⟩ := r.gen k
    exact ⟨⟨_, v1, g4 ▸ x.Q.dn v2⟩, ⟨_, r.lps.1, ⟨_, rfl, g1 ▸ r.lps.2⟩⟩, g2 ▸ r.nlps.1, g2 ▸ r.nlps.2⟩
  · have k : (x.Q.fs.ct c).kind = 2 := by rw [hk, h]; rfl
    obtain ⟨-, -, g3, g4⟩ := x.Q.inv.ct.defn c _ _ _ h
    obtain ⟨v1, v2⟩ := r.val k
    exact ⟨_, v1, g4 ▸ x.Q.dn v2⟩

theorem Kx.D.uniq {x : Kx V G g0 s} {N : W} {t u : Expr} (h : x.D N t) (h' : x.D N u) : t = u := Den.uniq (show Den C s.mem x.Q.fs.atoms x.Q.B N t from h) h'

/-- `Kx.vBvar`, with the other case. -/
theorem Kx.vBvar' (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ (tg = 1 → ∃ i, t = .bvar i ∧ a = nw i ∧ i < 2 ^ 32) ∧ (tg ≠ 1 → ∀ i, t ≠ .bvar i) := by
  obtain ⟨k, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨_, a, r.tg, r.a, fun e => ?_, fun e i q => ?_⟩
  · have e : k = 1 := nw_inj (a := k) (b := 1) (by omega) (by decide) e
    subst e
    cases v with
    | bvar e1 e2 => exact ⟨_, rfl, e1, e2⟩
    | lit e1 e2 j1 j2 => omega
  · subst q
    cases v with
    | bvar e1 e2 => exact e rfl

/-! ### The annotations -/

/-- `ind_ann_body` finds the body of a definition `fun (_ : Sort p) => b` at one level parameter. -/
def AnB (env : Env) (n : Name) (b : Expr) : Prop := ∃ cv r p, env.find? n = some (.defnInfo cv (.lam (.sort (.param p)) b) r) ∧ cv.levelParams = [p]

set_option maxHeartbeats 1000000 in
/-- **`ind_ann_body`**. -/
theorem Kx.annBody (x : Kx V G g0 s) {a : W} {n : Name} (hn : x.Nm a n) : wp (Nm.l_ind_ann_body C a) (x.Ret NoW fun w _ y => w ≠ 0 → ∃ b, AnB G.env n b ∧ y.D w b) X s := by
  dsimp only [Nm.l_ind_ann_body, Nm.s_ind_ann_body]
  have no : ∀ {s' : St σ} (y : Kx V G g0 s'), x.Le x.top NoW y → wp (PM.pure (0 : W)) (x.Ret NoW fun w _ y => w ≠ 0 → ∃ b, AnB G.env n b ∧ y.D w b) X s' := fun y xy => wp_pure ⟨y, xy, fun h => absurd rfl h⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := x.conRow hn
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => no x (.refl _)) fun k => ?_))
  obtain ⟨cv, v, r, hf⟩ := kindOf_defn (Classical.not_not.1 k)
  obtain ⟨-, ⟨q, q1, q2⟩, l1, l2⟩ := w3 _ hf
  obtain ⟨t, t1, t2⟩ := w4 _ _ _ hf
  refine wp_ev w1 (wp_ev l1 (wp_ite (fun _ => no x (.refl _)) fun k1 => ?_))
  have hl : cv.levelParams.length = 1 := nw_inj l2 (by decide) (Classical.not_not.1 k1)
  obtain ⟨p, hp⟩ : ∃ p, cv.levelParams = [p] := by
    match h : cv.levelParams, hl with
    | [p], _ => exact ⟨p, rfl⟩
  obtain ⟨tg, d, b, m1, m2, m3, hv⟩ := x.vLam t2
  refine wp_ev w1 (wp_ev t1 (wp_ev m1 (wp_ite (fun _ => no x (.refl _)) fun k2 => ?_)))
  obtain ⟨-, D, B, rfl, d1, d2, -⟩ := hv.resolve_right fun q => q.1 (Classical.not_not.1 k2)
  obtain ⟨tg', u, n1, n2, hs⟩ := x.vSort d1
  refine wp_ev m2 (wp_ev n1 (wp_ite (fun _ => no x (.refl _)) fun k3 => ?_))
  obtain ⟨-, U, rfl, hU⟩ := hs.resolve_right fun q => q.1 (Classical.not_not.1 k3)
  have q2 : x.Nms q cv.levelParams := q2
  rw [hp] at q2
  obtain ⟨o, z, o1, o2, o3⟩ := x.lpAt q2 (i := 0) (Nat.succ_pos _)
  refine wp_ev w1 (wp_ev q1 (wp_ev o1 (wp_ev o2 (wp_retS (x.call (x.dec.lvpj ((x.le_dec (k := 0) (Z := NoW)).nj o3)) fun w5 s5 y xy hw => ?_)))))
  obtain ⟨tg2, u2, -, n4, hs2⟩ := y.vSort (xy.den d1)
  obtain ⟨-, U', e1, hU'⟩ := hs2.resolve_right fun q => absurd rfl (q.2 U)
  obtain rfl := Expr.sort.inj e1
  refine wp_ev n4 (wp_ite (fun _ => wp_pure ⟨y, xy, fun h => absurd rfl h⟩) fun k4 => ?_)
  have k4 := Classical.not_not.1 k4
  subst k4
  obtain rfl : U = .param p := hU'.fun hw
  obtain ⟨tg3, d3, b3, -, -, m6, hv3⟩ := y.vLam (xy.den t2)
  obtain ⟨-, D', B', e2, -, d4, -⟩ := hv3.resolve_right fun q => absurd rfl (q.2 _ _)
  obtain ⟨-, rfl⟩ := Expr.lam.inj e2
  exact wp_ev m6 (wp_pure ⟨y, xy, fun _ => ⟨B, ⟨cv, r, p, hf, hp⟩, d4⟩⟩)

theorem ite1 {p : Prop} [Decidable p] (h : (if p then (1 : W) else 0) ≠ 0) : p := by
  by_cases q : p
  · exact q
  · rw [ite_eq_right q] at h; exact absurd rfl h

/-- **`ind_ann1`**. -/
theorem Kx.ann1 (x : Kx V G g0 s) {f : Name → Option ConstantInfo} (hG : FndG G.env f) {a : W} {n : Name} (hn : x.Nm a n) : wp (Nm.l_ind_ann1 C a) (x.Ret NoW fun w _ _ => w ≠ 0 → annIdent f n 1 = true) X s := by
  dsimp only [Nm.l_ind_ann1, Nm.s_ind_ann1]
  refine wp_retS (x.call (x.dec.annBody ((x.le_dec (k := 0) (Z := NoW)).nm hn)) fun w s1 y xy hw => ?_)
  refine wp_ite (fun _ => wp_pure ⟨y, xy, fun h => absurd rfl h⟩) fun k => ?_
  obtain ⟨b, ⟨cv, r, p, hf, hp⟩, d1⟩ := hw k
  obtain ⟨tg, i, m1, m2, m3⟩ := y.vBvar d1
  refine wp_ev m1 (wp_ite (fun _ => wp_pure ⟨y, xy, fun h => absurd rfl h⟩) fun k1 => wp_ev m2 (wp_pure ⟨y, xy, fun h => ?_⟩))
  obtain ⟨j, rfl, rfl, hj⟩ := m3 (Classical.not_not.1 k1)
  obtain rfl := (nwZ hj).1 (ite1 h)
  exact annIdent_of (hG _ _ hf) hp (by simp [annIdentVal])

theorem Kx.lz0 (x : Kx V G g0 s) {us : List Level} (h : x.Lz 0 us) : us = [] := by
  obtain ⟨e, l1⟩ := x.lsLen h
  obtain ⟨j, hj, h1, -⟩ := h
  have hc := nls_lt x.Q
  obtain rfl : 0 = j := nw_inj (a := 0) (b := j) (by decide) (by omega) hj
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨hR, -⟩ : RepsN C x.Q.S s.mem x.Q.fs.atoms := hp0.evm.lvl
  obtain ⟨r, P, -, -, hl, -⟩ := hR.ls
  obtain ⟨-, r2⟩ := hl.r0
  have := (hl.rows 0 h1).w4
  rw [r2] at this
  exact List.length_eq_zero_iff.1 (nw_inj l1 (by decide) (Option.some.inj (e.symm.trans this)))

/-- **`ind_ann_witness`**. -/
theorem Kx.annWit (x : Kx V G g0 s) (hw : x.Wc) {f : Name → Option ConstantInfo} (hG : FndG G.env f) {d : W} {D : Expr} (hd : x.D d D) : wp (Nm.l_ind_ann_witness C d) (x.Rd fun w => w ≠ 0 → annWitness f D = true) X s := by
  dsimp only [Nm.l_ind_ann_witness, Nm.s_ind_ann_witness]
  have no : wp (PM.pure (0 : W)) (x.Rd fun w => w ≠ 0 → annWitness f D = true) X s := wp_pure ⟨fun h => absurd rfl h, rfl, rfl⟩
  obtain ⟨tg, a, b, m1, m2, m3, hv⟩ := x.vConst hd
  refine wp_ev m1 (wp_ite (fun _ => no) fun k => wp_ev m3 (wp_ite (fun _ => no) fun k1 => ?_))
  obtain ⟨-, n, us, rfl, hn, j, j1, -, j2, j3⟩ := hv.resolve_right fun q => q.1 (Classical.not_not.1 k)
  obtain rfl : us = [] := x.lz0 ⟨j, (Classical.not_not.1 k1) ▸ j1, j2, j3⟩
  have hbd := x.Q.inv.nam.bd
  obtain ⟨i, i1, i2, i3⟩ := hw 300647711024 syntaxNm (by simp [pinCells])
  obtain ⟨l, l1, l2, l3⟩ := hw 300647711032 (syntaxNm.str "missing") (by simp [pinCells])
  refine wp_ev m2 (wp_ev i2 (wp_ite (fun _ => no) fun k2 => wp_ev l2 ?_))
  obtain rfl : n = syntaxNm := (x.nm_iff hn ⟨i, rfl, by omega, i3⟩).1 (Classical.not_not.1 k2)
  obtain ⟨w, w1, w2, w3, -⟩ := x.conRow (c := nw l) ⟨l, rfl, by omega, l3⟩
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => no) fun k3 => ?_))
  obtain ⟨ci, hci⟩ := kindOf_some k3
  obtain ⟨⟨t, t1, t2⟩, -, e1, e2⟩ := w3 _ hci
  refine wp_ev w1 (wp_ev t1 (wp_ite (fun _ => no) fun k4 => wp_ev w1 (wp_ev e1 (wp_pure ⟨fun h => ?_, rfl, rfl⟩))))
  obtain rfl := Classical.not_not.1 k4
  have h1 := t2.uniq hd
  have h2 := List.length_eq_zero_iff.1 ((nwZ e2).1 (ite1 h))
  unfold annWitness
  dsimp only
  rw [hG _ _ hci]
  simp [h1, h2]

/-- **`ind_ann2`**. -/
theorem Kx.ann2 (x : Kx V G g0 s) (hW : x.Wc) {f : Name → Option ConstantInfo} (hG : FndG G.env f) {a : W} {n : Name} (hn : x.Nm a n) : wp (Nm.l_ind_ann2 C a) (x.Ret NoW fun w _ _ => w ≠ 0 → annIdent f n 2 = true) X s := by
  dsimp only [Nm.l_ind_ann2, Nm.s_ind_ann2]
  refine wp_retS (x.call (x.dec.annBody ((x.le_dec (k := 0) (Z := NoW)).nm hn)) fun w s1 y xy hw => ?_)
  have no : wp (PM.pure (SR.retv 0)) (retQ (x.Ret NoW fun w _ _ => w ≠ 0 → annIdent f n 2 = true)) X s1 := wp_pure ⟨y, xy, fun h => absurd rfl h⟩
  refine wp_ite (fun _ => no) fun k => ?_
  obtain ⟨b, ⟨cv, r, p, hf, hp⟩, d1⟩ := hw k
  obtain ⟨tg, d, e, m1, m2, m3, hv⟩ := y.vLam d1
  refine wp_ev m1 (wp_ite (fun _ => no) fun k1 => wp_ev m3 ?_)
  obtain ⟨-, D, B, rfl, d2, d3, -⟩ := hv.resolve_right fun q => q.1 (Classical.not_not.1 k1)
  obtain ⟨tg2, i, n1, n2, n3⟩ := y.vBvar d3
  refine wp_ev n1 (wp_ite (fun _ => no) fun k2 => wp_ev n2 (wp_ite (fun _ => no) fun k3 => wp_ev m2 ?_))
  obtain ⟨j, rfl, rfl, hj⟩ := n3 (Classical.not_not.1 k2)
  obtain rfl : j = 1 := nw_inj hj (by decide) (Classical.not_not.1 k3)
  obtain ⟨tg3, q, o1, o2, o3⟩ := y.vBvar d2
  refine wp_ev o1 (wp_ite (fun k4 => wp_ev o2 (wp_pure ⟨y, xy, fun h => ?_⟩)) fun k4 => wp_popS (y.callR (y.dec.annWit ((y.le_dec (k := 0) (Z := NoW)).wc (xy.wc hW)) hG ((y.le_dec (k := 0) (Z := NoW)).den d2)) fun w2 s2 z yz zt _ h2 => wp_pure ⟨z, xy.trans (yz _ _) xy.top, fun h => ?_⟩))
  · obtain ⟨j, rfl, rfl, hj⟩ := o3 k4
    obtain rfl := (nwZ hj).1 (ite1 h)
    exact annIdent_of (hG _ _ hf) hp (by simp [annIdentVal])
  · exact annIdent_of (hG _ _ hf) hp (by simp [annIdentVal, h2 h])

theorem Fd_ix_lvleq' (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 108, 118, 108, 101, 113]) [a, b] = Nm.l_ix_lvleq C a b := by unfold Fd; rw [Nm.F_ix_lvleq hctx]; rfl
theorem Fd_ind_ann_eq (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 101, 113]) [a, b] = Nm.l_ind_ann_eq C a b := by unfold Fd; rw [Nm.F_ind_ann_eq hctx]; rfl
theorem Fd_ind_ann_all (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 97, 108, 108]) [a, b, c] = Nm.l_ind_ann_all C a b c := by unfold Fd; rw [Nm.F_ind_ann_all hctx]; rfl

/-- The level lists of the length 1. -/
theorem len1 {us : List Level} (h : us.length = 1) : ∃ l, us = [l] := by
  match us, h with
  | [l], _ => exact ⟨l, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **`ind_ann_eq`**: the answer is not 0 only where `annEq` holds. -/
theorem Kx.annEq (x : Kx V G g0 s) (hW : x.Wc) {f : Name → Option ConstantInfo} (hG : FndG G.env f) {a b : W} {S T : Expr} (hs : x.D a S) (ht : x.D b T) : wp (Nm.l_ind_ann_eq C a b) (x.Ret NoW fun w _ _ => w ≠ 0 → ConLeche.annEq f S T = true) X s := by
  dsimp only [Nm.l_ind_ann_eq, Nm.s_ind_ann_eq]
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => ∃ (y : Kx V G g0 s1) (c : W) (U : Expr), vs = [a, c] ∧ x.Le x.top NoW y ∧ y.D c U ∧ (ConLeche.annEq f S U = true → ConLeche.annEq f S T = true)) ?_ ⟨x, b, T, rfl, .refl _, ht, id⟩))
  rintro vs s1 ⟨y, c, U, rfl, xy, hc, hI⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  show wp (PM.call (Fd C Nm.prog (nm [105, 120, 95, 108, 118, 108, 101, 113]) [a, c]) _ _) _ _ _
  rw [Fd_ix_lvleq' G.hctx]
  have xy' : x.Le x.top NoW y.dec := xy.trans y.le_dec xy.top
  refine wp_call ((y.dec.dec.lvleq (((xy'.trans y.dec.le_dec xy'.top).den hs)) (((y.le_dec (k := 0) (Z := NoW)).trans y.dec.le_dec (Nat.le_refl _)).den hc)).imp (fun w s2 ⟨hq, z, z1, z2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have yz : y.Le y.top NoW z := (y.le_dec.trans y.dec.le_dec (Nat.le_refl _)).trans (z1 _) (Nat.le_refl _)
  have xz : x.Le x.top NoW z := xy.trans yz xy.top
  refine wp_ite (fun _ => ?_) fun k => wp_pure ⟨z, xz, fun _ => hI (ann_lv (hq.resolve_left k).2)⟩
  have hc := yz.den hc
  have hWz := xz.wc hW
  have hbd := z.Q.inv.nam.bd
  have cell : ∀ {p : W} {n' : Name}, (p, n') ∈ pinCells → ∃ i, ld64 C s2.mem p = some i ∧ z.Nm i n' := fun hp => by
    obtain ⟨i, i1, i2, i3⟩ := hWz _ _ hp
    exact ⟨_, i2, i, rfl, by omega, i3⟩
  obtain ⟨tg, h, q, m1, m2, m3, hv⟩ := z.vApp hc
  refine wp_ev m1 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k1 => wp_ev m2 ?_)
  obtain ⟨-, F, Y, rfl, d1, d2, -⟩ := hv.resolve_right fun q => q.1 (Classical.not_not.1 k1)
  obtain ⟨tg1, h1, q1, n1, n2, n3, hv1⟩ := z.vApp d1
  refine wp_ev n1 (wp_ite (fun k2 => wp_ev n2 ?_) fun k2 => ?_)
  · obtain ⟨-, H, A, rfl, d3, d4, -⟩ := hv1.resolve_right fun q => q.1 k2
    obtain ⟨tg2, nw1, lw, o1, o2, o3, hv2⟩ := z.vConst d3
    refine wp_ev o1 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k3 => wp_ev o3 ?_)
    obtain ⟨-, n, us, rfl, hn, j, j1, -, j2, j3⟩ := hv2.resolve_right fun q => q.1 (Classical.not_not.1 k3)
    obtain ⟨l1, l2⟩ := z.lsLen (w := lw) (us := us) ⟨j, j1, j2, j3⟩
    refine wp_ev l1 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k4 => wp_ev o2 ?_)
    obtain ⟨l, rfl⟩ := len1 (nw_inj l2 (by decide) (Classical.not_not.1 k4))
    obtain ⟨c1, c2, c3⟩ := cell (p := 300647710992) (n' := optParamName) (by simp [pinCells])
    obtain ⟨c4, c5, c6⟩ := cell (p := 300647711000) (n' := autoParamName) (by simp [pinCells])
    refine wp_ev c2 (wp_popS (wp_seqI (fun vs s' => vs = [nw1, h1, h, w, a, c] ∧ s' = s2 ∧ (n = optParamName ∨ n = autoParamName)) ?_ ?_))
    · exact wp_ite (fun _ => wp_ev c5 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k6 => wp_pure ⟨rfl, rfl, .inr ((z.nm_iff hn c6).1 (Classical.not_not.1 k6))⟩)) fun k5 => wp_pure ⟨rfl, rfl, .inl ((z.nm_iff hn c3).1 (Classical.not_not.1 k5))⟩
    · rintro vs s' ⟨rfl, rfl, hn2⟩
      refine wp_seqS (z.call (z.dec.ann2 ((z.le_dec (k := 0) (Z := NoW)).wc hWz) hG ((z.le_dec (k := 0) (Z := NoW)).nm hn)) fun w3 s3 u zu h3 => wp_pure ?_)
      have xu := xz.trans zu xz.top
      refine wp_ite (fun _ => wp_pure ⟨u, xu, fun h => absurd rfl h⟩) fun k7 => ?_
      obtain ⟨_, _, b', -, -, e3, hv3⟩ := u.vApp (zu.den d1)
      obtain ⟨-, _, _, e, -, d5, -⟩ := hv3.resolve_right fun q => absurd rfl (q.2 _ _)
      obtain ⟨-, rfl⟩ := Expr.app.inj e
      exact wp_ev e3 (wp_pure ⟨u, b', _, rfl, xu, d5, fun h => hI (ann_two hn2 (h3 k7) h)⟩)
  · obtain ⟨tg2, nw1, lw, o1, o2, o3, hv2⟩ := z.vConst d1
    refine wp_ev o1 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k3 => wp_ev o3 ?_)
    obtain ⟨-, n, us, rfl, hn, j, j1, -, j2, j3⟩ := hv2.resolve_right fun q => q.1 (Classical.not_not.1 k3)
    obtain ⟨l1, l2⟩ := z.lsLen (w := lw) (us := us) ⟨j, j1, j2, j3⟩
    refine wp_ev l1 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k4 => wp_ev o2 ?_)
    obtain ⟨l, rfl⟩ := len1 (nw_inj l2 (by decide) (Classical.not_not.1 k4))
    obtain ⟨c1, c2, c3⟩ := cell (p := 300647711008) (n' := outParamName) (by simp [pinCells])
    obtain ⟨c4, c5, c6⟩ := cell (p := 300647711016) (n' := semiOutParamName) (by simp [pinCells])
    refine wp_ev c2 (wp_popS (wp_seqI (fun vs s' => vs = [nw1, h, w, a, c] ∧ s' = s2 ∧ (n = outParamName ∨ n = semiOutParamName)) ?_ ?_))
    · exact wp_ite (fun _ => wp_ev c5 (wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k6 => wp_pure ⟨rfl, rfl, .inr ((z.nm_iff hn c6).1 (Classical.not_not.1 k6))⟩)) fun k5 => wp_pure ⟨rfl, rfl, .inl ((z.nm_iff hn c3).1 (Classical.not_not.1 k5))⟩
    · rintro vs s' ⟨rfl, rfl, hn2⟩
      refine wp_seqS (z.call (z.dec.ann1 hG ((z.le_dec (k := 0) (Z := NoW)).nm hn)) fun w3 s3 u zu h3 => wp_pure ?_)
      have xu := xz.trans zu xz.top
      refine wp_ite (fun _ => wp_pure ⟨u, xu, fun h => absurd rfl h⟩) fun k7 => ?_
      obtain ⟨_, _, b', -, -, e3, hv3⟩ := u.vApp (zu.den hc)
      obtain ⟨-, _, _, e, -, d5, -⟩ := hv3.resolve_right fun q => absurd rfl (q.2 _ _)
      obtain ⟨-, rfl⟩ := Expr.app.inj e
      exact wp_ev e3 (wp_pure ⟨u, b', _, rfl, xu, d5, fun h => hI (ann_one hn2 (h3 k7) h)⟩)

/-- **Two arrays, cell by cell**: the loop of `ind_ann_all` and of `ind_lvleq_all`. -/
theorem Kx.listRun (x : Kx V G g0 s) {fn : W → W → PM σ W} {r : Expr → Expr → Bool} {p q : W} {ts us : List Expr} (hp : x.Ts p ts) (hq : x.Ts q us) (hl : ts.length = us.length) (h32 : us.length < 2 ^ 32)
    (hf : ∀ {s1 : St σ} (y : Kx V G g0 s1) {a b : W} {t u : Expr}, x.Le x.top NoW y → y.D a t → y.D b u → wp (fn a b) (y.Ret NoW fun w _ _ => w ≠ 0 → r t u = true) X s1) :
    wp (PM.retS (PM.seqS (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat))) fun y_1 =>
        (fn y y_1).call (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) PM.throw)
      [0, p, q, nw us.length]) fun _ => PM.pure (SR.retv 1))) (x.Ret NoW fun w _ _ => w ≠ 0 → listRel r ts us = true) X s := by
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => ∃ (y : Kx V G g0 s1) (j : Nat), vs = [nw j, p, q, nw us.length] ∧ j ≤ us.length ∧ x.Le x.top NoW y ∧ ∀ i (h : i < ts.length) (h' : i < us.length), i < j → r ts[i] us[i] = true) ?_
    ⟨x, 0, rfl, Nat.zero_le _, .refl _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩))
  rintro vs s1 ⟨y, j, rfl, hj, xy, hI⟩
  refine ⟨_, rfl, fun k => ?_, fun k => ?_⟩
  · have hge : ¬ j < us.length := fun h => if1.1 k ((nw_ltI (by omega) h32).2 h)
    exact wp_pure ⟨y, xy, fun _ => listRel_at hl fun i h h' => hI i h h' (by omega)⟩
  · have hlt : j < us.length := Classical.byContradiction fun h => k (if1.2 fun h' => h ((nw_ltI (by omega) h32).1 h'))
    have xy' : x.Le x.top NoW y.dec := xy.trans y.le_dec xy.top
    obtain ⟨a, a1, a2⟩ := (xy'.ts hp (Nat.le_refl _)).ld (j := j) (by omega)
    obtain ⟨b, b1, b2⟩ := (xy'.ts hq (Nat.le_refl _)).ld (j := j) hlt
    refine wp_ev a1 (wp_ev b1 (y.dec.call (hf y.dec.dec (xy'.trans y.dec.le_dec xy'.top) ((y.dec.le_dec (k := 0) (Z := NoW)).den a2) ((y.dec.le_dec (k := 0) (Z := NoW)).den b2)) fun w s2 z yz hw => ?_))
    have xz : x.Le x.top NoW z := xy'.trans yz xy'.top
    refine wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k1 => wp_pure ⟨z, j + 1, ?_, hlt, xz, fun i h h' hi => ?_⟩
    · show [nw j + nw 1, _, _, _] = _
      rw [nwA]
    · by_cases e : i = j
      · subst e; exact hw k1
      · exact hI i h h' (by omega)

/-- **`ind_ann_all`**. -/
theorem Kx.annAll (x : Kx V G g0 s) (hW : x.Wc) {f : Name → Option ConstantInfo} (hG : FndG G.env f) {p q : W} {ts us : List Expr} (hp : x.Ts p ts) (hq : x.Ts q us) (hl : ts.length = us.length) (h32 : us.length < 2 ^ 32) :
    wp (Nm.l_ind_ann_all C p q (nw us.length)) (x.Ret NoW fun w _ _ => w ≠ 0 → listRel (ConLeche.annEq f) ts us = true) X s := by
  dsimp only [Nm.l_ind_ann_all, Nm.s_ind_ann_all]
  exact x.listRun (fn := fun a b => Fd C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 101, 113]) [a, b]) hp hq hl h32 @fun _ y _ _ _ _ xy d1 d2 => by
    show wp (Fd C Nm.prog _ _) _ _ _
    rw [Fd_ind_ann_eq G.hctx]; exact y.annEq (xy.wc hW) hG d1 d2

/-- **`ind_lvleq_all`**. -/
theorem Kx.lvAll (x : Kx V G g0 s) {p q : W} {ts us : List Expr} (hp : x.Ts p ts) (hq : x.Ts q us) (hl : ts.length = us.length) (h32 : us.length < 2 ^ 32) :
    wp (Nm.l_ind_lvleq_all C p q (nw us.length)) (x.Ret NoW fun w _ _ => w ≠ 0 → listRel Expr.lvlEq ts us = true) X s := by
  dsimp only [Nm.l_ind_lvleq_all, Nm.s_ind_lvleq_all]
  exact x.listRun (fn := fun a b => Fd C Nm.prog (nm [105, 120, 95, 108, 118, 108, 101, 113]) [a, b]) hp hq hl h32 @fun _ y _ _ _ _ xy d1 d2 => by
    show wp (Fd C Nm.prog _ _) _ _ _
    rw [Fd_ix_lvleq' G.hctx]; exact (y.lvleq d1 d2).imp (fun w s2 ⟨h, z, z1, _⟩ => ⟨z, z1 _, fun k => (h.resolve_left k).2⟩) fun _ _ _ q => q

/-- **`ind_ann_params`**: the first `n` domains of two telescopes. -/
theorem Kx.annParams (x : Kx V G g0 s) (hW : x.Wc) {f : Name → Option ConstantInfo} (hG : FndG G.env f) {a b : W} {S T : Expr} {n : Nat} (hn : n < 2 ^ 32) (hs : x.D a S) (ht : x.D b T) :
    wp (Nm.l_ind_ann_params C a b (nw n)) (x.Ret NoW fun w _ _ => w ≠ 0 → ∃ rd r pd r', S.stripPis n = some (rd, r) ∧ T.stripPis n = some (pd, r') ∧ listRel (ConLeche.annEq f) rd pd = true) X s := by
  dsimp only [Nm.l_ind_ann_params, Nm.s_ind_ann_params]
  refine wp_retS (wp_call ((x.dec.room1 hn).imp (fun p s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have y2 : p.toNat = x.top := y2
  have t8 := x.t8
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have yb : y.dec.Buf p n := ⟨y3.1, y3.2.1, by have := y3.2.2; show _ ≤ y.top; omega⟩
  refine wp_popS (wp_call ((y.dec.strip bdrPi (k := x.top) hn ((y.le_dec (k := 0) (Z := NoW)).den (xy.den hs)) (.inr yb) (.inr (by omega))).imp (fun w s2 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have xz : x.Le x.top NoW z := (xy.trans y.le_dec (Nat.le_refl _)).trans z1 (Nat.le_refl _)
  refine wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun k => ?_
  obtain ⟨-, rd, r, e1, l1, -, ha⟩ := z3.resolve_left fun q => k q.1
  have p0 : p ≠ 0 := fun e => by have := y3.2.1; rw [e] at this; exact absurd this (by decide)
  have ha := ha p0
  refine wp_popS (wp_call ((z.dec.room1 hn).imp (fun q s3 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have u2 : q.toNat = z.top := u2
  have t8' := z.t8
  have zu : z.Le z.top NoW u := z.le_dec.trans u1 (Nat.le_refl _)
  have ub : u.dec.Buf q n := ⟨u3.1, u3.2.1, by have := u3.2.2; show _ ≤ u.top; omega⟩
  refine wp_popS (wp_seqS (wp_call ((u.dec.strip bdrPi (k := z.top) hn ((u.le_dec (k := 0) (Z := NoW)).den (zu.den (xz.den ht))) (.inr ub) (.inr (by omega))).imp (fun w' s4 ⟨v, v1, v2, v3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have zv : z.Le z.top NoW v := (zu.trans u.le_dec (Nat.le_refl _)).trans v1 (Nat.le_refl _)
  have xv : x.Le x.top NoW v := xz.trans zv xz.top
  refine wp_ite (fun _ => wp_pure ⟨v, xv, fun h => absurd rfl h⟩) fun k' => ?_
  obtain ⟨-, pd, r', e2, l2, -, hb⟩ := v3.resolve_left fun q => k' q.1
  have q0 : q ≠ 0 := fun e => by have := u3.2.1; rw [e] at this; exact absurd this (by decide)
  have hb := hb q0
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 97, 108, 108]) [p, q, nw n]) _ _) _ _ _
  rw [Fd_ind_ann_all G.hctx]
  have key := v.dec.annAll ((v.le_dec (k := 0) (Z := NoW)).wc (xv.wc hW)) hG ((v.le_dec (Z := NoW)).ts (zv.ts ha (Nat.le_refl _)) (Nat.le_refl _)) ((v.le_dec (Z := NoW)).ts hb (Nat.le_refl _)) (l1.trans l2.symm) (by omega)
  rw [l2] at key
  exact v.call key fun w s5 o vo hw => wp_pure ⟨o, xv.trans vo xv.top, fun h => ⟨rd, r, pd, r', e1, e2, hw h⟩⟩
end

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.annParams
