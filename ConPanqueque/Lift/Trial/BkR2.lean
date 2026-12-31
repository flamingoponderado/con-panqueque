import ConPanqueque.Lift.Trial.BkR1

/-!
# Trial: the block is read, second part

**`rd_zero`** (an array of zeros), **`rd_tgt`** (the recursors' members, the first recursor of every member), **`rd_cnt`** (the numbers of indices).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### Lists -/

/-- One more element is looked at. -/
theorem find_take {α : Type} {l : List α} {p : α → Bool} {i : Nat} (hi : i < l.length) : (l.take (i + 1)).findIdx? p = ((l.take i).findIdx? p).or (if p l[i] then some i else none) := by
  rw [List.take_succ_eq_append_getElem hi, List.findIdx?_append, List.findIdx?_singleton, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  cases p l[i] <;> cases (l.take i).findIdx? p <;> simp

theorem find_idx {α : Type} {l : List α} {p : α → Bool} : l.find? p = (l.findIdx? p).bind (l[·]?) := List.find?_eq_bind_findIdx?_getElem?

theorem tele_bind : ∀ (t : Expr) (n : Nat), t.piSortTeleLen? = some n → t.piBinders.1.length = n ∧ ∃ u, t.piBinders.2 = .sort u
  | .forallE d b, n, h => by
    rw [Expr.piSortTeleLen?] at h
    cases hb : b.piSortTeleLen? with
    | none => rw [hb] at h; exact nomatch h
    | some k =>
      rw [hb] at h
      obtain ⟨h1, h2⟩ := tele_bind b k hb
      exact ⟨by show b.piBinders.1.length + 1 = n; rw [h1]; exact Option.some.inj h, h2⟩
  | .sort u, n, h => ⟨Option.some.inj h, u, rfl⟩
  | .bvar _, _, h | .fvar _ _, _, h | .const _ _, _, h | .app _ _, _, h | .lam _ _, _, h | .letE _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => nomatch h

theorem tele_none : ∀ (t : Expr), t.piSortTeleLen? = none → ∀ u, t.piBinders.2 ≠ .sort u
  | .forallE d b, h => by
    rw [Expr.piSortTeleLen?] at h
    cases hb : b.piSortTeleLen? with
    | none => exact tele_none b hb
    | some k => rw [hb] at h; exact nomatch h
  | .sort u, h => nomatch h
  | .bvar _, _ | .fvar _ _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _ | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ => fun _ e => nomatch e

namespace BlE
theorem cnt_len {B : BlE} {m n : Nat} (h : (B.tv m).type.piSortTeleLen? = some n) (hn : B.np ≤ n) : B.cnt m = .ok (B.np, n - B.np) := by
  obtain ⟨h1, u, h2⟩ := tele_bind _ _ h
  unfold cnt blockCounts
  cases hb : (B.tv m).type.piBinders with
  | mk bs e =>
    rw [hb] at h1 h2
    obtain rfl : e = .sort u := h2
    obtain rfl : bs.length = n := h1
    exact ite_eq_left hn

theorem cnt_rec {B : BlE} {m : Nat} {r : RcE} (h : (B.tv m).type.piSortTeleLen? = none) (hr : B.rcOf m = some r) (h1 : ¬ r.rp < B.cts.length + B.tys.length) (h2 : ¬ r.mi < r.rp)
    (h3 : r.rp - (B.cts.length + B.tys.length) = B.np ∨ (B.tys.length < B.rcs.length ∧ B.np + B.rcs.length + B.cts.length ≤ r.rp)) : B.cnt m = .ok (B.np, r.mi - r.rp) := by
  have h0 := tele_none _ h
  unfold cnt blockCounts
  rw [hr]
  cases hb : (B.tv m).type.piBinders with
  | mk bs e =>
    rw [hb] at h0
    have key : (if (decide (r.rp < B.cts.length + B.tys.length) || decide (r.mi < r.rp)) = true then (.error (blockCounts.recCountsError r.nm (B.tv m).name B.tys.length B.cts.length B.np) : Except CheckError (Nat × Nat))
      else if (r.rp - (B.cts.length + B.tys.length) == B.np) = true then .ok (B.np, r.mi - r.rp)
      else if (decide (B.tys.length < B.rcs.length) && decide (B.np + B.rcs.length + B.cts.length ≤ r.rp)) = true then .ok (B.np, r.mi - r.rp)
      else .error (blockCounts.recCountsError r.nm (B.tv m).name B.tys.length B.cts.length B.np)) = .ok (B.np, r.mi - r.rp) := by
      rw [ite_eq_right (by simp [h1, h2])]
      rcases h3 with h3 | ⟨h3, h4⟩
      · rw [ite_eq_left (beq_iff_eq.2 h3)]
      · split
        · rfl
        · rw [ite_eq_left (by simp [h3, h4])]
    cases e with
    | sort u => exact absurd rfl (h0 u)
    | _ => exact key
end BlE

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- Node numbers start at `2^31`, so telescopes are shorter than that. -/
theorem Kx.pis_lo (x : Kx V G g0 s) {k : Nat} (e : k = 2 ^ 31) : ∀ (t : Expr) {N : W}, x.D N t → t.piBinders.1.length + k ≤ N.toNat ∧ N.toNat < 2 ^ 32
  | .forallE f y, N, h => by
    obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
    have hN := r.hi
    cases v with
    | pi o1 o2 k1 k2 =>
      have := (Kx.pis_lo x e y k2).1
      exact ⟨by show y.piBinders.1.length + 1 + k ≤ _; omega, hN⟩
  | .bvar _, N, h | .sort _, N, h | .const _ _, N, h | .lam _ _, N, h | .app _ _, N, h | .letE _ _ _, N, h | .lit _, N, h | .proj _ _ _, N, h | .fvar _ _, N, h => by
    obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
    have lo := r.lo
    exact ⟨by show 0 + k ≤ _; omega, r.hi⟩

theorem idx_lt {α : Type} {l : List α} {p : α → Bool} {j : Nat} (h : l.findIdx? p = some j) : j < l.length := (List.findIdx?_eq_some_iff_getElem.1 h).1

theorem Kx.Wa.congr {x : Kx V G g0 s} {p : W} {n : Nat} {f f' : Nat → W} (h : x.Wa p n f) (e : ∀ j, j < n → f j = f' j) : x.Wa p n f' := ⟨h.bf, fun j hj => by rw [← e j hj]; exact h.rd j hj⟩

theorem nw_le' {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (nw a ≤ nw b) ↔ a ≤ b := by
  rw [BitVec.le_def, nw_toNat ha, nw_toNat hb]

/-- **An array is filled with zeros.** -/
theorem rd_zero (x : Kx V G g0 s) {p : W} {n m : Nat} {r : List W} (hn : n < 2 ^ 31) (hb : x.Buf p (n + 1)) (hm : ∀ a b : W, (a :: b :: r).getD m 0 = nw n) {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), (∀ Z, x.Le (p.toNat / 8 * 8) Z y) → y.top = x.top → y.Wa p (n + 1) (fun _ => 0) → Q (.norm (nw (n + 1) :: p :: r)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 ≤ x1.getD m 0 then 1 else 0))
      (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) (0 :: p :: r)) Q X s := by
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat), vs = nw i :: p :: r ∧ i ≤ n + 1 ∧ (∀ Z, x.Le (p.toNat / 8 * 8) Z y) ∧ y.top = x.top ∧ y.Buf p (n + 1) ∧ ∀ j, j < i → ld32 C s2.mem (ad4 p j) = some 0) ?_
    ⟨x, 0, rfl, Nat.zero_le _, fun _ => .refl _, rfl, hb, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rintro vs s2 ⟨y, i, rfl, hi, y1, y2, y3, y4⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · rw [hm] at q
    have hge : ¬ i ≤ n := fun h => if1.1 q ((nw_le' (by omega) (by omega)).2 h)
    obtain rfl : i = n + 1 := by omega
    exact hk s2 y y1 y2 ⟨y3, y4⟩
  · rw [hm] at q
    have hlt : i ≤ n := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_le' (by omega) (by omega)).1 h'))
    have yb : y.dec.Buf p (n + 1) := y3
    obtain ⟨m', e1, e2, e3, u, u1, u2⟩ := y.dec.wst yb (j := i) (by omega) (v := 0) (by decide)
    have ht := y.th
    have pa : ∀ {j}, j < n + 1 → (ad4 p j).toNat = p.toNat + 4 * j := fun hj => ad4_toNat (by have := y3.2.2; omega)
    refine wp_upd e1 (wp_pure ⟨u, i + 1, ?_, by omega, fun Z => ((y1 Z).trans y.le_dec (Nat.le_refl _)).trans (u1 Z) (Nat.le_refl _), u2.trans y2, (u1 NoW).buf' yb, fun j hj => ?_⟩)
    · show (nw i + nw 1) :: _ = _
      rw [nwA]
    · by_cases c : j = i
      · subst c; exact e2
      · have pj := pa (j := j) (by omega); have pi := pa (j := i) (by omega)
        exact (e3 _ (by have := y3.1; omega) fun q => by have := congrArg BitVec.toNat q; omega).trans (y4 j (by omega))

/-- The results of the first pass over the recursors are in places of their own. -/
theorem colR_sta {pl n : Nat} {b : W} (hn : n ≤ 16384) (h : Col 292059873280 52 n b) : ¬ StA pl b := by
  obtain ⟨i, hi, h⟩ := h
  rintro (⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩) <;> omega

theorem colT_sta {pl n o : Nat} {b : W} (hn : n ≤ 16384) (ho : o = 12 ∨ o = 56 ∨ o = 60) (h : Col 292058824704 o n b) : ¬ StA pl b := by
  obtain ⟨i, hi, h⟩ := h
  rintro (⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩) <;> omega

theorem colC_sta {pl n : Nat} {b : W} (hn : n ≤ 65536) (h : Col 292066164736 48 n b) : ¬ StA pl b := by
  obtain ⟨i, hi, h⟩ := h
  rintro (⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩) <;> omega

theorem posW_ne0 {j : Nat} (h : j < 2 ^ 31) : posW (some j) ≠ 0 := fun q => by have := (nwZ (a := j + 1) (by omega)).1 q; omega

/-- **The targets of the first `r` recursors.** -/
def BlE.tgW (B : BlE) (r : Nat) : W := nw (B.tgt (B.rcs.getD r default))
where default : RcE := ⟨.anonymous, [], .bvar 0, 0, 0, 0, 0, false, []⟩

/-- The first recursor of a member among the first `r`. -/
def BlE.fsW (B : BlE) (r t : Nat) : W := posW ((B.rcs.take r).findIdx? fun q => B.tgt q == t)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The recursors' members.** -/
theorem rd_tgt (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (hM : x.Mem B.names) {p : W} {k : Nat} (hp : x.Wa p (B.tys.length + 1) fun _ => 0) (hkp : k ≤ p.toNat / 8 * 8) (hkt : k ≤ x.top) {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Lt k NoW (Col 292059873280 52 B.rcs.length) y → ColF C s'.mem 292059873280 52 B.rcs.length B.tgW → y.Wa p (B.tys.length + 1) (B.fsW B.rcs.length) →
      Q (.norm [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) s') :
    wp (PM.popS List.tail
          (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0))
            (fun x =>
              PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 8)) fun y =>
                PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 12)) fun y_1 =>
                  PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 16)) fun y_2 =>
                    PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 20)) fun y_3 =>
                      PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 4)) fun y_4 =>
                        (Nm.l_ind_rec_target C (y + y_1 + y_2 + y_3) y_4).call
                          (fun w =>
                            PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292059873280 + x.getD 0 0 <<< (6 : Nat) + 52) w)
                              (PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + w <<< (2 : Nat))) fun v =>
                                PM.popS List.tail
                                  ((if v = 0 then
                                        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + w <<< (2 : Nat)) (x.getD 0 0 + 1))
                                          (PM.pure (SR.norm (w :: x)))
                                      else PM.pure (SR.norm (w :: x))).seqS
                                    fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1))))))
                          PM.throw)
            (0 :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]))) Q X s := by
  have hnr := hT.nrl
  have hnt := hT.ntl
  have hnl : B.names.length = B.tys.length := List.length_map _
  refine wp_popS (wp_count (n := B.rcs.length) (by omega) (fun r vs s2 => ∃ z : Kx V G g0 s2, r ≤ B.rcs.length ∧ vs = nw r :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt k NoW (Col 292059873280 52 B.rcs.length) z ∧
    ColF C s2.mem 292059873280 52 r B.tgW ∧ z.Wa p (B.tys.length + 1) (B.fsW r)) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨z, _, h2, h3, h4, h5⟩ => by subst h2; exact hk s2 z h3 h4 h5)
    (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun i hi => absurd hi (Nat.not_lt_zero _), hp.congr fun j _ => by unfold BlE.fsW; rw [List.take_zero]; rfl⟩)
  rintro r vs s2 hr ⟨z0, -, rfl, z1, z2, z3⟩
  obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt k NoW (Col 292059873280 52 B.rcs.length) z ∧ ColF C s2.dec.mem 292059873280 52 r B.tgW ∧ z.Wa p (B.tys.length + 1) (B.fsW r) :=
    ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)).ltN (Nat.le_trans hkt z1.top), z2, (z0.le_dec (k := z0.top) (Z := NoW)).wa z3 (Nat.le_refl _)⟩
  have zT : z.Tab pl B := z1.tab hT (fun _ q => q.elim) fun b hb => colR_sta hnr hb
  obtain ⟨-, ⟨ty, t1, t2⟩, n1, n2, n3, n4, -, -, -⟩ := zT.rc r hr
  have e0 : B.rcs.getD r BlE.tgW.default = B.rcs[r] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  refine wp_ev n1.1 (wp_ev n2.1 (wp_ev n3.1 (wp_ev n4.1 (wp_ev t1 ?_))))
  rw [nwA, nwA, nwA]
  show wp (PM.call (Nm.l_ind_rec_target C (nw B.rcs[r].mi) ty) _ _) _ _ _
  have a1 := n1.2; have a2 := n2.2; have a3 := n3.2; have a4 := n4.2
  have zM : z.Mem B.names := z1.le.mem hM fun q hq => by
    rcases hq with hq | hq
    · exact hq.elim
    · exact fun h => h.ntb.1 hq
  refine z.call (z.dec.recTarget ((z.le_dec (k := 0) (Z := NoW)).mem zM noImW) (by rw [hnl]; exact zT.nt) (by omega) (mi := B.rcs[r].mi) (by unfold RcE.mi; omega) ((z.le_dec (k := 0) (Z := NoW)).den t2)) fun w s3 y y1 hw => ?_
  obtain ⟨hw, hwl⟩ := hw
  have hw : w = nw (B.tgt B.rcs[r]) := hw
  have hwl : B.tgt B.rcs[r] ≤ B.tys.length := by rw [← hnl]; exact hwl
  generalize ht : B.tgt B.rcs[r] = t at *
  subst hw
  obtain ⟨b1, b2, b3⟩ := row_num (T := 292059873280) (i := r) (o := 52) (.inr (.inl rfl)) (by omega) (fun _ => by omega) (by decide)
  obtain ⟨m', e1, e2, u, u1, u2⟩ := y.wrow (a := rwR r + 52) (nw t) (b2 (by decide)) b3
  refine wp_upd e1 ?_
  have zu : z.Lt z.top NoW (Col 292059873280 52 B.rcs.length) u := (y1.ltN).trans ((u1 y.top NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact ⟨r, hr, b1⟩) y1.top
  have uW : u.Wa p (B.tys.length + 1) (B.fsW r) := zu.le.wa z3 (Nat.le_refl _)
  refine wp_ev (uW.rd t (by omega)) (wp_popS (wp_seqS ?_))
  have kz : k ≤ z.top := Nat.le_trans hkt z1.top
  have xu : x.Lt k NoW (Col 292059873280 52 B.rcs.length) u := z1.trans zu kz
  have uC : ColF C m' 292059873280 52 (r + 1) B.tgW := fun i hi => by
    by_cases c : i = r
    · subst c
      refine e2.trans (congrArg some ?_)
      unfold BlE.tgW; rw [e0, ht]
      exact lo32_of (by rw [nw_toNat (by omega)]; omega)
    · have b4 := row_num (T := 292059873280) (i := i) (o := 52) (.inr (.inl rfl)) (by omega) (fun _ => by omega) (by decide)
      refine ((u1 y.top NoW).hw _ (b4.2.1 (by decide)) b4.2.2 fun q => c ?_).trans (((Kx.Le.ltN (k := z.top) (Z := NoW) (S := fun _ => False) y1).hw _ (b4.2.1 (by decide)) b4.2.2 id).trans (z2 i (by omega)))
      have := congrArg BitVec.toNat q
      rw [b4.1] at this
      have b1 : (rwR r + 52).toNat = _ := b1
      omega
  have fs : ∀ j, B.fsW (r + 1) j = posW (((B.rcs.take r).findIdx? fun q => B.tgt q == j).or (if t == j then some r else none)) := fun j => by
    unfold BlE.fsW; rw [find_take hr, ht]
  have fin : ∀ (s4 : St σ) (v : Kx V G g0 s4), u.Le k NoW v → v.Wa p (B.tys.length + 1) (B.fsW (r + 1)) → (∀ b : W, b.toNat % 4 = 0 → TbA b → ld32 C s4.mem b = ld32 C m' b) →
      ∃ z : Kx V G g0 s4, r + 1 ≤ B.rcs.length ∧ [nw r + 1, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] = nw (r + 1) :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt k NoW (Col 292059873280 52 B.rcs.length) z ∧
    ColF C s4.mem 292059873280 52 (r + 1) B.tgW ∧ z.Wa p (B.tys.length + 1) (B.fsW (r + 1)) := fun s4 v v1 v2 v3 =>
    ⟨v, hr, by rw [show nw r + 1 = nw (r + 1) from (BitVec.ofNat_add ..).symm], xu.trans v1.ltN (Nat.le_refl _), fun i hi => by
      have b4 := row_num (T := 292059873280) (i := i) (o := 52) (.inr (.inl rfl)) (by omega) (fun _ => by omega) (by decide)
      exact (v3 _ (b4.2.1 (by decide)) b4.2.2).trans (uC i hi), v2⟩
  cases hf : (B.rcs.take r).findIdx? (fun q => B.tgt q == t) with
  | some j =>
    have hj := idx_lt hf
    rw [List.length_take] at hj
    refine wp_ite (fun q => absurd (show posW _ = 0 from q) (by rw [hf]; exact posW_ne0 (by omega))) fun _ => wp_pure (wp_pure ?_)
    refine fin _ u (.refl _) (uW.congr fun i _ => ?_) fun _ _ _ => rfl
    rw [fs]; unfold BlE.fsW
    by_cases c : t = i
    · subst c; rw [hf]; rfl
    · rw [ite_eq_right fun q => c (beq_iff_eq.1 q), Option.or_none]
  | none =>
    refine wp_ite (fun _ => ?_) fun q => absurd (show posW _ = 0 by rw [hf]; rfl) q
    obtain ⟨m2, g1, g2, v, v1, v2, v3⟩ := uW.put (j := t) (by omega) (v := nw (r + 1)) (by rw [nw_toNat (by omega)]; omega)
    refine wp_upd (m := m2) (by rw [← g1]; show ConPanqueque.Lift.st32 C m' _ (nw r + nw 1) = _; rw [nwA]; rfl) (wp_pure (wp_pure ?_))
    refine fin _ v ((v1 NoW).mono hkp fun _ h => h) (v3.congr fun i _ => ?_) fun b hb hb2 => g2 b hb fun q => ?_
    · rw [fs]; unfold BlE.fsW
      by_cases c : i = t
      · subst c; rw [ite_eq_left rfl, hf, ite_eq_left (beq_iff_eq.2 rfl)]; rfl
      · rw [ite_eq_right c, ite_eq_right fun q => c (beq_iff_eq.1 q).symm, Option.or_none]
    · have e := ad4_toNat (p := p) (i := t) (by have := uW.bf.2.2; have := u.th; omega)
      have := uW.bf.2.2; have := u.th
      rw [q] at hb2; unfold TbA at hb2; omega

/-- What the counts leave: numbers of indices. -/
def BlE.CntOk (B : BlE) (m : Nat) (ns : List Nat) : Prop := ns.length = m ∧ ∀ i, i < m → (∃ c, B.cnt i = .ok (c, ns.getD i 0)) ∧ ns.getD i 0 < 2 ^ 31

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The numbers of indices.** -/
theorem rd_cnt (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) {p : W} {k : Nat} (hp : x.Wa p (B.tys.length + 1) (B.fsW B.rcs.length)) (hkt : k ≤ x.top) {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s') (ns : List Nat), x.Lt k NoW (Col 292058824704 12 B.tys.length) y → B.CntOk B.tys.length ns → ColF C s'.mem 292058824704 12 B.tys.length (fun i => nw (ns.getD i 0)) →
      Q (.norm [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) s') :
    wp (PM.popS List.tail
          (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 5 0 then 1 else 0))
            (fun x =>
              PM.ev (fun s => ld32 C s.mem (292058824704 + x.getD 0 0 <<< (6 : Nat) + 4)) fun y =>
                (Nm.l_ix_pi_sort_len C y).call
                  (fun w =>
                    PM.popS (fun vs => vs.tail.tail)
                      ((if w = 0 then
                            PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun v =>
                              if v = 0 then PM.throw (nm [69, 114, 114]) 18
                              else
                                PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 8)) fun v_5 =>
                                  PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 12)) fun v_6 =>
                                    PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 16)) fun v_7 =>
                                      PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 8)) fun v_8 =>
                                        PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 12)) fun v_9 =>
                                          PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 16)) fun v_10 =>
                                            PM.ev (fun s => ld32 C s.mem (292059873280 + (v - 1) <<< (6 : Nat) + 20)) fun v_11 =>
                                              if v_5 + v_6 + v_7 < x.getD 4 0 + x.getD 5 0 then PM.throw (nm [69, 114, 114]) 18
                                              else
                                                if v_8 + v_9 + v_10 + v_11 < v_5 + v_6 + v_7 then PM.throw (nm [69, 114, 114]) 18
                                                else
                                                  PM.popS (fun vs => vs.tail.tail.tail.tail)
                                                    ((if v_5 + v_6 + v_7 - (x.getD 4 0 + x.getD 5 0) = x.getD 2 0 then
                                                          PM.pure (SR.norm (1 :: (v_8 + v_9 + v_10 + v_11) :: (v_5 + v_6 + v_7) :: v :: 0 :: w :: x))
                                                        else
                                                          if x.getD 5 0 < x.getD 3 0 then
                                                            if x.getD 2 0 + x.getD 3 0 + x.getD 4 0 ≤ v_5 + v_6 + v_7 then
                                                              PM.pure (SR.norm (1 :: (v_8 + v_9 + v_10 + v_11) :: (v_5 + v_6 + v_7) :: v :: 0 :: w :: x))
                                                            else PM.pure (SR.norm (0 :: (v_8 + v_9 + v_10 + v_11) :: (v_5 + v_6 + v_7) :: v :: 0 :: w :: x))
                                                          else PM.pure (SR.norm (0 :: (v_8 + v_9 + v_10 + v_11) :: (v_5 + v_6 + v_7) :: v :: 0 :: w :: x))).seqS
                                                      fun x => if x.getD 0 0 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 4 (x.getD 1 0 - x.getD 2 0))))
                          else if w - 1 < x.getD 2 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm ((w - 1 - x.getD 2 0) :: w :: x))).seqS
                        fun x =>
                        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + x.getD 2 0 <<< (6 : Nat) + 12) (x.getD 0 0)) (PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))))
                  PM.throw)
            (0 :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]))) Q X s := by
  have hnr := hT.nrl
  have hnt := hT.ntl
  have hnc := hT.ncl
  have hnp := hT.npl
  refine wp_popS (wp_count (n := B.tys.length) (by omega) (fun m vs s2 => ∃ (z : Kx V G g0 s2) (ns : List Nat), m ≤ B.tys.length ∧ vs = nw m :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt k NoW (Col 292058824704 12 B.tys.length) z ∧ z.top = x.top ∧
    ColF C s2.mem 292058824704 12 m (fun i => nw (ns.getD i 0)) ∧ z.Wa p (B.tys.length + 1) (B.fsW B.rcs.length) ∧ B.CntOk m ns) (fun r vs s2 ⟨z, ns, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨z, ns, _, h2, h3, _, h4, _, h5⟩ => by subst h2; exact hk s2 z ns h3 h5 h4)
    (i0 := 0) ⟨x, [], Nat.zero_le _, rfl, .refl _, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), hp, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩)
  rintro m vs s2 hm ⟨z0, ns, -, rfl, z1, zt, z2, z3, n1, n2⟩
  obtain ⟨z, z1, zt, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt k NoW (Col 292058824704 12 B.tys.length) z ∧ z.top = x.top ∧ ColF C s2.dec.mem 292058824704 12 m (fun i => nw (ns.getD i 0)) ∧ z.Wa p (B.tys.length + 1) (B.fsW B.rcs.length) :=
    ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)).ltN (Nat.le_trans hkt z1.top), zt, z2, (z0.le_dec (k := z0.top) (Z := NoW)).wa z3 (Nat.le_refl _)⟩
  have zT : z.Tab pl B := z1.tab hT (fun _ q => q.elim) fun b hb => colT_sta hnt (.inl rfl) hb
  obtain ⟨ty, t1, t2⟩ := (zT.ty m hm).ty
  have etv : (B.tv m).type = B.tys[m].ty := by unfold BlE.tv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]; rfl
  refine wp_ev t1 (z.callR (z.dec.piSort ((z.le_dec (k := 0) (Z := NoW)).den t2)) fun w s3 y y1 yt ye hw => wp_popS (wp_seqM (fun vs s4 => ∃ n : Nat, vs = [nw n, w, nw m, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ s4 = s3 ∧ n < 2 ^ 31 ∧ ∃ c, B.cnt m = .ok (c, n)) ?_ ?_))
  · rcases hw with ⟨rfl, hw⟩ | ⟨n, hw, rfl, hn⟩
    · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      have yW : y.Wa p (B.tys.length + 1) (B.fsW B.rcs.length) := (y1 z.top NoW).wa z3 (Nat.le_refl _)
      refine wp_ev (yW.rd m (by omega)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun v0 => ?_)
      cases hf : (B.rcs.take B.rcs.length).findIdx? (fun q => B.tgt q == m) with
      | none => exact absurd (show posW _ = 0 by rw [hf]; rfl) v0
      | some j =>
        have hj := idx_lt hf
        rw [List.length_take, Nat.min_self] at hj
        have ev : B.fsW B.rcs.length m - 1 = nw j := by unfold BlE.fsW; rw [hf]; exact nw_subI (i := j + 1) (j := 1) (by omega) (by omega)
        have hrc : B.rcOf m = some B.rcs[j] := by
          unfold BlE.rcOf; rw [List.take_length] at hf
          rw [find_idx, hf]; exact List.getElem?_eq_getElem hj
        rw [ev]
        have yT : y.Tab pl B := (y1 z.top NoW).tab zT fun _ q => q.elim
        obtain ⟨-, -, m1, m2, m3, m4, -, -, -⟩ := yT.rc j hj
        have a1 := m1.2; have a2 := m2.2; have a3 := m3.2; have a4 := m4.2
        refine wp_ev m1.1 (wp_ev m2.1 (wp_ev m3.1 (wp_ev m1.1 (wp_ev m2.1 (wp_ev m3.1 (wp_ev m4.1 ?_))))))
        show wp (ite (nw B.rcs[j].np + nw B.rcs[j].nmo + nw B.rcs[j].nmi < nw B.cts.length + nw B.tys.length) _ _) _ _ _
        rw [nwA, nwA, nwA, nwA]
        have erp : B.rcs[j].np + B.rcs[j].nmo + B.rcs[j].nmi = B.rcs[j].rp := rfl
        have emi : B.rcs[j].rp + B.rcs[j].ni = B.rcs[j].mi := rfl
        rw [erp, emi]
        have b1 : B.rcs[j].rp < 2 ^ 32 := by omega
        have b2 : B.rcs[j].mi < 2 ^ 32 := by omega
        refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun c1 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun c2 => wp_popS ?_
        have c1 : ¬ B.rcs[j].rp < B.cts.length + B.tys.length := fun h => c1 ((nw_ltI b1 (by omega)).2 h)
        have c2 : ¬ B.rcs[j].mi < B.rcs[j].rp := fun h => c2 ((nw_ltI b2 b1).2 h)
        have done : (B.rcs[j].rp - (B.cts.length + B.tys.length) = B.np ∨ (B.tys.length < B.rcs.length ∧ B.np + B.rcs.length + B.cts.length ≤ B.rcs[j].rp)) → ∃ n : Nat, [nw B.rcs[j].mi - nw B.rcs[j].rp, 0, nw m, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] =
            [nw n, 0, nw m, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ s3 = s3 ∧ n < 2 ^ 31 ∧ ∃ c, B.cnt m = .ok (c, n) := fun h =>
          ⟨B.rcs[j].mi - B.rcs[j].rp, by rw [nwS (by omega)], rfl, by omega, _, BlE.cnt_rec (by rw [etv]; exact hw) hrc c1 c2 h⟩
        refine wp_seqS ?_
        show wp (ite (nw B.rcs[j].rp - (nw B.cts.length + nw B.tys.length) = nw B.np) _ _) _ _ _
        rw [nwA, nwS (by omega)]
        refine wp_ite (fun c3 => wp_pure (wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (done (.inl (nw_inj (by omega) (by omega) c3))))) fun _ => ?_
        refine wp_ite (fun c4 => ?_) fun _ => wp_pure (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => absurd rfl q)
        show wp (ite (nw B.np + nw B.rcs.length + nw B.cts.length ≤ nw B.rcs[j].rp) _ _) _ _ _
        rw [nwA, nwA]
        refine wp_ite (fun c5 => wp_pure (wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (done (.inr ⟨(nw_ltI (by omega) (by omega)).1 c4, (nw_le' (by omega) b1).1 c5⟩)))) fun _ => wp_pure (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => absurd rfl q)
    · have n31 : n < 2 ^ 31 := by
        have hlt := z.pis_lo rfl _ t2
        have := piSort_le _ hw
        omega
      have ne : nw (n + 1) ≠ 0 := fun q => by
        have hlt := z.pis_lo rfl _ t2
        have := piSort_le _ hw
        have := (nwZ (a := n + 1) (by omega)).1 q; omega
      refine wp_ite (fun q => absurd q ne) fun _ => ?_
      have e1 : nw (n + 1) - 1 = nw n := by rw [show nw (n + 1) = nw n + 1 from BitVec.ofNat_add ..]; exact BitVec.add_sub_cancel _ _
      rw [e1]
      refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun c => wp_pure ?_
      have c : B.np ≤ n := Nat.le_of_not_lt fun h => c ((nw_ltI hn (by omega)).2 h)
      exact ⟨n - B.np, by show [nw n - nw B.np, _, _, _, _, _, _, _] = _; rw [nwS c], rfl, by omega, _, BlE.cnt_len (by rw [etv]; exact hw) c⟩
  · rintro vs s4 ⟨n, rfl, rfl, hn, hc⟩
    obtain ⟨b1, b2, b3⟩ := row_num (T := 292058824704) (i := m) (o := 12) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
    obtain ⟨m', e1, e2, u, u1, u2⟩ := y.wrow (a := rwT m + 12) (nw n) (b2 (by decide)) b3
    have kz : k ≤ z.top := Nat.le_trans hkt z1.top
    refine wp_upd e1 (wp_pure ⟨u, ns ++ [n], hm, by rw [show nw (m + 1) = nw m + 1 from BitVec.ofNat_add ..]; rfl, (z1.trans (y1 z.top _).ltN kz).trans ((u1 k NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact ⟨m, hm, b1⟩) (Nat.le_refl _),
      u2.trans (yt.trans zt), fun i hi => ?_, (u1 u.top NoW).le.wa ((y1 z.top NoW).wa z3 (Nat.le_refl _)) (Nat.le_of_eq u2.symm), by rw [List.length_append, n1]; rfl, fun i hi => ?_⟩)
    · have eg : ∀ i, i < m → (ns ++ [n]).getD i 0 = ns.getD i 0 := fun i hi => by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      by_cases c : i = m
      · subst c
        refine e2.trans (congrArg some ?_)
        show lo32 (nw n) = nw ((ns ++ [n]).getD i 0)
        rw [lo32_of (by rw [nw_toNat (by omega)]; omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), n1, Nat.sub_self]; rfl
      · have b4 := row_num (T := 292058824704) (i := i) (o := 12) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
        have b1 : (rwT m + 12).toNat = _ := b1
        show _ = some (nw ((ns ++ [n]).getD i 0))
        rw [eg i (by omega)]
        refine ((u1 y.top NoW).hw _ (b4.2.1 (by decide)) b4.2.2 fun q => c ?_).trans ((by rw [ye] : _ = _).trans (z2 i (by omega)))
        have := congrArg BitVec.toNat q
        rw [b4.1] at this; omega
    · by_cases c : i = m
      · subst c
        have e : (ns ++ [n]).getD i 0 = n := by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), n1, Nat.sub_self]; rfl
        rw [e]; exact ⟨hc, hn⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact n2 i (by omega)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.BlE.cnt_rec
#print axioms ConPanqueque.Lift.Front.rd_zero
#print axioms ConPanqueque.Lift.Front.rd_tgt
#print axioms ConPanqueque.Lift.Front.rd_cnt
