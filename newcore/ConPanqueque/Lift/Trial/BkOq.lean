import ConPanqueque.Lift.Trial.BkOp
import ConPanqueque.Lift.Trial.BkAdd

/-!
# Trial: a telescope at given values, and closing one

**`Kx.instPis`**: `ix_inst_pis` (`instMax`: `instPisWith` and `targetPiDomsWith`); **`Kx.close`**: `ix_close` (`closeB`:
`closeTelescope`, `closeLams`); **`Kx.dropVars`**, **`Kx.fvTypes`**, **`Kx.apps2`**.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (instMax instMax_not instMax_step instMax_with instMax_doms closeB closeB' closeB_eq closeB'_snoc dropVars_eq)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- An array of nodes as a filled one. -/
theorem Kx.Ts.fil {x : Kx V G g0 s} {p : W} {l : List Expr} (h : x.Ts p l) (h0 : l ≠ []) : x.Fil p l.length (fun _ => True) (fun j => l.getD j (.sort .zero)) := by
  obtain ⟨ws, h1, h2, h3⟩ := h
  have hl : 0 < l.length := List.length_pos_iff.2 h0
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h1 0 (by omega)
  refine ⟨⟨a1, a2, by omega⟩, fun j hj _ => ⟨ws[j]'(by omega), (h1 j (by omega)).2, (x.args_lt _ (h3 j (by omega) hj)).2, ?_⟩⟩
  show x.D _ (l.getD j _)
  rw [← getDE hj]; exact h3 j (by omega) hj

/-- The address `p` is 0 or moves on. -/
def oAd (p : W) (j : Nat) : W := if p = 0 then 0 else ad4 p j

theorem oAd_zero (p : W) : oAd p 0 = p := by unfold oAd; split <;> rename_i h
                                             · exact h.symm
                                             · exact ad4_z p

/-- What `ix_inst_pis` leaves. -/
def InsP (as : List Expr) (T : Expr) (out : W) (w : W) {s' : St σ} (y : Kx V G g0 s') : Prop :=
  (w = 0 ∧ instMax as T = none) ∨ (w ≠ 0 ∧ ∃ ds B, instMax as T = some (ds, B) ∧ ds.length = as.length ∧ y.D w B ∧ (out ≠ 0 → y.Ts out ds))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ix_inst_pis`.** -/
theorem Kx.instPis (x : Kx V G g0 s) {as : List Expr} (hn : as.length < 2 ^ 32) (hcl : ∀ a ∈ as, a.looseBVarsBounded 0 = true) {N args out : W} {T : Expr} (hd : x.D N T) (ha : x.Ts args as) (hb : out = 0 ∨ x.Buf out as.length)
    (hdj : out ≠ 0 → ∀ i j, i < as.length → j < as.length → ad4 args i ≠ ad4 out j) {k : Nat} (hk : out = 0 ∨ k ≤ out.toNat / 8 * 8) (hkt : k ≤ x.top) :
    wp (Nm.l_ix_inst_pis C (nw as.length) N args out) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ InsP as T out w y) X s := by
  generalize hln : as.length = n at *
  dsimp only [Nm.l_ix_inst_pis, Nm.s_ix_inst_pis]
  have hoa : ∀ {j}, out ≠ 0 → j < n → (ad4 out j).toNat = out.toNat + 4 * j := fun h0 hj => ad4_toNat (by have := (hb.resolve_left h0).2.2; have := x.th; omega)
  have ho0 : ∀ {j}, out ≠ 0 → j < n → ad4 out j ≠ 0 := fun h0 hj q => by have := congrArg BitVec.toNat q; rw [hoa h0 hj, show (0 : W).toNat = 0 from rfl] at this; have := (hb.resolve_left h0).2.1; omega
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (dn n' : Nat) (t : W) (T' : Expr) (pre : List Expr), vs = [nw n', t, ad4 args dn, oAd out dn] ∧ x.Le k NoW y ∧ y.D t T' ∧ dn + n' = n ∧ (n = 0 ∨ dn < n) ∧ pre.length = dn ∧
      instMax as T = (instMax (as.drop dn) T').map (fun r => (pre ++ r.1, r.2)) ∧ (out ≠ 0 → y.Fil out n (fun j => j < dn) (fun j => pre.getD j (.sort .zero))) ∧ (as ≠ [] → y.Fil args n (fun _ => True) (fun j => as.getD j (.sort .zero)))) ?_
    ⟨x, 0, n, N, T, [], by rw [ad4_z, oAd_zero], .refl _, hd, Nat.zero_add _, by omega, rfl, by rw [List.drop_zero]; cases instMax as T <;> rfl, fun h0 => .start (hb.resolve_left h0) fun j _ => Nat.not_lt_zero j, fun h => hln ▸ ha.fil h⟩))
  rintro vs s2 ⟨y, dn, n', t, T', pre, rfl, y1, y2, y3, yn, y4, y5, y6, y7⟩
  refine ⟨_, rfl, fun z => absurd z (by decide), fun _ => ?_⟩
  refine wp_ite (fun e => wp_pure ?_) fun e => ?_
  · obtain rfl : n' = 0 := (nwZ (by omega)).1 e
    obtain rfl : n = 0 := by omega
    obtain rfl : as = [] := List.length_eq_zero_iff.1 hln
    obtain rfl : dn = 0 := by omega
    have yd : y.Le y.top NoW y.dec := y.le_dec
    refine ⟨y.dec, y1.trans yd (Nat.le_trans hkt y1.top), .inr ⟨y.ne0 y2, pre, T', by rw [y5]; show some (pre ++ [], T') = _; rw [List.append_nil], y4, yd.den y2, fun h0 => ?_⟩⟩
    obtain rfl : pre = [] := List.length_eq_zero_iff.1 y4
    exact .nil
  have hn0 : n' ≠ 0 := fun q => e ((nwZ (by omega)).2 q)
  have has : as ≠ [] := fun q => by rw [q] at hln; have : 0 = n := hln; omega
  have y7 := y7 has
  refine wp_call ((y.dec.dec.room (n := n') (by omega)).imp (fun rv s3 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have u2 : rv.toNat = y.top := u2
  have yu : y.Le y.top NoW u := (y.le_dec.trans y.dec.le_dec (Nat.le_refl _)).trans u1 (Nat.le_refl y.top)
  have hyt := y.t8; have hyl := y.tl; have hyu := yu.top
  have hky : k ≤ y.top := Nat.le_trans hkt y1.top
  have xth := x.th; have yth := y.th; have uth := u.th
  have rth : rv.toNat + 4 * n' ≤ 287762808832 := by have := u3.2.2; omega
  have ar : ∀ {m}, m < n' → (ad4 rv m).toNat = rv.toNat + 4 * m := fun hm => ad4_toNat (by omega)
  have aa1 := y7.1.1; have aa2 := y7.1.2.1; have aa3 := y7.1.2.2
  have aa : ∀ {m}, m < n → (ad4 args m).toNat = args.toNat + 4 * m := fun hm => ad4_toNat (by omega)
  have dra : ∀ {m m'}, m < n' → m' < n → ad4 args m' ≠ ad4 rv m := fun hm hm' q => by have := congrArg BitVec.toNat q; rw [ar hm, aa hm'] at this; omega
  have dro : ∀ {m m'}, out ≠ 0 → m < n' → m' < n → ad4 out m' ≠ ad4 rv m := fun h0 hm hm' q => by have := congrArg BitVec.toNat q; rw [ar hm, hoa h0 hm'] at this; have := (hb.resolve_left h0).2.2; have := y1.top; omega
  -- the state in a pass
  let I : List W → St σ → Prop := fun vs s4 => ∃ (v : Kx V G g0 s4) (j : Nat) (tj : W) (Tj : Expr) (ds : List Expr), vs = [tj, nw j, rv, nw n', t, ad4 args dn, oAd out dn] ∧ x.Le k NoW v ∧ v.D tj Tj ∧ (j = 0 → Tj = T') ∧ j ≤ n' ∧ ds.length = j ∧
    instMax (as.drop dn) T' = (instMax (as.drop (dn + j)) (Tj.instantiateLift ((as.drop dn).take j).reverse)).map (fun r => (ds ++ r.1, r.2)) ∧
    (out ≠ 0 → v.Fil out n (fun m => m < dn + j) (fun m => (pre ++ ds).getD m (.sort .zero))) ∧ v.Fil args n (fun _ => True) (fun j => as.getD j (.sort .zero)) ∧
    v.Fil rv n' (fun m => n' - j ≤ m) (fun m => ((as.drop dn).take j).reverse.getD (m - (n' - j)) (.sort .zero))
  have lws : ∀ {j}, j ≤ n' → ((as.drop dn).take j).reverse.length = j := fun hj => by rw [List.length_reverse, List.length_take, List.length_drop, hln]; omega
  refine wp_popS (wp_seqM (fun vs s4 => ∃ (v : Kx V G g0 s4) (j : Nat) (tj : W) (Tj : Expr) (ds : List Expr), vs = [tj, nw j, rv, nw n', t, ad4 args dn, oAd out dn] ∧ x.Le k NoW v ∧ v.D tj Tj ∧ (j = 0 → Tj = T') ∧ j ≤ n' ∧ ds.length = j ∧ (j < n' → ∀ d b, Tj ≠ .forallE d b) ∧
    instMax (as.drop dn) T' = (instMax (as.drop (dn + j)) (Tj.instantiateLift ((as.drop dn).take j).reverse)).map (fun r => (ds ++ r.1, r.2)) ∧
    (out ≠ 0 → v.Fil out n (fun m => m < dn + j) (fun m => (pre ++ ds).getD m (.sort .zero))) ∧ v.Fil args n (fun _ => True) (fun j => as.getD j (.sort .zero)) ∧
    v.Fil rv n' (fun m => n' - j ≤ m) (fun m => ((as.drop dn).take j).reverse.getD (m - (n' - j)) (.sort .zero))) ?_ ?_)
  · refine wp_while I ?_ ⟨u, 0, t, T', [], rfl, y1.trans yu hky, yu.den y2, fun _ => rfl, Nat.zero_le _, rfl, by
        rw [List.take_zero, List.reverse_nil, Expr.instantiateLift_nil]; show _ = (instMax (as.drop dn) T').map _; cases instMax (as.drop dn) T' <;> rfl,
      fun h0 => by rw [List.append_nil]; exact (y6 h0).move yu (Nat.le_refl _), y7.move yu (Nat.le_refl _), .start u3 fun j hj => by omega⟩
    rintro vs s4 ⟨v, j, tj, Tj, ds, rfl, v1, v3, vz, v4, v5, v6, v7, va, v8⟩
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · have hge : ¬ j < n' := fun h => if1.1 z ((nw_ltI (by omega) (by omega)).2 h)
      exact ⟨v, j, tj, Tj, ds, rfl, v1, v3, vz, v4, v5, fun h => absurd h hge, v6, v7, va, v8⟩
    have hlt : j < n' := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have vd : ∀ {k'}, v.Le k' NoW v.dec := v.le_dec
    have hkv : k ≤ v.top := Nat.le_trans hkt v1.top
    obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := v.vPi v3
    refine wp_ev (a := tg) l1 (wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => wp_pure ?_))
    · rcases hv with ⟨q, -⟩ | ⟨-, hv⟩
      · exact absurd q e
      · exact ⟨v.dec, j, tj, Tj, ds, rfl, v1.trans vd hkv, (vd (k' := 0)).den v3, vz, v4, v5, fun _ => hv, v6, fun h0 => (v7 h0).move vd (Nat.le_refl _), va.move vd (Nat.le_refl _), v8.move vd (Nat.le_refl _)⟩
    rcases hv with ⟨-, A, B, rfl, d1, d2, -⟩ | ⟨q, -⟩
    rotate_left
    · exact absurd q e
    show wp _ _ _ _
    nrm
    -- the value of this binder
    have hja : dn + j < as.length := by omega
    have hdr : as.drop (dn + j) = as[dn + j] :: as.drop (dn + j + 1) := List.drop_eq_getElem_cons hja
    have htk : (as.drop dn).take (j + 1) = (as.drop dn).take j ++ [as[dn + j]] := by
      rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hja]; rfl
    have hrw : ((as.drop dn).take (j + 1)).reverse = as[dn + j] :: ((as.drop dn).take j).reverse := by rw [htk, List.reverse_append]; rfl
    -- what follows the store of the domain
    have rest : ∀ {s6 : St σ} (z : Kx V G g0 s6) (dd : Expr), v.Le k NoW z → dd = A.instantiateLift ((as.drop dn).take j).reverse → (out ≠ 0 → z.Fil out n (fun m => m < dn + (j + 1)) (fun m => (pre ++ (ds ++ [dd])).getD m (.sort .zero))) →
        z.Fil args n (fun _ => True) (fun j => as.getD j (.sort .zero)) → z.Fil rv n' (fun m => n' - j ≤ m) (fun m => ((as.drop dn).take j).reverse.getD (m - (n' - j)) (.sort .zero)) →
        wp (PM.ev (fun x_1 => ld32 C x_1.mem (ad4 args dn + nw j <<< (2 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (rv + (nw n' - 1 - nw j) <<< (2 : Nat)) v)
          (PM.ev (fun x_1 => ld32 C x_1.mem (tj <<< (4 : Nat) + 4)) fun v => PM.pure (SR.norm [v, nw j + 1, rv, nw n', t, ad4 args dn, oAd out dn]))) (loopQ I (normQ fun vs s4 => ∃ (v : Kx V G g0 s4) (j : Nat) (tj : W) (Tj : Expr) (ds : List Expr), vs = [tj, nw j, rv, nw n', t, ad4 args dn, oAd out dn] ∧ x.Le k NoW v ∧ v.D tj Tj ∧ (j = 0 → Tj = T') ∧ j ≤ n' ∧ ds.length = j ∧ (j < n' → ∀ d b, Tj ≠ .forallE d b) ∧
    instMax (as.drop dn) T' = (instMax (as.drop (dn + j)) (Tj.instantiateLift ((as.drop dn).take j).reverse)).map (fun r => (ds ++ r.1, r.2)) ∧
    (out ≠ 0 → v.Fil out n (fun m => m < dn + j) (fun m => (pre ++ ds).getD m (.sort .zero))) ∧ v.Fil args n (fun _ => True) (fun j => as.getD j (.sort .zero)) ∧
    v.Fil rv n' (fun m => n' - j ≤ m) (fun m => ((as.drop dn).take j).reverse.getD (m - (n' - j)) (.sort .zero)))) X s6 := by
      intro s6 z dd hz hdd z1 z2 z3
      obtain ⟨w, w1, -, w3⟩ := z2.2 (dn + j) (by omega) trivial
      have w3 : z.D w (as.getD (dn + j) (.sort .zero)) := w3
      rw [← getDE hja] at w3
      have f2 : z.Fil rv n' (fun m => n' - j ≤ m) (fun m => ((as.drop dn).take (j + 1)).reverse.getD (m - (n' - (j + 1))) (.sort .zero)) := z3.re fun m _ hm => ⟨hm, by
        show List.getD _ (m - (n' - (j + 1))) _ = _
        rw [hrw, show m - (n' - (j + 1)) = (m - (n' - j)) + 1 by omega]; rfl⟩
      obtain ⟨m2, p2, q2, c5, c6, c7, c8⟩ := f2.put (j := n' - (j + 1)) (by omega) (w := w) (by
        show z.D w (List.getD _ (n' - (j + 1) - (n' - (j + 1))) _)
        rw [hrw, Nat.sub_self]; exact w3) (Z := NoW)
      have en : nw n' - 1 - nw j = nw (n' - (j + 1)) := by
        rw [show nw n' - 1 = nw (n' - 1) from nwS (a := n') (b := 1) (by omega), nwS (by omega), show n' - 1 - j = n' - (j + 1) by omega]
      refine wp_ev (a := w) (by show ld32 C s6.mem (ad4 (ad4 args dn) j) = _; rw [ad4_ad4 args (by omega) (by omega) (by omega)]; exact w1) (wp_upd (m := m2) (by rw [en]; exact p2) ?_)
      have vc5 : v.Le k NoW c5 := hz.trans (c6.mono (by omega) fun _ h => h) (Nat.le_refl _)
      obtain ⟨tg', a', b', -, -, l3', hv'⟩ := c5.vPi (vc5.den v3)
      rcases hv' with ⟨-, A', B', e3, -, d2', -⟩ | ⟨-, hv'⟩
      rotate_left
      · exact absurd rfl (hv' _ _)
      injection e3 with e3 e4; subst e3 e4
      refine wp_ev (a := b') l3' (wp_pure ⟨c5, j + 1, b', B, ds ++ [dd], ?_, v1.trans vc5 (Nat.le_refl _), d2', fun h => absurd h (Nat.succ_ne_zero _), hlt, by rw [List.length_append, v5]; rfl, ?_, fun h0 => ?_, ?_, ?_⟩)
      · show [b', nw j + nw 1, _, _, _, _, _] = _
        rw [nwA]
      · rw [v6, hdr, instMax_step (hcl _ (List.getElem_mem hja)), hrw, hdd]
        show Option.map _ (Option.map _ (instMax (as.drop (dn + j + 1)) _)) = Option.map _ (instMax (as.drop (dn + (j + 1))) _)
        rw [show dn + (j + 1) = dn + j + 1 from rfl, Option.map_map]
        refine congrArg (fun f => Option.map f _) (funext fun r => ?_)
        show (ds ++ (_ :: r.1), r.2) = ((ds ++ [_]) ++ r.1, r.2)
        rw [List.append_assoc]; rfl
      · exact (z1 h0).keep c6 fun m hm => q2 _ (by rw [hoa h0 hm]; have := (hb.resolve_left h0).1; omega) (dro h0 (by omega) hm)
      · exact z2.keep c6 fun m hm => q2 _ (by rw [aa hm]; omega) (dra (by omega) hm)
      · exact c8.re fun m _ hm => ⟨by omega, rfl⟩
    refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => ?_)
    · have h0 : out = 0 := Classical.byContradiction fun h0 => by
        have q : oAd out dn = 0 := q
        unfold oAd at q; rw [ite_eq_right h0] at q; exact ho0 h0 (by omega) q
      show wp _ _ _ _
      nrm
      exact rest v.dec _ vd rfl (fun h => absurd h0 h) (va.move vd (Nat.le_refl _)) (v8.move vd (Nat.le_refl _))
    · have h0 : out ≠ 0 := fun h0 => q (by show oAd out dn = 0; unfold oAd; rw [ite_eq_left h0])
      have eo : oAd out dn = ad4 out dn := by unfold oAd; rw [ite_eq_right h0]
      refine wp_ev (a := a) l2 ?_
      rw [Fd_xo_instl G.hctx, nwS v4]
      have hrv : v.dec.Ts (ad4 rv (n' - j)) ((as.drop dn).take j).reverse := (vd.ts (v8.part (by omega) (by rw [lws v4]; omega) (fun m hm => by omega) fun m hm => by rw [show n' - j + m - (n' - j) = m by omega]; exact getDE hm) (Nat.le_refl v.top))
      have key := v.dec.dec.instl ((v.dec.le_dec (k := 0) (Z := NoW)).den ((vd (k' := 0)).den d1)) ((v.dec.le_dec (Z := NoW)).ts hrv (Nat.le_refl _)) (by rw [lws v4]; omega)
      rw [lws v4] at key
      refine v.dec.call key fun ty s5 z1 z2 z3 => ?_
      have v1z : v.Le v.top NoW z1 := vd.trans z2 (Nat.le_refl _)
      have hoL : (pre ++ ds).length = dn + j := by rw [List.length_append, y4, v5]
      have f1 := ((v7 h0).move v1z (Nat.le_refl _)).re (S' := fun m => m < dn + j) (f' := fun m => (pre ++ (ds ++ [A.instantiateLift ((as.drop dn).take j).reverse])).getD m (.sort .zero)) fun m _ hm => ⟨hm, by
        show (pre ++ (ds ++ _)).getD m _ = _
        rw [← List.append_assoc, getD_snoc, ite_eq_left (by rw [hoL]; exact hm)]⟩
      obtain ⟨m1, p1, q1, c1, c2, c3, c4⟩ := f1.put (j := dn + j) (by omega) (w := ty) (by
        show z1.D ty ((pre ++ (ds ++ _)).getD (dn + j) _)
        rw [← List.append_assoc, getD_snoc, ite_eq_right (by rw [hoL]; exact Nat.lt_irrefl _), ite_eq_left hoL.symm]; exact z3) (Z := NoW)
      refine wp_upd (m := m1) (by show ConPanqueque.Lift.st32 C s5.mem (oAd out dn + nw j <<< (2 : Nat)) ty = _; rw [eo]; show ConPanqueque.Lift.st32 C s5.mem (ad4 (ad4 out dn) j) ty = _; rw [ad4_ad4 out (by omega) (by omega) (by omega)]; exact p1) (wp_pure ?_)
      show wp _ _ _ _
      nrm
      refine rest c1 _ ((v1z.mono hkv fun _ h => h).trans (c2.mono (hk.resolve_left h0) fun _ h => h) (Nat.le_refl _)) rfl (fun _ => c4.re fun m _ hm => ⟨by omega, rfl⟩) ?_ ?_
      · exact (va.move v1z (Nat.le_refl _)).keep c2 fun m hm => q1 _ (by rw [aa hm]; omega) (hdj h0 _ _ hm (by omega))
      · exact (v8.move v1z (Nat.le_refl _)).keep c2 fun m hm => q1 _ (by rw [ar hm]; omega) fun q => dro h0 hm (by omega) q.symm
  · -- after the pass
    rintro vs s4 ⟨v, j, tj, Tj, ds, rfl, v1, v3, vz, v4, v5, v0, v6, v7, va, v8⟩
    have hkv : k ≤ v.top := Nat.le_trans hkt v1.top
    refine wp_ite (fun e => wp_pure ?_) fun e => ?_
    · obtain rfl : j = 0 := (nwZ (by omega)).1 e
      obtain rfl := vz rfl
      refine ⟨v, v1, .inl ⟨rfl, ?_⟩⟩
      rw [y5, List.drop_eq_getElem_cons (by omega), instMax_not (v0 (by omega))]; rfl
    have hj0 : j ≠ 0 := fun q => e (by rw [q]; rfl)
    have hrv : v.Ts (ad4 rv (n' - j)) ((as.drop dn).take j).reverse := v8.part (by omega) (by rw [lws v4]; omega) (fun m hm => by omega) fun m hm => by rw [show n' - j + m - (n' - j) = m by omega]; exact getDE hm
    show wp _ _ _ _
    nrm
    rw [Fd_xo_instl G.hctx, nwS v4]
    refine wp_seqS ?_
    have key := v.dec.instl ((v.le_dec (k := 0) (Z := NoW)).den v3) ((v.le_dec (Z := NoW)).ts hrv (Nat.le_refl _)) (by rw [lws v4]; omega)
    rw [lws v4] at key
    refine v.call key fun ty s5 z1 z2 z3 => wp_pure ?_
    show wp _ _ _ _
    nrm
    have tot : instMax as T = (instMax (as.drop (dn + j)) (Tj.instantiateLift ((as.drop dn).take j).reverse)).map (fun r => ((pre ++ ds) ++ r.1, r.2)) := by
      rw [y5, v6, Option.map_map]
      refine congrArg (fun f => Option.map f _) (funext fun r => ?_)
      show (pre ++ (ds ++ r.1), r.2) = _
      rw [List.append_assoc]
    have hoL : (pre ++ ds).length = dn + j := by rw [List.length_append, y4, v5]
    refine wp_ite (fun e2 => wp_pure ?_) fun e2 => ?_
    · obtain rfl : j = n' := nwInj (by omega) (by omega) e2
      refine ⟨z1, v1.trans z2 hkv, .inr ⟨z1.ne0 z3, pre ++ ds, _, ?_, by rw [hoL, hln]; exact y3, z3, fun h0 => ?_⟩⟩
      · rw [tot, List.drop_eq_nil_of_le (by omega)]
        show some ((pre ++ ds) ++ [], _) = _
        rw [List.append_nil]
      · exact ((v7 h0).move z2 (Nat.le_refl _)).ts (by rw [hoL]; omega) (fun m hm => by rw [hoL] at hm; exact hm) fun m hm => getDE hm
    have hne : j ≠ n' := fun q => e2 (by rw [q])
    have last : ∀ vs, vs = [nw (n' - j), ty, ad4 args (dn + j), oAd out (dn + j)] → ∃ (y : Kx V G g0 s5) (dn n' : Nat) (t : W) (T' : Expr) (pre : List Expr), vs = [nw n', t, ad4 args dn, oAd out dn] ∧ x.Le k NoW y ∧ y.D t T' ∧ dn + n' = n ∧ (n = 0 ∨ dn < n) ∧ pre.length = dn ∧
        instMax as T = (instMax (as.drop dn) T').map (fun r => (pre ++ r.1, r.2)) ∧ (out ≠ 0 → y.Fil out n (fun j => j < dn) (fun j => pre.getD j (.sort .zero))) ∧ (as ≠ [] → y.Fil args n (fun _ => True) (fun j => as.getD j (.sort .zero))) := fun vs hvs =>
      ⟨z1, dn + j, n' - j, ty, _, pre ++ ds, hvs, v1.trans z2 hkv, z3, by omega, by omega, hoL, tot, fun h0 => (v7 h0).move z2 (Nat.le_refl _), fun _ => va.move z2 (Nat.le_refl _)⟩
    have ea : ad4 args dn + nw j <<< (2 : Nat) = ad4 args (dn + j) := ad4_ad4 args (by omega) (by omega) (by omega)
    refine wp_ite (fun q => wp_pure (last _ ?_)) fun q => wp_pure (last _ ?_)
    · have h0 : out = 0 := Classical.byContradiction fun h0 => by
        have q : oAd out dn = 0 := q
        unfold oAd at q; rw [ite_eq_right h0] at q; exact ho0 h0 (by omega) q
      show [nw n' - nw j, ty, ad4 args dn + nw j <<< (2 : Nat), oAd out dn] = _
      rw [nwS v4, ea]; unfold oAd; rw [ite_eq_left h0, ite_eq_left h0]
    · have h0 : out ≠ 0 := fun h0 => q (by show oAd out dn = 0; unfold oAd; rw [ite_eq_left h0])
      show [nw n' - nw j, ty, ad4 args dn + nw j <<< (2 : Nat), oAd out dn + nw j <<< (2 : Nat)] = _
      rw [nwS v4, ea]; unfold oAd; rw [ite_eq_right h0, ite_eq_right h0]
      rw [show ad4 out dn + nw j <<< (2 : Nat) = ad4 out (dn + j) from ad4_ad4 out (by omega) (by omega) (by omega)]

/-! ### Closing -/

theorem Fd_xo_absr' (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 97, 98, 115, 114]) [a, b, c, d] = Nm.l_xo_absr C a b c d := by unfold Fd; rw [Nm.F_xo_absr hctx]; rfl

/-- The constructor of a binder node. -/
def mkB (lam : Bool) : Expr → Expr → Expr := if lam then .lam else .forallE

theorem Kx.bnd (x : Kx V G g0 s) (lam : Bool) {a b : W} {F E : Expr} (h1 : x.D a F) (h2 : x.D b E) : wp (Nm.l_nd_mk C (if lam then 5 else 6) a b 0) (x.Ret NoW (IsN (mkB lam F E))) X s := by
  cases lam
  · exact x.pi h1 h2
  · exact x.lam h1 h2

theorem closeB'_app (mk : Expr → Expr → Expr) (i : Nat) (r : Expr) : ∀ (as bs : List Expr) (m : Nat), closeB' mk i (as ++ bs) m r = closeB' mk i as m (closeB' mk i bs (m + as.length) r)
  | [], _, _ => rfl
  | a :: as, bs, m => by rw [List.cons_append, closeB', closeB'_app mk i r as bs (m + 1), closeB', List.length_cons, show m + 1 + as.length = m + (as.length + 1) by omega]

theorem take_snoc {l : List Expr} {j : Nat} (h : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`ix_close`**: the first domains `ps` are given closed at `cp`, the others `ds` as they are at `dp`. -/
theorem Kx.close (x : Kx V G g0 s) (lam : Bool) {ps ds : List Expr} (hl : ps.length + ds.length < 2 ^ 30) {cp dp N : W} {body : Expr} (hN : x.D N body) {cl : List Expr} (h1 : x.Ts cp cl) (hcl : cl = ps.mapIdx fun j d => d.abstractRange 0 j) (h2 : x.Ts dp ds) :
    wp (Nm.l_ix_close C (if lam then 5 else 6) cp (nw ps.length) dp (nw ds.length) N) (x.Ret NoW (IsN (closeB (mkB lam) 0 (ps ++ ds) 0 body))) X s := by
  have hcn : cl.length = ps.length := by rw [hcl, List.length_mapIdx]
  dsimp only [Nm.l_ix_close, Nm.s_ix_close]
  rw [Fd_xo_absr' G.hctx, nwA]
  refine wp_retS (x.call (x.dec.absr (d := 0) (c := nw 0) (by omega) ((x.le_dec (k := 0) (Z := NoW)).den hN)) fun r s1 y y1 y2 => ?_)
  refine wp_popS (wp_seqM (fun vs s2 => ∃ (z : Kx V G g0 s2) (a b : W) (r : W) (E : Expr), vs = [a, r, (if lam then 5 else 6), cp, nw ps.length, dp, nw ds.length, b] ∧ x.Le x.top NoW z ∧ z.D r E ∧ closeB (mkB lam) 0 (ps ++ ds) 0 body = closeB' (mkB lam) 0 ps 0 E) ?_ ?_)
  · refine wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (j : Nat) (r : W) (E : Expr), vs = [nw j, r, (if lam then 5 else 6), cp, nw ps.length, dp, nw ds.length, N] ∧ x.Le x.top NoW z ∧ j ≤ ds.length ∧ z.D r E ∧ closeB (mkB lam) 0 (ps ++ ds) 0 body = closeB' (mkB lam) 0 (ps ++ ds.take j) 0 E) ?_
      ⟨y, ds.length, r, _, rfl, y1, Nat.le_refl _, y2, by rw [List.take_length, closeB_eq, Nat.zero_add, List.length_append]; rfl⟩
    rintro vs s2 ⟨z, j, r, E, rfl, z1, z2, z3, z4⟩
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · obtain rfl : j = 0 := (nwZ (by omega)).1 e
      exact ⟨z, _, _, r, E, rfl, z1, z3, by rw [z4, List.take_zero, List.append_nil]⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun q => e (by show nw j = 0; rw [q]; rfl)
                                                     omega⟩
      have ej : nw (j + 1) - 1 = nw j := nwS (a := j + 1) (b := 1) (by omega)
      show wp _ _ _ _
      nrm
      obtain ⟨d, k1, k2⟩ := ((z1.trans z.le_dec z1.top).ts h2 (Nat.le_refl _)).ld (j := j) (by omega)
      rw [ej]
      refine wp_ev (a := d) k1 ?_
      rw [Fd_xo_absr' G.hctx, nwA]
      refine z.dec.call (z.dec.dec.absr (d := 0) (c := nw 0) (by omega) ((z.dec.le_dec (k := 0) (Z := NoW)).den k2)) fun w s3 u u1 u2 => ?_
      have zu : z.Le z.top NoW u := z.le_dec.trans u1 (Nat.le_refl _)
      rw [Fd_ndmk G.hctx]
      refine wp_popS (u.call (u.dec.bnd lam ((u.le_dec (k := 0) (Z := NoW)).den u2) ((u.le_dec (k := 0) (Z := NoW)).den (zu.den z3))) fun r' s4 v v1 v2 => wp_pure ⟨v, j, r', _, rfl, z1.trans (zu.trans v1 zu.top) z1.top, by omega, v2, ?_⟩)
      rw [z4, take_snoc (by omega), ← List.append_assoc, closeB'_snoc, List.length_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add]
      rfl
  · rintro vs s2 ⟨z, a, b, r, E, rfl, z1, z3, z4⟩
    refine wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (j : Nat) (r : W) (E : Expr), vs = [nw j, r, (if lam then 5 else 6), cp, nw ps.length, dp, nw ds.length, b] ∧ x.Le x.top NoW z ∧ j ≤ ps.length ∧ z.D r E ∧ closeB (mkB lam) 0 (ps ++ ds) 0 body = closeB' (mkB lam) 0 (ps.take j) 0 E) ?_
      ⟨z, ps.length, r, E, rfl, z1, Nat.le_refl _, z3, by rw [List.take_length]; exact z4⟩)
    rintro vs s2 ⟨z, j, r, E, rfl, z1, z2, z3, z4⟩
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · obtain rfl : j = 0 := (nwZ (by omega)).1 e
      refine wp_pure ⟨z, z1, ?_⟩
      show z.D r _
      rw [z4, List.take_zero]; exact z3
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun q => e (by show nw j = 0; rw [q]; rfl)
                                                     omega⟩
      have ej : nw (j + 1) - 1 = nw j := nwS (a := j + 1) (b := 1) (by omega)
      show wp _ _ _ _
      nrm
      obtain ⟨d, k1, k2⟩ := ((z1.trans z.le_dec z1.top).ts h1 (Nat.le_refl _)).ld (j := j) (by omega)
      rw [ej]
      refine wp_ev (a := d) k1 ?_
      rw [Fd_ndmk G.hctx]
      refine z.dec.call (z.dec.dec.bnd lam ((z.dec.le_dec (k := 0) (Z := NoW)).den k2) ((z.dec.le_dec (k := 0) (Z := NoW)).den ((z.le_dec (k := 0) (Z := NoW)).den z3))) fun r' s4 v v1 v2 => wp_pure ⟨v, j, r', _, rfl, z1.trans (z.le_dec.trans v1 (Nat.le_refl z.top)) z1.top, by omega, v2, ?_⟩
      have e1 : cl[j]'(by omega) = (ps[j]'(by omega)).abstractRange 0 j := by subst hcl; exact List.getElem_mapIdx
      rw [z4, take_snoc (by omega), closeB'_snoc, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add, e1]

/-! ### Small ones -/

/-- **`ix_drop_vars`**. -/
theorem Kx.dropVars (x : Kx V G g0 s) (hS : x.S0) {n : Nat} (hn : n < 2 ^ 32) {N : W} {t : Expr} (hN : x.D N t) : wp (Nm.l_ix_drop_vars C N (nw n)) (x.Ret NoW (IsN (t.dropVars n))) X s := by
  dsimp only [Nm.l_ix_drop_vars, Nm.s_ix_drop_vars]
  refine wp_ite (fun e => wp_pure ⟨x, .refl _, ?_⟩) fun e => ?_
  · obtain rfl := (nwZ hn).1 e
    exact hN
  obtain ⟨-, rg, -, r2, -, -, hb⟩ := (x.via (Z := NoW) (one_mem hN)).inf (.head _)
  refine wp_ev r2 (wp_ite (fun k0 => wp_pure ⟨x, .refl _, ?_⟩) fun _ => wp_retS ?_)
  · show x.D _ (Expr.dropVars _ _)
    have hb : t.bvarBound ≤ 0 := by
      rcases hb with q | q <;> rw [k0] at q
      · exact absurd q (by decide)
      · exact q
    rw [dropVars_eq, Expr.instantiateLift_of_bvarBound_le _ _ _ hb]
    exact hN
  refine wp_call ((x.dec.room hn).imp (fun p s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y2 : p.toNat = x.top := y2
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have h8 := x.t8
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat), vs = [nw i, p, N, nw n] ∧ i ≤ n ∧ x.Le x.top NoW z ∧ z.Fil p n (fun j => j < i) (fun _ => .sort .zero)) ?_ ⟨y, 0, rfl, Nat.zero_le _, xy, .start y3 fun j _ => Nat.not_lt_zero j⟩))
  rintro vs s2 ⟨z, i, rfl, hi, z1, z2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < n := fun h => if1.1 q ((nw_ltI (by omega) hn).2 h)
    have ha : z.Ts p (List.replicate n (.sort .zero)) := z2.ts (by rw [List.length_replicate]; exact Nat.le_refl _) (fun j hj => by rw [List.length_replicate] at hj; omega) fun j hj => List.getElem_replicate _
    show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108]) [N, p, nw n]) _ _) _ _ _
    rw [Fd_xo_instl G.hctx]
    have key := z.dec.instl ((z.le_dec (k := 0) (Z := NoW)).den (z1.den hN)) ((z.le_dec (Z := NoW)).ts ha (Nat.le_refl _)) (by rw [List.length_replicate]; exact hn)
    rw [List.length_replicate, ← dropVars_eq] at key
    exact z.call key fun w s3 u u1 u2 => wp_pure ⟨u, z1.trans u1 z1.top, u2⟩
  · have hlt : i < n := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) hn).1 h'))
    have zd : z.Le z.top NoW z.dec := z.le_dec
    have hS2 : z.dec.S0 := (z1.trans zd z1.top).s0 (fun x => x) hS
    obtain ⟨m1, p1, -, c1, c2, c3, c4⟩ := (z2.move zd (Nat.le_refl _)).put hlt (w := s2.mem 68719478616) hS2 (Z := NoW)
    refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_upd (m := m1) p1 (wp_pure ⟨c1, i + 1, ?_, hlt, (z1.trans zd z1.top).trans (c2.mono (by omega) fun _ h => h) (Nat.le_refl _), c4.re fun m _ hm => ⟨by omega, rfl⟩⟩))
    show [nw i + nw 1, _, _, _] = _
    rw [nwA]

/-- **`ix_fv_types`**: the types of an array of variables. -/
theorem Kx.fvTypes (x : Kx V G g0 s) {p : W} {ds : List (Nat × Expr)} (hp : x.Ts p (ds.map fun d => .fvar d.1 d.2)) (hn : ds.length < 2 ^ 32) :
    wp (Nm.l_ix_fv_types C p (nw ds.length)) (x.Ret NoW fun a _ y => y.Ts a (ds.map (·.2))) X s := by
  dsimp only [Nm.l_ix_fv_types, Nm.s_ix_fv_types]
  refine wp_retS (wp_call ((x.dec.room hn).imp (fun a s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have y2 : a.toNat = x.top := y2
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have h8 := x.t8
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat), vs = [nw i, a, p, nw ds.length] ∧ i ≤ ds.length ∧ x.Le x.top NoW z ∧ z.Fil a ds.length (fun j => j < i) (fun j => (ds.map (·.2)).getD j (.sort .zero))) ?_ ⟨y, 0, rfl, Nat.zero_le _, xy, .start y3 fun j _ => Nat.not_lt_zero j⟩))
  rintro vs s2 ⟨z, i, rfl, hi, z1, z2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < ds.length := fun h => if1.1 q ((nw_ltI (by omega) hn).2 h)
    exact wp_pure ⟨z, z1, z2.ts (by rw [List.length_map]; exact Nat.le_refl _) (fun j hj => by rw [List.length_map] at hj; omega) fun j hj => getDE hj⟩
  · have hlt : i < ds.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) hn).1 h'))
    have zd : z.Le z.top NoW z.dec := z.le_dec
    obtain ⟨u, u1, u2⟩ := ((z1.trans zd z1.top).ts hp (Nat.le_refl _)).ld (j := i) (by rw [List.length_map]; exact hlt)
    rw [List.getElem_map] at u2
    obtain ⟨b, b1, -, b3⟩ := u2.fv
    obtain ⟨m1, p1, -, c1, c2, c3, c4⟩ := (z2.move zd (Nat.le_refl _)).put hlt (w := b) (by
      show z.dec.D b (List.getD _ i _)
      rw [← getDE (by rw [List.length_map]; exact hlt), List.getElem_map]; exact b3) (Z := NoW)
    refine wp_ev (a := u) u1 (wp_ev (a := b) b1 (wp_upd (m := m1) p1 (wp_pure ⟨c1, i + 1, ?_, hlt, (z1.trans zd z1.top).trans (c2.mono (by omega) fun _ h => h) (Nat.le_refl _), c4.re fun m _ hm => ⟨by omega, rfl⟩⟩)))
    show [nw i + nw 1, _, _, _] = _
    rw [nwA]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.instPis
#print axioms ConPanqueque.Lift.Front.Kx.close
#print axioms ConPanqueque.Lift.Front.Kx.dropVars
#print axioms ConPanqueque.Lift.Front.Kx.fvTypes
