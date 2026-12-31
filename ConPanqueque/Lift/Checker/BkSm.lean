import ConPanqueque.Lift.Checker.GtSh
import ConPanqueque.Lift.Checker.BkTb
import ConPanqueque.Lift.Checker.BkCt
import ConPanqueque.Lift.Checker.NlAdd

/-!
# the small readings of `ind_read_block`

**`Kx.piSort`**: `ix_pi_sort_len` (`piSortTeleLen?`); **`Kx.lvp`**, **`Kx.llv`**, **`Kx.lln`**: a parameter level, a list of levels, a list of names; **`Kx.lvParams`**: `ix_lvparams`; **`Kx.Mem`**, **`Kx.mem`**: `ind_member`;
**`Kx.recTarget`**: `ind_rec_target` (`recTargetOf`); **`Kx.ctorMember`**: `ind_ctor_member` (`ctorMember?`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem piSort_not {t : Expr} (h : ∀ d b, t ≠ .forallE d b) : t.piSortTeleLen? = match t with | .sort _ => some 0 | _ => none := by
  cases t with
  | forallE d b => exact absurd rfl (h d b)
  | _ => rfl

theorem piSort_le : ∀ (t : Expr) {n : Nat}, t.piSortTeleLen? = some n → n = t.piBinders.1.length
  | .forallE d b, n, h => by
    rw [Expr.piSortTeleLen?] at h
    cases hb : b.piSortTeleLen? with
    | none => rw [hb] at h; exact nomatch h
    | some m =>
      rw [hb] at h
      obtain rfl := Option.some.inj h
      rw [piSort_le b hb]; rfl
  | .sort _, n, h => (Option.some.inj h).symm
  | .bvar _, _, h | .const _ _, _, h | .app _ _, _, h | .lam _ _, _, h | .letE _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h | .fvar _ _, _, h => nomatch h

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The tag of a node**, against one kind. -/
theorem Kx.vSort (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ((tg = 2 ∧ ∃ u, t = .sort u ∧ x.Lv a u) ∨ (tg ≠ 2 ∧ ∀ u, t ≠ .sort u)) := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  refine ⟨_, a, r.tg, r.a, ?_⟩
  cases v with
  | sort o1 o2 o3 => exact .inl ⟨rfl, _, rfl, _, o1, o3, rfl⟩
  | lit e1 e2 j1 j2 =>
    refine .inr ⟨fun e => ?_, fun _ e => nomatch e⟩
    have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (2 : W).toNat = 2 from rfl] at this; omega
  | bvar | lam | const | pi | app | letE | proj | fvar => exact .inr ⟨by decide, fun _ e => nomatch e⟩

/-- A constant's node. -/
theorem Kx.vConst (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a b, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧
    ((tg = 3 ∧ ∃ n us, t = .const n us ∧ x.Nm a n ∧ ∃ j, b = nw j ∧ j < 2 ^ 32 ∧ j < x.Q.fs.atoms.nls ∧ x.Q.fs.atoms.lvls j = us) ∨ (tg ≠ 3 ∧ ∀ n us, t ≠ .const n us)) := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  refine ⟨_, a, b, r.tg, r.a, r.b, ?_⟩
  cases v with
  | const o1 o2 o3 o4 o5 => exact .inl ⟨rfl, _, _, rfl, ⟨_, o1, o3, rfl⟩, _, o2, o4, o5, rfl⟩
  | lit e1 e2 j1 j2 =>
    refine .inr ⟨fun e => ?_, fun _ _ e => nomatch e⟩
    have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (3 : W).toNat = 3 from rfl] at this; omega
  | bvar | lam | sort | pi | app | letE | proj | fvar => exact .inr ⟨by decide, fun _ _ e => nomatch e⟩

/-- **`ix_pi_sort_len`**. -/
theorem Kx.piSort (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : wp (Nm.l_ix_pi_sort_len C N) (x.Rd fun w => (w = 0 ∧ t.piSortTeleLen? = none) ∨ ∃ n, t.piSortTeleLen? = some n ∧ w = nw (n + 1) ∧ n < 2 ^ 32) X s := by
  have hlt := x.pis_lt t h
  have hN32 : ∀ n, t.piSortTeleLen? = some n → n < 2 ^ 32 := fun n e => by have := piSort_le t e; omega
  dsimp only [Nm.l_ix_pi_sort_len, Nm.s_ix_pi_sort_len]
  refine wp_retS (wp_seqM (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ n N' T, vs = [nw n, N'] ∧ x.D N' T ∧ t.piSortTeleLen? = T.piSortTeleLen?.map (· + n) ∧ ∀ d b, T ≠ .forallE d b) ?_ ?_)
  · refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ n N' T, vs = [nw n, N'] ∧ x.D N' T ∧ t.piSortTeleLen? = T.piSortTeleLen?.map (· + n)) ?_ ⟨⟨rfl, rfl⟩, 0, N, t, rfl, h, by cases t.piSortTeleLen? <;> rfl⟩
    rintro vs s1 ⟨h1, n, N', T, rfl, hT, e⟩
    obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vPi hT
    refine ⟨if tg = 6 then 1 else 0, ?_, fun z => ?_, fun z => ?_⟩
    · show (ld8 C s1.mem (N' <<< (4 : Nat) + 12)).bind _ = _
      rw [h1.1, l1]; rfl
    · rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩
      · exact absurd z (by decide)
      · exact ⟨h1, n, N', T, rfl, hT, e, hv⟩
    · rcases hv with ⟨rfl, f, y, rfl, d1, d2, -⟩ | ⟨hn, -⟩
      · refine wp_ev (a := b) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l3) (wp_pure ⟨h1, n + 1, b, y, ?_, d2, ?_⟩)
        · show [nw n + 1, b] = _
          rw [show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
        · rw [e, Expr.piSortTeleLen?, Option.map_map]
          exact congrArg (fun f => Option.map f _) (funext fun k => by show k + 1 + n = k + (n + 1); omega)
      · exact absurd (ite_eq_right hn) z
  · rintro vs s1 ⟨h1, n, N', T, rfl, hT, e, hv⟩
    obtain ⟨tg, a, l1, -, hs⟩ := x.vSort hT
    refine wp_ev (a := tg) (by show ld8 C s1.mem _ = _; rw [h1.1]; exact l1) (wp_ite (fun q => wp_pure ⟨.inr ?_, h1⟩) fun q => wp_pure ⟨.inl ⟨rfl, ?_⟩, h1⟩)
    · rcases hs with ⟨-, u, rfl, -⟩ | ⟨q', -⟩
      · have e : t.piSortTeleLen? = some n := by rw [e]; show some (0 + n) = _; rw [Nat.zero_add]
        exact ⟨n, e, (BitVec.ofNat_add ..).symm, hN32 n e⟩
      · exact absurd q q'
    · rcases hs with ⟨q', -⟩ | ⟨-, hs⟩
      · exact absurd q' q
      · rw [e, piSort_not hv]
        cases T with
        | sort u => exact absurd rfl (hs u)
        | _ => rfl

/-! ### Levels and names -/

/-- A parameter. -/
theorem Kx.lvp (x : Kx V G g0 s) {a : W} {n : Name} (h : x.Nm a n) : wp (Nm.l_lv_mk C 4 a 0) (x.Ret NoW fun w _ y => y.Lv w (.param n)) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := h
  refine ((Blt.lvparam (Q0 := x.Q) (p := k) (by omega) (x.via (Z := NoW) (L := []) (fun _ h => nomatch h)))).imp (fun w s2 q => ?_) fun _ _ _ h => h
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ q (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, h5.2⟩

/-- The words of an array of ids, as the callee asks for them. -/
theorem Kx.Ar.args {x : Kx V G g0 s} {p : W} {ws : List W} (h : x.Ar p ws) (h0 : ws ≠ []) : ArgsAt C s.mem p ws ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * ws.length ≤ 287762808832 := by
  have hl := List.length_pos_iff.2 h0
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h 0 hl
  have := x.th
  refine ⟨⟨a1, by omega, fun j y hj => ?_⟩, a2, by omega⟩
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have e4 : slot4 p j = ad4 p j := by unfold slot4 ad4 nw; bv_omega
  rw [e4]; exact (h j h1).2

/-- **`ll_mk` on levels.** -/
theorem Kx.llv (x : Kx V G g0 s) {p : W} {ws : List W} {us : List Level} (h : x.Ar p ws) (hl : ws.length = us.length) (hu : ∀ j (h1 : j < ws.length) (h2 : j < us.length), x.Lv ws[j] us[j]) (hn : us.length < 2 ^ 28) (h0 : ws ≠ []) :
    wp (Nm.l_ll_mk C p (nw us.length) 0) (x.Ret NoW fun w _ y => y.Ls w us) X s := by
  obtain ⟨a1, a2, a3⟩ := h.args h0
  have nl := nl_lt x.Q
  let js : List Nat := ws.map (·.toNat)
  have hjl : js.length = ws.length := List.length_map _
  have hjs : ∀ j (h1 : j < ws.length) (h2 : j < us.length), ws[j].toNat < x.Q.fs.atoms.nl ∧ x.Q.fs.atoms.lvl ws[j].toNat = us[j] := fun j h1 h2 => by
    obtain ⟨i, e, i1, i2⟩ := hu j h1 h2
    rw [e, nw_toNat (by omega)]; exact ⟨i1, i2⟩
  have ews : js.map nw = ws := by
    show (ws.map (·.toNat)).map nw = ws
    rw [List.map_map]
    exact (List.map_congr_left fun w _ => (show nw w.toNat = w from (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _))).trans (List.map_id _) 
  have elv : js.map x.Q.fs.atoms.lvl = us := List.ext_getElem (by rw [List.length_map, hjl, hl]) fun j h1 h2 => by
    rw [List.getElem_map, List.getElem_map]
    exact (hjs j (by rw [← hjl]; simpa using h1) h2).2
  have hin : ∀ i ∈ js, i < x.Q.fs.atoms.nl := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    rw [List.getElem_map]
    exact (hjs j (by rw [← hjl]; exact hj) (by omega)).1
  have key := x.Q.inv.llmkN (p := p) (xs := js) (by rw [ews]; exact a1) (fun i hi => ⟨hin i hi, Nat.lt_trans (hin i hi) nl⟩) (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
  rw [show js.length = us.length by omega] at key
  refine key.imp (fun w s2 ⟨f6, ls, a6, ty6, e1, l26, l1, l2, n1, l3, x6, o6, i6⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, q2⟩ := x.Q.atoms f6 x6 o6 i6
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ (Z := NoW) (R := And2 (And2 NoR XoT) fun _ _ Q => ls < Q.fs.atoms.nls ∧ Q.fs.atoms.lvls ls = us ∧ LvL Q.fs.atoms ls) (P := fun _ => True) (L := [])
    ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, by show ls < Q'.fs.atoms.nls ∧ Q'.fs.atoms.lvls ls = us ∧ LvL Q'.fs.atoms ls; rw [q2]; exact ⟨l1, by rw [l2, elv], js, fun i hi => by rw [n1]; exact hin i hi, by rw [l2, l3]⟩⟩, fun _ h => nomatch h⟩ (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, ls, e1, h5.2.1, h5.2.2.1, h5.2.2.2⟩

/-- The empty list of levels. -/
theorem Kx.ls0 (x : Kx V G g0 s) : x.Ls 0 [] := by
  obtain ⟨cells, hp, -⟩ := x.Q.inv.pre.far
  obtain ⟨r, P, hP, h26, hL, -⟩ := hp.evm.lvl.1.ls
  have e := (Reps_ls0 hp.evm.lvl.1).2
  exact ⟨0, rfl, hL.pos, e, [], (fun _ h => nomatch h), e⟩

set_option maxHeartbeats 1000000 in
/-- **`ix_lvparams`**: the names lie at the address `a`. -/
theorem Kx.lvParams (x : Kx V G g0 s) {a : W} {ns : List Name} (h : ∀ j (hj : j < ns.length), ∃ w, ld32 C s.mem (a + nw j <<< (2 : Nat)) = some w ∧ x.Nm w ns[j])
    (ha : ∀ j, j < ns.length → (a + nw j <<< (2 : Nat)).toNat % 4 = 0 ∧ Pst (align8 (a + nw j <<< (2 : Nat)))) (hn : ns.length < 2 ^ 28) : wp (Nm.l_ix_lvparams C a (nw ns.length)) (x.Ret NoW fun w _ y => y.Ls w (ns.map .param)) X s := by
  dsimp only [Nm.l_ix_lvparams, Nm.s_ix_lvparams]
  refine wp_ite (fun e => wp_pure ⟨x, .refl _, ?_⟩) fun e => wp_retS ?_
  · obtain rfl : ns = [] := List.length_eq_zero_iff.1 ((nwZ (by omega)).1 e)
    exact x.ls0
  have hn0 : ns ≠ [] := fun q => e (by rw [q]; rfl)
  refine wp_call ((x.dec.room (n := ns.length) (by omega)).imp (fun p s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y2 : p.toNat = x.top := y2
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have yth := y.th; have xtl := x.tl; have h8 := x.t8
  have prm : p.toNat + 4 * ns.length ≤ 287762808832 := by have := y3.2.2; omega
  have pa : ∀ {j}, j < ns.length → (ad4 p j).toNat = p.toNat + 4 * j := fun hj => ad4_toNat (by omega)
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat) (ws : List W), vs = [nw i, p, a, nw ns.length] ∧ i ≤ ns.length ∧ x.Le x.top NoW z ∧ p.toNat + 4 * ns.length ≤ z.top ∧ ws.length = i ∧
    ∀ j (h1 : j < ws.length) (h2 : j < ns.length), ld32 C s2.mem (ad4 p j) = some ws[j] ∧ z.Lv ws[j] (.param ns[j])) ?_ ⟨y, 0, [], rfl, Nat.zero_le _, xy, y3.2.2, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩))
  rintro vs s2 ⟨z, i, ws, rfl, hi, z1, zt, hl, z2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < ns.length := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    have har : z.Ar p ws := fun j hj => by
      have := pa (j := j) (by omega)
      exact ⟨⟨y3.1, by omega, by omega⟩, (z2 j hj (by omega)).1⟩
    have key := (z.dec.llv (p := p) (ws := ws) (us := ns.map .param) (fun j hj => har j hj) (by rw [List.length_map]; omega) (fun j h1 h2 => by
      rw [List.getElem_map]; exact (z2 j h1 (by simpa using h2)).2) (by rw [List.length_map]; exact hn) fun q => by rw [q] at hl; exact hn0 (List.length_eq_zero_iff.1 (by have : 0 = i := hl; omega)))
    rw [List.length_map] at key
    exact z.call key fun w s3 u u1 u2 => wp_pure ⟨u, z1.trans u1 z1.top, u2⟩
  · have hlt : i < ns.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have zd : z.Le z.top NoW z.dec := z.le_dec
    obtain ⟨w, w1, w2⟩ := h i hlt
    obtain ⟨b1, b2⟩ := ha i hlt
    refine wp_ev (a := w) ((ld32_congr b1 (z1.ps _ b2 fun h => h)).trans w1) ?_
    refine z.dec.call (z.dec.dec.lvp ((z.dec.le_dec (k := 0) (Z := NoW)).nm ((zd.nm (z1.nm w2))))) fun l s3 u u1 u2 => ?_
    have zu : z.Le z.top NoW u := zd.trans u1 (Nat.le_refl _)
    have pi := pa hlt
    have := zu.top
    obtain ⟨m', e1, e2, e3, v, v1, v2, -⟩ := u.st32 (Z := NoW) (k := p.toNat / 8 * 8) (a := ad4 p i) l (by have := y3.1; omega) (by omega) (by omega) (by omega)
    refine wp_upd (m := m') e1 (wp_pure ⟨v, i + 1, ws ++ [l], ?_, hlt, (z1.trans zu z1.top).trans (v1.mono (by omega) fun _ h => h) (Nat.le_refl _), by omega, by rw [List.length_append, hl]; rfl, fun j h1 h2 => ?_⟩)
    · show [nw i + nw 1, _, _, _] = _
      rw [nwA]
    · by_cases c : j < i
      · obtain ⟨g1, g2⟩ := z2 j (by omega) h2
        have pj := pa h2
        rw [List.getElem_append_left (by omega)]
        refine ⟨(e3 _ (by have := y3.1; omega) fun q => by have := congrArg BitVec.toNat q; omega).trans ?_, v1.lv (zu.lv g2)⟩
        exact (ld32_congr (by have := y3.1; omega) (zu.ar _ (by have := align8_toNat (ad4 p j); unfold Arn; omega) (by have := align8_toNat (ad4 p j); omega))).trans g1
      · obtain rfl : j = i := by rw [List.length_append, hl] at h1; have : j < i + 1 := h1; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨e2.trans (congrArg some ?_), v1.lv u2⟩
        obtain ⟨k, rfl, k1, -⟩ := u2
        exact lo32_of (by rw [nw_toNat (Nat.lt_trans k1 (nl_lt u.Q))]; exact Nat.lt_trans k1 (nl_lt u.Q))

/-! ### The members -/

/-- **The places of the member names.** -/
def Kx.Mem (x : Kx V G g0 s) (names : List Name) : Prop := MemR names x.g s x.Q

/-- The words of the small map. -/
def ImW (q : W) : Prop := T64.Own imT.d imT.p imT.cap q

theorem Kx.Le.mem {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {names : List Name} (hm : x.Mem names) (hz : ∀ q, Z q → ¬ ImW q) : y.Mem names :=
  MemR.move (Q := x.Q) (Q' := y.Q) hm h.q fun a ha => h.ps a (by have := ownIm ha; unfold Pst; omega) fun z => hz a z ha

theorem Kx.mem (x : Kx V G g0 s) {names : List Name} (h : x.Mem names) {a : W} {n : Name} (hn : x.Nm a n) : wp (Nm.l_ind_member C a) (x.Rd fun w => w = posW (names.findIdx? (· == n))) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := hn
  exact MemR.get (Q := x.Q) h hk

theorem noImW : ∀ q : W, NoW q → ¬ ImW q := fun _ h => h.elim

set_option maxHeartbeats 1000000 in
/-- **`ind_rec_target`**. -/
theorem Kx.recTarget (x : Kx V G g0 s) {names : List Name} (hm : x.Mem names) (hk : s.mem 292057776128 = nw names.length) (hk2 : names.length < 2 ^ 32) {mi : Nat} (hmi : mi < 2 ^ 32) {N : W} {t : Expr} (hN : x.D N t) :
    wp (Nm.l_ind_rec_target C (nw mi) N) (x.Ret NoW fun w _ _ => w = nw (recTargetOf names mi t) ∧ recTargetOf names mi t ≤ names.length) X s := by
  dsimp only [Nm.l_ind_rec_target, Nm.s_ind_rec_target]
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_retS ?_)
  show wp (PM.call _ (fun w => ite (w = 0) (PM.pure (SR.retv (s.mem 292057776128))) _) _) _ _ _
  rw [hk]
  have non : recTargetOf names mi t = names.length → ∀ {s2 : St σ} (y : Kx V G g0 s2), x.Le x.top NoW y → retQ (x.Ret NoW fun w _ _ => w = nw (recTargetOf names mi t) ∧ recTargetOf names mi t ≤ names.length) (SR.retv (nw names.length)) s2 := fun e _ y hy => ⟨y, hy, by rw [e]; exact ⟨rfl, Nat.le_refl _⟩⟩
  refine wp_call ((x.dec.strip (k := x.top) bdrPi hmi ((x.le_dec (k := 0) (Z := NoW)).den hN) (.inl rfl) (.inl rfl)).imp (fun w s1 ⟨y, y1, _, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  rcases y3 with ⟨rfl, e⟩ | ⟨w0, ds, b, e, -, yb, -⟩
  · exact wp_ite (fun _ => wp_pure (non (by unfold recTargetOf; rw [e]) y xy)) fun q => absurd rfl q
  refine wp_ite (fun q => absurd q w0) fun _ => ?_
  obtain ⟨tg, a, b', l1, l2, l3, hv⟩ := y.vPi yb
  refine wp_ev (a := tg) l1 (wp_ite (fun q => wp_pure (non ?_ y xy)) fun q => ?_)
  · rcases hv with ⟨q', -⟩ | ⟨-, hv⟩
    · exact absurd q' q
    · unfold recTargetOf; rw [e]
      cases b with
      | forallE d r => exact absurd rfl (hv d r)
      | _ => rfl
  rcases hv with ⟨-, dom, r, rfl, d1, -, -⟩ | ⟨q', -⟩
  rotate_left
  · exact absurd q' q
  refine wp_ev (a := a) l2 (wp_popS (y.callR (y.dec.fn ((y.le_dec (k := 0) (Z := NoW)).den d1)) fun h s2 z z1 _ _ hh => ?_))
  have hh : z.D h dom.getAppFn := (z1 0 NoW).den hh
  have xz : x.Le x.top NoW z := xy.trans (z1 y.top NoW) xy.top
  obtain ⟨tg, a, b', l1, l2, l3, hv⟩ := z.vConst hh
  refine wp_ev (a := tg) l1 (wp_ite (fun q => wp_pure (non ?_ z xz)) fun q => ?_)
  · rcases hv with ⟨q', -⟩ | ⟨-, hv⟩
    · exact absurd q' q
    · unfold recTargetOf; rw [e]; dsimp only
      cases hf : dom.getAppFn with
      | const n us => exact absurd hf (hv n us)
      | _ => rfl
  rcases hv with ⟨-, n, us, e2, hn, -⟩ | ⟨q', -⟩
  rotate_left
  · exact absurd q' q
  have er : recTargetOf names mi t = (names.findIdx? (· == n)).getD names.length := by unfold recTargetOf; rw [e]; dsimp only; rw [e2]
  refine wp_ev (a := a) l2 (wp_popS (z.callR (z.dec.mem ((z.le_dec (k := 0) (Z := NoW)).mem (xz.mem hm noImW) noImW) ((z.le_dec (k := 0) (Z := NoW)).nm hn)) fun w s3 v v1 _ _ hw => ?_))
  have xv : x.Le x.top NoW v := xz.trans (v1 z.top NoW) xz.top
  cases hf : names.findIdx? (· == n) with
  | none =>
    rw [hf] at hw er
    exact wp_ite (fun _ => wp_pure (non er v xv)) fun q => absurd hw q
  | some j =>
    rw [hf] at hw er
    have hj := find_lt hf
    refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨v, xv, ?_⟩
    · exact absurd (hw.symm.trans q) fun q => by have := (nwZ (by omega)).1 q; omega
    · rw [er]
      exact ⟨by rw [hw]; exact nwS (a := j + 1) (b := 1) (by omega), Nat.le_of_lt hj⟩

set_option maxHeartbeats 1000000 in
/-- **`ind_ctor_member`**; `ls`: the cell of the block's level parameters. -/
theorem Kx.ctorMember (x : Kx V G g0 s) {names : List Name} (hm : x.Mem names) {pl : Nat} {B : BlE} (hT : x.Tab pl B) {i : Nat} (hi : i < B.cts.length) {lps : List Name} (hl : x.Ls (s.mem 292057776184) (lps.map .param)) :
    wp (Nm.l_ind_ctor_member C (nw i)) (x.Ret NoW fun w _ _ => w = posW (ctorMember? names lps B.np (⟨B.cts[i].nm, B.cts[i].lps, B.cts[i].ty⟩, B.cts[i].nf))) X s := by
  obtain ⟨-, ⟨T, t1, t2⟩, ⟨n1, n2⟩, -, -⟩ := hT.ct i hi
  have hnp := hT.npl
  dsimp only [Nm.l_ind_ctor_member, Nm.s_ind_ctor_member]
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_ev n1 (wp_ev t1 (wp_retS ?_)))
  show wp (PM.call (Nm.l_xo_strip C 6 (s.mem 292057776168 + nw B.cts[i].nf) T 0) _ _) _ _ _
  rw [hT.np, nwA]
  generalize hc : ctorMember? names lps B.np (⟨B.cts[i].nm, B.cts[i].lps, B.cts[i].ty⟩, B.cts[i].nf) = r
  have non : r = none → ∀ {s2 : St σ} (y : Kx V G g0 s2), x.Le x.top NoW y → retQ (x.Ret NoW fun w _ _ => w = posW r) (SR.retv 0) s2 := fun e _ y hy => ⟨y, hy, by rw [e]; rfl⟩
  refine wp_call ((x.dec.strip (k := x.top) bdrPi (by omega) ((x.le_dec (k := 0) (Z := NoW)).den t2) (.inl rfl) (.inl rfl)).imp (fun w s1 ⟨y, y1, _, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  unfold ctorMember? at hc
  rcases y3 with ⟨rfl, e⟩ | ⟨w0, ds, b, e, -, yb, -⟩
  · rw [e] at hc
    exact wp_ite (fun _ => wp_pure (non hc.symm y xy)) fun q => absurd rfl q
  rw [e] at hc; dsimp only at hc
  refine wp_ite (fun q => absurd q w0) fun _ => wp_popS (y.callR (y.dec.fn ((y.le_dec (k := 0) (Z := NoW)).den yb)) fun h s2 z z1 _ _ hh => ?_)
  have hh : z.D h b.getAppFn := (z1 0 NoW).den hh
  have xz : x.Le x.top NoW z := xy.trans (z1 y.top NoW) xy.top
  obtain ⟨tg, a, b', l1, l2, l3, hv⟩ := z.vConst hh
  refine wp_ev (a := tg) l1 (wp_ite (fun q => wp_pure (non ?_ z xz)) fun q => ?_)
  · rcases hv with ⟨q', -⟩ | ⟨-, hv⟩
    · exact absurd q' q
    · rw [← hc]; unfold memberIdxAt?
      cases hf : b.getAppFn with
      | const n us => exact absurd hf (hv n us)
      | _ => rfl
  rcases hv with ⟨-, n, us, e2, hn, j, rfl, j32, j1, j2⟩ | ⟨q', -⟩
  rotate_left
  · exact absurd q' q
  have hc7 : s2.mem 292057776184 = s.mem 292057776184 := xz.ps _ (by unfold Pst; decide) fun h => h
  obtain ⟨j', e3, k1, k2, -⟩ := xz.lvs hl
  have k32 : j' < 2 ^ 32 := by
    obtain ⟨cells, hp, -⟩ := z.Q.inv.pre.far
    have := (Reps_ls0 hp.evm.lvl.1).1; omega
  have inj : j = j' ↔ us = lps.map .param := by
    constructor
    · rintro rfl; rw [← j2, k2]
    · intro q; exact z.Q.inv.inj.lvls _ _ j1 k1 (by rw [j2, k2, q])
  rw [e2] at hc
  refine wp_ev (a := nw j) l3 (wp_ev (a := nw j') ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some (hc7.trans e3))) (wp_ite (fun q => wp_pure (non ?_ z xz)) fun q => ?_))
  · have : us ≠ lps.map .param := fun e => q (congrArg nw (inj.2 e))
    rw [← hc]; unfold memberIdxAt?; simp [this]
  · obtain rfl : j = j' := nw_inj j32 k32 (Decidable.not_not.1 q)
    have hu := inj.1 rfl
    have hr : r = names.findIdx? (· == n) := by rw [← hc]; unfold memberIdxAt?; simp [hu]
    refine wp_ev (a := a) l2 (wp_popS (z.callR (z.dec.mem ((z.le_dec (k := 0) (Z := NoW)).mem (xz.mem hm noImW) noImW) ((z.le_dec (k := 0) (Z := NoW)).nm hn)) fun w s3 v v1 _ _ hw => wp_pure ⟨v, xz.trans (v1 z.top NoW) xz.top, ?_⟩))
    rw [hr]; exact hw
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.piSort
#print axioms ConPanqueque.Lift.Front.Kx.lvParams
#print axioms ConPanqueque.Lift.Front.Kx.recTarget
#print axioms ConPanqueque.Lift.Front.Kx.ctorMember
