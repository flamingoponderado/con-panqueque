import ConPanqueque.Lift.Trial.BkLt
import ConPanqueque.Lift.Trial.BkSh

/-!
# Trial: the block is read, first part

The pieces of `ind_read_block`, each as a statement about its text with a rest `Q`: **`rd_names`** (the member names, their places in the small map), **`rd_lps`** (the block's level parameters, as names and as levels).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The small map with the members' places and nothing else. -/
def memF (ns : List Name) : Name → Nat → W := fun n t => if t = 1 then posW (ns.findIdx? (· == n)) else 0

theorem memF_nil : memF [] = fun _ _ => 0 := by
  funext n t; unfold memF; split <;> rfl

theorem memF_old {ns : List Name} {i : Nat} (hi : i < ns.length) {j : Nat} (h : (ns.take i).findIdx? (· == ns[i]) = some j) : memF (ns.take (i + 1)) = memF (ns.take i) := by
  funext n t
  unfold memF
  split
  · rw [List.take_succ_eq_append_getElem hi, List.findIdx?_append]
    cases hn : (ns.take i).findIdx? (· == n) with
    | some k => rfl
    | none =>
      have : (ns[i] == n) = false := by
        cases e : ns[i] == n with
        | false => rfl
        | true => rw [beq_iff_eq.1 e, hn] at h; exact nomatch h
      rw [List.findIdx?_singleton, this]; rfl
  · rfl

theorem memF_new {ns : List Name} {i : Nat} (hi : i < ns.length) (h : (ns.take i).findIdx? (· == ns[i]) = none) : memF (ns.take (i + 1)) = imSet (memF (ns.take i)) ns[i] 1 (nw (i + 1)) := by
  funext n t
  unfold memF imSet; dsimp only
  by_cases ht : t = 1
  · rw [ite_eq_left ht, ite_eq_left ht, List.take_succ_eq_append_getElem hi, List.findIdx?_append, List.findIdx?_singleton]
    by_cases hn : n = ns[i]
    · rw [hn, h, ite_eq_left (beq_iff_eq.2 rfl), ite_eq_left (⟨rfl, ht⟩ : ns[i] = ns[i] ∧ t = 1)]
      show nw (0 + (ns.take i).length + 1) = _
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.zero_add]
    · rw [ite_eq_right fun q : (ns[i] == n) = true => hn (beq_iff_eq.1 q).symm, ite_eq_right fun q : n = ns[i] ∧ t = 1 => hn q.1]
      cases (ns.take i).findIdx? (· == n) <;> rfl
  · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right fun q => ht q.2]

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

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The names `ns` lie at `p`** in the arena. -/
def Kx.Nma (x : Kx V G g0 s) (p : W) (ns : List Name) : Prop := x.Buf p ns.length ∧ ∀ j (h : j < ns.length), ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ x.Nm w ns[j]

theorem Kx.Le.buf' {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {n : Nat} (hb : x.Buf p n) : y.Buf p n := ⟨hb.1, hb.2.1, Nat.le_trans hb.2.2 h.top⟩

/-- A half word of an array below the top stays. -/
theorem Kx.Le.cell {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {n : Nat} (hb : x.Buf p n) (hk : x.top ≤ k) {j : Nat} (hj : j < n) : ld32 C s'.mem (ad4 p j) = ld32 C s.mem (ad4 p j) := by
  obtain ⟨h1, h2, h3⟩ := hb
  obtain ⟨-, a2, a3, a4, -⟩ := ar_at h1 h2 h3 x.th x.t8 hj
  exact ld32_congr a2 (h.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))

theorem Kx.Le.nma {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {ns : List Name} (hn : x.Nma p ns) (hk : x.top ≤ k) : y.Nma p ns :=
  ⟨h.buf' hn.1, fun j hj => (hn.2 j hj).imp fun _ q => ⟨(h.cell hn.1 hk hj).trans q.1, h.nm q.2⟩⟩

theorem Kx.Nm.lt {x : Kx V G g0 s} {w : W} {n : Name} (h : x.Nm w n) : w.toNat < 2 ^ 32 := by
  obtain ⟨k, rfl, h1, -⟩ := h
  rw [nw_toNat (by omega)]; omega

/-- The words that the reader of the names writes. -/
def NmZ (q : W) : Prop := q = 292057776272 ∨ ImW q

theorem ImW.ntb {q : W} (h : ImW q) : ¬ TbA q ∧ ¬ TbC q := by
  have := ownIm h
  constructor
  · unfold TbA; omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact absurd this (by decide)

theorem NmZ.ntb {q : W} (h : NmZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with rfl | h
  · constructor
    · unfold TbA; decide
    · unfold TbC; decide
  · exact h.ntb

/-- The state between two names. -/
def Kx.NmI (x : Kx V G g0 s) (p : W) (r : List W) (ns : List Name) (vs : List W) (s2 : St σ) : Prop :=
  ∃ (z : Kx V G g0 s2) (i : Nat), vs = nw i :: p :: r ∧ i ≤ ns.length ∧ x.Le x.top NmZ z ∧ z.Buf p ns.length ∧ s2.mem 292057776272 = p ∧ z.Im (memF (ns.take i)) ∧
    ∀ j (h : j < ns.length), j < i → ∃ w, ld32 C s2.mem (ad4 p j) = some w ∧ z.Nm w ns[j]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The member names.** -/
theorem rd_names (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (him : x.Im fun _ _ => 0) {a b c : W} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Le x.top NmZ y → y.Im (memF B.names) → y.Nma (s'.mem 292057776272) B.names → Q (.norm [a, b, c, nw B.tys.length]) s') :
    wp (PM.call (Nm.l_xalloc C (nw B.tys.length <<< (2 : Nat))) (fun w =>
        PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776272 w)
          (PM.popS (fun vs => vs.tail.tail)
            (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 5 0 then 1 else 0))
              (fun x =>
                PM.ev (fun x_1 => ld32 C x_1.mem (292058824704 + x.getD 0 0 <<< (6 : Nat) + 0)) fun v =>
                  PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) v)
                    (PM.popS List.tail
                      ((Nm.l_ind_member C v).call
                        (fun w =>
                          PM.popS List.tail
                            ((if w = 0 then
                                  (Nm.l_ind_tput C v 1 (x.getD 0 0 + 1)).call
                                    (fun _x_1 => PM.pure (SR.norm (w :: v :: x))) PM.throw
                                else PM.pure (SR.norm (w :: v :: x))).seqS
                              fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))))
                        PM.throw)))
              [0, w, a, b, c, nw B.tys.length])))
      PM.throw) Q X s := by
  have hnt := hT.ntl
  have hnl : B.names.length = B.tys.length := List.length_map _
  refine wp_call ((x.dec.room (n := B.tys.length) (by omega)).imp (fun p s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y2 : p.toNat = x.top := y2
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  obtain ⟨e1, z, z1, z2⟩ := y.wcel (a := 292057776272) p (by decide) (by decide)
  have xz : x.Le x.top NmZ z := xy.no.trans ((z1 y.top).mono (Nat.le_refl _) fun _ => .inl) xy.top
  refine wp_upd e1 (wp_popS (wp_while (x.NmI p [a, b, c, nw B.tys.length] B.names) ?_ ?_))
  rotate_left
  · refine ⟨z, 0, rfl, Nat.zero_le _, xz, by rw [hnl]; exact (z1 0).buf' y3, upd1_self s1.mem 292057776272 p, ?_, fun j _ h => absurd h (Nat.not_lt_zero _)⟩
    rw [List.take_zero, memF_nil]
    exact (z1 y.top).im (xy.im him noImW) fun q e => by subst e; intro h; have := ownIm h; revert this; decide
  rintro vs s2 ⟨z, i, rfl, hi, z1, z2, z3, z4, z5⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < B.tys.length := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    obtain rfl : i = B.names.length := by omega
    exact hk s2 z z1 (by rw [List.take_length] at z4; exact z4) (by rw [z3]; exact ⟨z2, fun j hj => z5 j hj hj⟩)
  have hlt : i < B.tys.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
  have hltn : i < B.names.length := by omega
  have zT : z.Tab pl B := z1.tab hT fun q hq => hq.ntb
  obtain ⟨w, w1, w2, -⟩ := (zT.ty i hlt).nm
  have w2 : z.Nm w B.names[i] := by rw [show B.names[i] = B.tys[i].nm from List.getElem_map ..]; exact w2
  refine wp_ev w1 ?_
  have hz2 : z.dec.Buf p B.names.length := z2
  obtain ⟨m', e1, e2, e3, u, u1, u2⟩ := z.dec.wst hz2 hltn w2.lt
  refine wp_upd e1 (wp_popS ?_)
  have px : x.top ≤ p.toNat / 8 * 8 := by have := x.t8; omega
  have zu : ∀ Z, z.Le (p.toNat / 8 * 8) Z u := fun Z => (z.le_dec (k := p.toNat / 8 * 8)).trans (u1 Z) (Nat.le_refl _)
  have uI : u.Im (memF (B.names.take i)) := (zu NoW).im z4 noImW
  have uM : u.Mem (B.names.take i) := uI.mem fun n => rfl
  have uN : u.Nm w B.names[i] := (zu NoW).nm w2
  refine u.callR (u.dec.mem ((u.le_dec (k := 0) (Z := NoW)).mem uM noImW) ((u.le_dec (k := 0) (Z := NoW)).nm uN)) fun r s3 v v1 _ ve hr => wp_popS ?_
  have pa : ∀ {j}, j < B.names.length → (ad4 p j).toNat = p.toNat + 4 * j := fun hj => ad4_toNat (by have := z2.2.2; have := z.th; omega)
  have fin : ∀ (s4 : St σ) (t : Kx V G g0 s4), v.Le v.top ImW t → t.Im (memF (B.names.take (i + 1))) → x.NmI p [a, b, c, nw B.tys.length] B.names [nw i + 1, p, a, b, c, nw B.tys.length] s4 := fun s4 t t1 t2 => by
    have ub : u.Buf p B.names.length := (zu NoW).buf' z2
    have vb : v.Buf p B.names.length := (v1 0 NoW).buf' ub
    refine ⟨t, i + 1, by rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add ..).symm], hltn, ?_, t1.buf' vb, ?_, t2, fun j hj hji => ?_⟩
    · exact ((z1.trans (zu _) px).trans (v1 u.top _) (Nat.le_trans z1.top (zu NoW).top)).trans (t1.mono (Nat.le_refl _) fun _ => .inr) (Nat.le_trans (Nat.le_trans z1.top (zu NoW).top) (v1 0 NoW).top)
    · have c1 : Pst (292057776272 : W) := by unfold Pst; decide
      have c2 : ¬ ImW (292057776272 : W) := fun h => by have := ownIm h; revert this; decide
      rw [t1.ps _ c1 c2, ve, (zu NoW).ps _ c1 fun h => h]; exact z3
    · have back : ld32 C s4.mem (ad4 p j) = ld32 C m' (ad4 p j) := (t1.cell vb (Nat.le_refl _) hj).trans (by rw [ve])
      by_cases hij : j = i
      · subst hij
        exact ⟨w, back.trans e2, t1.nm ((v1 0 NoW).nm uN)⟩
      · obtain ⟨w', w3, w4⟩ := z5 j hj (by omega)
        have pj := pa hj; have pi := pa hltn
        exact ⟨w', back.trans ((e3 _ (by have := z2.1; omega) fun q => by have := congrArg BitVec.toNat q; omega).trans w3), t1.nm ((v1 0 NoW).nm ((zu NoW).nm w4))⟩
  have vI : v.Im (memF (B.names.take i)) := (v1 0 NoW).im uI noImW
  have vN : v.Nm w B.names[i] := (v1 0 NoW).nm uN
  cases hf : (B.names.take i).findIdx? (· == B.names[i]) with
  | some j =>
    rw [hf] at hr
    have := find_lt hf
    rw [List.length_take] at this
    refine wp_seqS (wp_ite (fun q => absurd (hr.symm.trans q) fun q => by have := (nwZ (by omega)).1 q; omega) fun _ => wp_pure (wp_pure ?_))
    exact fin s3 v (.refl _) (by rw [memF_old hltn hf]; exact vI)
  | none =>
    rw [hf] at hr
    refine wp_seqS (wp_ite (fun _ => ?_) fun q => absurd hr q)
    show wp (PM.call (Nm.l_ind_tput C w (nw 1) (nw i + nw 1)) _ _) _ _ _
    rw [nwA]
    refine wp_call ((v.dec.tput ((v.le_dec (k := 0) (Z := NoW)).im vI noImW) ((v.le_dec (k := 0) (Z := NoW)).nm vN) (by decide) (by decide) (v := nw (i + 1)) (by rw [nw_toNat (by omega)]; omega)).imp
      (fun _ s4 ⟨t, t1, _, t3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
    exact fin s4 t ((v.le_dec (k := v.top)).trans (t1 v.top) (Nat.le_refl _)) (by rw [memF_new hltn hf]; exact t3)

/-! ### The level parameters -/

/-- **The block's level parameters**: names, levels, where they lie, how many. -/
structure Kx.Lps (x : Kx V G g0 s) (lps : List Name) : Prop where
  nms : x.Nms (s.mem 292057776176) lps
  lsv : x.Ls (s.mem 292057776184) (lps.map .param)
  ptr : ∃ o, ld32 C s.mem (rwT 0 + 16) = some o ∧ s.mem 292057776192 = 292326211584 + o <<< (2 : Nat)
  nlp : s.mem 292057776200 = nw lps.length

/-- The cells of the level parameters. -/
def LpZ (q : W) : Prop := q = 292057776176 ∨ q = 292057776184 ∨ q = 292057776192 ∨ q = 292057776200

theorem LpZ.ntb {q : W} (h : LpZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with rfl | rfl | rfl | rfl <;> (unfold TbA TbC; decide)

theorem LpZ.pst {q : W} (h : LpZ q) : Pst q := by rcases h with rfl | rfl | rfl | rfl <;> (unfold Pst; decide)

theorem Kx.Lt.lps {k : Nat} {Z S : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Lt k Z S y) {lps : List Name} (hl : x.Lps lps) (hz : ∀ q, Z q → ¬ LpZ q) (hS : ¬ S (rwT 0 + 16)) : y.Lps lps := by
  have c : ∀ q, LpZ q → s'.mem q = s.mem q := fun q hq => h.cel hq.pst hq.ntb.1 fun q3 => hz q q3 hq
  obtain ⟨p, p1, p2⟩ := hl.nms
  obtain ⟨o, o1, o2⟩ := hl.ptr
  refine ⟨⟨p, (c _ (.inl rfl)).trans p1, h.le.q.nml _ _ p2⟩, by rw [c _ (.inr (.inl rfl))]; exact h.le.lvs hl.lsv, ⟨o, (h.hw _ (by decide) (by unfold TbA; decide) hS).trans o1, (c _ (.inr (.inr (.inl rfl)))).trans o2⟩, (c _ (.inr (.inr (.inr rfl)))).trans hl.nlp⟩

/-- Where the names of a row lie in the pool. -/
theorem Kx.Np.pl {x : Kx V G g0 s} {pl : Nat} {o n : W} {ns : List Name} (h : x.Np pl o n ns) (hp : pl ≤ 134217728) : n = nw ns.length ∧ ns.length ≤ 134217728 ∧ (292326211584 + o <<< (2 : Nat) : W).toNat % 4 = 0 ∧ 292326211584 ≤ (292326211584 + o <<< (2 : Nat) : W).toNat ∧
    (292326211584 + o <<< (2 : Nat) : W).toNat + 4 * ns.length ≤ 292863082496 ∧ ∀ j (h : j < ns.length), ∃ w, ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ x.Nm w ns[j] := by
  have h' := h
  obtain ⟨k, rfl, h2, h3, -⟩ := h
  have e : (292326211584 + nw k <<< (2 : Nat) : W).toNat = 292326211584 + 4 * k := pl_at (o := k) (by omega)
  refine ⟨h2, by omega, ?_, ?_, ?_, fun j hj => h'.at hp hj⟩ <;> omega

theorem BlE.tv0 {B : BlE} (h0 : 0 < B.tys.length) : B.tv 0 = B.tys[0].cv := by unfold BlE.tv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]

/-- **The level parameters are read.** -/
theorem rd_lps (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (h0 : 0 < B.tys.length) {L : List W} {R : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Le x.top LpZ y → y.Lps B.lps → wp (R L) Q X s') :
    wp (PM.ev (fun s => ld32 C s.mem (292058824704 + 0 <<< (6 : Nat) + 16)) fun v =>
            PM.ev (fun x => ld32 C x.mem (292058824704 + 0 <<< (6 : Nat) + 20)) fun v_4 =>
              PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776192 (292326211584 + v <<< (2 : Nat)))
                (PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776200 v_4)
                  ((PM.popS (fun vs => vs.tail.tail)
                        ((Nm.l_ll_mk C (292326211584 + v <<< (2 : Nat)) v_4 1).call
                          (fun w =>
                            PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776176 w)
                              (PM.popS List.tail
                                (((Nm.l_ix_lvparams C (292326211584 + v <<< (2 : Nat)) v_4).call
                                      (fun w => PM.pure (SR.norm (w :: v_4 :: (292326211584 + v <<< (2 : Nat)) :: L)))
                                      PM.throw).seqS
                                  fun x =>
                                  PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776184 (x.getD 0 0))
                                    (PM.pure (SR.norm x)))))
                          PM.throw)).seqS R))) Q X s := by
  obtain ⟨o, n, c1, c2, c3⟩ := (hT.ty 0 h0).lp
  have hp := hT.pll
  have el : B.lps = B.tys[0].lps := by unfold BlE.lps; rw [BlE.tv0 h0]; rfl
  rw [el] at hk
  generalize B.tys[0].lps = ns at *
  obtain ⟨rfl, n1, n2, n3, n4, n5⟩ := c3.pl hp
  have up : ∀ {k} {Z : W → Prop} {s1 : St σ} {y : Kx V G g0 s1}, x.Le k Z y → (∀ q, Z q → LpZ q) → ∀ j (h : j < ns.length), ∃ w, ld32 C s1.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ y.Nm w ns[j] := fun {k Z s1 y} hl hz j hj => by
    obtain ⟨w, w1, w2⟩ := n5 j hj
    have e : (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat) : W).toNat = (292326211584 + o <<< (2 : Nat) : W).toNat + 4 * j := ad4_toNat (p := 292326211584 + o <<< (2 : Nat)) (i := j) (by omega)
    have t : TbA (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) := by unfold TbA; omega
    exact ⟨w, ((hl.lt (S := fun _ => False) fun q hq => (hz q hq).ntb.1).hw _ (by omega) t id).trans w1, hl.nm w2⟩
  refine wp_ev c1 (wp_ev c2 ?_)
  obtain ⟨e1, y1, y1', -⟩ := x.wcel (a := 292057776192) (292326211584 + o <<< (2 : Nat)) (by decide) (by decide)
  refine wp_upd e1 ?_
  obtain ⟨e2, y2, y2', -⟩ := y1.wcel (a := 292057776200) (nw ns.length) (by decide) (by decide)
  refine wp_upd e2 (wp_seqS (wp_popS ?_))
  have x2 : x.Le x.top LpZ y2 := ((y1' x.top).mono (Nat.le_refl _) fun q hq => .inr (.inr (.inl hq))).trans ((y2' _).mono (Nat.le_refl _) fun q hq => .inr (.inr (.inr hq))) (Nat.le_refl x.top)
  refine y2.call (y2.dec.lln (fun j hj => up (x2.trans y2.le_dec x2.top) (fun _ h => h) j hj) n2 (by omega) (by omega) (.inr ⟨by omega, by omega⟩)) fun l s3 y3 y3' h3 => ?_
  obtain ⟨e4, y4, y4', -⟩ := y3.wcel (a := 292057776176) l (by decide) (by decide)
  refine wp_upd e4 (wp_popS (wp_seqS ?_))
  have x4 : x.Le x.top LpZ y4 := (x2.trans y3'.no x2.top).trans ((y4' x.top).mono (Nat.le_refl _) fun q hq => .inl hq) (Nat.le_refl _)
  have t4 : x.top ≤ y4.top := x4.top
  refine y4.call (y4.dec.lvParams (a := 292326211584 + o <<< (2 : Nat)) (ns := ns) (up (x4.trans y4.le_dec t4) fun _ h => h) (fun j hj => by
      have e : (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat) : W).toNat = (292326211584 + o <<< (2 : Nat) : W).toNat + 4 * j := ad4_toNat (p := 292326211584 + o <<< (2 : Nat)) (i := j) (by omega)
      have := align8_toNat (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat) : W)
      constructor
      · omega
      · unfold Pst; omega) (by omega)) fun l2 s5 y5 y5' h5 => wp_pure ?_
  obtain ⟨e6, y6, y6', -⟩ := y5.wcel (a := 292057776184) l2 (by decide) (by decide)
  refine wp_upd e6 (wp_pure ?_)
  have x6 : x.Le x.top LpZ y6 := (x4.trans y5'.no t4).trans ((y6' x.top).mono (Nat.le_refl _) fun q hq => .inr (.inl hq)) (Nat.le_refl _)
  have nn : ∀ a b : W, a ≠ b → ¬ (a = b) := fun _ _ h => h
  refine hk _ y6 x6 ⟨?_, ?_, ⟨o, ?_, ?_⟩, ?_⟩
  · have : (upd1 s5.mem 292057776184 l2) 292057776176 = l := by
      rw [upd1_ne _ _ (by decide), y5'.ps _ (by unfold Pst; decide) id]; exact upd1_self s3.mem 292057776176 l
    show y6.Nms (upd1 s5.mem 292057776184 l2 292057776176) ns
    rw [this]
    obtain ⟨p, p1, p2⟩ := h3
    exact ⟨p, p1, (y6' 0).q.nml _ _ (y5'.q.nml _ _ ((y4' 0).q.nml _ _ p2))⟩
  · show y6.Ls (upd1 s5.mem 292057776184 l2 292057776184) _
    rw [upd1_self]; exact (y6' 0).lvs h5
  · exact ((x6.lt (S := fun _ => False) fun q hq => hq.ntb.1).hw _ (by decide) (by unfold TbA; decide) id).trans c1
  · show upd1 s5.mem 292057776184 l2 292057776192 = _
    rw [upd1_ne _ _ (by decide), y5'.ps _ (by unfold Pst; decide) id]
    show upd1 s3.mem 292057776176 l 292057776192 = _
    rw [upd1_ne _ _ (by decide), y3'.ps _ (by unfold Pst; decide) id]
    show upd1 (upd1 s.mem 292057776192 (292326211584 + o <<< (2 : Nat))) 292057776200 (nw ns.length) 292057776192 = _
    rw [upd1_ne _ _ (by decide), upd1_self]
  · show upd1 s5.mem 292057776184 l2 292057776200 = _
    rw [upd1_ne _ _ (by decide), y5'.ps _ (by unfold Pst; decide) id]
    show upd1 s3.mem 292057776176 l 292057776200 = _
    rw [upd1_ne _ _ (by decide), y3'.ps _ (by unfold Pst; decide) id]
    show upd1 (upd1 s.mem 292057776192 (292326211584 + o <<< (2 : Nat))) 292057776200 (nw ns.length) 292057776200 = _
    rw [upd1_self]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rd_names
#print axioms ConPanqueque.Lift.Front.rd_lps
