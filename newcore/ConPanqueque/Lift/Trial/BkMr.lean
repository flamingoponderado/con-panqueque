import ConPanqueque.Lift.Trial.BkMq

/-!
# Trial: the level parameters of a rule's constructor

What the link check of a pinned block does for one rule: the constructor is looked up by its name (**`Kx.named`**), and its level parameters are compared with those of the pin's constructor, read through the recursor's renaming (**`Kx.linkPs`**).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN QP2)
open NM.Blk
open ConPanqueque.Lift.Txt (wp_for)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- An instance on a level. -/
theorem subst_mk' (u : Level) {ps : List Name} {us : List Level} (h : us.length = ps.length) : Level.subst (NM.Inst.mk' ps us).ps (NM.Inst.mk' ps us).us u = Level.subst ps us u := by
  cases ps with
  | nil => obtain rfl : us = [] := List.length_eq_zero_iff.mp h; rfl
  | cons => rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- The word of a list of names determines it. -/
theorem Kx.Nms.uniq {x : Kx V G g0 s} {w : W} {ps ps' : List Name} (h : x.Nms w ps) (h' : x.Nms w ps') : ps = ps' := by
  obtain ⟨o, a1, a2, a3, a4⟩ := x.nmsRow h
  obtain ⟨o', a1', a2', a3', a4'⟩ := x.nmsRow h'
  obtain rfl : o = o' := Option.some.inj (a1.symm.trans a1')
  have e : ps.length = ps'.length := nw_inj32 (by omega) (by omega) (Option.some.inj (a2.symm.trans a2'))
  refine List.ext_getElem e fun j h1 h2 => ?_
  obtain ⟨v, b1, b2⟩ := a4 j h1
  obtain ⟨v', b1', b2'⟩ := a4' j h2
  obtain rfl : v = v' := Option.some.inj (b1.symm.trans b1')
  exact b2.uniq b2'

/-- A parameter. -/
theorem Kx.lvpj (x : Kx V G g0 s) {a : W} {n : Name} (h : x.Nj a n) : wp (Nm.l_lv_mk C 4 a 0) (x.Ret NoW fun w _ y => y.Lv w (.param n)) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := h
  refine ((Blt.lvparam (Q0 := x.Q) (p := k) hk (x.via (Z := NoW) (L := []) (fun _ h => nomatch h)))).imp (fun w s2 q => ?_) fun _ _ _ h => h
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ q (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, h5.2⟩

/-- **An instance**: the id `i` stands for `K`. -/
def Kx.InK (x : Kx V G g0 s) (i : Nat) (K : NM.Inst) : Prop := InsI i K x.g s x.Q

theorem Kx.Le.inK {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {i : Nat} {K : NM.Inst} (hd : x.InK i K) : y.InK i K := Kept.keep (Z := VolA) (R := InsI i K) _ _ h.q hd

/-- **`linst`.** -/
theorem Kx.linst (x : Kx V G g0 s) {i : Nat} {K : NM.Inst} {l : W} {u : Level} (hi : x.InK i K) (hl : x.Lv l u) : wp (Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [l, nw i]) (x.Ret NoW fun w _ y => y.Lv w (Level.subst K.ps K.us u)) X s := by
  have h0 : Blt V NoW (And2 (And2 (InsI i K) (LvR l u)) XoT) x.Q (fun _ => True) [] s := .start x.Q ⟨⟨hi, hl⟩, x.tab _ (List.mem_cons_self ..)⟩ fun _ => trivial
  haveI : Has (And2 (And2 (InsI (G := G) i K) (LvR l u)) XoT) (InsI i K) := ⟨fun _ h => h.1.1⟩
  haveI : Has (And2 (And2 (InsI (G := G) i K) (LvR l u)) XoT) (LvR l u) := ⟨fun _ h => h.1.2⟩
  refine (h0.linst (K := K) (u := u)).imp (fun w s2 q => ?_) fun _ _ _ h => h
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ q (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, h5.2⟩

/-- **`inst_mk`.** -/
theorem Kx.instMk (x : Kx V G g0 s) {p u : W} {ps : List Name} {us : List Level} (hp : x.Nms p ps) (hu : x.Lz u us) :
    wp (Nm.l_inst_mk C p u) (x.Ret NoW fun w _ y => ∃ i, w = nw i ∧ i ≤ 2 ^ 27 ∧ y.InK i (NM.Inst.mk' ps us) ∧ y.Q.fs.atoms.inst 0 = NM.Inst.id) X s := by
  obtain ⟨p, rfl, hp⟩ := hp
  obtain ⟨j, rfl, hj, rfl⟩ := hu
  refine (x.Q.instMk hp hj).imp (fun w s2 ⟨Q', i, q1, e2, i27, hI, h0⟩ => ?_) fun _ _ _ q => q
  obtain ⟨y, y1, -, -, -, -, y4, y5⟩ := x.backQ (Z := NoW) (R := And2 (And2 NoR XoT) (And2 (InsI i (NM.Inst.mk' ps (x.Q.fs.atoms.lvls j))) fun _ _ Q => Q.fs.atoms.inst 0 = NM.Inst.id)) (P := fun _ => True) (L := [])
    ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, hI, h0⟩, fun p hp => nomatch hp⟩ (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, y1 _, i, e2, i27, y4, y5⟩

/-- **`pk_named`**: the first row with the name. -/
theorem Kx.named (x : Kx V G g0 s) {b : Nat} (B : PbB b) {cs : List ConstantInfo} (h : x.PbK b cs) {c : Nat} (hc : c < G.nnm) :
    wp (Nm.l_pk_named C (nw b) (nw c)) (x.Rd fun r => r ≠ 0 → ∃ i, ∃ hi : i < cs.length, r = nw (b + 64 + 64 * i) ∧ constNamed? cs (x.Q.fs.atoms.name c) = some cs[i]) X s := by
  have nl := h.nle
  have o1 := B.lo; have o2 := B.hi; have o3 := B.b8
  have bd := x.Q.inv.nam.bd
  have h0 : ld64 C s.mem (nw b) = some (nw cs.length) := (glb G.hA _ _ (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega)).trans (congrArg some h.n)
  dsimp only [Nm.l_pk_named, Nm.s_pk_named]
  refine wp_ev h0 (wp_retS (wp_seqS (wp_for (fun i vs s1 => vs = [nw i, nw cs.length, nw b, nw c] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∀ j (hj : j < cs.length), j < i → cs[j].name ≠ x.Q.fs.atoms.name c) cs.length (by omega) ?_ ?_ ?_ ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩)))
  · rintro i vs s1 ⟨rfl, -⟩; rfl
  · rintro i vs s1 hi ⟨rfl, m1, f1, hn⟩
    have ea : nw b + 64 + nw i <<< (6 : Nat) = nw (b + 64 + 64 * i) := by
      rw [nw_shl, show nw b + 64 = nw (b + 64) from Stores.nw_add _ _, Stores.nw_add]; congr 1; omega
    obtain ⟨j, j1, j2, j3⟩ := ((h.row i hi).cv).1.name
    refine wp_ev (a := nw j) (by show ld32 C s1.mem (nw b + 64 + nw i <<< (6 : Nat) + 4) = _; rw [ea, m1, show nw (b + 64 + 64 * i) + 4 = nw (b + 64 + 64 * i + 4) from Stores.nw_add _ _]; exact j3) (wp_ite (fun e => ?_) fun e => ?_)
    · have e' : j = c := nw_inj32 (by omega) (by omega) e
      subst e'
      refine show wp (PM.pure (SR.retv _)) _ X _ from wp_pure (X := X) ⟨fun _ => ⟨i, hi, ea, ?_⟩, m1, f1⟩
      unfold constNamed?
      refine List.find?_eq_some_iff_getElem.2 ⟨by rw [beq_iff_eq]; exact j2.symm, i, hi, rfl, fun k hk => ?_⟩
      have := hn k (by omega) hk
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact this
    · refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show [nw i + 1, _, _, _] = _; rw [nwPl1], m1, f1, fun k hk hki => ?_⟩
      by_cases q : k = i
      · subst q
        intro z
        exact e (congrArg nw (x.Q.inv.inj.name _ _ (j2.trans z)))
      · exact hn k hk (by omega)
  · rintro vs s1 ⟨rfl, m1, f1, -⟩
    exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨fun e => absurd rfl e, m1, f1⟩

/-- One name of a list, by the row that has the list. -/
theorem Kx.lpAt (x : Kx V G g0 s) {ps : List Name} {q : W} (hq : x.Nms q ps) {i : Nat} (hi : i < ps.length) : ∃ o v : W, ld32 C s.mem (91268055040 + q <<< (4 : Nat)) = some o ∧ ld32 C s.mem (92341796864 + (o + nw i) <<< (2 : Nat)) = some v ∧ x.Nj v ps[i] := by
  obtain ⟨o, o1, -, -, o4⟩ := x.nmsRow hq
  obtain ⟨v, v1, v2⟩ := o4 i hi
  refine ⟨o, v, o1, ?_, v2⟩
  rw [show 92341796864 + (o + nw i) <<< (2 : Nat) = ad4 (92341796864 + o <<< (2 : Nat)) i by unfold ad4; rw [shl_dist, BitVec.add_assoc]]
  exact v1

/-- What one rule's comparison finds after `n` parameters. -/
def LinkN (K : NM.Inst) (c p : List Name) (n : Nat) : Prop := ∀ j (h : j < c.length) (h' : j < p.length), j < n → Level.param c[j] = Level.subst K.ps K.us (.param p[j])

set_option maxHeartbeats 2000000 in
/-- **The parameters of a constructor and of the pin's constructor.** -/
theorem Kx.linkPs (x : Kx V G g0 s) {A1 A2 : Nat} {c p : List Name} {q1 q2 : W} {i0 : Nat} {K : NM.Inst} {nr b : W} {r : List W}
    (a1 : A1 % 4 = 0 ∧ 301721452544 ≤ A1 ∧ A1 + 8 < 303063629824) (a2 : A2 % 4 = 0 ∧ 301721452544 ≤ A2 ∧ A2 + 8 < 303063629824) (h1 : ld32 C s.mem (nw (A1 + 8)) = some q1) (h2 : ld32 C s.mem (nw (A2 + 8)) = some q2) (l1 : x.Nms q1 c) (l2 : x.Nms q2 p)
    (he : c.length = p.length) (hc : c.length < 2 ^ 31) (hi : x.InK i0 K) (i27 : i0 ≤ 2 ^ 27) (h0 : i0 = 0 → K = NM.Inst.id) :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 8)) fun y => PM.ev (fun s => ld32 C s.mem (91268055040 + y <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (92341796864 + (y + x.getD 0 0) <<< (2 : Nat))) fun y =>
        (Nm.l_lv_mk C 4 y 0).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (91268055040 + v <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (92341796864 + (v + x.getD 0 0) <<< (2 : Nat))) fun v =>
          PM.popS List.tail ((Nm.l_lv_mk C 4 v 0).call (fun w_3 => PM.popS List.tail ((if x.getD 6 0 = 0 then PM.pure (SR.norm (w_3 :: w :: x)) else (Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [w_3, x.getD 6 0]).call (fun w_4 => PM.pure (SR.norm (w_4 :: w :: x))) PM.throw).seqS fun x =>
            if x.getD 1 0 ≠ x.getD 0 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw)) PM.throw)
      (0 :: nw c.length :: nw A2 :: nw A1 :: nr :: b :: nw i0 :: r))
      (fun q s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (q = .retv 0 ∨ q = .norm (nw c.length :: nw c.length :: nw A2 :: nw A1 :: nr :: b :: nw i0 :: r) ∧ LinkN K c p c.length)) X s := by
  refine wp_for (fun i vs s1 => vs = nw i :: nw c.length :: nw A2 :: nw A1 :: nr :: b :: nw i0 :: r ∧ ∃ y : Kx V G g0 s1, x.Le x.top NoW y ∧ LinkN K c p i) c.length (by omega) ?_ ?_ ?_ ⟨rfl, x, .refl _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s1 ⟨rfl, -⟩; rfl
  · rintro i vs s1 hi' ⟨rfl, y, xy, hN⟩
    have rd : ∀ {s' : St σ} (z : Kx V G g0 s'), x.Le x.top NoW z → ld32 C s'.mem (nw A1 + 8) = some q1 ∧ ld32 C s'.mem (nw A2 + 8) = some q2 := fun z l => by
      rw [show nw A1 + 8 = nw (A1 + 8) from Stores.nw_add _ _, show nw A2 + 8 = nw (A2 + 8) from Stores.nw_add _ _]
      have e1 : (nw (A1 + 8)).toNat = A1 + 8 := nw64' (by omega)
      have e2 : (nw (A2 + 8)).toNat = A2 + 8 := nw64' (by omega)
      exact ⟨(l.pb32 (by omega) (by omega) (by omega)).trans h1, (l.pb32 (by omega) (by omega) (by omega)).trans h2⟩
    obtain ⟨o, v, v1, v2, v3⟩ := y.lpAt (xy.nms l1) hi'
    refine wp_ev (a := q1) (rd y xy).1 (wp_ev (a := o) v1 (wp_ev (a := v) v2 ?_))
    refine y.dec.call (y.dec.dec.lvpj v3) fun lc s2 z z1 z2 => ?_
    have xz : x.Le x.top NoW z := xy.trans (y.le_dec.trans z1 (Nat.le_refl _)) xy.top
    obtain ⟨o', v', v1', v2', v3'⟩ := z.lpAt (xz.nms l2) (show i < p.length by omega)
    refine wp_ev (a := q2) (rd z xz).2 (wp_ev (a := o') v1' (wp_ev (a := v') v2' (wp_popS ?_)))
    refine z.call (z.dec.lvpj v3') fun lp s3 u u1 u2 => wp_popS ?_
    have xu : x.Le x.top NoW u := xz.trans u1 xz.top
    refine wp_seqI (fun vs s4 => ∃ (l : W) (t : Kx V G g0 s4), vs = l :: lc :: nw i :: nw c.length :: nw A2 :: nw A1 :: nr :: b :: nw i0 :: r ∧ x.Le x.top NoW t ∧ t.Lv lc (.param c[i]) ∧ t.Lv l (Level.subst K.ps K.us (.param (p[i]'(by omega))))) (wp_ite (fun e => ?_) fun e => ?_) ?_
    · have e0 : i0 = 0 := nw_inj32 (by omega) (by decide) e
      refine wp_pure ⟨lp, u, rfl, xu, u1.lv z2, ?_⟩
      rw [h0 e0]; exact u2
    · refine u.call (u.dec.linst ((xu.trans u.le_dec xu.top).inK hi) u2) fun l s4 t t1 t2 => wp_pure ⟨l, t, rfl, xu.trans t1 xu.top, t1.lv (u1.lv z2), t2⟩
    · rintro _ s4 ⟨l, t, rfl, xt, t1, t2⟩
      refine wp_ite (fun _ => ?_) fun e => ?_
      · exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨t, xt, .inl rfl⟩
      · refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show (nw i + 1) :: _ = _; rw [nwPl1], t, xt, fun j h h' hj => ?_⟩
        by_cases c0 : j = i
        · subst c0
          have e : lc = l := Classical.byContradiction e
          subst e
          exact t1.fun t2
        · exact hN j h h' (by omega)
  · rintro vs s1 ⟨rfl, y, xy, hN⟩
    exact ⟨y, xy, .inr ⟨rfl, hN⟩⟩

/-- **The comparison of a rule's constructor, put together.** -/
theorem pinLinkOk_of {R Rp c p : List Name} (hl : R.length = Rp.length) (he : c.length = p.length) (h : LinkN (NM.Inst.mk' Rp (R.map .param)) c p c.length) : pinLinkOk R Rp c p = true := by
  unfold pinLinkOk
  rw [beq_iff_eq]
  refine List.ext_getElem (by rw [List.length_map, List.length_map, he]) fun j h1 h2 => ?_
  rw [List.length_map] at h1 h2
  rw [List.getElem_map, List.getElem_map, h j h1 h2 h1, subst_mk' _ (by rw [List.length_map]; exact hl)]

/-- What the comparison of the first `n` rules finds. -/
def RuleL (R Rp : List Name) (cs ds : List ConstantInfo) (rs : List RecRule) (n : Nat) : Prop := ∀ j (h : j < rs.length), j < n →
  (match constNamed? cs rs[j].ctor, constNamed? ds rs[j].ctor with
    | some C, some Cp => pinLinkOk R Rp C.toConstantVal.levelParams Cp.toConstantVal.levelParams
    | _, _ => false) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The rules of the pin's recursor.** -/
theorem Kx.linkRules (x : Kx V G g0 s) {b1 b2 : Nat} (B1 : PbB b1) (B2 : PbB b2) {cs ds : List ConstantInfo} (h1 : x.PbK b1 cs) (h2 : x.PbK b2 ds) {rs : List RecRule} {o : Nat} (ho : o + rs.length ≤ 1048576)
    (hr : ∀ j (h : j < rs.length), PbRu C x.Q.fs.atoms.name G.nnm s.mem x.D (b2 + 67108864 + 12 * (o + j)) rs[j]) {R Rp : List Name} (hl : R.length = Rp.length) {i0 : Nat} (hi : x.InK i0 (NM.Inst.mk' Rp (R.map .param))) (i27 : i0 ≤ 2 ^ 27) (h0 : i0 = 0 → NM.Inst.mk' Rp (R.map .param) = NM.Inst.id)
    {us z5 z6 z7 z8 z9 z10 z11 : W} :
    wp (PM.while (fun x1 _ => some (if x1.getD 4 0 < x1.getD 0 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun y => (Nm.l_pk_named C (x.getD 12 0) y).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v => PM.popS List.tail ((Nm.l_pk_named C (x.getD 13 0) v).call (fun w_2 =>
        if w = 0 then PM.pure (SR.retv 0) else if w_2 = 0 then PM.pure (SR.retv 0) else PM.ev (fun x => ld32 C x.mem (w + 12)) fun v => PM.ev (fun s => ld32 C s.mem (w_2 + 12)) fun v_3 => if v ≠ v_3 then PM.pure (SR.retv 0) else
          PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0))
            (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 8)) fun y => PM.ev (fun s => ld32 C s.mem (91268055040 + y <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (92341796864 + (y + x.getD 0 0) <<< (2 : Nat))) fun y =>
              (Nm.l_lv_mk C 4 y 0).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (91268055040 + v <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (92341796864 + (v + x.getD 0 0) <<< (2 : Nat))) fun v =>
                PM.popS List.tail ((Nm.l_lv_mk C 4 v 0).call (fun w_3 => PM.popS List.tail ((if x.getD 6 0 = 0 then PM.pure (SR.norm (w_3 :: w :: x)) else (Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [w_3, x.getD 6 0]).call (fun w_4 => PM.pure (SR.norm (w_4 :: w :: x))) PM.throw).seqS fun x =>
                  if x.getD 1 0 ≠ x.getD 0 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw)) PM.throw)
            (0 :: v :: w_2 :: w :: x)).seqS fun x => PM.pure (SR.norm ((x.set 5 (x.getD 5 0 + 12)).set 8 (x.getD 8 0 + 1))))) PM.throw)) PM.throw)
      [nw rs.length, nw (b2 + 67108864 + 12 * o), nw i0, us, 0, z5, z6, z7, z8, z9, z10, z11, nw b1, nw b2])
      (fun q s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (q = .retv 0 ∨ (∃ b' j', q = .norm [nw rs.length, b', nw i0, us, j', z5, z6, z7, z8, z9, z10, z11, nw b1, nw b2]) ∧ RuleL R Rp cs ds rs rs.length)) X s := by
  have n1 := h1.nle; have n2 := h2.nle
  have o1 := B1.lo; have o2 := B1.hi; have o3 := B1.b8; have p1 := B2.lo; have p2 := B2.hi; have p3 := B2.b8
  have la : ∀ {m : W → W} {a o : Nat} {v : Option W}, ld32 C m (nw (a + o)) = v → ld32 C m (nw a + nw o) = v := fun h => by rw [Stores.nw_add]; exact h
  refine wp_for (fun j vs s1 => vs = [nw rs.length, nw (b2 + 67108864 + 12 * (o + j)), nw i0, us, nw j, z5, z6, z7, z8, z9, z10, z11, nw b1, nw b2] ∧ ∃ y : Kx V G g0 s1, x.Le x.top NoW y ∧ RuleL R Rp cs ds rs j) rs.length (by omega) ?_ ?_ ?_ ⟨rfl, x, .refl _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro j vs s1 ⟨rfl, -⟩; rfl
  · rintro j vs s1 hj ⟨rfl, y, xy, hN⟩
    have K1 := xy.pbru (hr j hj) (by omega) (by omega) (by omega)
    obtain ⟨c, c1, c2, c3⟩ := K1.ctor
    generalize hD : b2 + 67108864 + 12 * (o + j) = D at *
    have hy1 := xy.pbk h1 B1; have hy2 := xy.pbk h2 B2
    refine wp_ev (a := nw c) c3 (y.dec.callR (y.dec.dec.named B1 hy1 c1) fun w s2 y2 l2 t2 m2 f1 => ?_)
    refine wp_ev (a := nw c) (by show ld32 C s2.mem (nw D) = _; rw [m2]; exact c3) (wp_popS ?_)
    have l2' : ∀ k Z, y.Le k Z y2 := fun k Z => y.le_dec.trans (l2 k Z) (Nat.le_refl _)
    refine y2.callR (y2.dec.named B2 ((l2' 0 NoW).pbk hy2 B2) c1) fun w' s3 y3 l3 t3 m3 f2 => ?_
    have xy3 : x.Le x.top NoW y3 := (xy.trans (l2' _ _) (Nat.le_refl _)).trans (l3 x.top NoW) (Nat.le_refl _)
    refine wp_ite (fun _ => ?_) fun w0 => wp_ite (fun _ => ?_) fun w0' => ?_
    · exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨y3, xy3, .inl rfl⟩
    · exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨y3, xy3, .inl rfl⟩
    obtain ⟨i1, hi1, rfl, g1⟩ := f1 w0
    obtain ⟨i2, hi2, rfl, g2⟩ := f2 w0'
    have e2 : y2.Q.fs.atoms.name c = rs[j].ctor := by rw [(l2' 0 NoW).q.name]; exact c2
    have g1 : constNamed? cs rs[j].ctor = some cs[i1] := by rw [← c2]; exact g1
    have g2 : constNamed? ds rs[j].ctor = some ds[i2] := by rw [← e2]; exact g2
    obtain ⟨d1, -⟩ := ((xy3.pbk h1 B1).row i1 hi1).cv
    obtain ⟨d2, -⟩ := ((xy3.pbk h2 B2).row i2 hi2).cv
    generalize hA1 : b1 + 64 + 64 * i1 = A1 at *
    generalize hA2 : b2 + 64 + 64 * i2 = A2 at *
    obtain ⟨q1, -, q11, q12⟩ := d1.lps
    obtain ⟨q2, -, q21, q22⟩ := d2.lps
    obtain ⟨-, -, -, L1, -⟩ := y3.nmsRow (w := nw q1) ⟨q1, rfl, q11⟩
    obtain ⟨-, -, -, L2, -⟩ := y3.nmsRow (w := nw q2) ⟨q2, rfl, q21⟩
    refine wp_ev (a := nw cs[i1].toConstantVal.levelParams.length) (la (a := A1) (o := 12) d1.nlps) (wp_ev (a := nw ds[i2].toConstantVal.levelParams.length) (la (a := A2) (o := 12) d2.nlps) (wp_ite (fun _ => ?_) fun e => ?_))
    · exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨y3, xy3, .inl rfl⟩
    have E : cs[i1].toConstantVal.levelParams.length = ds[i2].toConstantVal.levelParams.length := nw_inj32 (by omega) (by omega) (Classical.byContradiction e)
    refine wp_popS (wp_seqS ((y3.linkPs (A1 := A1) (A2 := A2) (nr := nw rs.length) (b := nw D) (r := [us, nw j, z5, z6, z7, z8, z9, z10, z11, nw b1, nw b2]) (by omega) (by omega) q12 q22 ⟨q1, rfl, q11⟩ ⟨q2, rfl, q21⟩ E (by omega) (xy3.inK hi) i27 h0).imp ?_ fun _ _ _ q => q))
    rintro _ s4 ⟨z, z1, rfl | ⟨rfl, hL⟩⟩
    · exact ⟨z, xy3.trans z1 xy3.top, .inl rfl⟩
    · refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨?_, z, xy3.trans z1 xy3.top, fun k hk hkj => ?_⟩
      · show [_, nw D + 12, _, _, nw j + 1, _, _, _, _, _, _, _, _, _] = _
        rw [nwPl1, show nw D + 12 = nw (D + 12) from Stores.nw_add _ _, show D + 12 = b2 + 67108864 + 12 * (o + (j + 1)) by omega]
      · by_cases c0 : k = j
        · subst c0
          rw [g1, g2]
          exact pinLinkOk_of hl E hL
        · exact hN k hk (by omega)
  · rintro vs s1 ⟨rfl, y, xy, hN⟩
    exact ⟨y, xy, .inr ⟨⟨_, _, rfl⟩, hN⟩⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.linst
#print axioms ConPanqueque.Lift.Front.Kx.instMk
#print axioms ConPanqueque.Lift.Front.Kx.named
#print axioms ConPanqueque.Lift.Front.Kx.linkPs
#print axioms ConPanqueque.Lift.Front.Kx.linkRules
