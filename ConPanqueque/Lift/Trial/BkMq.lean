import ConPanqueque.Lift.Trial.BkMo

/-!
# Trial: a row is compared with a pinned row

**`Kx.pinCopy`**: `pk_pin_copy` answers with 1 only if the row's constant is the pin at its own level parameters (`pinCopyOk`).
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

/-- The kind of a packed constant. -/
def kdI : ConstantInfo → Nat
  | .indInfo .. => 4
  | .ctorInfo .. => 5
  | .recInfo .. => 6
  | _ => 0

theorem _root_.ConPanqueque.Lift.Front.PbRow.cv {C : Ctx} {nl : Nat → List Name → Prop} {f : Nat → Name} {nnm : Nat} {m : W → W} {D : W → Expr → Prop} {Ru : Nat → RecRule → Prop} {a : Nat} {ci : ConstantInfo} (h : PbRow C nl f nnm m D Ru a ci) :
    PbCv C nl f nnm m D a (kdI ci) ci.toConstantVal ∧ kdI ci < 7 := by
  cases ci with
  | indInfo cv c => exact ⟨h, by show 4 < 7; decide⟩
  | ctorInfo cv a b T => exact ⟨h.1, by show 5 < 7; decide⟩
  | recInfo cv a b k r => exact ⟨h.1, by show 6 < 7; decide⟩
  | axiomInfo => exact h.elim
  | defnInfo => exact h.elim
  | thmInfo => exact h.elim

/-- What the rest of the comparison finds. -/
def RestOk (ps : List Name) (us : List Level) : ConstantInfo → ConstantInfo → Prop
  | .indInfo .., .indInfo .. => True
  | .ctorInfo _ a b T, .ctorInfo _ a' b' T' => a = a' ∧ b = b' ∧ T = T'
  | .recInfo _ a b k r, .recInfo _ a' b' k' r' => a = a' ∧ b = b' ∧ k = k' ∧ r.length = r'.length ∧ ∀ x (h : x < r.length) (h' : x < r'.length), r[x].ctor = r'[x].ctor ∧ r[x].nfields = r'[x].nfields ∧ r[x].fire = .plain ∧ r'[x].fire = .plain ∧ r[x].rhs = r'[x].rhs.instantiateLevelParams ps us
  | _, _ => False

theorem listBeq_of {α : Type} {f : α → α → Bool} : ∀ {l l' : List α}, l.length = l'.length → (∀ x (h : x < l.length) (h' : x < l'.length), f l[x] l'[x] = true) → listBeqBy f l l' = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, b :: l', h, k => by
    simp only [listBeqBy, Bool.and_eq_true]
    exact ⟨k 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), listBeq_of (Nat.succ.inj h) fun x h1 h2 => k (x + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

/-- **The comparison, put together.** -/
theorem pinCopyOk_of {ci pin : ConstantInfo} (hn : ci.toConstantVal.name = pin.toConstantVal.name) (hl : ci.toConstantVal.levelParams.length = pin.toConstantVal.levelParams.length) (nd : Name.nodup ci.toConstantVal.levelParams = true)
    (ht : ci.toConstantVal.type = pin.toConstantVal.type.instantiateLevelParams pin.toConstantVal.levelParams (ci.toConstantVal.levelParams.map .param)) (hr : RestOk pin.toConstantVal.levelParams (ci.toConstantVal.levelParams.map .param) ci pin) : pinCopyOk ci pin = true := by
  unfold pinCopyOk
  dsimp only
  rw [nd, hl, beq_self_eq_true, Bool.true_and, Bool.true_and]
  have hv : ci.toConstantVal.beqP (pin.toConstantVal.atLps ci.toConstantVal.levelParams) = true := by
    simp only [ConstantVal.beqP, ConstantVal.atLps, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hn, trivial⟩, ht⟩
  cases ci <;> cases pin <;> try exact hr.elim
  · exact hv
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [ConstantInfo.atLps, pinAgrees, ConstantInfo.beqP, Bool.and_eq_true, beq_iff_eq, _root_.and_true]
    exact hv
  · obtain ⟨rfl, rfl, rfl, r1, r2⟩ := hr
    simp only [ConstantInfo.atLps, pinAgrees, ConstantInfo.beqP, Bool.and_eq_true, beq_iff_eq, _root_.and_true]
    refine ⟨hv, listBeq_of (by rw [List.length_map]; exact r1) fun x h h' => ?_⟩
    rw [List.length_map] at h'
    obtain ⟨a1, a2, a3, a4, a5⟩ := r2 x h h'
    rw [List.getElem_map]
    simp only [RecRule.beqP, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨a1, a2⟩, ?_⟩, a5⟩
    rw [a3, a4]; rfl

/-- The base of a packed block. -/
structure PbB (base : Nat) : Prop where
  b8 : base % 8 = 0
  lo : 301721452544 ≤ base
  hi : base + 268435456 ≤ 303063629824

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **A packed block**, in a state of the block checker. -/
def Kx.PbK (x : Kx V G g0 s) (base : Nat) (cs : List ConstantInfo) : Prop := PbAt C x.Q.S.nm x.Q.fs.atoms.name G.nnm s.mem x.D base cs

theorem Kx.Le.pbk {k : Nat} {x : Kx V G g0 s} {y : Kx V G g0 s'} (l : x.Le k NoW y) {base : Nat} {cs : List ConstantInfo} (h : x.PbK base cs) (hb : PbB base) : y.PbK base cs := by
  have := PbAt.keep (D' := y.D) (nl' := y.Q.S.nm) h hb.b8 (by have := hb.hi; omega) (fun p ps => l.q.nml p ps) (fun w e => l.den) fun q q1 q2 => l.pb ⟨Nat.le_trans hb.lo q1, Nat.lt_of_lt_of_le q2 hb.hi⟩
  unfold Kx.PbK; rw [l.q.name]; exact this

/-- A packed rule stays. -/
theorem Kx.Le.pbru {k : Nat} {x : Kx V G g0 s} {y : Kx V G g0 s'} (l : x.Le k NoW y) {a : Nat} {u : RecRule} (h : PbRu C x.Q.fs.atoms.name G.nnm s.mem x.D a u) (h4 : a % 4 = 0) (h1 : 301721452544 ≤ a) (h2 : a + 12 ≤ 303063629824) : PbRu C y.Q.fs.atoms.name G.nnm s'.mem y.D a u := by
  have m : ∀ i, i % 4 = 0 → i < 12 → ld32 C s'.mem (nw (a + i)) = ld32 C s.mem (nw (a + i)) := fun i i4 hi => by
    have e : (nw (a + i)).toNat = a + i := nw64' (by omega)
    exact l.pb32 (by omega) (by omega) (by omega)
  obtain ⟨⟨c, c1, c2, c3⟩, d1, d2, ⟨w, w1, w2⟩, p⟩ := h
  exact ⟨⟨c, c1, by rw [l.q.name]; exact c2, (m 0 rfl (by decide)).trans c3⟩, (m 4 rfl (by decide)).trans d1, d2, ⟨w, (m 8 rfl (by decide)).trans w1, l.den w2⟩, p⟩

theorem ruAd (b o : Nat) : nw b + 67108864 + (nw o <<< (3 : Nat) + nw o <<< (2 : Nat)) = nw (b + 67108864 + 12 * o) := by
  rw [nw_shl, nw_shl, Stores.nw_add, show nw b + 67108864 = nw (b + 67108864) from Stores.nw_add _ _, Stores.nw_add]
  congr 1; omega

theorem Fd_pk_pin_copy (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [112, 107, 95, 112, 105, 110, 95, 99, 111, 112, 121]) [a, b, c, d] = Nm.l_pk_pin_copy C a b c d := by unfold Fd; rw [Nm.F_pk_pin_copy hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`pk_pin_copy`.** -/
theorem Kx.pinCopy (x : Kx V G g0 s) {b1 b2 : Nat} (B1 : PbB b1) (B2 : PbB b2) {cs ds : List ConstantInfo} (h1 : x.PbK b1 cs) (h2 : x.PbK b2 ds) {i : Nat} (hi : i < cs.length) (hi' : i < ds.length) (hl : ds[i].toConstantVal.levelParams.length ≤ 48) :
    wp (Fd C Nm.prog (nm [112, 107, 95, 112, 105, 110, 95, 99, 111, 112, 121]) [nw (b1 + 64 + 64 * i), nw (b2 + 64 + 64 * i), nw b1, nw b2]) (x.Ret NoW fun r _ _ => r ≠ 0 → pinCopyOk cs[i] ds[i] = true) X s := by
  have n1 := h1.nle; have n2 := h2.nle
  have o1 := B1.lo; have o2 := B1.hi; have o3 := B1.b8; have p1 := B2.lo; have p2 := B2.hi; have p3 := B2.b8
  obtain ⟨c1, k1⟩ := (h1.row i hi).cv
  obtain ⟨c2, k2⟩ := (h2.row i hi').cv
  generalize hA1 : b1 + 64 + 64 * i = A1 at *
  generalize hA2 : b2 + 64 + 64 * i = A2 at *
  have la : ∀ {m : W → W} {a o : Nat} {v : Option W}, ld32 C m (nw (a + o)) = v → ld32 C m (nw a + nw o) = v := fun h => by rw [Stores.nw_add]; exact h
  rw [Fd_pk_pin_copy G.hctx]
  dsimp only [Nm.l_pk_pin_copy, Nm.s_pk_pin_copy]
  obtain ⟨j1, j11, j12, j13⟩ := c1.name
  obtain ⟨j2, j21, j22, j23⟩ := c2.name
  obtain ⟨q1, q11, q12, q13⟩ := c1.lps
  obtain ⟨q2, q21, q22, q23⟩ := c2.lps
  have bd := x.Q.inv.nam.bd
  have zero : ∀ (s' : St σ) (y : Kx V G g0 s'), x.Le x.top NoW y → (x.Ret NoW fun r _ _ => r ≠ 0 → pinCopyOk cs[i] ds[i] = true) 0 s' := fun s' y l => ⟨y, l, fun e => absurd rfl e⟩
  refine wp_ev (a := nw cs[i].toConstantVal.levelParams.length) (la (a := A1) (o := 12) c1.nlps) (wp_ev (a := nw (kdI cs[i])) c1.kind (wp_ev (a := nw (kdI ds[i])) c2.kind (wp_ite (fun _ => wp_pure (zero _ x (.refl _))) fun e1 => ?_)))
  refine wp_ev (a := nw j1) (la (a := A1) (o := 4) j13) (wp_ev (a := nw j2) (la (a := A2) (o := 4) j23) (wp_ite (fun _ => wp_pure (zero _ x (.refl _))) fun e2 => wp_ev (a := nw ds[i].toConstantVal.levelParams.length) (la (a := A2) (o := 12) c2.nlps) (wp_ite (fun _ => wp_pure (zero _ x (.refl _))) fun e3 => wp_ite (fun _ => wp_pure (zero _ x (.refl _))) fun e4 => ?_)))
  have E1 : kdI cs[i] = kdI ds[i] := nw_inj32 (by omega) (by omega) (Classical.byContradiction e1)
  have E2 : cs[i].toConstantVal.name = ds[i].toConstantVal.name := by
    rw [← j12, ← j22, nw_inj32 (by omega) (by omega) (Classical.byContradiction e2)]
  have l3 : cs[i].toConstantVal.levelParams.length ≤ 64 := by
    obtain ⟨-, -, -, l0, -⟩ := x.nmsRow (w := nw q1) ⟨q1, rfl, q12⟩
    refine Nat.not_lt.1 fun c => e4 (BitVec.lt_def.2 ?_)
    rw [nw_toNat (by omega)]; exact c
  have E3 : cs[i].toConstantVal.levelParams.length = ds[i].toConstantVal.levelParams.length := nw_inj32 (by omega) (by omega) (Classical.byContradiction e3)
  have nA1 : (nw A1).toNat = A1 := nw64' (by omega)
  have nA2 : (nw A2).toNat = A2 := nw64' (by omega)
  have eA8 : (nw A1 + 8).toNat = A1 + 8 := by rw [show nw A1 + 8 = nw (A1 + 8) from Stores.nw_add _ _, nw64' (by omega)]
  have NF := c1.name
  refine wp_retS (wp_seqI (fun vs s1 => vs = [nw cs[i].toConstantVal.levelParams.length, nw A1, nw A2, nw b1, nw b2] ∧ ∃ y : Kx V G g0 s1, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Tmp cs[i].toConstantVal.levelParams cs[i].toConstantVal.levelParams.length)
    (wp_popS ((x.tmpLoop (k := 0) (r := [nw A1, nw A2, nw b1, nw b2]) (a := nw A1) rfl (by omega) (by omega) (by omega) (la (a := A1) (o := 8) q13) ⟨q1, rfl, q12⟩ l3).imp (fun _ s1 ⟨e, y, y1, y2, _, y3⟩ => by subst e; exact ⟨rfl, y, y1, y2, y3⟩) fun _ _ _ q => q)) ?_)
  rintro _ s1 ⟨rfl, y, y1, y2, y3⟩
  nrm
  refine y.callR (y.dec.tmpNodup y3 l3) fun w s2 y' yl yt ym hnd => ?_
  have xy : x.Le x.top NoW y' := (y1 _).trans (yl x.top NoW) (Nat.le_refl _)
  have ret0 : ∀ {s' : St σ} (u : Kx V G g0 s'), x.Le x.top NoW u → (x.Ret NoW fun r _ _ => r ≠ 0 → pinCopyOk cs[i] ds[i] = true) 0 s' := fun u l => ⟨u, l, fun e => absurd rfl e⟩
  refine wp_ite (fun _ => wp_pure (ret0 y' xy)) fun w0 => wp_popS ?_
  have nd := hnd w0
  have T' : y'.Tmp cs[i].toConstantVal.levelParams cs[i].toConstantVal.levelParams.length := fun j hj hj' => by
    obtain ⟨v, v1, v2⟩ := y3 j hj hj'; exact ⟨v, by rw [ym]; exact v1, (yl 0 NoW).nj v2⟩
  refine y'.call (y'.dec.tmpParams T' (by omega)) fun us s3 z z1 z2 => ?_
  have xz : x.Le x.top NoW z := xy.trans z1 (Nat.le_of_eq (yt.trans y2).symm)
  have hz2 := xz.pbk h2 B2
  obtain ⟨c2z, -⟩ := (hz2.row i hi').cv
  rw [hA2] at c2z
  obtain ⟨w2, w21, w22⟩ := c2z.type
  obtain ⟨q2', q21', q22', q23'⟩ := c2z.lps
  refine wp_ev (a := w2) (la (a := A2) (o := 16) w21) (wp_ev (a := nw q2') (la (a := A2) (o := 8) q23') (wp_popS ?_))
  rw [Fd_xo_instlv G.hctx]
  refine z.call (z.dec.instlv w22 ⟨q2', rfl, q22'⟩ z2 (by rw [List.length_map]; exact E3)) fun w3 s4 u u1 u2 => ?_
  have xu : x.Le x.top NoW u := xz.trans u1 xz.top
  have r1 := (xu.pbk h1 B1).row i hi
  have r2 := (xu.pbk h2 B2).row i hi'
  rw [hA1] at r1; rw [hA2] at r2
  obtain ⟨w4, w41, w42⟩ := r1.cv.1.type
  refine wp_ev (a := w4) (la (a := A1) (o := 16) w41) (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e5 => ?_)
  have E4 : cs[i].toConstantVal.type = ds[i].toConstantVal.type.instantiateLevelParams ds[i].toConstantVal.levelParams (cs[i].toConstantVal.levelParams.map .param) := by
    obtain rfl := Classical.byContradiction e5
    exact (Bst.D.uniq u2 w42)
  have fin : RestOk ds[i].toConstantVal.levelParams (cs[i].toConstantVal.levelParams.map .param) cs[i] ds[i] → pinCopyOk cs[i] ds[i] = true := pinCopyOk_of E2 E3 nd E4
  have Ls := u1.lvs z2
  have L48 : ds[i].toConstantVal.levelParams.length = (cs[i].toConstantVal.levelParams.map Level.param).length := by rw [List.length_map]; exact E3.symm
  clear hz2 c2z w21 w22 q21' q22' q23' w41 w42 h1 h2 c1 c2 NF hnd nd T' y3 e4 e5 E4 E2 E3 l3 j12 j13 j22 j23 q12 q13 q22 q23
  revert ret0 r1 r2 fin Ls L48 E1
  generalize cs[i] = ci
  generalize ds[i] = pin
  intro E1 ret0 r1 r2 fin Ls L48
  have ret1 : ∀ {s' : St σ} (v : Kx V G g0 s') (r : W), x.Le x.top NoW v → RestOk pin.toConstantVal.levelParams (ci.toConstantVal.levelParams.map .param) ci pin → (x.Ret NoW fun r _ _ => r ≠ 0 → pinCopyOk ci pin = true) r s' := fun v r l h => ⟨v, l, fun _ => fin h⟩
  refine wp_ev (a := nw (kdI ci)) r1.cv.1.kind ?_
  cases ci with
  | axiomInfo => exact r1.elim
  | defnInfo => exact r1.elim
  | thmInfo => exact r1.elim
  | indInfo cv c =>
    cases pin with
    | indInfo cv' c' => exact wp_ite (fun _ => wp_pure (ret1 u _ xu trivial)) fun e => absurd rfl e
    | _ => first | exact r2.elim | (dsimp only [kdI] at E1; omega)
  | ctorInfo cv a b T =>
    refine wp_ite (fun e => absurd e (by show ¬ (nw 5 = 4); decide)) fun _ => ?_
    cases pin with
    | ctorInfo cv' a' b' T' =>
      obtain ⟨-, a1, a2, a3, a4, t, t1, t2, t3⟩ := r1
      obtain ⟨-, a1', a2', a3', a4', t', t1', t2', t3'⟩ := r2
      refine wp_ev (a := nw a) (la (a := A1) (o := 20) a1) (wp_ev (a := nw a') (la (a := A2) (o := 20) a1') (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e1 => ?_))
      refine wp_ev (a := nw b) (la (a := A1) (o := 24) a3) (wp_ev (a := nw b') (la (a := A2) (o := 24) a3') (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e2 => ?_))
      refine wp_ite (fun _ => ?_) fun e => absurd rfl e
      refine wp_ev (a := nw t) (la (a := A1) (o := 32) t3) (wp_ev (a := nw t') (la (a := A2) (o := 32) t3') (wp_pure ⟨u, xu, fun e3 => fin ⟨?_, ?_, ?_⟩⟩))
      · exact nw_inj32 a2 a2' (Classical.byContradiction e1)
      · exact nw_inj32 a4 a4' (Classical.byContradiction e2)
      · rw [← t2, ← t2', nw_inj32 (by omega) (by omega) (Classical.byContradiction fun q => e3 (ite_eq_right q))]
    | _ => first | exact r2.elim | (dsimp only [kdI] at E1; omega)
  | recInfo cv a b k rs =>
    refine wp_ite (fun e => absurd e (by show ¬ (nw 6 = 4); decide)) fun _ => ?_
    cases pin with
    | recInfo cv' a' b' k' rs' =>
      have R1 := r1; have R2 := r2
      obtain ⟨-, a1, a2, a3, a4, a5, a6, o, a7, a8, a9⟩ := r1
      obtain ⟨-, a1', a2', a3', a4', a5', a6', o', a7', a8', a9'⟩ := r2
      refine wp_ev (a := nw a) (la (a := A1) (o := 20) a1) (wp_ev (a := nw a') (la (a := A2) (o := 20) a1') (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e1 => ?_))
      refine wp_ev (a := nw b) (la (a := A1) (o := 24) a3) (wp_ev (a := nw b') (la (a := A2) (o := 24) a3') (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e2 => ?_))
      refine wp_ite (fun e => absurd e (by show ¬ (nw 6 = 5); decide)) fun _ => ?_
      refine wp_ev (la (a := A1) (o := 28) a5) (wp_ev (la (a := A2) (o := 28) a5') (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e3 => ?_))
      refine wp_ev (la (a := A1) (o := 36) a6) (wp_ev (la (a := A2) (o := 36) a6') (wp_ite (fun _ => wp_pure (ret0 u xu)) fun e4 => ?_))
      refine wp_ev (la (a := A1) (o := 40) a7) (wp_ev (la (a := A1) (o := 40) a7) (wp_ev (la (a := A2) (o := 40) a7') (wp_ev (la (a := A2) (o := 40) a7') ?_)))
      have L1 : rs.length = rs'.length := nw_inj32 (by omega) (by omega) (Classical.byContradiction e4)
      refine wp_popS (wp_seqS ?_)
      rw [ruAd, ruAd]
      refine wp_for (fun j vs s1 => vs = [nw j, nw (b2 + 67108864 + 12 * (o' + j)), nw (b1 + 67108864 + 12 * (o + j)), nw rs.length, nw 6, w3, us, w, nw cv.levelParams.length, nw A1, nw A2, nw b1, nw b2] ∧ ∃ v : Kx V G g0 s1, x.Le x.top NoW v ∧ u.Le 0 NoW v ∧
        ∀ x (h : x < rs.length) (h' : x < rs'.length), x < j → rs[x].ctor = rs'[x].ctor ∧ rs[x].nfields = rs'[x].nfields ∧ rs[x].fire = .plain ∧ rs'[x].fire = .plain ∧ rs[x].rhs = rs'[x].rhs.instantiateLevelParams cv'.levelParams (cv.levelParams.map .param)) rs.length (by omega) ?_ ?_ ?_ ⟨rfl, u, xu, .refl _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · rintro j vs s1 ⟨rfl, -⟩; rfl
      · rintro j vs s1 hj ⟨rfl, v, xv, uv, hv⟩
        have hj' : j < rs'.length := by omega
        have K1 := uv.pbru (a9 j hj) (by omega) (by omega) (by omega)
        have K2 := uv.pbru (a9' j hj') (by omega) (by omega) (by omega)
        obtain ⟨q3, q31, q32, q33⟩ := R2.1.lps
        have q33 : ld32 C s1.mem (nw (A2 + 8)) = some (nw q3) := (uv.pb32 (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega)).trans q33
        obtain ⟨c, c1, c2, c3⟩ := K1.ctor
        obtain ⟨c', c1', c2', c3'⟩ := K2.ctor
        obtain ⟨p, p1, p2⟩ := K1.rhs
        obtain ⟨p', p1', p2'⟩ := K2.rhs
        have bdv := v.Q.inv.nam.bd
        generalize hD1 : b1 + 67108864 + 12 * (o + j) = D1 at *
        generalize hD2 : b2 + 67108864 + 12 * (o' + j) = D2 at *
        refine wp_ev (a := nw c) c3 (wp_ev (a := nw c') c3' (wp_ite (fun _ => wp_pure (ret0 v.dec (xv.trans v.le_dec xv.top))) fun e5 => ?_))
        refine wp_ev (a := nw rs[j].nfields) (la (a := D1) (o := 4) K1.nf) (wp_ev (a := nw rs'[j].nfields) (la (a := D2) (o := 4) K2.nf) (wp_ite (fun _ => wp_pure (ret0 v.dec (xv.trans v.le_dec xv.top))) fun e6 => ?_))
        refine wp_ev (a := p') (la (a := D2) (o := 8) p1') (wp_ev (a := nw q3) (la (a := A2) (o := 8) q33) ?_)
        rw [Fd_xo_instlv G.hctx]
        refine v.dec.call (v.dec.dec.instlv p2' ⟨q3, rfl, uv.q.nml _ _ q32⟩ (uv.lvs Ls) L48.symm) fun wr s2 z z1 z2 => ?_
        have vz : v.Le v.top NoW z := v.le_dec.trans z1 (Nat.le_refl _)
        refine wp_ev (a := p) (la (a := D1) (o := 8) ((vz.pb32 (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega)).trans p1)) (wp_ite (fun _ => wp_pure (ret0 z (xv.trans vz xv.top))) fun e7 => ?_)
        refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨?_, z, xv.trans vz xv.top, uv.trans vz (Nat.zero_le _), fun x h h' hx => ?_⟩
        · show [nw j + 1, nw D2 + 12, nw D1 + 12, _, _, _, _, _, _, _, _, _, _] = _
          rw [nwPl1, show nw D2 + 12 = nw (D2 + 12) from Stores.nw_add _ _, show nw D1 + 12 = nw (D1 + 12) from Stores.nw_add _ _, show D2 + 12 = b2 + 67108864 + 12 * (o' + (j + 1)) by omega, show D1 + 12 = b1 + 67108864 + 12 * (o + (j + 1)) by omega]
        · by_cases c0 : x = j
          · subst c0
            refine ⟨?_, nw_inj32 K1.nfl K2.nfl (Classical.byContradiction e6), K1.plain, K2.plain, ?_⟩
            · rw [← c2, ← c2', nw_inj32 (by omega) (by omega) (Classical.byContradiction e5)]
            · obtain rfl := Classical.byContradiction e7
              exact Bst.D.uniq z2 (vz.den p2)
          · exact hv x h h' (by omega)
      · rintro vs s1 ⟨rfl, v, xv, -, hv⟩
        refine show wp (PM.pure (SR.retv 1)) _ X _ from wp_pure (X := X) (ret1 v 1 xv ⟨nw_inj32 a2 a2' (Classical.byContradiction e1), nw_inj32 a4 a4' (Classical.byContradiction e2), ?_, L1, fun x h h' => hv x h h' h⟩)
        have e3 := Classical.byContradiction e3
        revert e3
        cases k <;> cases k' <;> first | (intro _; rfl) | (intro e; exact absurd e (by decide))
    | _ => first | exact r2.elim | (dsimp only [kdI] at E1; omega)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pinCopyOk_of
#print axioms ConPanqueque.Lift.Front.Kx.pinCopy
