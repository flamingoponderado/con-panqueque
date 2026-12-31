import ConPanqueque.Lift.Trial.BkPh
import ConPanqueque.Lift.Trial.BkAsq
import ConPanqueque.NM.Blk.EqOk

/-!
# Trial: a type former is brought to its telescope

**`Kx.Phs.reduce`**: `ind_reduce_member` = `reduceMember` over the true answers.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ Stg QHasT semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The member `i` of the block, its former of type `t`. -/
def BlE.mbr (B : BlE) (ns : List Nat) (i : Nat) (t : Expr) : MemberShape := ⟨{ B.tv i with type := t }, B.tv i, ns.getD i 0, (B.grp i).map B.ctv⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Fd_q_eq (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 101, 113]) [a, b] = Nm.l_q_eq C a b := by unfold Fd; rw [Nm.F_q_eq hctx]; rfl

theorem Kx.D.lt32 {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : N.toNat < 2 ^ 32 := (x.pis_lt t h).2

theorem Kx.D.tag2 {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ tg : Nat, ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ (nw tg = 2 ↔ ∃ u, t = .sort u) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, r.tg, ?_⟩
  have e : nw tg = 2 ↔ tg = 2 := ⟨fun q => nw_inj (b := 2) (by omega) (by decide) q, fun q => by rw [q]; rfl⟩
  rw [e]
  cases v <;> first | exact ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩ | (refine ⟨fun q => ?_, fun ⟨_, q⟩ => nomatch q⟩; first | exact absurd q (by decide) | omega)

/-- **A name is compared with a pinned one**: `d` stays 0 only where they differ. -/
theorem Kx.pinStep (x : Kx V G g0 s) (hw : x.Wc) {a : W} {n' : Name} (ha : (a, n') ∈ pinCells) {c : W} {n : Name} (hc : x.Nm c n) {d : W} {L : List W} {κ : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ d', (d' = 0 → d = 0 ∧ n ≠ n') → wp (κ (d' :: c :: L)) Q X s) :
    wp (PM.ev (fun s => ld64 C s.mem a) fun v => (if c = v then PM.pure (SR.norm (1 :: c :: L)) else PM.pure (SR.norm (d :: c :: L))).seqS κ) Q X s := by
  obtain ⟨i, i1, i2, i3⟩ := hw a n' ha
  have hbd := x.Q.inv.nam.bd
  have hn : x.Nm (nw i) n' := ⟨i, rfl, by omega, i3⟩
  refine wp_ev i2 (wp_seqS (wp_ite (fun q => wp_pure (hk 1 fun h => absurd h (by decide))) fun q => wp_pure (hk d fun h => ⟨h, fun e => q ((x.nm_iff hc hn).2 e)⟩)))

/-- The column of the formers' types. -/
def CvC (B : BlE) (b : W) : Prop := Col 292058824704 8 B.tys.length b

theorem CvC.ph {B : BlE} {pl : Nat} {b : W} (hnt : B.tys.length ≤ 16384) (h : CvC B b) : ¬ PhS B pl b := by
  obtain ⟨i, hi, h⟩ := h
  rintro ((⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩) | (⟨j, _, h3⟩ | ⟨j, _, h3⟩ | ⟨j, _, h3⟩ | (⟨j, _, h3⟩ | ⟨j, _, h3⟩) | ⟨o, _, _, h3⟩)) <;> omega

variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

/-- **The type of a former is written.** -/
theorem Kx.Phs.setCv {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {i : Nat} (hi : i < B.tys.length) {v : W} {t : Expr} (hd : x.D v t) :
    ∃ m', ConPanqueque.Lift.st32 C s.mem (rwT i + 8) v = some m' ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ k Z, x.Lt k Z (CvC B) y) ∧ y.top = x.top ∧ y.Phs pl B ns F (cv.set i t) p cap es := by
  have hnt := h.tab.ntl
  have hcl := h.cvl
  have num : ∀ {j}, j < B.tys.length → (rwT j + 8).toNat = 292058824704 + 64 * j + 8 ∧ (rwT j + 8).toNat % 4 = 0 ∧ TbA (rwT j + 8) := fun {j} hj => by
    have n := row_num (T := 292058824704) (i := j) (o := 8) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
    exact ⟨n.1, n.2.1 (by decide), n.2.2⟩
  obtain ⟨n1, n2, n3⟩ := num hi
  obtain ⟨m', e1, e2, y, y1, y2⟩ := x.wrow v n2 n3
  have y3 : ∀ k Z, x.Lt k Z (CvC B) y := fun k Z => (y1 k Z).mono (Nat.le_refl _) (fun _ q => q) fun b e => ⟨i, hi, by subst e; exact n1⟩
  refine ⟨m', e1, y, y3, y2, h.moveS (y3 x.top NoW) (Nat.le_refl _) (fun _ q => q.elim) (fun b hb => hb.ph hnt) (by rw [List.length_set]; exact hcl) fun j hj => ?_⟩
  rw [List.length_set] at hj
  by_cases e : j = i
  · subst e
    refine ⟨v, by rw [e2, lo32_of hd.lt32], ?_⟩
    rw [List.getElem_set_self]; exact (y3 0 NoW).den hd
  · obtain ⟨w, w1, w2⟩ := h.cv j hj
    obtain ⟨k1, k2, k3⟩ := num (j := j) (by omega)
    refine ⟨w, ((y1 0 NoW).hw _ k2 k3 fun q => e ?_).trans w1, ?_⟩
    · have := congrArg BitVec.toNat q; omega
    · rw [List.getElem_set_ne fun q => e q.symm]; exact (y3 0 NoW).den w2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_reduce_member`.** -/
theorem Kx.Phs.reduce {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap []) (Y : Gy G) {i : Nat} (hi : i < B.tys.length) (hc : cv[i]? = some (B.tv i).type) :
    wp (Nm.l_ind_reduce_member C (nw i)) (fun _ s' => ∃ (y : Kx V G g0 s') (t' : Expr), x.Lt x.top CsZ (CvC B) y ∧ y.Phs pl B ns F (cv.set i t') p cap [] ∧
      ∀ m, y.P m → x.P m ∧ ∀ u, reduceMember (semOps V G.env m.M u) G.env (B.mbr ns i (B.tv i).type) B.np = .ok (B.mbr ns i t')) X s := by
  have hnt := h.tab.ntl
  have etv : B.tv i = B.tys[i].cv := by unfold BlE.tv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have ety : (B.tv i).type = B.tys[i].ty := by rw [etv]; rfl
  have enm : (B.tv i).name = B.tys[i].nm := by rw [etv]; rfl
  have elp : (B.tv i).levelParams = B.lps := by rw [etv]; exact h.eT _ (List.getElem_mem hi)
  have hti := h.tab.ty i hi
  obtain ⟨ty, t1, t2⟩ := hti.ty
  obtain ⟨c, c1, c2, -⟩ := hti.nm
  have hcn := h.nb.ty i hi c c1
  dsimp only [Nm.l_ind_reduce_member, Nm.s_ind_reduce_member]
  refine wp_ev t1 (wp_retS ?_)
  refine x.callR (x.dec.piResult ((x.le_dec (k := 0) (Z := NoW)).den t2)) fun w s1 y y1 yt ym hw => ?_
  have hw : y.D w B.tys[i].ty.piResult := ((x.le_dec (k := 0) (Z := NoW)).den t2 |> fun _ => (y1 0 NoW).den (by exact hw))
  obtain ⟨tg, g1, g2⟩ := hw.tag2
  have hy := h.no (y1 x.top NoW)
  have lxy : x.Lt x.top CsZ (CvC B) y := (y1 x.top NoW).ltN
  refine wp_ev g1 (wp_ite (fun q => wp_pure ⟨y, (B.tv i).type, lxy, ?_, fun m hm => ⟨(y1 0 NoW).p m hm, fun u => ?_⟩⟩) fun q => ?_)
  · have e : cv.set i (B.tv i).type = cv := by
      obtain ⟨hc1, hc2⟩ := List.getElem?_eq_some_iff.1 hc
      rw [← hc2]; exact List.set_getElem_self hc1
    rw [e]; exact hy
  · obtain ⟨v, hv⟩ := g2.1 q
    exact NM.Blk.reduceMember_sort (u := v) (by show (B.tv i).type.piResult = _; rw [ety]; exact hv)
  have hns : ∀ u, (B.tv i).type.piResult ≠ .sort u := fun u e => q (g2.2 ⟨u, by rw [← ety]; exact e⟩)
  -- the names of the pinned definitions
  have hcy : y.Nm c B.tys[i].nm := (y1 0 NoW).nm c2
  have wc := hy.wc
  obtain ⟨j0, j1, j2, j3⟩ := wc 68719477408 stringOfByteArrayName (by simp [pinCells])
  have hbd := y.Q.inv.nam.bd
  refine wp_ev (a := c) (by show ld32 C s1.mem _ = _; rw [ym]; exact c1) (wp_ev j2 (wp_popS (wp_seqS (wp_popS (wp_seqS ?_)))))
  have st0 : ∀ {κ : List W → PM σ SR} {Q : SR → St σ → Prop}, (∀ d', (d' = 0 → B.tys[i].nm ≠ stringOfByteArrayName) → wp (κ [d', c, w, ty, nw i]) Q X s1) →
      wp (if c = nw j0 then PM.pure (SR.norm [1, c, w, ty, nw i]) else PM.pure (SR.norm [0, c, w, ty, nw i])) (seqQ κ Q X) X s1 := fun hk =>
    wp_ite (fun _ => wp_pure (hk 1 fun h => absurd h (by decide))) fun q => wp_pure (hk 0 fun _ e => q ((y.nm_iff hcy ⟨j0, rfl, by omega, j3⟩).2 e))
  refine st0 fun d1 e1 => ?_
  refine y.pinStep wc (n' := listNilName) (by simp [pinCells]) hcy fun d2 e2 => ?_
  refine y.pinStep wc (n' := listConsName) (by simp [pinCells]) hcy fun d3 e3 => ?_
  refine y.pinStep wc (n' := boolName) (by simp [pinCells]) hcy fun d4 e4 => ?_
  refine y.pinStep wc (n' := byteArrayMkName) (by simp [pinCells]) hcy fun d5 e5 => ?_
  refine y.pinStep wc (n' := arrayMkName) (by simp [pinCells]) hcy fun d6 e6 => ?_
  refine y.pinStep wc (n' := uint8OfNatName) (by simp [pinCells]) hcy fun d7 e7 => ?_
  refine wp_ite (fun q7 => wp_pure ?_) fun _ => wp_throw (G.hE _ _)
  have hdec : (B.tv i).name ∉ declinedAtDefinition := by
    obtain ⟨q6, n7⟩ := e7 q7
    obtain ⟨q5, n6⟩ := e6 q6
    obtain ⟨q4, n5⟩ := e5 q5
    obtain ⟨q3, n4⟩ := e4 q4
    obtain ⟨q2, n3⟩ := e3 q3
    obtain ⟨q1, n2⟩ := e2 q2
    have n1 := e1 q1
    rw [enm]; unfold declinedAtDefinition
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨n1, n2, n3, n4, n5, n6, n7⟩
  -- the header
  show wp _ _ _ _
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  refine wp_ev (dm _ _ (by decide)) (wp_ev (dm _ _ (by decide)) (wp_seqS ?_))
  show wp (PM.call (Fd C Nm.prog _ [c, ty, _, _]) _ _) _ _ _
  rw [Fd_q_const G.hctx]
  have hyd := hy.no (y.le_dec (k := y.top))
  have hty : y.dec.D ty B.tys[i].ty := (y.le_dec (k := 0) (Z := NoW)).den ((y1 0 NoW).den t2)
  refine wp_call ((hyd.const Y ((y.le_dec (k := 0) (Z := NoW)).nm hcy) hcn hty).imp (fun _ s2 ⟨a, a1, a2, a3, ⟨Lp, a4⟩, a5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have ya : y.Le y.top CsZ a := y.le_dec.trans a1 (Nat.le_refl _)
  have xa : x.Lt x.top CsZ (CvC B) a := lxy.trans ((ya.lt fun q hq => hq.ph.2.2).mono (by rw [yt]; exact Nat.le_refl _) (fun _ q => q) fun _ q => q) (Nat.le_refl _)
  -- its telescope
  show wp _ _ _ _
  refine wp_ev (a := nw B.np) ((dm _ _ (by decide)).trans (congrArg some a2.tab.np)) (wp_ev (a := nw (ns.getD i 0)) (a2.ix i hi) ?_)
  have hnp := a2.tab.npl
  have hil := a2.il i hi
  rw [nwA, Fd_redFormer G.hctx]
  refine a.call (a.dec.redFormer ((a.le_dec (k := 0) (Z := NoW)).wc a2.wc) (n := B.np + ns.getD i 0) (by omega) ((a.le_dec (k := 0) (Z := NoW)).den (a1.den hty)) a3.cl) fun w' s3 b b1 b2 => ?_
  obtain ⟨t', b2, b3⟩ := b2
  have xb : x.Lt x.top CsZ (CvC B) b := xa.trans (b1.ltN.mono xa.top (fun _ q => q) fun _ q => q) (Nat.le_refl _)
  have hb := a2.no b1
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [ty, w']) _ _) _ _ _
  rw [Fd_q_eq G.hctx]
  have lad : a.Le a.top NoW b.dec := b1.trans (b.le_dec (k := b.top)) b1.top
  have qb : QB b.dec (qC []) (qT []) p _ _ Lp := a4.move lad (Nat.le_refl _) fun _ q => q.elim
  refine wp_call ((b.dec.qEq Y qb (lad.den (a1.den hty)) ((b.le_dec (k := 0) (Z := NoW)).den b2)).imp (fun r s4 ⟨f, f1, _, f3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_) fun _ _ _ q => wp_throw q)
  have bf : b.Le b.top CsZ f := ((b.le_dec (Z := QsW)).trans f1 (Nat.le_refl _)).mono (Nat.le_refl _) fun _ q => .inr (.inr q)
  have hf := hb.le bf (Nat.le_refl _) fun q hq => hq.ph
  obtain ⟨m', u1, u, u2, u3, u4⟩ := hf.setCv hi (bf.den b2)
  refine wp_upd u1 (wp_pure ⟨u, t', ?_, u4, fun m hm => ?_⟩)
  · exact (xb.trans ((bf.lt fun q hq => hq.ph.2.2).mono xb.top (fun _ q => q) fun _ q => q) (Nat.le_refl _)).trans (u2 x.top CsZ) (Nat.le_refl _)
  obtain ⟨p1, p2⟩ := f3 m ((u2 0 NoW).p m hm)
  have p3 := lad.p m p1
  obtain ⟨p4, p5⟩ := a5 m p3
  refine ⟨(y1 0 NoW).p m p4, fun lv => ?_⟩
  have hq : QHasT (qC []) (qT []) G.env := ⟨fun {c j} q => absurd q (by simp [qC, QCtx.pos]), fun {c c' j} q => absurd q (by simp [qC, QCtx.pos]), fun {c j} q => absurd q (by simp [qC, QCtx.pos])⟩
  have hck := (p5.check a3 a3.fresh ⟨hq, fun _ q => q, fun {c j} q => absurd q (by simp [qC, QCtx.pos])⟩ lv).1
  refine NM.Blk.reduceMember_ok (ms := B.mbr ns i (B.tv i).type) hns hdec ?_ (b3 _ _ _ (NM.Blk.EnvX.refl _) rfl ety) ?_
  · show checkConstantVal _ _ ⟨(B.tv i).name, (B.tv i).levelParams, (B.tv i).type⟩ = _
    rw [enm, elp, ety]; exact hck
  · show CheckerOps.isDefEq _ _ _ (B.tv i).type t' = _
    rw [ety]; exact NM.Blk.eqOk (p2 r0) hq lv 0
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phs.reduce
