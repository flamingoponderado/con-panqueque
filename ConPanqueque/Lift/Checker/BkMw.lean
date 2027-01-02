import ConPanqueque.Lift.Checker.BkMv
import ConPanqueque.Lift.Checker.VdFn
import ConPanqueque.Lift.Checker.Rk3Ib
import ConPanqueque.Lift.Checker.GtRow
import ConPanqueque.Lift.Checker.TbOf
import ConPanqueque.Lift.Checker.DcMono

/-!
# an inductive block's record, read again

**`ibOk`**: the second reading of a saved block's record, when it comes to an end, is a step of the fold, and the driver's invariant holds at the new environment.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model ConLeche.Frontend
open NM.L2 (State Atoms absN QP2 LvlCmp)
open ConPanqueque.Lift.Txt (IbK IbI RdB VdK VdOk VdW MnK ExD NmK NidR IdW XpB P3 blkEs blkC ordR ordK pairW_out rread3_wp lnAt_uniq nw_inj' blk_src ge gn vdK_of mnK_of)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The number of an expression that the reader looks up is small. -/
theorem _root_.ConPanqueque.Lift.Txt.IbK.bdd {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop} (K : IbK C X F p n z s Ex J Pw) :
    IbK C X F p n z s (fun i w => Ex i w ∧ i < 100000000000000) J Pw :=
  { K with step := fun es s1 a Q hj hf ha hk => K.step es s1 a Q hj hf ha fun w s2 e => hk w s2 ⟨e, ha⟩ }

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The counter of the checked blocks changes.** -/
theorem Kx.cnt (x : Kx V G g0 s) (hφ : s'.ffi = s.ffi) (hm : ∀ q, q ≠ 68719483168 → s'.mem q = s.mem q) : ∃ y : Kx V G g0 s', (∀ k Z, x.Le k Z y) ∧ y.top = x.top := by
  have ne : ∀ {q : W}, q.toNat ≠ 68719483168 → q ≠ 68719483168 := fun h e => h (by rw [e]; rfl)
  refine ⟨{ x with Q := { x.Q with S := { x.Q.S with fe := s'.mem }, inv := x.Q.inv.prs (by rw [hφ]; exact .refl _) fun q hq => hm q fun c => hq (by subst c; unfold Prs; decide) },
                   tab := fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => hm a (ne (by have := mOwn ht ha; omega)), topE := (hm _ (by decide)).trans x.topE,
                   sea := x.sea.move (fun w t h => den_mem (fun q q1 q2 => hm q (ne (by omega))) h) fun a ha => hm a (ne (by unfold SeA at ha; omega)) }, fun k Z => ?_, rfl⟩
  refine ⟨⟨by rw [hφ]; exact .refl _, rfl, fun _ _ h => h, fun w t h => den_mem (fun q q1 q2 => hm q (ne (by omega))) h, fun _ h => ⟨h, rfl⟩, fun q _ hq _ => hm q fun c => hq (.inr (.inr (.inr (.inl (by rw [c]; rfl))))),
    Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩, fun _ h => h, Nat.le_refl _, fun q hq _ => hm q (ne (by unfold Arn at hq; omega)), fun q hq _ => hm q (ne (by unfold Pst at hq; omega)), fun _ => rfl⟩
end

section
variable {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ}

/-- **The arena's cell is no word of the invariant.** -/
theorem Iv3.xr (h : Iv3 R env g s) (hφ : s'.ffi = s.ffi) (hm : ∀ q, q ≠ 68719478272 → s'.mem q = s.mem q) : Iv3 R env g s' := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5, io, ix, i6⟩ := h
  let Q : Bst (R.gx env) g s := ⟨slot, B, S, Lp, Rl, nn, ty, b, I, fs, l, c, i6⟩
  obtain ⟨Q', q1, q2, q3⟩ := Q.cel (Z := fun q => q = 68719478272) (s' := s') (by rw [hφ]; exact .refl _) hm (fun q e => by subst e; unfold Cel BvW; decide)
  exact ⟨Q'.slot, Q'.B, Q'.Rl, Q'.nn, Q'.S, Q'.Lp, Q'.ty, Q'.b, Q'.I, Q'.fs, Q'.l, Q'.c, Nat.le_trans i1 q1.le, fun n hn => (q1.id n (Nat.lt_of_lt_of_le hn i1)).trans (i2 n hn), by rw [q2]; exact i3,
    fun n hn => (q1.ab n (Nat.lt_of_lt_of_le hn i1)).trans (i4 n hn), i5.grow (fun q hq => hm q fun e => by subst e; revert hq; unfold PinA; decide) q1.name q1.le q1.ab q1.id q1.nml,
    io.keep R.hA io.of fun q hq => hm q fun e => by subst e; revert hq; decide, ix.keep R.hA fun q hq => hm q fun e => by subst e; revert hq; unfold ExW; decide, Q'.inv⟩
end

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {t : St σ}

theorem BlE.block_names (B : BlE) : B.block.map (·.name) = B.tys.map (·.nm) ++ B.cts.map (·.nm) ++ B.rcs.map (·.nm) := by
  unfold BlE.block; simp only [List.map_append, List.map_map]; rfl

/-- **The array of the names**, from the rows. -/
theorem nmE_of {z : Kx V G g0 t} {pl : Nat} {B : BlE} {mx : W → W} (hT : z.Tab pl B) (hB : NmB C t.mem G.nnm B) (hR : NmRc C t.mem G.nnm B)
    (hs : ∀ a : W, a.toNat % 4 = 0 → 292058824704 ≤ a.toNat → a.toNat < 292074553344 → a.toNat < 292061970432 ∨ 292066164736 ≤ a.toNat → ld32 C mx a = ld32 C t.mem a)
    (hN : ∀ j, j < B.tys.length + B.cts.length + B.rcs.length → ld32 C t.mem (ad4 nmsP j) = some (nmO C mx B.tys.length B.cts.length j)) :
    NmE C t.mem z.Q.fs.atoms.name G.nnm (B.block.map (·.name)) := by
  have ntl := hT.ntl; have ncl := hT.ncl; have nrl := hT.nrl
  have fin : ∀ {a w : W} {n : Name}, ld32 C t.mem a = some w → z.Nm w n → w.toNat < G.nnm → ld32 C mx a = ld32 C t.mem a → ∃ c, c < G.nnm ∧ (ld32 C mx a).getD 0 = nw c ∧ z.Q.fs.atoms.name c = n := fun {a w n} h ⟨c, c1, c2, c3⟩ h3 e => by
    subst c1
    rw [nw_toNat (by omega)] at h3
    exact ⟨c, h3, by rw [e, h]; rfl, c3⟩
  have aT : ∀ {i}, i < B.tys.length → (rwT i + 0).toNat = 292058824704 + 64 * i + 0 := fun hi => rw_at (T := 292058824704) (by decide) (by omega) (by decide)
  have aC : ∀ {i}, i < B.cts.length → (rwC i + 0).toNat = 292066164736 + 64 * i + 0 := fun hi => rw_at (T := 292066164736) (by decide) (by omega) (by decide)
  have aR : ∀ {i}, i < B.rcs.length → (rwR i + 0).toNat = 292059873280 + 64 * i + 0 := fun hi => rw_at (T := 292059873280) (by decide) (by omega) (by decide)
  intro j hj
  have hj' : j < B.tys.length + B.cts.length + B.rcs.length := by
    have := hj; rw [BlE.block_names] at this; simpa [Nat.add_assoc] using this
  have key : ∃ c, c < G.nnm ∧ nmO C mx B.tys.length B.cts.length j = nw c ∧ (B.tys.map (·.nm) ++ B.cts.map (·.nm) ++ B.rcs.map (·.nm))[j]? = some (z.Q.fs.atoms.name c) := by
    unfold nmO
    by_cases c1 : j < B.tys.length
    · rw [ite_eq_left c1]
      obtain ⟨w, w1, w2, -⟩ := (hT.ty j c1).nm
      have := aT c1
      obtain ⟨c, h1, h2, h3⟩ := fin w1 w2 (hB.ty j c1 w w1) (hs _ (by omega) (by omega) (by omega) (by omega))
      exact ⟨c, h1, h2, by rw [h3, List.append_assoc, List.getElem?_append_left (by rw [List.length_map]; exact c1), List.getElem?_map, List.getElem?_eq_getElem c1]; rfl⟩
    · rw [ite_eq_right c1]
      by_cases c2 : j < B.tys.length + B.cts.length
      · rw [ite_eq_left c2]
        have h0 : j - B.tys.length < B.cts.length := by omega
        obtain ⟨w, w1, w2, -⟩ := (hT.ct _ h0).nm
        have := aC h0
        obtain ⟨c, h1, h2, h3⟩ := fin w1 w2 (hB.ct _ h0 w w1) (hs _ (by omega) (by omega) (by omega) (by omega))
        exact ⟨c, h1, h2, by rw [h3, List.append_assoc, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, List.getElem?_append_left (by rw [List.length_map]; exact h0), List.getElem?_map, List.getElem?_eq_getElem h0]; rfl⟩
      · rw [ite_eq_right c2]
        have h0 : j - B.tys.length - B.cts.length < B.rcs.length := by omega
        obtain ⟨w, w1, w2, -⟩ := (hT.rc _ h0).nm
        have := aR h0
        obtain ⟨c, h1, h2, h3⟩ := fin w1 w2 (hR.nm _ h0 w w1) (hs _ (by omega) (by omega) (by omega) (by omega))
        exact ⟨c, h1, h2, by rw [h3, List.getElem?_append_right (by simp; omega), List.getElem?_map, show j - (B.tys.map (·.nm) ++ B.cts.map (·.nm)).length = j - B.tys.length - B.cts.length by simp; omega, List.getElem?_eq_getElem h0]; rfl⟩
  obtain ⟨c, h1, h2, h3⟩ := key
  refine ⟨c, h1, (hN j hj').trans (congrArg some h2), ?_⟩
  rw [← BlE.block_names, List.getElem?_eq_getElem hj] at h3
  exact (Option.some.inj h3).symm
end

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {R : Tb3 σ C X} {env : Env} {g : State} {s : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration} {pins : List NatOpPinSet}

/-- `nmB_of`, without a type too. -/
theorem nmB_of' {G : Gx σ C X} {g0 : State} {s' : St σ} {F : W → Prop} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {D : RdB} {s0 x s1 : St σ}
    {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W} {nm : Nat → Frontend.M Name} {ex : Nat → Frontend.M Expr} {npd : Nat} {kss : List (List Nat)} {z : Kx V G g0 s'}
    (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (o : ∀ q, TblW q → s'.mem q = x.mem q) (N : SrcK s.mem Ex nm ex z) :
    NmB C s'.mem G.nnm (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd) := by
  by_cases h0 : 0 < D.tys.length
  · exact nmB_of hv h h0 o N
  have e0 : (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd).tys.length = 0 := (List.length_map _).trans (by omega)
  refine ⟨fun i hi => absurd hi (by rw [e0]; exact Nat.not_lt_zero _), fun i hi => ?_, fun o ho j hj => absurd hj (by rw [BlE.lps_nil e0]; exact Nat.not_lt_zero _)⟩
  have hi : i < (ordK kss).length := by unfold bleOf ordR at hi; rwa [List.length_map, List.length_pmap] at hi
  exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) (hv.bnd _ (List.getElem_mem hi)).2) h0

/-- The name of a number of the stream: the one of its row, if there is one. -/
noncomputable def nmF (C : Ctx) (m : W → W) (f : Nat → Name) (nm : Nat → Frontend.M Name) (u : Nat) : Frontend.M Name :=
  if u < 268435456 then match ld32 C m (114890375168 + nw u <<< (2 : Nat)) with
    | some w => .ok (f w.toNat)
    | none => nm u
  else nm u

/-- A pair with the index of an expression gives a node of the driver. -/
theorem Rw3.nodeX (h : Rw3 R s.mem r D a k l d st) (hN : ∀ n, n < R.nn → (R.N n).toNat < 2 ^ 32) {i : Nat} (hi : i < 100000000000000) {w : W} (hw : XpB s.mem k (k + (dcEs d).length) i w) :
    ∃ n, n < R.nn ∧ w = R.N n ∧ st.expr i = .ok (R.ab n) := by
  obtain ⟨j, j1, j2, j3, j4⟩ := hw
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le j1
  have hj : j < (dcEs d).length := by omega
  obtain ⟨n, n1, n2, n3⟩ := h.prs j hj
  have i2 := h.idx _ (List.getElem_mem hj)
  obtain ⟨p1, p2⟩ := pairW_out (i := (dcEs d)[j]) (w := R.N n) (by omega) (hN n n1)
  rw [n2, p1] at j3
  rw [n2, p2] at j4
  have e : (dcEs d)[j] = i := nw_inj' (by omega) (by omega) j3
  exact ⟨n, n1, j4, e ▸ n3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **From `ind_init` on**: the arrays hold the block. -/
theorem Kx.declTail {t : St σ} (z : Kx V (R.gx env) g t) {pl : Nat} {B : BlE} {F : Name → Nat → W} (of : z.Of) (tab : z.Tab pl B) (hpl : t.mem 292057776160 = nw pl) (him : z.Im F) (hnt : z.Nt) (hal : AlsR C t.mem z.Q.fs.atoms.name env)
    (nmb : NmB C t.mem R.nnm B) (nmr : NmRc C t.mem R.nnm B) (nme : NmE C t.mem R.f R.nnm (B.block.map (·.name))) (len : B.block.length ≤ 2 ^ 20)
    (src : ∃ ts cs rs N, B.block = ts ++ cs ++ rs ∧ SrcBlk C R.f R.nnm t.mem z.Q.fs.atoms z.Q.B ts cs rs N) (hh : MdAt V env g) (hof : OfI env) (hinj : ∀ i j, R.f i = R.f j → i = j) (hfv : ∀ r ∈ B.rcs, r.ty.hasFvar = false)
    (hS : t.mem 68719484768 ≠ 0 → StoOk env (.indDecl B.block B.np)) :
    wp (Nm.l_ind_init C) (fun _ t1 => ∀ v m', ld64 C t1.mem 68719483168 = some v → ConPanqueque.Lift.st64 C t1.mem 68719483168 (v + 1) = some m' →
      wp (Nm.l_ind_check C nmsP (nw B.block.length)) (fun _ t2 => ∃ env' g', BkO V (t.mem 68719484768) env g (.indDecl B.block B.np) env' g' ∧ Iv3 R env' g' t2 ∧ SameF t.ffi t2.ffi ∧ ∀ q, Kp3 q → t2.mem q = t.mem q) X (⟨m', t1.clock, t1.ffi⟩ : St σ).dec) X t := by
  refine (z.indInit tab him).imp ?_ fun _ _ _ q => q
  rintro _ t1 ⟨y, y1, y2, y3, y4, y5, y6⟩ v m' - hs
  obtain rfl : upd1 t1.mem 68719483168 (v + 1) = m' := Option.some.inj ((st64_dom (R.hA _ (by decide) (by decide) (by decide))).symm.trans hs)
  have zn : ∀ q, InZ q → ¬ (294071042048 ≤ q.toNat ∧ q.toNat < 294075236352) ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292863082496) ∧ ¬ IaW q := fun q hq => by
    rcases hq with hq | rfl
    · have := ownIm hq
      refine ⟨by omega, by omega, ?_⟩
      rintro (c | rfl | c)
      · have := ownIa c; omega
      · revert this; decide
      · omega
    · refine ⟨by decide, by decide, ?_⟩
      rintro (c | c | c)
      · have := ownIa c; revert this; decide
      · revert c; decide
      · revert c; decide
  have sn : ∀ b, InS B b → ¬ StA pl b := fun b hb => hb.sta tab.nrl tab.ncl
  have cy : y.Ci pl B (t1.mem 292057776248) :=
    { of := of.move y1.le, tab := y2, im := y3, pl := ?_, ctl := y4, s0 := y6, nmb := nmb.lt' tab y1 sn, xt := ⟨y5, nmr.lt tab y1 sn, y1.le.nt hnt, by rw [y1.le.q.name]; exact hal.move R.hA fun q hq => y1.cel hq.pst.1 hq.pst.2 fun z => (zn q z).2.2 hq, rfl⟩,
      nme := nme.keep (by rw [List.length_map]; exact len) fun q q1 q2 => y1.le.ps q (by unfold Pst; omega) fun c => ?_, len := len, src := ?_ }
  · obtain ⟨u, u1, u2⟩ := y.cnt (s' := (⟨upd1 t1.mem 68719483168 (v + 1), t1.clock, t1.ffi⟩ : St σ).dec) rfl fun q hq => upd1_ne _ _ hq
    have rk : (⟨upd1 t1.mem 68719483168 (v + 1), t1.clock, t1.ffi⟩ : St σ).dec.mem 68719484768 = t.mem 68719484768 := ((u1 0 NoW).kp _ (by unfold Kp3; decide)).trans (y1.le.kp _ (by unfold Kp3; decide))
    refine (u.indCheck (cy.move (u1 0 NoW) fun _ q => q.elim) hh hof hinj hfv (by rw [rk]; exact hS)).imp (fun _ t2 ⟨env', g', a1, a2, a3, a4⟩ => ⟨env', g', rk ▸ a1, a2, y1.le.q.ffi.trans a3, fun q hq => ?_⟩) fun _ _ _ q => q
    exact (a4 q hq).trans (((u1 0 NoW).kp q hq).trans (y1.le.kp q hq))
  · rw [y1.cel (by unfold Pst; decide) (by unfold TbA; decide) fun c => (zn _ c).2.1 ⟨by decide, by decide⟩]; exact hpl
  · rcases c with c | c
    · exact (zn q c).1 ⟨q1, q2⟩
    · unfold TbA at c; omega
  · obtain ⟨ts, cs, rs, N, e, h1⟩ := src
    refine ⟨ts, cs, rs, N, e, h1.keep4 (fun _ _ => y1.den) (fun q q1 q2 => y1.cel (by unfold Pst; omega) (by unfold TbA; omega) fun c => (zn q c).2.1 ⟨by omega, by omega⟩) fun q h4 q1 q2 q3 => y1.hw q h4 ⟨by have := align8_toNat q; omega, by omega⟩ ?_⟩
    have := tab.ncl; have := tab.nrl
    unfold NoCol at q3
    rintro (⟨i, i1, i2⟩ | ⟨i, i1, i2⟩) <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The second reading of a block.** -/
theorem ind_row {Q : W → St σ → Prop} (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) (hh : MdAt V env g)
    (hSt : s.mem 68719484768 ≠ 0 → StoOk env D)
    (hQ : ∀ s' env' g', BkO V (s.mem 68719484768) env g D env' g' → (∃ b p, D = .indDecl b p) → Iv3 R env' g' s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → Q (nw a + nw (l.length + 1)) s') :
    wp (Nm.l_fe_r_ind C (nw a)) Q X s := by
  have K' := (hw.ibK h0).bdd
  refine Txt.r_ind_wp K' ⟨h0, fun _ _ _ => rfl⟩ fun l' cts rcs tys nrl pc s2 hl hi => ?_
  obtain ⟨rfl, e⟩ := lnAt_uniq hw.ln hl
  have ed : d = .ind tys cts rcs := (LineRec.decl.inj e).symm
  rw [Txt.Fd_ind_decl R.hctx]
  have ph := hi.j.1.ph
  -- what the driver knows
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b1, I, fs, l0, c0, i1, i2, i3, i4, i5, io, ix, i6⟩ := id h
  obtain ⟨KK, AA, ee, nq, nd⟩ := ix.nt
  have n27 := nq.n1
  obtain ⟨P, mnp, nk⟩ := hw.nmk tys cts rcs ed
  have nmr : ∀ u w, NidR C s.mem u w → u < 268435456 ∧ w.toNat < R.nnm ∧ nmF C s.mem R.f st.name u = .ok (R.f w.toNat) := fun u w q => by
    have hu : u < 268435456 := Nat.lt_of_lt_of_le q.lt h0.nn
    exact ⟨hu, hw.nmu u w hu q.rd, by unfold nmF; rw [ite_eq_left hu, q.rd]⟩
  have hnm : ∀ u w, NidR C s.mem u w → ∃ c, w = nw c ∧ c < R.nnm ∧ nmF C s.mem R.f st.name u = .ok (R.f c) := fun u w q => by
    obtain ⟨-, a2, a3⟩ := nmr u w q
    exact ⟨w.toNat, BitVec.eq_of_toNat_eq (by rw [nw64' w.isLt]), a2, a3⟩
  have hnm' : ∀ u w, NidR C s.mem u w → ∃ c, c < R.nnm ∧ w = nw c ∧ nmF C s.mem R.f st.name u = .ok (R.f c) := fun u w q => by obtain ⟨c, c1, c2, c3⟩ := hnm u w q; exact ⟨c, c2, c1, c3⟩
  have hle : ∀ i, P i → RfE (st.name i) (nmF C s.mem R.f st.name i) := fun i hi => ⟨fun n hn => by
    unfold nmF
    split
    · next hu =>
      split
      · next w e => rw [nk i n w hi hn hu e]
      · exact hn
    · exact hn⟩
  have N : NmK C s.mem R.nnm KK AA ee R.f (nmF C s.mem R.f st.name) := ⟨nq, nd, ix.inj, hnm⟩
  have hex : ∀ i w, XpB s.mem k (k + (dcEs d).length) i w ∧ i < 100000000000000 → ∃ n, n < R.nn ∧ w = R.N n ∧ st.expr i = .ok (R.ab n) := fun i w q => hw.nodeX h.n32 q.2 q.1
  have hsub : ∀ i w, XpB s.mem k (k + (dcEs d).length) i w ∧ i < 100000000000000 → ExD C s.mem fs.atoms B st.expr i w := fun i w q => by
    obtain ⟨n, n1, rfl, n3⟩ := hex i w q
    have := i6.denN n (Nat.lt_of_lt_of_le n1 i1)
    rw [i2 n n1, i4 n n1] at this
    exact ⟨_, this, n3⟩
  have V0 := vdK_of (A := fs.atoms) (B := B) (ex := st.expr) (s := s) (F := F3w) R.hA (R.hE 14) N fun q hq => by
    constructor
    · intro c
      have c' : q.toNat = 68719476784 ∨ q.toNat = 68719483416 ∨ ((68719482880 ≤ q.toNat ∧ q.toNat < 68719482944) ∨ (172603998208 ≤ q.toNat ∧ q.toNat < 176898965504)) ∨ (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464) := c.imp id (Or.imp id (Or.imp Txt.ownN id))
      rcases hq with x | x | x
      · have := x.num; omega
      · unfold IdW at x; omega
      · omega
    · rcases hq with x | x | x
      · have := x.num; omega
      · unfold IdW at x; omega
      · omega
  have VK : VdK C X F3w s (fun i w => XpB s.mem k (k + (dcEs d).length) i w ∧ i < 100000000000000) _ _ _ := ⟨V0.bad, fun i w x Q q => V0.pi i w x Q (hsub i w q), fun i w x Q q => V0.so i w x Q (hsub i w q), V0.isr, V0.pre⟩
  have M0 := mnK_of (A := fs.atoms) (B := B) (ex := st.expr) N
  have M : MnK C s.mem (fun i w => XpB s.mem k (k + (dcEs d).length) i w ∧ i < 100000000000000) (nmF C s.mem R.f st.name) st.expr _ _ _ _ := ⟨M0.nmv, M0.inj, M0.b, fun i w q => M0.exv i w (hsub i w q), M0.rnv⟩
  have hi := hi.same K' (s2 := s2.dec) rfl rfl
  refine ind_decl3_wp R.hctx K' VK hi rfl ph fun npd s1 kss x t hv hN => ?_
  -- the record is the block
  have hi := hi.same K' (s2 := s2.dec.dec) rfl rfl
  have hD : D = .indDecl (blkC (nmF C s.mem R.f st.name) st.expr tys (ordR (nmF C s.mem R.f st.name) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ hv.bnd) rcs) npd := by
    have e1 : declOfF st.name st.level st.expr (.ind tys cts rcs) = .ok (.inl D) := ed ▸ hw.dc
    have e2 := (declInd_le (lv := st.level) (lv' := st.level) hle (fun _ => .rfl' _) mnp).ok _ e1
    exact Sum.inl.inj (Except.ok.inj (e2.symm.trans (hv.block (lv := st.level) hi M)))
  rw [← bleOf_block _ _ _ _ _ npd] at hD
  have vs := hv.vi.vs
  have oxs : ∀ q, ¬ F3w q → x.mem q = s.mem q := fun q hq => (vs.out q fun c => hq (.inr (.inl c.id))).trans (hi.ff.same q hq)
  have ots : ∀ q, ¬ F3w q → q ≠ 68719478272 → t.mem q = s.mem q := fun q hq h1 => (hN.out q (fun c => hq (.inr (.inl (by unfold NaZ at c; unfold IdW; omega)))) h1).trans (oxs q hq)
  have hf : t.ffi = s.ffi := hN.ffi.trans (vs.ffi.trans hi.ff.ffi)
  have rk : t.dec.mem 68719484768 = s.mem 68719484768 := ots _ (fun c => by
    have e : (68719484768 : W).toNat = 68719484768 := rfl
    rcases c with c | c | c
    · have := c.num; omega
    · unfold IdW at c; omega
    · omega) (by decide)
  let sS : St σ := ⟨fun q => if q = 68719478272 then s.mem q else t.mem q, t.clock, t.ffi⟩
  have hS : Iv3 R env g sS := h.scr (by show SameF s.ffi t.ffi; rw [hf]; exact .refl _) fun q hq => by
    show (if _ then _ else _) = _
    split
    · rfl
    · next c =>
      refine ots q (fun c' => hq ?_) c
      rcases c' with c' | c' | c'
      · exact .inl c'
      · exact .inr (.inr (.inl c'))
      · exact .inr (.inl (.inl c'))
  obtain ⟨z, of, ztop, ev, ex, ⟨F, him⟩, hnt, hal⟩ := hS.kx (V := V) (s' := t.dec) (.refl _) (fun q hq => (ite_eq_right hq).symm) hN.top
  -- the tables
  have oT : ∀ q, TblW q → t.mem q = x.mem q := fun q hq => hN.out q (by unfold TblW at hq; unfold NaZ; omega) fun c => by subst c; revert hq; unfold TblW; decide
  have N' : SrcK s.mem (fun i w => XpB s.mem k (k + (dcEs d).length) i w ∧ i < 100000000000000) (nmF C s.mem R.f st.name) st.expr z :=
    ⟨fun u w q => by obtain ⟨c, c1, c2, c3⟩ := hnm u w q; exact ⟨c, c2, c1, by rw [of.nam]; unfold Txt.gn; rw [c3]; rfl⟩, fun i w q => by obtain ⟨n, n1, rfl, n3⟩ := hex i w q; unfold Txt.ge; rw [n3]; exact of.den n1, n27⟩
  have tab := tab_of (s' := t.dec) (z := z) hv hi oT N'
  have nmr' := nmRc_of (s' := t.dec) (z := z) hv hi oT N'
  have nmb := nmB_of' (s' := t.dec) (z := z) hv hi oT N'
  have ntl := hi.ntl; have ncl := hi.ncl; have nrc := hi.nrl
  have L1 : (bleOf (nmF C s.mem R.f st.name) st.expr tys (ordR (nmF C s.mem R.f st.name) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ hv.bnd) rcs npd).tys.length = tys.length := List.length_map _
  have L2 : (bleOf (nmF C s.mem R.f st.name) st.expr tys (ordR (nmF C s.mem R.f st.name) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ hv.bnd) rcs npd).cts.length = cts.length := (List.length_map _).trans ((List.length_pmap ..).trans (ordK_len hv))
  have L3 : (bleOf (nmF C s.mem R.f st.name) st.expr tys (ordR (nmF C s.mem R.f st.name) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ hv.bnd) rcs npd).rcs.length = rcs.length := List.length_map _
  have nodes : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → x.mem q = t.mem q := fun q q1 q2 => (hN.out q (by unfold NaZ; omega) fun c => by rw [c] at q2; exact absurd q2 (by decide)).symm
  have src0 := blk_src (f := R.f) (nnm := R.nnm) (m := x.mem) (A := z.Q.fs.atoms) (B := z.Q.B) hv hi rfl (fun _ _ => rfl) ⟨hnm' , fun i w q => den_mem nodes (N'.ex i w q)⟩
  have hfv : ∀ r ∈ rcs.map (rcEn (nmF C s.mem R.f st.name) st.expr), r.ty.hasFvar = false := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    have hm : q.cv.type ∈ dcEs d := by
      rw [ed]; unfold dcEs
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩))
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hm
    obtain ⟨n, -, -, n3⟩ := hw.prs j hj
    rw [ej] at n3
    show (Txt.ge st.expr q.cv.type).hasFvar = false
    unfold Txt.ge; rw [n3]; exact hw.fv _ hm _ n3
  have hfv : ∀ r ∈ (bleOf (nmF C s.mem R.f st.name) st.expr tys (ordR (nmF C s.mem R.f st.name) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ hv.bnd) rcs npd).rcs, r.ty.hasFvar = false := hfv
  have nme := nmE_of (t := t.dec) (z := z) (mx := x.mem) tab nmb nmr' (fun q h4 q1 q2 q3 => (Memo.ld32_congr h4 (oT _ (by have := align8_toNat q; unfold TblW; omega))).symm) (by rw [L1, L2, L3]; exact hN.nms)
  rw [of.nam] at nme
  have hpl : t.mem 292057776160 = nw pc := (oT _ (by unfold TblW; decide)).trans ((vs.out _ (by unfold VdW; decide)).trans hi.pc)
  obtain ⟨ts, cs, rs, e5, src1⟩ := src0
  have src : SrcBlk C R.f R.nnm t.mem z.Q.fs.atoms z.Q.B ts cs rs nrl := src1.keep4 (fun _ _ => den_mem fun q q1 q2 => (nodes q q1 q2).symm) (fun q q1 q2 => oT q (by unfold TblW; omega))
    fun q h4 q1 q2 _ => Memo.ld32_congr h4 (hN.out _ (by have := align8_toNat q; unfold NaZ; omega) fun c => by have := align8_toNat q; rw [c, show (68719478272 : W).toNat = 68719478272 from rfl] at this; omega)
  rw [← bleOf_block _ _ _ _ _ npd] at e5
  have L4 : tys.length + cts.length + rcs.length = (bleOf (nmF C s.mem R.f st.name) st.expr tys (ordR (nmF C s.mem R.f st.name) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ hv.bnd) rcs npd).block.length := by
    rw [← L1, ← L2, ← L3]; unfold BlE.block; simp only [List.length_append, List.length_map]
  show wp (Nm.l_ind_init C) (fun _ t1 => ∀ v m', ld64 C t1.mem 68719483168 = some v → ConPanqueque.Lift.st64 C t1.mem 68719483168 (v + 1) = some m' →
    wp (Nm.l_ind_check C nmsP (nw (tys.length + cts.length + rcs.length))) _ X (⟨m', t1.clock, t1.ffi⟩ : St σ).dec) X t.dec
  rw [L4]
  refine (z.declTail of tab hpl him hnt hal nmb nmr' nme (by rw [← L4]; have q1 : tys.length ≤ 16384 := ntl; have q2 : cts.length ≤ 65536 := ncl; have q3 : rcs.length ≤ 16384 := nrc; omega) ⟨ts, cs, rs, nrl, e5.symm, src⟩ hh io.of ix.inj hfv (fun c => by have q := hSt (by rw [← rk]; exact c); rw [hD] at q; exact q)).imp
    (fun _ t1 q v m' h1 h2 => (q v m' h1 h2).imp (fun _ t2 ⟨env', g', a1, a2, a3, a4⟩ m2 c hs => ?_) fun _ _ _ q => q) fun _ _ _ q => q
  obtain rfl : upd1 t2.mem 68719478272 283467841536 = m2 := Option.some.inj ((st64_dom (R.hA _ (by decide) (by decide) (by decide))).symm.trans hs)
  refine hQ _ env' g' (hD ▸ rk ▸ a1) ⟨_, _, hD⟩ (a2.xr rfl fun q hq => upd1_ne _ _ hq) (by rw [← hf]; exact a3) fun q hq => ?_
  have nt : q ≠ 68719478272 := fun c => by subst c; revert hq; unfold Kp3; decide
  refine (upd1_ne _ _ nt).trans ((a4 q hq).trans (ots q (fun c => ?_) nt))
  unfold Kp3 at hq
  rcases c with c | c | c
  · have := c.num; omega
  · unfold IdW at c; omega
  · omega

/-- **The inductive blocks.** -/
theorem ibOk : IbOk V pins R := by
  rintro r t env g s kd hh h hw h0 - ⟨tys, cts, rcs, hd⟩ hS
  refine rread3_wp R.hctx (hw.rcC R.hE) R.hE h0 hw.ln (fun _ => ?_) (fun _ _ _ e => by rw [hd] at e; cases e) (fun _ _ _ _ _ _ _ e => by rw [hd] at e; cases e) (fun _ _ _ _ e => by rw [hd] at e; cases e) (fun _ _ _ _ _ e => by rw [hd] at e; cases e)
    (fun _ _ _ _ _ _ _ e => by rw [hd] at e; cases e)
  refine ind_row (V := V) (s := s.dec) (h.same rfl rfl) hw h0 hh hS fun s' env' g' a1 ⟨b, p, e⟩ a2 a3 a4 => ⟨env', g', ?_, a2, a3, a4⟩
  rcases a1 with ⟨L, a1⟩ | ⟨c, a1⟩
  · refine Stp.m ⟨L, .oth a1 ?_⟩
    exact (by intro _ _ x; rw [e] at x; rcases x with x | ⟨_, x⟩ | x <;> exact (nomatch x))
  · exact ⟨a1.k, fun z => absurd z c⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.cnt
#print axioms ConPanqueque.Lift.Front.Iv3.xr
#print axioms ConPanqueque.Lift.Front.nmE_of
#print axioms ConPanqueque.Lift.Front.ind_row
#print axioms ConPanqueque.Lift.Front.Kx.declTail
#print axioms ConPanqueque.Lift.Front.ibOk
