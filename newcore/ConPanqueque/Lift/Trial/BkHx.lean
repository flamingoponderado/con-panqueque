import ConPanqueque.Lift.Trial.BkHz

/-!
# Trial: the classes of the generated recursor

**`Kx.blkClasses`**: `ind_block_classes` is `checkBlockClasses`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_class_read (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 114, 101, 97, 100]) [] = Nm.l_ind_class_read C := by unfold Fd; rw [Nm.F_ind_class_read hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- The reading stays. -/
theorem Kx.CrT.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {b : Nat} {sl : List ClassSlot} {cls : List Nat} (h : x.CrT b sl cls) {Z : W → Prop} (hl : x.Le x.top Z y) (hZ : ∀ q, ClsZ q → ¬ Z q) : y.CrT b sl cls := by
  have c : ∀ q : W, Pst q → ClsZ q → s'.mem q = s.mem q := fun q q1 q2 => hl.ps q q1 (hZ q q2)
  obtain ⟨⟨lo, a1, a2⟩, a3, a4, a5, ⟨f, a6, a7, a8⟩, a9⟩ := h
  have c1 := c 292057776448 (by unfold Pst; decide) (by simp [ClsZ])
  have c2 := c 292057776456 (by unfold Pst; decide) (by simp [ClsZ])
  have c3 := c 292057776464 (by unfold Pst; decide) (by simp [ClsZ])
  have c4 := c 292057776536 (by unfold Pst; decide) (by simp [ClsZ])
  have c5 := c 292057776480 (by unfold Pst; decide) (by simp [ClsZ])
  exact ⟨⟨lo, by rw [c1]; exact a1, by rw [c1]; exact hl.slT (Nat.le_refl _) a2⟩, c2.trans a3, c3.trans a4, c4.trans a5, ⟨f, by rw [c5]; exact a6, by rw [c5]; exact hl.wa a7 (Nat.le_refl _), a8⟩, a9⟩

theorem ClcZ.cls : ∀ q, ClsZ q → ¬ ClcZ q := fun q h z => by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> (unfold ClcZ QsW at z; revert z; decide)

/-- **The rows of the classes `Ms`**, with the reading behind them. -/
structure Kx.ClT (x : Kx V G g0 s) (env : Env) (k b : Nat) (tv : List Expr) (sl0 sl : List ClassSlot) (cls : List Nat) (Ms : List TargetMajor) : Prop where
  cr : x.CrT b sl cls
  srs : SlRs (fun i => tv[i]?) sl0 sl
  ms : ∃ hi, b ≤ (s.mem 292057776472).toNat ∧ x.MsT (s.mem 292057776472) hi Ms.length Ms (motPos sl)
  ok : ∀ M ∈ Ms, MjOk env tv.length k M
  key : (ClassRead.classes ⟨sl0, []⟩).mapM (classKeyOf (m := CheckM) tv.length tv) = .ok (ClassRead.classes ⟨sl, []⟩)
  len : Ms.length = (motPos sl).length
  ihb : IhB Ms.length sl
  clb : ∀ c ∈ cls, c < Ms.length

/-- The classes stay where their cells and the arena do. -/
theorem Kx.ClT.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {env : Env} {k b : Nat} {tv : List Expr} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} (h : x.ClT env k b tv sl0 sl cls Ms) {Z : W → Prop} (hl : x.Le x.top Z y) (hZ : ∀ q, ClsZ q → ¬ Z q) (hz : ¬ Z 292057776472) :
    y.ClT env k b tv sl0 sl cls Ms := by
  obtain ⟨h1, h2, ⟨hi, h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  have c := hl.ps 292057776472 (by unfold Pst; decide) hz
  exact ⟨h1.keep hl hZ, h2, ⟨hi, by rw [c]; exact h3, by rw [c]; exact hl.msT (Nat.le_refl _) h4⟩, h5, h6, h7, h8, h9⟩

theorem Kx.room128 (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C ((nw n + 1) <<< (7 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ x.top + 128 * (n + 1) ≤ y.top) X s := by
  have e : (nw n + 1) <<< (7 : Nat) = nw (128 * (n + 1)) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  exact (xalloc_wide x (n := 128 * (n + 1)) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, y3⟩) fun _ _ _ q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_block_classes` is `checkBlockClasses`.** -/
theorem Kx.blkClasses {x : Kx V G g0 s} (h : x.Pvs pl B ns F cv tv p cap es b s0) (Y : Gy G) {f : Name → Option ConstantInfo} (hf : FndX G.env f) (hr0 : 0 < B.rcs.length) (hfv : ∀ r ∈ B.rcs, r.ty.hasFvar = false) :
    wp (Nm.l_ind_block_classes C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top ClbZ y ∧ ∃ sl0 sl cls Ms, y.ClT G.env B.tys.length x.top tv sl0 sl cls Ms ∧ cls.length = B.rcs.length ∧
      ∀ m, y.P m → x.P m ∧ ∀ (fe : FEnv) ps, fe.find? = f → Stg (qC es) (qT es) G.env fe.env ps → EnvX G.env fe.env → StoredFacts fe.env → (∀ n, G.env.find? n = none → fe.find? n ≠ none → n ∈ B.names) →
        checkBlockClasses (semOps V G.env m.M s0) fe ((B.shc ns cv).withSort s0) tv = .ok (⟨sl0, cls⟩, Ms)) X s := by
  have x8 := x.t8; have hx1 := x.tl; have hxt := x.th
  have hT := h.ph.ph.tab
  have hnt := hT.ntl; have hnp := h.nc.np
  obtain ⟨R, hop⟩ := h.nc.op
  obtain ⟨htl, htc⟩ := opn_vars hop
  obtain ⟨pv, pv1, pv2, pv3⟩ := h.nc.pr
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have xd := x.le_dec (k := x.top) (Z := NoW)
  have hPd := h.cl xd.no
  dsimp only [Nm.l_ind_block_classes]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hT.np)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some hT.nt)) (wp_retS ?_))
  rw [Fd_ind_class_read G.hctx]
  refine wp_call ((x.dec.classRd hPd.ph.ph.tab hr0 hfv (hPd.ph.ph.im.mem hPd.ph.ph.f1) hop (by show x.dec.Ts (s.mem 292057776280) tv; rw [pv1]; exact xd.ts pv3 (Nat.le_refl _)) ns).imp (fun ok s1 hw => ?_) fun _ _ _ q => wp_throw q)
  rcases hw with rfl | ⟨rfl, r, r1, sl, cls, sl0, hCr, hcl, hcr, hSl⟩
  · exact wp_ite (fun _ => wp_throw (G.hE _ _)) fun c => absurd rfl c
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  have xr : x.Le x.top ClsZ r := xd.no.trans r1 (Nat.le_refl _)
  have hPr : r.Pvs pl B ns F cv tv p cap es b s0 := h.clb (xr.mono (Nat.le_refl _) fun _ q => .inr q)
  have hxr := xr.top
  have hCr : r.CrT x.top sl cls := hCr
  obtain ⟨⟨lo0, sb, hST⟩, sns, snc, -, -, -⟩ := id hCr
  have hb := hST.2.1; have hc := hST.2.2.1; have hd := hST.2.2.2.1; have hrt := r.th; have r8 := r.t8
  have hsl : sl.length < 2 ^ 28 := by omega
  have hmp : (motPos sl).length ≤ sl.length := by rw [← classes_len]; exact List.length_filterMap_le ..
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some snc)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some sns)) (wp_popS ?_))
  -- the rows' room
  refine wp_call ((r.dec.room128 (n := (motPos sl).length) (by omega)).imp (fun ms s2 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have u2 : ms.toNat = r.top := u2
  have u3 : r.top + 128 * ((motPos sl).length + 1) ≤ u.top := u3
  have ru : r.Le r.top NoW u := r.le_dec.trans u1 (Nat.le_refl _)
  obtain ⟨p1, v, v1, v2, v3⟩ := u.st64 (Z := fun q => q = 292057776472) (k := u.top) (a := 292057776472) (v := ms) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  refine wp_upd p1 (wp_popS (wp_seqS (wp_popS ?_)))
  have rv : r.Le r.top ClcZ v := ru.no.trans (v1.mono (Nat.le_refl _) fun _ q => .inr q) ru.top
  have cms : (upd1 s2.mem 292057776472 ms) 292057776472 = ms := upd1_self ..
  -- the keys
  refine Kx.keysGd rfl hST rv (np := B.np) (by omega) fun s3 z z1 hG => ?_
  show wp _ _ _ _
  have rz := rv.trans z1.no rv.top
  have hzt : v.top ≤ z.top := z1.top
  -- the counts
  refine wp_call ((z.dec.room1 (n := B.tys.length) (by omega)).imp (fun sn s4 ⟨a, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have a2 : sn.toNat = z.top := a2
  have za : z.Le z.top NoW a := z.le_dec.trans a1 (Nat.le_refl _)
  have z8 := z.t8; have a8 := a.t8; have hat := a.th; have hza := za.top
  have ha3 : sn.toNat + 4 * (B.tys.length + 1) ≤ a.top := a3.2.2
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine a.zeroL (l := [sn, ms, nw sl.length, nw (motPos sl).length, 1, nw B.tys.length, nw B.np]) 5 0 a3 (by omega) (by omega) rfl rfl fun s5 c g c1 c2 c3 c4 => ?_
  show wp _ _ _ _
  have rc : r.Le r.top ClcZ c := (rz.trans za.no rz.top).trans ((c1.mono (Nat.le_of_eq a2.symm) fun _ q => q).no) (by have := rz.top; omega)
  -- the rows
  refine wp_popS (wp_seqS ?_)
  refine Kx.clsRun hPr Y hf rfl hST hG rc (ms := ms) (sn := sn) (by omega) (by omega) (n := (motPos sl).length) (Nat.le_refl _) (by omega) (by omega) (hi := a.top) a8 (by omega) ha3 c3 c4 fun s6 d Ms g' d1 d3 d4 d5 d6 dk d7 => ?_
  show wp _ _ _ _
  -- exactly one class each
  refine wp_seqS (wp_popS ?_)
  refine d.onesL (l := [nw sl.length, sn, ms, nw sl.length, nw (motPos sl).length, 1, nw B.tys.length, nw B.np]) 6 1 d4 (by omega) rfl rfl fun s7 e e1 e2 e3 => ?_
  dsimp only [popQ, seqQ, List.tail]
  refine wp_pure ?_
  have re : r.Le r.top ClcZ e := (rc.trans (d1.mono (Nat.le_refl _) fun _ q => .inl q) (by omega)).trans (e1 r.top).no (Nat.le_refl _)
  have xe : x.Le x.top ClbZ e := (xr.mono (Nat.le_refl _) fun _ q => .inr q).trans (re.mono (Nat.le_refl _) fun _ q => .inl q) hxr
  -- the cell of the rows
  have cm : s7.mem 292057776472 = ms := by
    have k : ∀ {t t' : St σ} {y : Kx V G g0 t} {y' : Kx V G g0 t'} {k : Nat} {Z : W → Prop}, y.Le k Z y' → ¬ Z 292057776472 → t'.mem 292057776472 = t.mem 292057776472 := fun h n => h.ps _ (by unfold Pst; decide) n
    have n0 : ¬ NoW 292057776472 := fun q => q
    exact (k (e1 0) n0).trans ((k d1 (by unfold QsW; decide)).trans ((k c1 n0).trans ((k za n0).trans ((k z1 n0).trans cms))))
  have hkey := hSl.keys htl hG
  have hMt : e.MsT ms a.top Ms.length Ms (motPos sl) := by rw [d6]; exact (e1 d.top).msT (Nat.le_refl _) d3
  refine ⟨e, xe, sl0, sl, cls, Ms, ⟨hCr.keep re ClcZ.cls, hSl, ⟨a.top, by rw [cm]; omega, by rw [cm]; exact hMt⟩, by rw [htl]; exact dk, by rw [htl]; exact hkey, d6, by rw [d6]; exact hSl.ihB (hSl.motPos ▸ (rdB hcr).1), by rw [d6]; exact hSl.motPos ▸ (rdB hcr).2⟩, hcl, fun m hm => ?_⟩
  obtain ⟨q1, q2⟩ := d7 m ((e1 0).p m hm)
  refine ⟨xr.p m (rc.p m q1), fun fe ps b1 b2 b3 b4 b5 => ?_⟩
  have hN : ((B.shc ns cv).withSort s0).memberNames = B.names := BlE.shc_names ns cv
  have hck : (ClassRead.classes ⟨sl, []⟩).length = Ms.length := by rw [classes_len, d6]
  refine blockClasses_ok (ks := ClassRead.classes ⟨sl, []⟩) ?_ hkey (majors_ok hck.symm fun i h1 h2 => q2 i h1 h2 fe ps b1 b2 b3 b4) fun t ht => ?_
  · rw [npc_eq (by rw [b1]; exact hf) (by rw [hN]; exact b5), hN]; exact hcr
  · have ht : t < B.tys.length := by
      have : ((B.shc ns cv).withSort s0).k = B.tys.length := by show (List.map _ (List.range _)).length = _; rw [List.length_map, List.length_range]
      omega
    obtain ⟨k1, k2⟩ := d5 t ht
    have := (e3 t ht).symm.trans k1
    exact (nw_inj32 (by decide) k2 this).symm
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.blkClasses
