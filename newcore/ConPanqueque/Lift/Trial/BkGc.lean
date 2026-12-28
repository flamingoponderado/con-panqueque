import ConPanqueque.Lift.Trial.BkGb

/-!
# Trial: a new container frame

`Kx.contNew`: `nest_cont_new`, con-leche's `nestContNew`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The number of active keys is written.** -/
theorem Kx.Wks.setAct {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l l' : List NestKey} {t : Nat} (h : x.Wks H st l t) (hl : x.Le x.top AcZ y) (hk : y.Keys 293165072384 l') (hl' : l'.length ≤ 2 ^ 20) {a : List NestKey} (am : ∀ k, k ∈ a ↔ k ∈ l') :
    ConPanqueque.Lift.st64 C s'.mem 292057776392 (nw l'.length) = some (upd1 s'.mem 292057776392 (nw l'.length)) ∧ ∃ z : Kx V G g0 (⟨upd1 s'.mem 292057776392 (nw l'.length), s'.clock, s'.ffi⟩ : St σ), x.Le x.top KyZ z ∧ y.top = z.top ∧ z.Wks H { st with active := a } l' t := by
  obtain ⟨p, z, z1, z2, -⟩ := y.st64 (Z := fun q => q = 292057776392) (k := y.top) (a := 292057776392) (v := nw l'.length) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  have a1 : (293131517952 : W).toNat = 293131517952 := rfl
  have a2 : (293165072384 : W).toNat = 293165072384 := rfl
  have a3 : (292057776392 : W).toNat = 292057776392 := rfl
  have L : x.Le x.top (fun q => AcZ q ∨ q = 292057776392) z := (hl.mono (Nat.le_refl _) fun q hq => .inl hq).trans (z1.mono (Nat.le_refl _) fun q hq => .inr hq) hl.top
  have L' : x.Le x.top KyZ z := L.mono (Nat.le_refl _) fun q hq => hq.elim AcZ.ky fun e => by subst e; unfold KyZ; decide
  have kl := h.kl
  refine ⟨p, z, L', z2.symm, h.keys L' (Nat.le_refl _) rfl ?_ kl ?_ (upd1_self s'.mem 292057776392 _) hl' ?_ am⟩
  · exact (L.ps _ (by unfold Pst; decide) (by unfold AcZ; decide)).trans h.kc
  · refine h.ky.keep L (by decide) (by decide) (by rw [a1, Array.length_toList]; omega) fun q hq => ?_
    rw [a1, Array.length_toList]
    rcases hq with hq | rfl
    · unfold AcZ at hq; omega
    · omega
  · exact hk.keep z1 (by decide) (by decide) (by rw [a2]; omega) fun q hq => by subst hq; omega

/-- The word of a nested field. -/
theorem kdW_nest {kb : Nat} (hkb : kb < 2 ^ 32) : ((4 : W) ||| (if nw kb ≠ 0 then (1 : W) else 0) <<< (8 : Nat)) = kdW (.nested (kb != 0)) := by
  unfold kdW
  dsimp only
  by_cases hk0 : kb = 0
  · subst hk0; decide
  · have h1 : nw kb ≠ 0 := fun e => hk0 (by have := congrArg BitVec.toNat e; rw [nw_toNat hkb] at this; exact this)
    have h2 : (kb != 0) = true := bne_iff_ne.2 hk0
    rw [ite_eq_left h1, h2]; rfl

/-- The new frame, run on the reference. -/
def CnR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (ctx : NestCtx) (f : Nat) (prog : List NestHole) (kb : Nat) (n : Name) (us : List Level) (ds : List Expr) (npc : Nat) (cty : Expr) (st st' : NestState) : Prop :=
  ∀ env' ps, Stg q T env env' ps → EnvX env env' → StoredFacts env' → nestContNew ctx (semOps V env M ctx.sort) env' (nestPos (semOps V env M ctx.sort) env' ctx f) prog kb n us ds npc cty st = .ok (.nested (kb != 0), st')

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`nest_cont_new`**. -/
theorem Kx.contNew (x : Kx V G g0 s) (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} (P : PosK V G g0 (C := C) (X := X) ctx q T f) (hf : FndX G.env ctx.find?) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} {prog : List NestHole} {us : List Level}
    {ds : List Expr} {pp c uw dw ty dsn : W} {n : Name} {cty : Expr} {npc kb : Nat} {cl : Bool} (hW : x.Wx ctx q T) (hK : x.Wks H st l t) (hH : ∀ a, H a → a < x.top) (hF : x.Frm ctx pp prog t) (hc : x.Nm c n) {cv : ConstantVal} {caps : IndCaps} (hI : G.env.find? n = some (.indInfo cv caps))
    (hu : x.Lz uw us) (hd : x.Ts dw ds) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdf : ∀ a ∈ ds, a.fvarRange ≤ ctx.hiAt prog.length) (hl : ds.length < 2 ^ 30) (hnp : npc < 2 ^ 32) (hty : x.D ty cty) (hdn : x.D dsn (lsE ds)) (hkb : kb < 2 ^ 32)
    (hcl : ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = cl) :
    wp (Nm.l_nest_cont_new C (nw f) pp (nw prog.length) (nw kb) c uw dw (nw ds.length) (nw npc) ty dsn (obw cl)) (fun w s' => w = kdW (.nested (kb != 0)) ∧ ∃ (y : Kx V G g0 s') (st' : NestState), x.Le x.top (WkZ t) y ∧ y.Wks H st' l t ∧
      ∀ m, y.P m → x.P m ∧ CnR G.env m.M q T ctx f prog kb n us ds npc cty st st') X s := by
  have hnn := hW.lt; have hnP := hW.np
  have f1 := hF.lo; have f2 := hF.tp; have f3 := hF.t8; have f4 := hF.hi
  have tr := hK.tr
  dsimp only [Nm.l_nest_cont_new, Nm.s_nest_cont_new]
  refine wp_retS (wp_seqS ?_)
  -- the stack of the walk
  obtain ⟨wq, hwq⟩ : ∃ wq, wq = (if cl then [] else prog) := ⟨_, rfl⟩
  refine wp.imp (Q := fun r s1 => s1 = s ∧ ∃ wp', r = SR.norm [nw wq.length, wp', nw f, pp, nw prog.length, nw kb, c, uw, dw, nw ds.length, nw npc, ty, dsn, obw cl] ∧ x.Frm ctx wp' wq t) ?_ (fun r s1 h => ?_) fun _ _ _ q => q
  · refine wp_ite (fun e => wp_pure ⟨rfl, pp, ?_, ?_⟩) fun e => ?_
    · rw [hwq, obw0.1 e]; rfl
    · rw [hwq, obw0.1 e]; exact hF
    · have e : cl = true := by cases cl with
        | true => rfl
        | false => exact absurd rfl e
      have tn : (nw t).toNat = t := by unfold nw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some hK.tc)) (wp_pure ⟨rfl, nw t, by rw [hwq, e]; rfl, ?_⟩)
      rw [hwq, e]
      exact ⟨by omega, by rw [tn]; rfl, f3, f4, fun i hi => absurd hi (Nat.not_lt_zero _), hW.ri (nw t) (by omega) (by omega) (by omega)⟩
  obtain ⟨rfl, wp', rfl, hF'⟩ := h
  have hdf' : ∀ a ∈ ds, a.fvarRange ≤ ctx.hiAt wq.length := by
    rw [hwq]
    cases cl with
    | false => exact hdf
    | true => exact fun a ha => by have := of_decide_eq_true (List.all_eq_true.1 hcl a ha); rw [Expr.fvarB_eq] at this; exact this
  have g1 := hF'.lo; have g2 := hF'.tp
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ctx.hiAt wq.length := ⟨_, rfl⟩
  have hhn : hi = ctx.nP + ctx.names.length + wq.length := hhi
  show wp _ _ _ _
  refine wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some hW.nn.cp)) (wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some hW.nn.ct)) (wp_popS ?_))
  -- the recorded block
  show wp (PM.call (Nm.l_ind_all_of C c) _ _) _ _ _
  refine wp_call ((x.dec.allOf (hW.move (t := 0) (x.le_dec (k := x.top)).no (Nat.le_refl _)).al (x.le_dec (k := 0) (Z := NoW) |>.nm hc) hI).imp (fun al s2 ⟨a, L, a1, a2, a3, a4, a5⟩ => ?_) fun _ _ _ q => wp_throw q)
  have hLl := a5.1
  have xa : x.Le x.top NoW a := x.le_dec.trans (a1 _) (Nat.le_refl _)
  have a2 : a.top = x.top := a2
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some a3)) (wp_popS ?_)
  have e2 : (nw L.length + 2 : W) = nw (L.length + 2) := nwA _ _
  rw [e2]
  refine wp_call ((a.dec.room (n := L.length + 2) (by omega)).imp (fun gn s3 ⟨b, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have b2 : gn.toNat = a.top := b2
  have ab : a.Le a.top NoW b := a.le_dec.trans b1 (Nat.le_refl _)
  refine wp_popS ?_
  refine wp_call ((b.dec.room (n := L.length + 2) (by omega)).imp (fun gt s4 ⟨d, d1, d2, d3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have d2 : gt.toNat = b.top := d2
  have bd : b.Le b.top NoW d := b.le_dec.trans d1 (Nat.le_refl _)
  have ad : a.Le a.top NoW d := ab.trans bd ab.top
  have xd : x.Le x.top NoW d := xa.trans ad xa.top
  have G0 : d.Grp gn gt (L.length + 2) [] := ⟨d1.buf (b.le_dec (k := b.top) (Z := NoW) |>.buf b3), by have := b3.2.2; omega, d3, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨m1, p1, m2, p2, e, e1, e3, e4⟩ := G0.push (Nat.succ_pos _) (xd.nm hc) (xd.den hty)
  have z4 : ∀ p : W, ad4 p ([] : List (Name × Expr)).length = p := fun p => BitVec.add_zero p
  rw [z4] at p1 p2
  have e3 : e.top = d.top := e3
  have x8 := x.t8
  have ae : a.Le a.top NoW e := ad.trans (e1.mono (by have := a.t8; omega) fun _ q => q) (Nat.le_refl _)
  have xe : x.Le x.top NoW e := xa.trans ae xa.top
  refine wp_upd p1 (wp_upd p2 (wp_popS (wp_seqS (wp_popS ?_))))
  have hi1 : nw ctx.nP + nw ctx.names.length + nw wq.length = nw hi := by rw [hhn, nwA, nwA]
  -- the group
  nrm
  rw [hi1]
  refine Kx.growRun (x := a) (z := e) ae (hW.move (t := 0) xa.no (Nat.le_refl _)) hf (hi := hi) (by omega) (by omega) a5 (n := n) (cty := cty) (xa.lz hu) (xa.ts hd (Nat.le_refl _)) (by omega) hdc e4 (by omega) (r := [nw npc, ty, dsn, obw cl]) fun s6 u g u1 u2 u3 u4 => ?_
  dsimp only [popQ, seqQ, List.tail]
  have xu : x.Le x.top NoW u := xa.trans u1 xa.top
  have hKu : u.Wks H st l t := hK.no xu (Nat.le_refl _)
  have gln := u3.ln
  have lal := hKu.al
  -- the active keys
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some hKu.ac)) ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc' => ?_
  have hr : l.length + g.length < 2 ^ 20 := by
    refine Nat.lt_of_not_le fun q => hc' (BitVec.le_def.2 ?_)
    show (1048576 : W).toNat ≤ (nw l.length + nw g.length).toNat
    rw [nwA, nw_toNat (by omega), show (1048576 : W).toNat = 1048576 from rfl]; exact q
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine u.actRun hKu.ak u3 hr (xu.lz hu) (xu.den hdn) (r := [obw cl]) fun s7 v v1 v2 => ?_
  dsimp only [popQ, seqQ, List.tail]
  have hlg : (l ++ gkeys us ds g).length = l.length + g.length := by unfold gkeys; rw [List.length_append, List.length_map]
  obtain ⟨p3, z, z1, z2, z3⟩ := hKu.setAct v1 v2 (by omega) (a := g.map (fun p => (⟨p.1, us, ds⟩ : NestKey)) ++ st.active) fun k => by
    rw [List.mem_append, List.mem_append, hKu.am, or_comm]; rfl
  have hwz : (nw l.length + nw g.length : W) = nw (l ++ gkeys us ds g).length := by rw [hlg, nwA]
  show wp (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776392 (nw l.length + nw g.length)) _) _ _ _
  rw [hwz]
  refine wp_upd p3 ?_
  -- the frame
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw f, wp', nw wq.length, nw hi, uw, dw, nw ds.length, nw npc, gn, gt, nw g.length]) _ _) _ _ _
  rw [Fd_nest_frame G.hctx, hhi]
  have uz : u.Le u.top (WkZ t) z := z1.mono (Nat.le_refl _) fun _ q => q.wk
  have xz : x.Le x.top (WkZ t) z := xu.no.trans uz xu.top
  have zd : z.Le z.top NoW z.dec := z.le_dec
  have xzd : x.Le x.top (WkZ t) z.dec := xz.trans zd.no xz.top
  have u3d := u3.move (uz.trans zd.no uz.top) (Nat.le_refl _)
  refine wp_call ((z.dec.nestFrame Y P hf (hW.move xzd (Nat.le_refl _)) (z3.no zd (Nat.le_refl _)) (fun a ha => Nat.lt_of_lt_of_le (hH a ha) xzd.top) (hF'.le xzd (Nat.le_refl _)) (xzd.lz hu) (xzd.ts hd (Nat.le_refl _)) hdc hdf' hl u3d.nma u3d.ts (by omega) hnp).imp (fun _ s8 ⟨b', st1, b1', b2', b3'⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xb : x.Le x.top (WkZ t) b' := xzd.trans b1' xzd.top
  show wp _ _ _ _
  -- the active keys again
  obtain ⟨p4, w, w1, w2, w3⟩ := b2'.setAct (.refl _) b2'.ak.take hK.al (a := st.active) hK.am
  refine wp_upd p4 (wp_seqS ?_)
  have bw' : b'.Le b'.top (WkZ t) w := w1.mono (Nat.le_refl _) fun _ q => q.wk
  have xw : x.Le x.top (WkZ t) w := xb.trans bw' xb.top
  have Gw : w.Grp gn gt (L.length + 2) g := (u3d.move b1' (Nat.le_refl _)).move bw' (Nat.le_refl _)
  -- the model
  have run : ∀ m, b'.P m → x.P m ∧ CnR G.env m.M q T ctx f prog kb n us ds npc cty st { st1 with active := st.active, keys := if cl then nestAcceptGroup us ds g st1.keys else st1.keys } := fun m hm => by
    obtain ⟨n1, n2⟩ := b3' m hm
    refine ⟨xzd.p m n1, fun env' ps h1 h2 h3 => ?_⟩
    have hg := u4 (semOps V G.env m.M ctx.sort) env' h2 rfl
    have hm' : mates n L = mates n (nestBlockOf ctx n) := by
      rw [a4]; unfold nestBlockOf; rw [hf.1 _ _ hI]
    rw [hm', hhi, hwq] at hg
    have hfr := n2 env' ps h1 h2 h3
    rw [hwq] at hfr
    exact contNew_ok hcl hg hfr
  -- the accepted keys
  refine wp.imp (Q := fun r s9 => r = SR.norm [nw l.length, nw g.length, gt, gn, nw L.length, al, nw hi, nw wq.length, wp', nw f, pp, nw prog.length, nw kb, c, uw, dw, nw ds.length, nw npc, ty, dsn, obw cl] ∧ ∃ y : Kx V G g0 s9, w.Le w.top KyZ y ∧ y.Wks H { st1 with active := st.active, keys := if cl then nestAcceptGroup us ds g st1.keys else st1.keys } l t) ?_ (fun r s9 h => ?_) fun _ _ _ q => q
  · rw [← hhi]
    refine wp_ite (fun e => wp_pure ⟨rfl, w, .refl _, ?_⟩) fun e => wp_popS ?_
    · rw [obw0.1 e]; exact w3
    · have e : cl = true := by cases cl with
        | true => rfl
        | false => exact absurd rfl e
      refine w.accRun w3 Gw (by omega) (xw.lz hu) (xw.den hdn) (r := [obw cl]) fun s10 y y1 y2 => ?_
      refine ⟨rfl, y, y1, ?_⟩
      rw [e]; exact y2
  obtain ⟨rfl, y, y1, y2⟩ := h
  show wp _ _ _ _
  nrm
  rw [kdW_nest hkb]
  refine wp_pure ⟨rfl, y, { st1 with active := st.active, keys := if cl then nestAcceptGroup us ds g st1.keys else st1.keys }, xw.trans (y1.mono (Nat.le_refl _) fun _ q => q.wk) xw.top, y2, fun m hm => run m (w1.p m (y1.p m hm))⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Wks.setAct
#print axioms ConPanqueque.Lift.Front.Kx.contNew
