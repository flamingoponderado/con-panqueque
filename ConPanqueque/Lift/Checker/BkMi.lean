import ConPanqueque.Lift.Checker.BkMh
/-! # Inductive blocks: the recursors of the stream against the generated ones -/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_stream_rec (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 116, 114, 101, 97, 109, 95, 114, 101, 99]) [a] = Nm.l_ind_stream_rec C a := by unfold Fd; rw [Nm.F_ind_stream_rec hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE}
variable {sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor}
variable {ty : Nat → Expr} {el : Level} {PB PV : List Expr} {names : List Name} {tbl : List NestCtorNf} {Y : Nat → ClassCtor} {Ni : Nat → Nat × List (Nat × Nat)} {Er : Nat → Expr} {Rl : Nat → Nat → Expr}

/-- **What the check of a recursor finds.** -/
structure StmR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (nR : Bool) (rc : RcE) (Mj : TargetMajor) (E : Expr) (R : Nat → Expr) : Prop where
  len : rc.rules.length = (if nR = true then [] else Mj.ctors).length
  shp : ∀ i (h : i < rc.rules.length) (h' : i < (if nR = true then [] else Mj.ctors).length), rc.rules[i].ctor = (if nR = true then [] else Mj.ctors)[i].1.name ∧ rc.rules[i].nfields = (if nR = true then [] else Mj.ctors)[i].2
  nst : streamNestedOk rc.ty rc.mi rc.rp (generatedFire Mj rc.rp) = true
  ty : rc.ty = E ∨ RtyR env M q T (rc.mi + 1) rc.ty E
  ru : ∀ i (hi : i < rc.rules.length), RulR env M q T rc.lps rc.rp rc.rules[i] (R i)

/-- **`streamRecCheck` passes.** -/
theorem stmRec_of {env env' : Env} {M : Name → List Nat → V} {q q' : QCtx} {T T' : Nat → Expr} {nR : Bool} {rc : RcE} {Mj Mj' : TargetMajor} {E : Expr} {R : Nat → Expr} (h : StmR env M q T nR rc Mj E R) (hI : QIn q env env' none) (hQ : QHasT q T env') (hC : CvQ env M q' T' rc.lps rc.ty)
    (hI' : QIn q' env env' (some rc.lps)) (hQ' : QHasT q' T' env') (hc : rc.ty.looseBVarsBounded 0 = true) (hf : rc.ty.hasFvar = false) (hf' : E.hasFvar = false) (hj : Mj'.ctors = if nR = true then [] else Mj.ctors) (hj' : generatedFire Mj' rc.rp = generatedFire Mj rc.rp) {gs : List Expr}
    (hg : gs.length = rc.rules.length) (hg' : ∀ i (h : i < gs.length), gs[i] = R i) (tgt : Nat) (u : Level) : streamRecCheck (semOps V env M u) (mkFEnv env') ⟨⟨rc.nm, rc.lps, rc.ty⟩, rc.rp, rc.mi, tgt, rc.rules, rc.k⟩ (⟨rc.nm, rc.lps, E⟩, Mj', gs) = .ok () := by
  have k1 : streamRulesShape (m := CheckM) rc.nm rc.rules Mj'.ctors = .ok () := by rw [hj]; exact shape_of h.len h.shp
  have k2 : streamNestedOk rc.ty rc.mi rc.rp (generatedFire Mj' rc.rp) = true := by rw [hj']; exact h.nst
  have k3 : streamRulesCheck (semOps V env M u) (mkFEnv env') rc.nm rc.lps rc.rp rc.rules gs = .ok () := rulesChk_of hI hQ hg.symm (fun i h1 h2 => by rw [hg' i h2]; exact h.ru i h1) _ u
  unfold streamRecCheck streamRecCompare
  dsimp only
  rw [k1, k2, k3]
  rcases h.ty with e | e
  · rw [e]; simp only [beq_self_eq_true, bind, Except.bind, pure, Except.pure, ite_true]
  · rw [tyChk_of hC hI' hQ' hc hf hf' e hQ]
    simp only [bind, Except.bind, pure, Except.pure, ite_true, ite_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_stream_rec`.** -/
theorem Kx.streamRec (x : Kx V G g0 s) (Yg : Gy G) (h : x.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl) {r c : Nat} (hr : r < B.rcs.length) (hcl : cls.length = B.rcs.length) (hcr : cls.getD r 0 = c) (hc : c < Ms.length) (hmb : ∀ t, Ms[c].member = some t → t < 2 ^ 31) (hrp : B.rcs[r].rp ≤ 2 ^ 30) (cv' : List Expr) (s0 : Level) :
    wp (Nm.l_ind_stream_rec C (nw r)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ StmR G.env m.M (qC es) (qT es) ((B.shc ns cv').withSort s0).noRules B.rcs[r] Ms[c] (Er r) (Rl r)) X s := by
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hnr := h.ph.tab.nrl
  have hrl : ld32 C s.mem (rwR r + 36) = some (nw B.rcs[r].rules.length) := by obtain ⟨_, _, h, _⟩ := (h.ph.tab.rc r hr).ru; exact h
  obtain ⟨H, rM, -, -⟩ := h.gt.na.gs.row hc
  generalize hnR : ((B.shc ns cv').withSort s0).noRules = nR
  dsimp only [Nm.l_ind_stream_rec, Nm.s_ind_stream_rec]
  refine wp_ev (a := s.mem 292057776480) (dm _ _ (by decide)) (wp_ev (a := nw (cls.getD r 0)) (h.gt.na.rc.rd _ (by omega)) ?_)
  rw [hcr]
  refine wp_ev (a := nw B.rcs[r].rules.length) (by exact hrl) (wp_ev (a := s.mem 292057776472) (dm _ _ (by decide)) (wp_ev (a := nw Ms[c].ctors.length) (by exact rM.nc.1) (wp_retS (wp_seqS ?_))))
  have xd := x.le_dec (k := x.top) (Z := NoW)
  have hd := h.no xd
  refine x.callR (x.dec.noRules h.ph.nt0 hd.ph.tab hd.ph.elm ns cv' s0) fun nru s1 y y1 y2 y3 y4 => ?_
  rw [hnR] at y4
  have hy := h.no (y1 x.top NoW)
  -- the constructors to compare
  refine wp.imp (Q := fun rr s2 => rr = .norm [nw (if nR = true then [] else Ms[c].ctors).length, nw B.rcs[r].rules.length, nw c, nw r] ∧ s2 = s1) ?_ (fun rr s2 ⟨e1, e2⟩ => ?_) fun _ _ _ q => q
  · subst y4
    cases nR with
    | false => exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩
  subst e1 e2
  obtain ⟨H, rM, -, -⟩ := hy.gt.na.gs.row hc
  obtain ⟨w32, -⟩ := hy.gt.na.gs.wds hc
  refine show wp _ _ _ _ from wp_ev (a := s2.mem 292057776472) (dm _ _ (by decide)) (wp_ev (a := s2.mem (msA (s2.mem 292057776472) c + 32)) (by exact w32) (wp_seqS ?_))
  have yd := y.le_dec (k := y.top) (Z := NoW)
  have hyd := hy.no yd
  have hcn := rM.nc.2
  have hD : y.dec.Dsc (s2.mem (msA (s2.mem 292057776472) c + 32)) (if nR = true then [] else Ms[c].ctors) := by
    cases nR with
    | false => exact fun k d e => rM.cd.2 k d e
    | true => exact fun k d e => nomatch e
  refine wp_call ((y.dec.rulesShape hyd.ph.tab hr (by cases nR <;> simp <;> omega) hD).imp (fun _ s3 ⟨z, z1, z2, z3, len, shp⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have yz : y.Le y.top NoW z := yd.trans z1 (Nat.le_refl _)
  have hz := hy.no yz
  have hle : B.rcs[r].rules.length ≤ Ms[c].ctors.length := by rw [len]; cases nR <;> simp
  obtain ⟨H, rM, -, -⟩ := hz.gt.na.gs.row hc
  refine show wp _ _ _ _ from wp_ev (a := s3.mem 292057776472) (dm _ _ (by decide)) (wp_ev (a := posW Ms[c].member) (by exact rM.mb) (wp_seqS ?_))
  -- the major premise of an auxiliary recursor
  refine wp.imp (Q := fun rr s4 => rr = .norm [nw (if nR = true then [] else Ms[c].ctors).length, nw B.rcs[r].rules.length, nw c, nw r] ∧ ∃ u : Kx V G g0 s4, z.Le z.top NoW u ∧ streamNestedOk B.rcs[r].ty B.rcs[r].mi B.rcs[r].rp (generatedFire Ms[c] B.rcs[r].rp) = true) ?_ (fun rr s4 ⟨e1, u, u1, nst⟩ => ?_) fun _ _ _ q => q
  · cases hm : Ms[c].member with
    | some t => exact wp_ite (fun q => absurd q (posW_ne0 (hmb t hm))) fun _ => wp_pure ⟨rfl, z, .refl _, by unfold generatedFire; rw [hm]; rfl⟩
    | none =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      show wp (PM.call (Fd C Nm.prog _ [nw r, nw c]) _ _) _ _ _
      rw [Fd_ind_stream_nested_ok G.hctx]
      have zd := z.le_dec (k := z.top) (Z := NoW)
      have hzd := hz.no zd
      refine wp_call ((z.dec.nestedOk hzd.ph.tab hzd.gt.na.gs hr hc hrp).imp (fun w s4 ⟨u, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
      exact wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_pure ⟨rfl, u, zd.trans u1 (Nat.le_refl _), by unfold generatedFire; rw [hm]; exact u2 w0⟩
  subst e1
  have hu := hz.no u1
  have R := hu.ph.tab.rc r hr
  obtain ⟨tw, t1, t2⟩ := R.ty
  obtain ⟨gw, g1, g2⟩ := hu.go.ty r hr
  obtain ⟨a8, b8⟩ := R.np
  obtain ⟨a12, b12⟩ := R.mo
  obtain ⟨a16, b16⟩ := R.mi
  obtain ⟨a20, b20⟩ := R.ni
  refine show wp _ _ _ _ from wp_ev (a := tw) (by exact t1) (wp_ev (a := gw) (by exact g1) (wp_seqS ?_))
  -- the types
  refine wp.imp (Q := fun rr s5 => rr = .norm [nw (if nR = true then [] else Ms[c].ctors).length, nw B.rcs[r].rules.length, nw c, nw r] ∧ ∃ v : Kx V G g0 s5, u.Le u.top QsW v ∧ ∀ m, v.P m → u.P m ∧ (B.rcs[r].ty = Er r ∨ RtyR G.env m.M (qC es) (qT es) (B.rcs[r].mi + 1) B.rcs[r].ty (Er r))) ?_ (fun rr s5 ⟨e1, v, v1, v2⟩ => ?_) fun _ _ _ q => q
  · refine wp_ite (fun _ => ?_) fun e => wp_pure ⟨rfl, u, .refl _, fun m hm => ⟨hm, .inl (Bst.D.uniq g2 (Classical.not_not.1 e ▸ t2))⟩⟩
    refine wp_ev (a := nw B.rcs[r].np) (by exact a8) (wp_ev (a := nw B.rcs[r].nmo) (by exact a12) (wp_ev (a := nw B.rcs[r].nmi) (by exact a16) (wp_ev (a := nw B.rcs[r].ni) (by exact a20) (wp_popS ?_))))
    rw [nwA B.rcs[r].np B.rcs[r].nmo, nwA (B.rcs[r].np + B.rcs[r].nmo) B.rcs[r].nmi, nwA (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi) B.rcs[r].ni, nw_succ]
    show wp (PM.call (Fd C Nm.prog _ [tw, gw, nw (B.rcs[r].mi + 1)]) _ _) _ _ _
    rw [Fd_ind_rec_ty_check G.hctx]
    have ud := u.le_dec (k := u.top) (Z := NoW)
    obtain ⟨lpp, nlp, Lp, qb⟩ := (hu.no ud).qb
    refine wp_call ((u.dec.recTyChk Yg qb (ud.den t2) (ud.den g2) (by show B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni + 1 + 1 < _; omega)).imp (fun _ s5 ⟨v, v1, v2⟩ => ?_) fun _ _ _ q => wp_throw q)
    exact wp_pure ⟨rfl, v, ud.no.trans v1 ud.top, fun m hm => ⟨(u.le_dec (k := 0) (Z := NoW)).p m (v2 m hm).1, .inr (v2 m hm).2⟩⟩
  subst e1
  -- the rules
  have hv := hu.qs v1
  have vd := v.le_dec (k := v.top) (Z := NoW)
  refine show wp _ _ _ _ from wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw r, nw c, nw B.rcs[r].rules.length]) _ _) _ _ _
  rw [Fd_ind_rules_check G.hctx]
  refine wp_call ((v.dec.rulesChk Yg (hv.no vd) hr hcr hc hle).imp (fun _ s6 ⟨w, w1, w2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xz : x.Le x.top NoW z := (y1 x.top NoW).trans yz (Nat.le_of_eq y2.symm)
  have xu : x.Le x.top NoW u := xz.trans u1 xz.top
  have xv : x.Le x.top QsW v := xu.no.trans v1 xu.top
  refine show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨w, xv.trans (vd.no.trans w1 vd.top) xv.top, fun m hm => ?_⟩
  obtain ⟨p1, p2⟩ := w2 m hm
  obtain ⟨p3, p4⟩ := v2 m (vd.p m p1)
  exact ⟨xu.p m p3, len, shp, nst, p4, p2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_stream_recs`.** -/
theorem Kx.streamRecs (x : Kx V G g0 s) (Yg : Gy G) (h : x.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl) (hcl : cls.length = B.rcs.length) (hc : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length) (hmb : ∀ M ∈ Ms, ∀ t, M.member = some t → t < 2 ^ 31)
    (hrp : ∀ r, r < B.rcs.length → (B.rcD r).rp ≤ 2 ^ 30) (cv' : List Expr) (s0 : Level) :
    wp (Nm.l_ind_stream_recs C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ ∀ r, r < B.rcs.length → StmR G.env m.M (qC es) (qT es) ((B.shc ns cv').withSort s0).noRules (B.rcD r) (Ms.getD (cls.getD r 0) default) (Er r) (Rl r)) X s := by
  have hT := h.ph.tab
  have hnr := hT.nrl
  dsimp only [Nm.l_ind_stream_recs, Nm.s_ind_stream_recs]
  refine wp_ev (a := nw B.rcs.length) ((x.dm _ _ (by decide)).trans (congrArg some hT.nr)) (wp_retS (wp_seqS ?_))
  refine wp_count (a := 0) (b := 1) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, nw B.rcs.length] ∧ ∃ u : Kx V G g0 s5, x.Le x.top QsW u ∧
      ∀ m, u.P m → x.P m ∧ ∀ r, r < i → StmR G.env m.M (qC es) (qT es) ((B.shc ns cv').withSort s0).noRules (B.rcD r) (Ms.getD (cls.getD r 0) default) (Er r) (Rl r))
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, fun m hm => ⟨hm, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s5 hi ⟨-, rfl, u, u1, u2⟩
    have hu := h.qs u1
    have ud := (u.le_dec (k := u.top) (Z := NoW)).trans (u.dec.le_dec (k := u.top) (Z := NoW)) (Nat.le_refl _)
    have hcc := hc i hi
    have eM : Ms.getD (cls.getD i 0) default = Ms[cls.getD i 0] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcc]; rfl
    have eR : B.rcD i = B.rcs[i] := BlE.rcD_eq hi
    have hrp := hrp i hi
    rw [eR] at hrp
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog _ [nw i]) _ _) _ _ _
    rw [Fd_ind_stream_rec G.hctx]
    refine wp_call ((u.dec.dec.streamRec Yg (hu.no ud) hi hcl rfl hcc (hmb _ (List.getElem_mem hcc)) hrp cv' s0).imp (fun _ s6 ⟨v, v1, v2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    refine wp_pure ⟨hi, by show [nw i + 1, _] = _; rw [nw_succ], v, u1.trans (ud.no.trans v1 ud.top) u1.top, fun m hm => ?_⟩
    obtain ⟨p1, p2⟩ := v2 m hm
    obtain ⟨p3, p4⟩ := u2 m (ud.p m p1)
    refine ⟨p3, fun r hlt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with c | rfl
    · exact p4 r c
    · rw [eR, eM]; exact p2
  · rintro vs s5 ⟨-, rfl, u, u1, u2⟩
    exact wp_pure (X := X) ⟨u, u1, u2⟩

/-- **`streamRecsCheck` passes.** -/
theorem stmRecs_of {env env' : Env} {M : Name → List Nat → V} {q q' : QCtx} {T T' : Nat → Expr} {cv' : List Expr} {s0 : Level} (h : ∀ r, r < B.rcs.length → StmR env M q T ((B.shc ns cv').withSort s0).noRules (B.rcD r) (Ms.getD (cls.getD r 0) default) (Er r) (Rl r))
    (hc : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length) (hI : QIn q env env' none) (hQ : QHasT q T env') (hC : ∀ r, r < B.rcs.length → CvQ env M q' T' (B.rcD r).lps (B.rcD r).ty) (hI' : ∀ r, r < B.rcs.length → QIn q' env env' (some (B.rcD r).lps)) (hQ' : QHasT q' T' env')
    (hS : ∀ r, r < B.rcs.length → CvS env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty) (hE : ∀ r, r < B.rcs.length → (Er r).hasFvar = false) (u : Level) :
    streamRecsCheck (semOps V env M u) (mkFEnv env') ((B.shc ns cv').withSort s0).recs (((B.shc ns cv').withSort s0).ruleOut (outL B tv tbl Ms cls Er Rl)) = .ok () := by
  have hrs : ((B.shc ns cv').withSort s0).recs = B.rcs.map fun r => ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := rfl
  have hlo : (outL B tv tbl Ms cls Er Rl).length = B.rcs.length := by unfold outL; rw [List.length_map, List.length_range]
  have hlr : (((B.shc ns cv').withSort s0).ruleOut (outL B tv tbl Ms cls Er Rl)).length = B.rcs.length := by unfold BlockShape.ruleOut; split <;> simp [hlo]
  refine recsCheck_of (by rw [hrs, List.length_map, hlr]) fun r h1 h2 => ?_
  have hr : r < B.rcs.length := hlr ▸ h2
  have hcc := hc r hr
  have e1 : ((B.shc ns cv').withSort s0).recs[r] = ⟨⟨(B.rcD r).nm, (B.rcD r).lps, (B.rcD r).ty⟩, (B.rcD r).rp, (B.rcD r).mi, B.tgt (B.rcD r), (B.rcD r).rules, (B.rcD r).k⟩ := by
    rw [BlE.rcD_eq hr]; exact List.getElem_map ..
  have hmj : (Ms.map (clN tv tbl)).getD (cls.getD r 0) default = clN tv tbl (Ms.getD (cls.getD r 0) default) := by
    generalize cls.getD r 0 = c at hcc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcc, Option.map_some, Option.getD_some]
  have eo : ∀ h, (outL B tv tbl Ms cls Er Rl)[r]'h = (⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩, clN tv tbl (Ms.getD (cls.getD r 0) default), (List.range (Ms.getD (cls.getD r 0) default).ctors.length).map (Rl r)) := fun h => by
    rw [← hmj]
    refine (List.getElem_map ..).trans ?_
    rw [List.getElem_range]
  have H := h r hr
  rw [e1]
  cases hn : ((B.shc ns cv').withSort s0).noRules with
  | true =>
    have e2 : ∀ h, (((B.shc ns cv').withSort s0).ruleOut (outL B tv tbl Ms cls Er Rl))[r]'h = (⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩, { clN tv tbl (Ms.getD (cls.getD r 0) default) with ctors := [] }, []) := by
      have e : ((B.shc ns cv').withSort s0).ruleOut (outL B tv tbl Ms cls Er Rl) = (outL B tv tbl Ms cls Er Rl).map fun g => (g.1, { g.2.1 with ctors := [] }, []) := by unfold BlockShape.ruleOut; rw [ite_eq_left hn]
      intro h
      have := List.getElem_of_eq e h
      rw [this]
      refine (List.getElem_map ..).trans ?_
      rw [eo]
    rw [hn] at H
    rw [e2]
    exact stmRec_of H hI hQ (hC r hr) (hI' r hr) hQ' (hS r hr).cl (hS r hr).nf (hE r hr) rfl rfl (Mj' := { clN tv tbl (Ms.getD (cls.getD r 0) default) with ctors := [] }) (gs := []) (H.len).symm (fun i h => absurd h (Nat.not_lt_zero _)) _ u
  | false =>
    have e2 : ∀ h, (((B.shc ns cv').withSort s0).ruleOut (outL B tv tbl Ms cls Er Rl))[r]'h = (⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩, clN tv tbl (Ms.getD (cls.getD r 0) default), (List.range (Ms.getD (cls.getD r 0) default).ctors.length).map (Rl r)) := by
      have e : ((B.shc ns cv').withSort s0).ruleOut (outL B tv tbl Ms cls Er Rl) = outL B tv tbl Ms cls Er Rl := by unfold BlockShape.ruleOut; rw [hn]; rfl
      intro h
      rw [List.getElem_of_eq e h, eo]
    rw [hn] at H
    rw [e2]
    exact stmRec_of H hI hQ (hC r hr) (hI' r hr) hQ' (hS r hr).cl (hS r hr).nf (hE r hr) rfl rfl (by rw [List.length_map, List.length_range]; exact H.len.symm) (fun i h => by rw [List.getElem_map, List.getElem_range]) _ u

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.stmRec_of
#print axioms ConPanqueque.Lift.Front.Kx.streamRec
#print axioms ConPanqueque.Lift.Front.Kx.streamRecs
#print axioms ConPanqueque.Lift.Front.stmRecs_of
