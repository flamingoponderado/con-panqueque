import ConPanqueque.Lift.Trial.BkKn
import ConPanqueque.NM.Blk.EqOk
import ConLeche.Verify.CheckerF

/-!
# Trial: a generated recursor type, checked

**`Kx.genRecOk`**: `ind_gen_rec_ok`: the record's member, rule prefix and major index are the generated ones, the generated type is a type, and the stream's type equals it.  **`recTyOk_of`**: the reference's `classRecTyOk` from that.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- A name that the environment's guards do not look up has no shape to keep. -/
theorem reserved_lit {n : Name} (h : reservedRecName n = false) (ps : List Name) (t : Expr) : litShapeOk (.axiomInfo ⟨n, ps, t⟩) = true := by
  have h1 : n ∉ litGuardNames := fun q => by
    unfold reservedRecName at h
    rw [List.contains_iff_mem.2 q] at h
    simp at h
  have ne : ∀ {a : Name}, a ∈ litGuardNames → n ≠ a := fun ha q => h1 (q ▸ ha)
  unfold litShapeOk
  show (if n = _ then _ else _) = true
  simp only [show (ConstantInfo.axiomInfo ⟨n, ps, t⟩).name = n from rfl]
  rw [ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])),
    ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])),
    ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames])), ite_eq_right (ne (by simp [litGuardNames]))]

/-- **What the checked type `E` satisfies without a model**: closed, at the level parameters `ps`. -/
structure RcC (ps : List Name) (E : Expr) : Prop where
  cl : E.looseBVarsBounded 0 = true
  nf : E.hasFvar = false
  lv : E.allLevelParamsDefined ps = true

section
universe w
variable {V : Type w} [ConLeche.SetTheory V]

/-- **A generated constant is checked.** -/
theorem constOk_of {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {n : Name} {ps : List Name} {t : Expr} {cx : Nat → Option Expr} {d : Nat} {us : List Level} (hf : env'.find? n = none) (hr : reservedRecName n = false) (hn : Name.nodup ps = true)
    (hc : RcC ps t) (hs : t.constsResolve env' = true) (ht : TypedQ env M Q T cx d us t) (hQ : QHasT Q T env') (s : Level) : classConstOk (semOps V env M s) (mkFEnv env') ⟨n, ps, t⟩ = .ok () := by
  obtain ⟨t', v, e1, e2, -⟩ := semSort_ok (s := s) (ht.row hQ hs 0)
  unfold classConstOk
  simp only [mkFEnv_find?, mkFEnv_env, constsResolveF_eq, hf, reserved_lit hr, hn, hc.cl, hc.nf, hc.lv, hs, Option.isSome_none, bind, Except.bind, pure, Except.pure, e1, e2, if_true, Bool.false_eq_true, if_false, ite_true, ite_false]

/-- **The reference's check of one generated type.** -/
theorem recTyOk_of {ops : CheckerOps CheckM} {env' : Env} {g : ClassGen} {k c : Nat} {rc : RecShape} {E : Expr} (h1 : rc.tgt = (g.cls.getD c default).member.getD k) (h2 : rc.rP = g.nP + g.slots.length) (h3 : rc.mI = rc.rP + (g.cls.getD c default).nIdx) (h4 : classGenRecTy g c = some E)
    (h5 : classConstOk ops (mkFEnv env') { rc.cvR with type := E } = .ok ()) (h6 : ops.isDefEq env' 0 rc.cvR.type E = .ok true) : classRecTyOk ops (mkFEnv env') g k rc rc.cvR c = .ok { rc.cvR with type := E } := by
  unfold classRecTyOk classRecTyCheck
  simp only [h4, h5, h6, ← h1, ← h2, ← h3, mkFEnv_env, unwrapOr, beq_self_eq_true, Bool.and_self, bind, Except.bind, pure, Except.pure, if_true, ite_true]

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Fd_ind_ty_lane (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 116, 121, 95, 108, 97, 110, 101]) [a, b] = Nm.l_ind_ty_lane C a b := by unfold Fd; rw [Nm.F_ind_ty_lane hctx]; rfl

/-- **Names of the pool as a list of numbers.** -/
theorem Kx.Np.ids {x : Kx V G g0 s} {pl : Nat} {o n : W} {ns : List Name} (h : x.Np pl o n ns) (hp : pl ≤ 134217728) : ∃ Lp : List W, nms x.Q.fs.atoms Lp = ns ∧ IdA C s.mem (292326211584 + o <<< (2 : Nat)) Lp ∧ n.toNat = Lp.length := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h.pl hp
  have ch : ∀ j : Fin ns.length, ∃ w, ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ x.Nm w ns[j.1] := fun j => m6 j.1 j.2
  let Lp : List W := List.ofFn fun j => Classical.choose (ch j)
  have hln : Lp.length = ns.length := List.length_ofFn
  have hLp : ∀ j (h1 : j < Lp.length) (h2 : j < ns.length), ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some Lp[j] ∧ x.Nm Lp[j] ns[j] := fun j h1 h2 => by
    rw [List.getElem_ofFn]; exact Classical.choose_spec (ch ⟨j, h2⟩)
  refine ⟨Lp, List.ext_getElem (by unfold nms; rw [List.length_map, hln]) fun j h1 h2 => ?_, ⟨by omega, fun i hi => (hLp i hi (by omega)).1⟩, by rw [m1, nw_toNat (by omega), hln]⟩
  have h1 : j < Lp.length := by unfold nms at h1; rw [List.length_map] at h1; exact h1
  obtain ⟨i, i1, i2, i3⟩ := (hLp j h1 h2).2
  have e : (nms x.Q.fs.atoms Lp)[j]'(by unfold nms; rw [List.length_map]; exact h1) = x.Q.fs.atoms.name (Lp[j]).toNat := List.getElem_map ..
  have := x.Q.inv.nam.bd
  rw [e, i1, nw_toNat (by omega)]; exact i3

/-- **The cells that the last part of the stage writes**: the answer of a question, the tables of the results. -/
def GnZ (q : W) : Prop := QsW q ∨ q = 292057776520 ∨ 293802606592 ≤ q.toNat ∧ q.toNat < 293936824320

theorem GnZ.far {q : W} (h : GnZ q) : q.toNat = 292057776520 ∨ q.toNat = 292057776688 ∨ 293802606592 ≤ q.toNat ∧ q.toNat < 293936824320 := by
  rcases h with h | h | h
  · unfold QsW at h; subst h; decide
  · subst h; decide
  · omega

/-- **What the last part of the stage reads**: the generator's state, the prefix, the slots. -/
structure Kx.GnA (x : Kx V G g0 s) (Ms : List TargetMajor) (sl : List ClassSlot) (ty : Nat → Expr) (nP : Nat) (el : Level) (PB : List Expr) (cls : List Nat) : Prop where
  gs : x.GnS Ms (motPos sl) ty nP el
  cp : x.CpS PB
  slt : ∃ lo, x.SlT lo (s.mem 292057776448) sl
  rc : x.Wa (s.mem 292057776480) cls.length fun i => nw (cls.getD i 0)

variable {Ms : List TargetMajor} {sl : List ClassSlot} {ty : Nat → Expr} {nP : Nat} {el : Level} {PB : List Expr} {cls : List Nat}

theorem Kx.GnA.mv {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.GnA Ms sl ty nP el PB cls) {Z : W → Prop} (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → GnZ q) : y.GnA Ms sl ty nP el PB cls := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776520 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) fun z => by have := (hZ q z).far; omega
  obtain ⟨⟨a1, a2, ⟨hi, n, a6⟩, a7, a8, a9, a10, a11⟩, ⟨b1, b2, b3⟩, ⟨lo, c1⟩, d1⟩ := h
  refine ⟨⟨hl.s0 (fun q => by have := (hZ _ q).far; revert this; decide) a1, by rw [c _ (by decide)]; exact hl.lv a2, ⟨hi, n, by rw [c _ (by decide)]; exact hl.msT (Nat.le_refl _) a6⟩, (c _ (by decide)).trans a7, a8, a9, a10, fun c' hc => ?_⟩,
    ⟨(c _ (by decide)).trans b1, b2, by rw [c _ (by decide)]; exact hl.ts b3 (Nat.le_refl _)⟩, ⟨lo, by rw [c _ (by decide)]; exact hl.slT (Nat.le_refl _) c1⟩, by rw [c _ (by decide)]; exact hl.wa d1 (Nat.le_refl _)⟩
  obtain ⟨w, w1, w2⟩ := a11 c' hc
  have e : (cxN c' + 24).toNat = 293668388864 + 32 * c' + 24 := cxN_nat (by omega) (by decide)
  exact ⟨w, (hl.half (by omega) (by omega) fun q z => by have := (hZ q z).far; omega).trans w1, hl.den w2⟩

/-- **The classes and slots fit**, without a state. -/
structure GnF (Ms : List TargetMajor) (sl : List ClassSlot) (ty : Nat → Expr) (nP : Nat) (el : Level) (Y : Nat → ClassCtor) (PB : List Expr) : Prop where
  len : PB.length = nP + sl.length
  min : ∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → c < Ms.length
  lvs : ∀ M ∈ Ms, ∀ ct ∈ M.ctors, M.lvls.length = ct.1.levelParams.length
  sle : ∀ i, i < sl.length → SlE Ms (motPos sl) ty nP el Y sl i (nP + i) (PB.getD (nP + i) default)

variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} {Y : Nat → ClassCtor} {pl : Nat} {B : BlE}

/-- **What the program has found about the generated type `E`** of a recursor with the type `A`. -/
def RcQ (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (Ms : List TargetMajor) (sl : List ClassSlot) (nP P : Nat) (ps : List Name) (A E : Expr) : Prop :=
  (∃ cx d us, ScoQ env q T cx d ps E ∧ TypedQ env M q T cx d us E) ∧ (A = E ∨ ∃ cx d us, Asked env M q T cx d 1 us A E) ∧ LnTy env M q T Ms sl nP P E

/-- **The facts of the recursor `r`.** -/
structure RcF (B : BlE) (Ms : List TargetMajor) (js : List Nat) (ty : Nat → Expr) (nP : Nat) (PB : List Expr) (r c : Nat) (E : Expr) : Prop where
  shp : RcT PB nP (js.getD c 0) (Ms.getD c default) (ty c) E
  cl : RcC (B.rcD r).lps E
  tgt : B.tgt (B.rcD r) = (Ms.getD c default).member.getD B.tys.length
  rp : (B.rcD r).rp = PB.length
  mi : (B.rcD r).mi = PB.length + (Ms.getD c default).nIdx

/-- The place of the generated type of the recursor `r`. -/
def rxN (r : Nat) : W := 293802606592 + nw r <<< (4 : Nat)

theorem rxN_nat {r : Nat} (h : r < 2 ^ 20) : (rxN r).toNat = 293802606592 + 16 * r := by
  unfold rxN
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293802606592 : W).toNat = 293802606592 from rfl]; omega

/-- **The cells of one recursor's check.** -/
def RoZ (r : Nat) (q : W) : Prop := QsW q ∨ q = rxN r

theorem RoZ.gn {r : Nat} (hr : r < 2 ^ 20) {q : W} (h : RoZ r q) : GnZ q := by
  rcases h with h | rfl
  · exact .inl h
  · exact .inr (.inr (by rw [rxN_nat hr]; omega))

theorem GnZ.tab {q : W} (h : GnZ q) : ¬ TbA q ∧ ¬ TbC q := by
  have := h.far
  refine ⟨fun a => by unfold TbA at a; omega, fun a => ?_⟩
  rcases a with rfl | rfl | rfl | rfl | rfl <;> (revert this; decide)

theorem rx_nqb {q : W} (h : 293802606592 ≤ q.toNat ∧ q.toNat < 293936824320) : ¬ QbW q := by
  rintro (rfl | rfl | rfl | rfl | rfl | h' | h')
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · have := ownIm h'; omega
  · unfold PoW at h'; omega

theorem RoZ.nqb {r : Nat} (hr : r < 2 ^ 20) {q : W} (h : RoZ r q) : ¬ QbW q := by
  rcases h with h | rfl
  · exact h.nqb
  · exact rx_nqb (by rw [rxN_nat hr]; omega)

/-- **`fe_within` at names of the pool.** -/
theorem Kx.withinN (x : Kx V G g0 s) {pl : Nat} {o n : W} {ns : List Name} (h : x.Np pl o n ns) (hp : pl ≤ 134217728) {N : W} {t : Expr} (hd : x.D N t) :
    wp (Nm.l_fe_within C N (292326211584 + o <<< (2 : Nat)) n) (x.Rd fun r => r ≠ 0 → t.allLevelParamsDefined ns = true) X s := by
  obtain ⟨Lp, l1, l2, l3⟩ := h.ids hp
  obtain ⟨_, _, _, _, _, _, q⟩ := x.Q.inv.nd
  exact (within_wp (q.all.par q.pv.sets) hd l2 l3).imp (fun r s' ⟨h1, h2, h3⟩ => ⟨fun h => l1 ▸ h3 h, h1, h2⟩) fun _ _ _ q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_gen_rec_ok`.** -/
theorem Kx.genRecOk (x : Kx V G g0 s) (Yg : Gy G) (qb : QB x q T p lpp nlp Lp) (hA : x.GnA Ms sl ty nP el PB cls) (hF : GnF Ms sl ty nP el Y PB) (hT : x.Tab pl B) (htg : ColF C s.mem 292059873280 52 B.rcs.length B.tgW)
    (hmb : ∀ M ∈ Ms, ∀ t, M.member = some t → t < 2 ^ 31) {r : Nat} (hr : r < B.rcs.length) (hcl : cls.length = B.rcs.length) (hc : cls.getD r 0 < Ms.length) :
    wp (Nm.l_ind_gen_rec_ok C (nw r)) (fun _ s' => ∃ (y : Kx V G g0 s') (w : W) (E : Expr), x.Le x.top (RoZ r) y ∧ ld32 C s'.mem (rxN r) = some w ∧ y.D w E ∧ RcF B Ms (motPos sl) ty nP PB r (cls.getD r 0) E ∧
      ∀ m, y.P m → x.P m ∧ RcQ G.env m.M q T Ms sl nP PB.length (nms x.Q.fs.atoms Lp) (B.rcD r).ty E) X s := by
  obtain ⟨c, hcd⟩ : ∃ c, c = cls.getD r 0 := ⟨_, rfl⟩
  rw [← hcd] at hc ⊢
  have hnr := hT.nrl
  have hr20 : r < 2 ^ 20 := by omega
  obtain ⟨H, rw0, -, -⟩ := hA.gs.row hc
  have eM : Ms.getD c default = Ms[c] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  have eR : B.rcD r = B.rcs[r] := by show B.rcs.getD r _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have R := hT.rc r hr
  have e480 := hA.rc.2 r (by omega)
  have own : ∀ a : W, 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s.mem a = some (s.mem a) := fun a h => x.dm _ _ h
  dsimp only [Nm.l_ind_gen_rec_ok, Nm.s_ind_gen_rec_ok]
  refine wp_ev (own _ (by decide)) (wp_ev (a := nw c) (by rw [hcd]; exact e480) (wp_ev (a := nw PB.length) ((own _ (by decide)).trans (congrArg some hA.cp.rp)) (wp_ev (a := nw B.tys.length) ((own _ (by decide)).trans (congrArg some hT.nt)) (wp_ev (own _ (by decide))
    (wp_ev (a := posW Ms[c].member) (by exact rw0.mb) (wp_retS (wp_seqS (wp_popS (wp_seqS ?_)))))))))
  -- the member
  obtain ⟨want, hw⟩ : ∃ want, want = Ms[c].member.getD B.tys.length := ⟨_, rfl⟩
  have hntl := hT.ntl
  have hwl : want < 2 ^ 31 := by
    rw [hw]
    cases e : Ms[c].member with
    | none => show B.tys.length < _; omega
    | some t => exact hmb _ (List.getElem_mem hc) t e
  refine wp.imp (Q := fun r' s1 => s = s1 ∧ r' = SR.norm [posW Ms[c].member, nw want, nw PB.length, nw c, nw r]) ?_ ?_ fun _ _ _ q => q
  · cases e : Ms[c].member with
    | none => exact wp_ite (fun _ => wp_pure ⟨rfl, by rw [hw, e]; rfl⟩) fun q => absurd rfl q
    | some t => 
      have ht := hmb _ (List.getElem_mem hc) t e
      exact wp_ite (fun q => absurd q (posW_ne0 ht)) fun _ => wp_pure ⟨rfl, by rw [hw, e]; show SR.norm [_, nw (t + 1) - 1, _, _, _] = _; rw [show nw (t + 1) - 1 = nw t from nw_subI (i := t + 1) (j := 1) (by omega) (by omega)]; rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  have htl := B.tgt_le (B.rcD r)
  refine wp_ev (a := B.tgW r) (by exact htg r hr) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun e52 => wp_pure ?_)
  have htgt : B.tgt (B.rcD r) = want := nwInj (by omega) (by omega) (Classical.not_not.1 e52)
  -- the rule prefix and the major index
  obtain ⟨a8, b8⟩ := R.np
  obtain ⟨a12, b12⟩ := R.mo
  obtain ⟨a16, b16⟩ := R.mi
  obtain ⟨a20, b20⟩ := R.ni
  have hPl := hA.cp.lt
  have hni := rw0.ni.2
  show wp _ _ _ _
  refine wp_ev (a := nw B.rcs[r].np) (by exact a8) (wp_ev (a := nw B.rcs[r].nmo) (by exact a12) (wp_ev (a := nw B.rcs[r].nmi) (by exact a16) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => ?_)))
  have hrp : B.rcs[r].rp = PB.length := by
    have := Classical.not_not.1 q1
    rw [nwA, nwA] at this
    exact nwInj (show B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi < _ by omega) (by omega) this
  refine wp_ev (a := nw B.rcs[r].np) (by exact a8) (wp_ev (a := nw B.rcs[r].nmo) (by exact a12) (wp_ev (a := nw B.rcs[r].nmi) (by exact a16) (wp_ev (a := nw B.rcs[r].ni) (by exact a20) (wp_ev (own _ (by decide)) (wp_ev (a := nw Ms[c].nIdx) (by exact rw0.ni.1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => ?_))))))
  have hmi : B.rcs[r].mi = PB.length + Ms[c].nIdx := by
    have := Classical.not_not.1 q2
    have := congrArg BitVec.toNat this
    rw [nwA, nwA, nwA] at this
    change (nw (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni)).toNat = (nw PB.length + nw Ms[c].nIdx).toNat at this
    rw [nw_toNat (by omega), BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega)] at this
    show B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni = _
    omega
  -- the generated type
  show wp (PM.call (Fd C Nm.prog _ [nw c]) _ _) _ _ _
  rw [Fd_ind_gen_rec_ty G.hctx]
  refine x.call (x.dec.genRecTy (hA.gs.no x.le_dec) (hA.cp.no x.le_dec) hc) fun w s1 y xy ⟨E, y2, y3⟩ => ?_
  have erx := rxN_nat hr20
  obtain ⟨m', u1, u2, -, -, u, u3, u4⟩ := y.st32P (k := y.top) (a := rxN r) w (by omega) (by omega) (by omega)
  have u3 := u3.mono (Z' := RoZ r) (Nat.le_refl _) fun q e => by subst e; exact .inr (BitVec.eq_of_toNat_eq (by rw [align8_toNat, erx]; omega))
  refine wp_upd u1 (wp_popS ?_)
  have xu : x.Le x.top (RoZ r) u := xy.no.trans u3 xy.top
  have hdu : u.D w E := u3.den y2
  show wp (PM.call (Fd C Nm.prog _ [w]) _ _) _ _ _
  refine wp_call ((u.dec.loose (a := w) (t := E) ((u.le_dec (k := 0) (Z := NoW)).den hdu)).imp (fun rr s3 ⟨v, v1, v2, v3⟩ => wp_ite (fun r0 => ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ q => wp_throw q)
  have hcl' := v3 r0
  have uv : ∀ k, u.Le k NoW v := fun k => u.le_dec.trans (v1 k) (Nat.le_refl _)
  have hdv := (uv 0).den hdu
  have xv : x.Le x.top (RoZ r) v := xu.trans (uv _).no xu.top
  obtain ⟨fl, f1, f2⟩ := (v.via (Z := NoW) (one_mem hdv)).flag (.head _)
  refine wp_ev (a := fl) (by exact f1) (wp_ite (fun v0 => ?_) fun _ => wp_throw (G.hE _ _))
  have hnf := f2.1 v0
  have tabv := xv.tab hT fun q hq => (hq.gn hr20).tab
  obtain ⟨o, n, l1, l2, l3⟩ := (tabv.rc r hr).lp
  refine wp_ev (a := o) (by exact l1) (wp_ev (a := n) (by exact l2) (wp_popS (wp_seqS ?_)))
  have l3' : v.dec.Np pl o n B.rcs[r].lps := by
    obtain ⟨k, k1, k2, k3, k4⟩ := l3
    exact ⟨k, k1, k2, k3, k4⟩
  refine v.callR (v.dec.withinN l3' hT.pll ((v.le_dec (k := 0) (Z := NoW)).den hdv)) fun w2 s4 z z1 zt zm hz => wp_pure ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun h2 => wp_seqS ?_
  have hlv := hz h2
  have xz : x.Le x.top (RoZ r) z := xv.trans (z1 _ _) xv.top
  have qz : QB z q T p lpp nlp Lp := qb.move xz (Nat.le_refl _) fun _ h => h.nqb hr20
  -- it is a type
  show wp (PM.call (Fd C Nm.prog _ [w]) _ _) _ _ _
  rw [Fd_q_type G.hctx]
  have hdz : z.D w E := (z1 0 NoW).den hdv
  refine wp_call ((z.dec.qType Yg (qz.no z.le_dec (Nat.le_refl _)) (z.le_dec.den (k := 0) (Z := NoW) hdz)).imp (fun _ s5 ⟨a, cx, d, us, g1, _, _, g4, g5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have za : z.Le z.top QsW a := (z.le_dec (k := z.top)).trans g1 (Nat.le_refl _)
  have xa : x.Le x.top (RoZ r) a := xz.trans (za.mono (Nat.le_refl _) fun _ h => .inl h) xz.top
  have hZ : ∀ q, RoZ r q → ¬ TbA q ∧ ¬ TbC q := fun q hq => (hq.gn hr20).tab
  -- it equals the stream's
  obtain ⟨sw, t1, t2⟩ := ((xa.tab hT hZ).rc r hr).ty
  show wp _ _ _ _
  refine wp_ev (a := sw) (by exact t1) (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [sw, w]) _ _) _ _ _
  rw [Fd_q_eq G.hctx]
  refine wp_call ((a.dec.qEq Yg ((qz.qs za).no a.le_dec (Nat.le_refl _)) (a.le_dec.den (k := 0) (Z := NoW) t2) (a.le_dec.den (k := 0) (Z := NoW) (za.den hdz))).imp (fun e s6 ⟨b, b1, _, b3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun he => wp_seqS ?_
  have ab : a.Le a.top QsW b := (a.le_dec (k := a.top)).trans b1 (Nat.le_refl _)
  have zb : z.Le z.top QsW b := za.trans ab za.top
  have xb : x.Le x.top (RoZ r) b := xa.trans (ab.mono (Nat.le_refl _) fun _ h => .inl h) xa.top
  -- the rows
  show wp (PM.call (Fd C Nm.prog _ [nw c, w]) _ _) _ _ _
  rw [Fd_ind_ty_lane G.hctx]
  have hAb := (hA.mv xb fun _ h => h.gn hr20).mv (Z := NoW) b.le_dec fun _ h => h.elim
  have hTb := (xb.trans (b.le_dec.no (Z := RoZ r)) xb.top).tab hT hZ
  obtain ⟨lo, hS⟩ := hAb.slt
  obtain ⟨hi, n', hM⟩ := hAb.gs.ms
  obtain ⟨ds, r1, o1, o2⟩ := y3
  have hrl : (((fvL ds).map Expr.fvarTypeD) ++ [mjE Ms[c] (fvL ds)]).length = Ms[c].nIdx + 1 := by
    have : (fvL ds).length = Ms[c].nIdx := ConLeche.Verify.openPisAtFvars_length _ o1
    simp only [List.length_append, List.length_map, List.length_singleton, this]
  refine wp_call ((b.dec.tyLane Yg ((qz.qs zb).no b.le_dec (Nat.le_refl _)) hS hM hAb.cp.rp hPl hAb.gs.np hF.len hF.min hF.lvs hF.sle hc (b.le_dec.den (k := 0) (Z := NoW) (zb.den hdz)) hcl' hrl o2).imp (fun _ s7 ⟨g, g6, g7⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  have bg : b.Le b.top QsW g := (b.le_dec (k := b.top)).trans g6 (Nat.le_refl _)
  have xg : x.Le x.top (RoZ r) g := xb.trans (bg.mono (Nat.le_refl _) fun _ h => .inl h) xb.top
  have zg : z.Le z.top QsW g := zb.trans bg zb.top
  have hrx : ld32 C s7.mem (rxN r) = some w := by
    have ea := align8_toNat (rxN r)
    have nz : ¬ QsW (align8 (rxN r)) := fun q => by unfold QsW at q; have := congrArg BitVec.toNat q; rw [show (292057776688 : W).toNat = 292057776688 from rfl] at this; omega
    have ug : u.Le u.top QsW g := ((uv _).no.trans ((z1 _ _).trans zg (z1 u.top QsW).top) (uv u.top).top)
    exact (ld32_congr (by omega) (ug.ps _ (by unfold Pst; omega) nz)).trans (u2.trans (congrArg some (Nd.lo32_of y2.lt32)))
  refine ⟨g, w, E, xg, hrx, zg.den hdz, ?_, fun m hm => ?_⟩
  · exact ⟨by rw [eM]; exact ⟨ds, r1, o1, o2⟩, ⟨hcl', hnf, by rw [eR]; exact hlv⟩, by rw [htgt, eM]; exact hw, by rw [eR, hrp], by rw [eR, hmi, eM]⟩
  · obtain ⟨p1, p2⟩ := g7 m hm
    obtain ⟨p3, p4⟩ := b3 m (b.le_dec.p (k := 0) (Z := NoW) m p1)
    obtain ⟨p5, p6⟩ := g5 m (a.le_dec.p (k := 0) (Z := NoW) m p3)
    refine ⟨xz.p m p5, ⟨cx, d, us, ?_, p6⟩, ?_, p2⟩
    · rw [show nms x.Q.fs.atoms Lp = nms z.dec.Q.fs.atoms Lp by unfold nms; rw [(xz.trans z.le_dec.no xz.top).q.name]]; exact g4
    · rw [eR]; exact p4 he

end

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.reserved_lit
#print axioms ConPanqueque.Lift.Front.constOk_of
#print axioms ConPanqueque.Lift.Front.recTyOk_of
#print axioms ConPanqueque.Lift.Front.Kx.GnA.mv
#print axioms ConPanqueque.Lift.Front.Kx.genRecOk
