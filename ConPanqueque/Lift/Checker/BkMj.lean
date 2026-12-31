import ConPanqueque.Lift.Checker.BkMi
import ConPanqueque.Lift.Checker.BkMg
/-! # Inductive blocks: what the installation needs, computed before any row is written -/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_never_zero (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [a] = Nm.l_ind_never_zero C a := by unfold Fd; rw [Nm.F_ind_never_zero hctx]; rfl

theorem inter_never : ∀ a b : PropWhen, (a.inter b).isNever = (a.isNever || b.isNever)
  | .never, _ => rfl
  | .ifAllZero _, .never => rfl
  | .ifAllZero _, .ifAllZero _ => rfl

/-- The two readings of "never zero" agree. -/
theorem zeroness_never : ∀ l : Level, (Level.zeronessOf l).isNever = l.isNeverZero
  | .zero | .succ _ | .param _ => rfl
  | .max a b => by rw [Level.zeronessOf, inter_never, zeroness_never a, zeroness_never b]; rfl
  | .imax _ b => by rw [Level.zeronessOf, zeroness_never b]; rfl

/-- The flag byte of a former. -/
def capB (eta nz : Bool) : W := (if eta then 2 else 0) ||| if nz then 4 else 0

/-- The capabilities of a member, in one line. -/
theorem capsAt_eq (p : BlockShape) (mi : Nat) (ir : Bool) : blockCapsAt p mi ir =
    { eta := (p.members.getD mi default).ctors.length == 1 && ((p.members.getD mi default).nIdx == 0 && !ir && (p.flagsAt mi).hasEta), all := p.memberNames, nparams := p.nP, nIdx := (p.members.getD mi default).nIdx
      ctors := (p.members.getD mi default).ctors.map (·.1.name), neverZero := (formerZ (p.members.getD mi default).declared).isNever } := by
  unfold blockCapsAt
  split
  · next h => rw [h]; rfl
  · next h =>
    have : ((p.members.getD mi default).ctors.length == 1) = false := by
      cases q : (p.members.getD mi default).ctors with
      | nil => rfl
      | cons a l =>
        cases l with
        | nil => exact absurd q (h a)
        | cons b l => rfl
    rw [this]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **`ind_never_zero`** reads off a former's type whether its sort is never zero. -/
theorem Kx.neverZero (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) (cv : ConstantVal) (ht : cv.type = t) : wp (Nm.l_ind_never_zero C N) (x.Rd fun w => w = 0 ↔ (formerZ cv).isNever = false) X s := by
  have ez : formerZ cv = match formerResSort t with | some s => Level.zeronessOf s | none => .ifAllZero [] := by subst ht; rfl
  dsimp only [Nm.l_ind_never_zero, Nm.s_ind_never_zero]
  refine wp_retS (wp_seqM (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ N' T, vs = [N', N] ∧ x.D N' T ∧ t.piResult = T) ?_ ?_)
  · refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ N' T, vs = [N', N] ∧ x.D N' T ∧ t.piResult = T.piResult) ?_ ⟨⟨rfl, rfl⟩, N, t, rfl, h, rfl⟩
    rintro vs s1 ⟨h1, N', T, rfl, hT, e⟩
    obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vPi hT
    refine ⟨if tg = 6 then 1 else 0, ?_, fun z => ?_, fun z => ?_⟩
    · show (ld8 C s1.mem (N' <<< (4 : Nat) + 12)).bind _ = _
      rw [h1.1, l1]; rfl
    · rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩
      · exact absurd z (by decide)
      · exact ⟨h1, N', T, rfl, hT, by rw [e, (pi_not hv).2]⟩
    · rcases hv with ⟨rfl, f, y, rfl, d1, d2, -⟩ | ⟨hn, -⟩
      · exact wp_ev (a := b) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l3) (wp_pure ⟨h1, b, y, rfl, d2, e⟩)
      · exact absurd (ite_eq_right hn) z
  · rintro vs s1 ⟨h1, N', T, rfl, hT, e⟩
    obtain ⟨tg, a, l1, l2, hv⟩ := x.vSort hT
    refine wp_ev (a := tg) (by show ld8 C s1.mem _ = _; rw [h1.1]; exact l1) (wp_ite (fun q => ?_) fun q => ?_)
    · rcases hv with ⟨q', -⟩ | ⟨-, hv⟩
      · exact absurd q' q
      · refine wp_pure ⟨⟨fun _ => ?_, fun _ => rfl⟩, h1⟩
        have : formerResSort t = none := by
          unfold formerResSort; rw [e]
          cases T with
          | sort u => exact absurd rfl (hv u)
          | _ => rfl
        rw [ez, this]; rfl
    · rcases hv with ⟨-, u, rfl, j, rfl, hj, hu⟩ | ⟨q', -⟩
      · refine wp_ev (a := nw j) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l2) ?_
        have hr : LvRep C s1.dec.mem x.Q.fs.atoms := by show LvRep C s1.mem _; rw [h1.1]; exact x.Q.inv.pre.rep.1.lv
        refine wp_call ((lv_never_zero_wp G.hctx _ s1.dec x.Q.fs.atoms j hr hj (Nat.lt_succ_self _)).imp (fun w s2 ⟨k1, k2, k3⟩ => wp_pure ⟨?_, k1.trans h1.1, k2.trans h1.2⟩) fun _ _ _ q => wp_throw q)
        have : formerResSort t = some u := by unfold formerResSort; rw [e]
        rw [ez, this]
        show w = 0 ↔ (Level.zeronessOf u).isNever = false
        rw [zeroness_never, ← hu]; exact k3
      · exact absurd (fun q'' => q' q'') (fun _ => q q')

variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

/-- **`ind_type_flags`** is the flag byte of `blockCapsAt`. -/
theorem Kx.Phb.typeFlags {x : Kx V G g0 s} (h : x.Phb pl B ns) {i : Nat} (hi : i < B.tys.length) {s0 : Level} {ir : Bool} (hir : s.mem 292057776248 = if ir = true then 1 else 0) {fa : W} (hf : FlW fa (((B.shc ns cv).withSort s0).flagsAt i)) :
    wp (Nm.l_ind_type_flags C (nw i) fa) (x.Rd fun w => w = capB (blockCapsAt ((B.shc ns cv).withSort s0) i ir).eta (blockCapsAt ((B.shc ns cv).withSort s0) i ir).neverZero) X s := by
  have hnt := h.tab.ntl
  have hnc := h.tab.ncl
  have hil := h.il i hi
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hgl : (gpu B.gm B.cts.length i).length ≤ 65536 := by
    have : (gpu B.gm B.cts.length i).length ≤ (List.range B.cts.length).length := List.length_filter_le _ _
    rw [List.length_range] at this; omega
  have em : ((B.shc ns cv).withSort s0).members.getD i default = B.mbr ns i (cvZ cv i) := by
    show (List.map _ (List.range _)).getD i default = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  have eg : (B.mbr ns i (cvZ cv i)).ctors = (gpu B.gm B.cts.length i).map B.ctv := by rw [← BlE.grp_eq hi]; rfl
  generalize hF : ((B.shc ns cv).withSort s0).flagsAt i = fl at hf
  rw [capsAt_eq, em, eg, List.length_map, hF]
  dsimp only
  generalize hE : ((gpu B.gm B.cts.length i).length == 1 && ((B.mbr ns i (cvZ cv i)).nIdx == 0 && !ir && fl.hasEta)) = eta
  have b8 : fa &&& 8 = 0 ↔ fl.hasEta = false := by rw [bitK 3 (by decide) (by decide), hf.2.1.2]
  dsimp only [Nm.l_ind_type_flags, Nm.s_ind_type_flags]
  refine wp_ev (h.ln i hi) (wp_retS (wp_seqS ?_))
  refine (?_ : wp _ (fun r s1 => r = .norm [if eta then 2 else 0, nw i, fa] ∧ s1 = s) X s).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_ev (h.ix i hi) (wp_ite (fun q2 => wp_ev (dm _ _ (by decide)) ?_) fun q2 => wp_pure ⟨?_, rfl⟩)) fun q => wp_pure ⟨?_, rfl⟩
    · have a1 : (gpu B.gm B.cts.length i).length = 1 := nw_inj (a := _) (b := 1) (by omega) (by decide) q
      have a2 : ns.getD i 0 = 0 := (nwZ (by omega)).1 q2
      have hE : (!ir && fl.hasEta) = eta := by rw [← hE, a1, show (B.mbr ns i (cvZ cv i)).nIdx = ns.getD i 0 from rfl, a2]; simp
      rw [hir]
      cases ir with
      | true => exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨by rw [← hE]; rfl, rfl⟩
      | false =>
        refine wp_ite (fun _ => ?_) fun q => absurd rfl q
        refine wp_ite (fun q => wp_pure ⟨by rw [← hE, b8.1 q]; rfl, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
        rw [← hE]
        cases c : fl.hasEta with
        | false => exact absurd (b8.2 c) q
        | true => rfl
    · have a2 : ns.getD i 0 ≠ 0 := fun e => q2 ((nwZ (by omega)).2 e)
      have : eta = false := by rw [← hE, show (B.mbr ns i (cvZ cv i)).nIdx = ns.getD i 0 from rfl, beq_eq_false_iff_ne.2 a2]; simp
      rw [this]; rfl
    · have a1 : (gpu B.gm B.cts.length i).length ≠ 1 := fun e => q (by show nw (gpu B.gm B.cts.length i).length = 1; rw [e]; rfl)
      have : eta = false := by rw [← hE, beq_eq_false_iff_ne.2 a1, Bool.false_and]
      rw [this]; rfl
  rintro _ s1 ⟨rfl, rfl⟩
  obtain ⟨w, w1, w2⟩ := (h.tab.ty i hi).ty
  show wp (PM.ev _ _) _ _ _
  refine wp_ev (a := w) w1 ?_
  rw [Fd_ind_never_zero G.hctx]
  refine wp_call ((x.dec.neverZero ((x.le_dec (k := 0) (Z := NoW)).den w2) (B.mbr ns i (cvZ cv i)).declared ?_).imp (fun r s2 ⟨hr, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  · show (B.tv i).type = _
    exact congrArg ConstantVal.type (BlE.tv_at hi)
  refine wp_popS (wp_seqS ?_)
  generalize hz : (formerZ (B.mbr ns i (cvZ cv i)).declared).isNever = nz at hr ⊢
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := hr.1 q
    refine wp_pure (wp_pure ⟨?_, y2, y3⟩)
    show (if eta then (2 : W) else 0) = _
    unfold capB; cases eta <;> rfl
  · have : nz = true := by cases nz with
      | true => rfl
      | false => exact absurd (hr.2 rfl) q
    subst this
    refine wp_pure (wp_pure ⟨?_, y2, y3⟩)
    rfl

/-! ### Where the results lie -/

/-- The data of recursor `r`; the data of member `i`. -/
def PrR (r : Nat) (q : W) : Prop := 293936824320 + 64 * r ≤ q.toNat ∧ q.toNat < 293936824320 + 64 * r + 64
def PrT (i : Nat) (q : W) : Prop := 294003933184 + 16 * i ≤ q.toNat ∧ q.toNat < 294003933184 + 16 * i + 16

abbrev prR (r : Nat) : W := 293936824320 + nw r <<< (6 : Nat)
abbrev prT (i : Nat) : W := 294003933184 + nw i <<< (4 : Nat)

theorem prR_at {r : Nat} (hr : r < 16384) {o : W} (ho : o.toNat < 64) : (prR r + o).toNat = 293936824320 + 64 * r + o.toNat := rw_at (T := 293936824320) (by decide) (by omega) ho
theorem prT_at {i : Nat} (hi : i < 16384) {o : W} (ho : o.toNat < 16) : (prT i + o).toNat = 294003933184 + 16 * i + o.toNat := by
  have : (nw i <<< (4 : Nat) : W).toNat = 16 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, this, show (294003933184 : W).toNat = 294003933184 from rfl]; omega

/-- **A store to the results.** -/
theorem Kx.prc (x : Kx V G g0 s) {a : W} (v : W) {Z : W → Prop} (hz : Z a) (h8 : a.toNat % 8 = 0) (ha : 293936824320 ≤ a.toNat ∧ a.toNat < 294004195328) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k Z y) ∧ y.top = x.top := by
  have key := fun k => x.st64 (Z := Z) (k := k) (a := a) (v := v) h8 (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun _ => hz
  obtain ⟨e, y, y1, y2, -⟩ := key x.top
  exact ⟨e, y, fun k => { y1 with ar := fun q q1 _ => upd1_ne _ _ fun q3 => by subst q3; unfold Arn at q1; omega }, y2⟩

theorem prc_ld (G : Gx σ C X) (m : W → W) {a : W} (h8 : a.toNat % 8 = 0) (ha : 293936824320 ≤ a.toNat ∧ a.toNat < 294004195328) : ld64 C m a = some (m a) := ld64_dom (G.hA _ h8 (by omega) (by omega))

/-- **The rules' bodies of a recursor.** -/
def Kx.RbR (x : Kx V G g0 s) (r : Nat) (rc : RcE) : Prop := x.Ts (s.mem (prR r)) (rc.rules.map fun ru => ru.rhs.lamBody (rc.rp + ru.nfields))

/-- **How a recursor's rules fire.** -/
def Kx.FiR (x : Kx V G g0 s) (r : Nat) (f : RecRuleFire) : Prop :=
  (s.mem (prR r + 8) = 0 ∧ f = .plain) ∨ (s.mem (prR r + 8) = 1 ∧ ∃ us ps, f = .nested us ps ∧ x.Ts (s.mem (prR r + 16)) ps ∧ s.mem (prR r + 24) = nw ps.length ∧ ps.length < 2 ^ 32 ∧ x.Lz (s.mem (prR r + 32)) us)

theorem prR_ps {r : Nat} (hr : r < 16384) {o : W} (ho : o.toNat < 64) : Pst (prR r + o) := by have := prR_at hr ho; unfold Pst; omega

theorem Kx.RbR.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {k r : Nat} {Z : W → Prop} {rc : RcE} (h : x.RbR r rc) (hr : r < 16384) (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ PrR r q) : y.RbR r rc := by
  have e0 : prR r = prR r + 0 := (BitVec.add_zero _).symm
  have a0 := prR_at hr (o := 0) (by decide)
  have : s'.mem (prR r) = s.mem (prR r) := hl.ps _ (by rw [e0]; exact prR_ps hr (by decide)) fun q => hZ _ q (by rw [e0]; unfold PrR; rw [a0]; simp)
  unfold Kx.RbR; rw [this]; exact hl.ts h hk

theorem Kx.FiR.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {k r : Nat} {Z : W → Prop} {f : RecRuleFire} (h : x.FiR r f) (hr : r < 16384) (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ PrR r q) : y.FiR r f := by
  have e : ∀ o : W, o.toNat < 64 → s'.mem (prR r + o) = s.mem (prR r + o) := fun o ho => hl.ps _ (prR_ps hr ho) fun q => hZ _ q (by unfold PrR; rw [prR_at hr ho]; omega)
  unfold Kx.FiR; rw [e 8 (by decide), e 16 (by decide), e 24 (by decide), e 32 (by decide)]
  exact h.imp id fun ⟨h1, us, ps, h2, h3, h4, h5, h6⟩ => ⟨h1, us, ps, h2, hl.ts h3 hk, h4, h5, hl.lz h6⟩

theorem lamBody_strip : ∀ {n : Nat} {e : Expr} {r : List Expr × Expr}, e.stripLams n = some r → e.lamBody n = r.2
  | 0, _, _, h => by rw [Expr.stripLams] at h; obtain rfl := Option.some.inj h; rw [Expr.lamBody]; intro _ _ _ q; exact nomatch q
  | n + 1, .lam _ b, r, h => by
    rw [Expr.stripLams] at h
    obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Expr.lamBody, lamBody_strip h1]
  | _ + 1, .bvar _, _, h | _ + 1, .sort _, _, h | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .forallE _ _, _, h | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h | _ + 1, .fvar _ _, _, h => nomatch h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_prep_rules`**: the bodies of the rules. -/
theorem Kx.prepRules (x : Kx V G g0 s) (hT : x.Tab pl B) {r : Nat} (hr : r < B.rcs.length) :
    wp (Nm.l_ind_prep_rules C (nw r)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top (PrR r) y ∧ y.RbR r B.rcs[r] ∧ ∀ o : W, o.toNat < 64 → o ≠ 0 → s'.mem (prR r + o) = s.mem (prR r + o)) X s := by
  have hnr := hT.nrl
  have R := hT.rc r hr
  obtain ⟨r0, u1, u2, u3, u4⟩ := R.ru
  have b1 := R.np.2; have b2 := R.mo.2; have b3 := R.mi.2
  generalize hrc : B.rcs[r] = rc at *
  have hrp : rc.rp < 3 * 1073741824 := by unfold RcE.rp; omega
  dsimp only [Nm.l_ind_prep_rules, Nm.s_ind_prep_rules]
  refine wp_ev R.np.1 (wp_ev R.mo.1 (wp_ev R.mi.1 (wp_ev u2 (wp_retS ?_))))
  rw [nwA, nwA, nw_succ, show rc.np + rc.nmo + rc.nmi = rc.rp from rfl]
  refine wp_call ((x.dec.room (n := rc.rules.length + 1) (by omega)).imp (fun p s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y2 : p.toNat = x.top := y2
  have h8 := x.t8
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  let f : Nat → Expr := fun j => (rc.rules.map fun ru => ru.rhs.lamBody (rc.rp + ru.nfields)).getD j (.sort .zero)
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat), vs = [nw i, p, nw rc.rules.length, nw rc.rp, nw r] ∧ i ≤ rc.rules.length ∧ x.Le x.top NoW z ∧ z.Fil p (rc.rules.length + 1) (fun j => j < i) f) ?_
    ⟨y, 0, rfl, Nat.zero_le _, xy, .start y3 fun j _ => Nat.not_lt_zero j⟩))
  rintro vs s2 ⟨z, i, rfl, hi, z1, z2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < rc.rules.length := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    have e0 : prR r = prR r + 0 := (BitVec.add_zero _).symm
    have a0 := prR_at (r := r) (by omega) (o := 0) (by decide)
    have a0' : (prR r).toNat = 293936824320 + 64 * r := by rw [e0]; exact a0
    have ha : z.Ts p (rc.rules.map fun ru => ru.rhs.lamBody (rc.rp + ru.nfields)) := z2.ts (by rw [List.length_map]; omega) (fun j hj => by rw [List.length_map] at hj; omega) fun j hj => getDE hj
    obtain ⟨e1, u, w1, w2⟩ := z.prc (a := prR r) p (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
    show wp (PM.upd _ _) _ _ _
    refine wp_upd e1 (wp_pure ⟨u, z1.no.trans (w1 z.top) z1.top, ?_, fun o ho h0 => ?_⟩)
    · show u.Ts (upd1 _ _ _ _) _
      rw [upd1_self]; exact (w1 z.top).ts ha (Nat.le_refl _)
    · refine (upd1_ne _ _ fun q => h0 ?_).trans (z1.ps _ (prR_ps (by omega) ho) fun q => q)
      have := congrArg BitVec.toNat q; rw [prR_at (by omega) ho, a0'] at this
      exact BitVec.eq_of_toNat_eq (by rw [show (0 : W).toNat = 0 from rfl]; omega)
  · have hlt : i < rc.rules.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have zd : z.Le z.top NoW z.dec := z.le_dec
    have xz := z1.trans zd z1.top
    have hT' : z.dec.Tab pl B := xz.tab hT fun _ q => q.elim
    have R' := hT'.rc r hr
    rw [hrc] at R'
    obtain ⟨r0', u1', -, u3', u4'⟩ := R'.ru
    have U := u4' i hlt
    obtain ⟨wr, wr1, wr2⟩ := U.rh
    have hnf := U.nf.2
    refine wp_ev (a := nw r0') u1' ?_
    show wp (PM.ev (fun s => ld32 C s.mem (292074553344 + (nw r0' + nw i) <<< (4 : Nat) + 4)) _) _ _ _
    rw [nwA]
    have wr1' : ld32 C s2.dec.mem (292074553344 + (nw r0' + nw i) <<< (4 : Nat) + 8) = some wr := by rw [nwA]; exact wr1
    refine wp_ev U.nf.1 (wp_ev (by exact wr1') ?_)
    show wp (PM.popS _ (PM.call (Nm.l_xo_strip C 5 (nw rc.rp + nw _) wr 0) _ _)) _ _ _
    rw [nwA]
    refine wp_popS (wp_call ((z.dec.dec.strip bdrLam (n := rc.rp + rc.rules[i].nfields) (by omega) (p := 0) (k := z.top) ((z.dec.le_dec (k := 0) (Z := NoW)).den wr2) (.inl rfl) (.inl rfl)).imp (fun w s3 ⟨v, v1, v2, v3⟩ => ?_) fun _ _ _ q => wp_throw q))
    have xv : x.Le x.top NoW v := xz.trans (z.dec.le_dec.trans v1 (Nat.le_refl _)) z1.top
    rcases v3 with ⟨rfl, -⟩ | ⟨w0, ds, b, h1, -, h3, -⟩
    · exact wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => absurd rfl q
    · refine wp_ite (fun q => absurd q w0) fun _ => ?_
      have z3 : v.Fil p (rc.rules.length + 1) (fun j => j < i) f := (z2.move (zd.trans (z.dec.le_dec.trans v1 (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _))
      have hb : v.D w (f i) := by
        show v.D w ((rc.rules.map _).getD i _)
        rw [← getDE (by rw [List.length_map]; exact hlt), List.getElem_map, lamBody_strip h1]; exact h3
      obtain ⟨m1, p1, -, c1, c2, c3, c4⟩ := z3.put (Nat.lt_succ_of_lt hlt) hb (Z := NoW)
      refine wp_upd (m := m1) p1 (wp_pure ⟨c1, i + 1, ?_, hlt, xv.trans (c2.mono (by omega) fun _ h => h) (Nat.le_refl _), c4.re fun m _ hm => ⟨by omega, rfl⟩⟩)
      show [nw i + 1, _, _, _, _] = _
      rw [nw_succ]

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.prepRules
#print axioms ConPanqueque.Lift.Front.Kx.neverZero
#print axioms ConPanqueque.Lift.Front.Kx.Phb.typeFlags
