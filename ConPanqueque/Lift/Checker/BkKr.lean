import ConPanqueque.Lift.Checker.BkKp
import ConPanqueque.Lift.Checker.BkKq

/-!
# the generated rules of a recursor

**`Kx.genRules`**: `ind_gen_rules`: one rule per constructor of the recursor's class, each closed, at the recursor's level parameters, with the binders of the prefix and the fields.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The place of the generated rule `i`. -/
def glN (i : Nat) : W := 293869715456 + nw i <<< (2 : Nat)

theorem glN_nat {i : Nat} (h : i < 2 ^ 24) : (glN i).toNat = 293869715456 + 4 * i := by
  unfold glN
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293869715456 : W).toNat = 293869715456 from rfl]; omega

theorem ccN_succ {i : Nat} (h : i < 2 ^ 20) : ccN i + 32 = ccN (i + 1) := by
  refine BitVec.eq_of_toNat_eq ?_
  have e1 := ccN_nat h (o := 0) (by decide)
  have e2 := ccN_nat (i := i) h (o := 24) (by decide)
  unfold ccN
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show (293735497728 : W).toNat = 293735497728 from rfl, show (32 : W).toNat = 32 from rfl]
  omega

/-- **What the program has found about a generated rule** `E` of the constructor `Y` with the slot `n`. -/
structure RlC (PB : List Expr) (Ms : List TargetMajor) (nP n : Nat) (hd : Nat → Option Expr) (ps : List Name) (Y : ClassCtor) (E : Expr) : Prop where
  ru : RuT PB Ms nP n hd Y E
  cl : RcC ps E
  st : ∃ bs b, E.stripLams (PB.length + Y.nF) = some (bs, b)

/-- The recursors of the classes, at the levels `rl` and the variables of the prefix. -/
def rhE (nm : Nat → Name) (f : Nat → Option Nat) (rl : List Level) (PV : List Expr) (t : Nat) : Option Expr := ((f t).map nm).map fun r => (Expr.const r rl).mkAppN PV

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {Ms : List TargetMajor} {sl : List ClassSlot} {ty : Nat → Expr} {nP : Nat} {el : Level} {PB : List Expr} {cls : List Nat} {pl : Nat} {B : BlE}

/-- **What the rules are generated from**, besides the generator's state. -/
structure Kx.RhS (x : Kx V G g0 s) (B : BlE) (PB : List Expr) (nc : Nat) (N : Nat → W) (f : Nat → Option Nat) (recof : W) (PV : List Expr) : Prop where
  ro : x.Wa recof nc fun t => rfW N (f t)
  nm : ∀ t r, t < nc → f t = some r → x.Nm (N r) (B.rcD r).nm ∧ (N r).toNat < 2 ^ 31
  pv : x.Ts (s.mem 292057776552) PV
  pl : PV.length = PB.length

theorem Kx.RhS.mv {x : Kx V G g0 s} {y : Kx V G g0 s'} {nc : Nat} {N : Nat → W} {f : Nat → Option Nat} {recof : W} {PV : List Expr} (h : x.RhS B PB nc N f recof PV) {Z : W → Prop} (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → GnZ q) : y.RhS B PB nc N f recof PV := by
  have c : s'.mem 292057776552 = s.mem 292057776552 := hl.ps _ (by unfold Pst; decide) fun z => by have := (hZ _ z).far; revert this; decide
  exact ⟨hl.wa h.ro (Nat.le_refl _), fun t r ht e => ⟨hl.nm (h.nm t r ht e).1, (h.nm t r ht e).2⟩, by rw [c]; exact hl.ts h.pv (Nat.le_refl _), h.pl⟩

theorem Kx.RhS.ihM {x : Kx V G g0 s} {N : Nat → W} {f : Nat → Option Nat} {recof rl : W} {PV : List Expr} (h : x.RhS B PB Ms.length N f recof PV) (hml : Ms.length < 2 ^ 20) (hP : x.CpS PB) {ls : List Level} (hr : x.Ls rl ls) {js : List Nat} :
    x.IhM Ms js nP recof rl true (rhE (fun r => (B.rcD r).nm) f ls PV) := by
  have hb := h.ro.bf
  have h1 := hb.1; have h2 := hb.2.1; have h3 := hb.2.2; have hx := x.th
  refine ⟨fun q => by rw [q] at h2; exact absurd h2 (by decide), ls, PV, fun t => (f t).map fun r => (B.rcD r).nm, hr, by rw [h.pl]; exact hP.rp, by have := hP.lt; rw [h.pl]; omega, h.pv, fun t ht => ⟨⟨_, h.ro.2 t ht, fun h0 => ?_⟩, ?_, rfl⟩⟩
  · cases e : f t with
    | none => rw [e] at h0; exact absurd rfl h0
    | some r => exact ⟨_, by show x.Nm (N r + 1 - 1) _; rw [BitVec.add_sub_cancel]; exact (h.nm t r ht e).1, by show (f t).map _ = _; rw [e]; rfl⟩
  · have e : (ad4 recof t).toNat = recof.toNat + 4 * t := ad4_toNat (by omega)
    omega

/-- The generated rules. -/
def GlZ (q : W) : Prop := 293869715456 ≤ q.toNat ∧ q.toNat < 293936824320

theorem GlZ.gn {q : W} (h : GlZ q) : GnZ q := .inr (.inr (by unfold GlZ at h; omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_gen_rules`.** -/
theorem Kx.genRules (x : Kx V G g0 s) (hA : x.GnA Ms sl ty nP el PB cls) (hT : x.Tab pl B) {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Y : Nat → ClassCtor} {Ni : Nat → Nat × List (Nat × Nat)}
    (hG : x.CtG names tv tbl Ms sl (cB Ms Ms.length) Y Ni) (hQ : cB Ms Ms.length < 2 ^ 20) (h16 : ∀ c, c < Ms.length → ld32 C s.mem (cxN c + 16) = some (nw (cB Ms c))) (hsl : sl.length < 2 ^ 31)
    {N : Nat → W} {f : Nat → Option Nat} {recof : W} {PV : List Expr} (hR : x.RhS B PB Ms.length N f recof PV) {o : Nat} (ho : s.mem 292057776520 = nw o) (hol : o < 2 ^ 24) {r : Nat} (hr : r < B.rcs.length) (hcl : cls.length = B.rcs.length) (hc : cls.getD r 0 < Ms.length) :
    wp (Nm.l_ind_gen_rules C (nw r) recof) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top GnZ y ∧ (∀ i, i < 16384 → ld32 C s'.mem (rxN i) = ld32 C s.mem (rxN i) ∧ (i ≠ r → ld32 C s'.mem (rxN i + 8) = ld32 C s.mem (rxN i + 8))) ∧ (∀ i, i < o → ld32 C s'.mem (glN i) = ld32 C s.mem (glN i)) ∧
      ld32 C s'.mem (rxN r + 8) = some (nw o) ∧ s'.mem 292057776520 = nw (o + (Ms.getD (cls.getD r 0) default).ctors.length) ∧ o + (Ms.getD (cls.getD r 0) default).ctors.length < 2 ^ 24 ∧
      ∀ j, j < (Ms.getD (cls.getD r 0) default).ctors.length → ∃ w E, ld32 C s'.mem (glN (o + j)) = some w ∧ y.D w E ∧
        RlC PB Ms nP (Ni (cB Ms (cls.getD r 0) + j)).1 (rhE (fun r => (B.rcD r).nm) f ((B.rcD r).lps.map .param) PV) (B.rcD r).lps (Y (cB Ms (cls.getD r 0) + j)) E) X s := by
  obtain ⟨c, hcd⟩ : ∃ c, c = cls.getD r 0 := ⟨_, rfl⟩
  rw [← hcd] at hc ⊢
  have hnr := hT.nrl
  have hr20 : r < 2 ^ 20 := by omega
  have hml := hA.gs.ml
  have hPl := hA.cp.lt
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨H, rw0, -, -⟩ := hA.gs.row hc
  have eM : Ms.getD c default = Ms[c] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  have eR : B.rcD r = B.rcs[r] := by show B.rcs.getD r _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  rw [eM]
  have hnc := rw0.nc.2
  have hbT : cB Ms c + Ms[c].ctors.length ≤ cB Ms Ms.length := by rw [← cB_succ hc]; exact cB_le hc (Nat.le_refl _)
  generalize hnn : Ms[c].ctors.length = n at hnc hbT ⊢
  have e480 := hA.rc.2 r (by omega)
  have own : ∀ a : W, 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s.mem a = some (s.mem a) := fun a h => x.dm _ _ h
  dsimp only [Nm.l_ind_gen_rules, Nm.s_ind_gen_rules]
  refine wp_ev (own _ (by decide)) (wp_ev (a := nw c) (by rw [hcd]; exact e480) (wp_ev (own _ (by decide)) (wp_ev (a := nw n) (by rw [← hnn]; exact rw0.nc.1) (wp_ev (a := nw (cB Ms c)) (by exact h16 c hc) (wp_ev (a := nw o) ((own _ (by decide)).trans (congrArg some ho)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => ?_))))))
  have hon : o + n < 2 ^ 24 := by
    rw [nwA, BitVec.le_def, nw_toNat (by omega), show (16777216 : W).toNat = 2 ^ 24 from rfl] at q1; omega
  -- the two cells
  have erx := rxN_nat hr20
  have erx8 : (rxN r + 8).toNat = 293802606592 + 16 * r + 8 := by rw [BitVec.toNat_add, erx, show (8 : W).toNat = 8 from rfl]; omega
  obtain ⟨m1, u1, u2, u3, -, u, u4, u5⟩ := x.st32P (k := x.top) (a := rxN r + 8) (nw o) (by omega) (by omega) (by omega)
  have u4 := u4.mono (Z' := GnZ) (Nat.le_refl _) fun q e => by subst e; have := align8_toNat (rxN r + 8); exact .inr (.inr (by omega))
  refine wp_upd (by exact u1) ?_
  obtain ⟨v1, v, v2, v3, -⟩ := u.st64 (Z := GnZ) (k := u.top) (a := 292057776520) (v := nw o + nw n) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => .inr (.inl rfl)
  refine wp_upd (by exact v1) ?_
  have xv : x.Le x.top GnZ v := u4.trans v2 (Nat.le_of_eq u5.symm)
  have uv8 : ∀ i, i < 16384 → ∀ d : W, d.toNat < 16 → d.toNat % 4 = 0 → ld32 C (upd1 m1 292057776520 (nw o + nw n)) (rxN i + d) = ld32 C m1 (rxN i + d) := fun i hi d d1 d2 => by
    have e := rxN_nat (r := i) (by omega)
    have e' : (rxN i + d).toNat = 293802606592 + 16 * i + d.toNat := by rw [BitVec.toNat_add, e]; omega
    have a := align8_toNat (rxN i + d)
    exact ld32_congr (by omega) (upd1_ne _ _ fun q => by rw [q] at a; have : (292057776520 : W).toNat = 292057776520 := rfl; omega)
  have uvG : ∀ i, i < o → ld32 C (upd1 m1 292057776520 (nw o + nw n)) (glN i) = ld32 C s.mem (glN i) := fun i hi => by
    have e := glN_nat (i := i) (by omega)
    have a := align8_toNat (glN i)
    refine (ld32_congr (by omega) (upd1_ne _ _ fun q => by rw [q] at a; have : (292057776520 : W).toNat = 292057776520 := rfl; omega)).trans (u3 _ (by omega) fun q => ?_)
    rw [q] at e; omega
  have rx0 : ∀ i, i < 16384 → ld32 C (upd1 m1 292057776520 (nw o + nw n)) (rxN i) = ld32 C s.mem (rxN i) ∧ (i ≠ r → ld32 C (upd1 m1 292057776520 (nw o + nw n)) (rxN i + 8) = ld32 C s.mem (rxN i + 8)) := fun i hi => by
    have e := rxN_nat (r := i) (by omega)
    have e' : (rxN i + 8).toNat = 293802606592 + 16 * i + 8 := by rw [BitVec.toNat_add, e, show (8 : W).toNat = 8 from rfl]; omega
    have h0 := uv8 i hi 0 (by decide) (by decide)
    rw [show rxN i + 0 = rxN i from BitVec.add_zero _] at h0
    exact ⟨h0.trans (u3 _ (by omega) fun q => by rw [q] at e; omega), fun hne => (uv8 i hi 8 (by decide) (by decide)).trans (u3 _ (by omega) fun q => by rw [q] at e'; omega)⟩
  have rx8 : ld32 C (upd1 m1 292057776520 (nw o + nw n)) (rxN r + 8) = some (nw o) := (uv8 r (by omega) 8 (by decide) (by decide)).trans (u2.trans (congrArg some (Nd.lo32_of (by rw [nw_toNat (by omega)]; omega))))
  have c520 : upd1 m1 292057776520 (nw o + nw n) 292057776520 = nw (o + n) := by rw [upd1_self, nwA]
  generalize upd1 m1 292057776520 (nw o + nw n) = m2 at *
  clear uv8
  -- the recursor's levels
  have hTv := xv.tab hT fun q hq => hq.tab
  obtain ⟨po, pn, l1, l2, l3⟩ := (hTv.rc r hr).lp
  refine wp_ev (a := po) (by exact l1) (wp_ev (a := pn) (by exact l2) (wp_retS ?_))
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := l3.pl hT.pll
  rw [p1]
  have pat : ∀ j, j < B.rcs[r].lps.length → (292326211584 + po <<< (2 : Nat) + nw j <<< (2 : Nat) : W).toNat = (292326211584 + po <<< (2 : Nat) : W).toNat + 4 * j := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  refine v.call (v.dec.lvParams (ns := B.rcs[r].lps) (fun j hj => p6 j hj) (fun j hj => ⟨by rw [pat j hj]; omega, by have := align8_toNat (292326211584 + po <<< (2 : Nat) + nw j <<< (2 : Nat)); have := pat j hj; unfold Pst; omega⟩) (by omega)) fun rl s3 e ve hrl => wp_popS (wp_seqS ?_)
  have xe : x.Le x.top GnZ e := xv.then ve.no
  have me : ∀ a : W, a.toNat % 4 = 0 → 292058824704 ≤ a.toNat ∧ a.toNat < 295279001600 → ld32 C s3.mem a = ld32 C m2 a := fun a h4 hp => ve.half h4 (.inl hp) fun _ q => q.elim
  refine wp_count (a := 0) (b := 4) (n := n) (by omega) (fun i vs s5 => i ≤ n ∧ vs = [nw i, rl, nw o, ccN (cB Ms c + i), nw n, nw c, nw r, recof] ∧ ∃ z : Kx V G g0 s5, e.Le e.top GlZ z ∧ (∀ i, i < o → ld32 C s5.mem (glN i) = ld32 C s3.mem (glN i)) ∧
      ∀ j, j < i → ∃ w E, ld32 C s5.mem (glN (o + j)) = some w ∧ z.D w E ∧ RlC PB Ms nP (Ni (cB Ms c + j)).1 (rhE (fun r => (B.rcD r).nm) f ((B.rcD r).lps.map .param) PV) (B.rcD r).lps (Y (cB Ms c + j)) E)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, e, .refl _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, z, z1, z2, z3⟩
    have xz := xe.trans (z1.mono (Nat.le_refl _) fun _ h => h.gn) xe.top
    have mz : ∀ a : W, a.toNat % 4 = 0 → 293802606592 ≤ a.toNat ∧ a.toNat < 293869715456 → ld32 C s5.mem a = ld32 C m2 a := fun a h4 hp => (z1.half h4 (by omega) fun q hq => by unfold GlZ at hq; omega).trans (me a h4 (by omega))
    refine wp_pure ⟨z, xz, fun i hi => ?_, fun i hi => (z2 i hi).trans ((me _ (by rw [glN_nat (by omega)]; omega) (by rw [glN_nat (by omega)]; omega)).trans (uvG i hi)), (mz _ (by omega) (by omega)).trans rx8, ?_, hon, z3⟩
    · have q := rxN_nat (r := i) (by omega)
      have q' : (rxN i + 8).toNat = 293802606592 + 16 * i + 8 := by rw [BitVec.toNat_add, q, show (8 : W).toNat = 8 from rfl]; omega
      exact ⟨(mz _ (by omega) (by omega)).trans (rx0 i hi).1, fun hne => (mz _ (by omega) (by omega)).trans ((rx0 i hi).2 hne)⟩
    · exact (z1.ps _ (by unfold Pst; decide) (by unfold GlZ; decide)).trans ((ve.ps _ (by unfold Pst; decide) id).trans c520)
  rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3⟩
  have xz := xe.trans (z1.mono (Nat.le_refl _) fun _ h => h.gn) xe.top
  have xd : x.Le x.top GnZ z.dec.dec := (xz.trans z.le_dec xz.top).trans z.dec.le_dec xz.top
  have hrow : ∀ {s' : St σ} {y : Kx V G g0 s'}, x.Le x.top GnZ y → y.CtG names tv tbl Ms sl (cB Ms Ms.length) Y Ni := fun hl => hG.keep (by omega) hl (Nat.le_refl _) fun q q1 q2 h => by
    have := h.far
    omega
  obtain ⟨g1, g2, g3, g4, -⟩ := hrow xd c hc i (by omega) (by omega)
  -- the rule
  show wp (PM.call (Fd C Nm.prog _ [ccN (cB Ms c + i), recof, rl]) _ _) _ _ _
  rw [Fd_ind_gen_rule G.hctx]
  have hlz : z.dec.dec.Ls rl (B.rcs[r].lps.map .param) := ((z1.trans z.le_dec z1.top).trans z.dec.le_dec z1.top).lvs hrl
  refine z.dec.call (z.dec.dec.genRule (hA.mv xd fun _ h => h).gs (hA.mv xd fun _ h => h).cp (by omega) (by omega) g1 g4 ((hR.mv xd fun _ h => h).ihM (by omega) (hA.mv xd fun _ h => h).cp hlz)) fun w s6 a za' ⟨E, a1, a2⟩ => wp_popS ?_
  have za : z.Le z.top NoW a := z.le_dec.trans za' (Nat.le_refl _)
  rw [← eR] at a2
  show wp (PM.call (Fd C Nm.prog _ [w]) _ _) _ _ _
  refine wp_call ((a.dec.loose (a := w) (t := E) ((a.le_dec (k := 0) (Z := NoW)).den a1)).imp (fun rr s7 ⟨b, b1, b2, b3⟩ => wp_ite (fun r0 => ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ q => wp_throw q)
  have hcl' := b3 r0
  have ab : ∀ k, a.Le k NoW b := fun k => a.le_dec.trans (b1 k) (Nat.le_refl _)
  have hdb := (ab 0).den a1
  obtain ⟨fl, f1, f2⟩ := (b.via (Z := NoW) (one_mem hdb)).flag (.head _)
  refine wp_ev (a := fl) (by exact f1) (wp_ite (fun v0 => ?_) fun _ => wp_throw (G.hE _ _))
  have hnf := f2.1 v0
  have zb : z.Le z.top NoW b := za.then (ab _)
  have xb : x.Le x.top GnZ b := xz.then zb.no
  obtain ⟨o1, n1, t1, t2, t3⟩ := ((xb.tab hT fun q hq => hq.tab).rc r hr).lp
  refine wp_ev (a := o1) (by exact t1) (wp_ev (a := n1) (by exact t2) (wp_popS (wp_seqS ?_)))
  have t3' : b.dec.Np pl o1 n1 B.rcs[r].lps := by
    obtain ⟨k, k1, k2, k3, k4⟩ := t3
    exact ⟨k, k1, k2, k3, k4⟩
  refine b.callR (b.dec.withinN t3' hT.pll ((b.le_dec (k := 0) (Z := NoW)).den hdb)) fun w2 s8 d d1 dt dm hz => wp_pure ?_
  refine show wp _ _ _ _ from wp_ite (fun _ => wp_throw (G.hE _ _)) fun h2 => ?_
  have hlv := hz h2
  rw [← eR] at hlv
  have zd : z.Le z.top NoW d := zb.then (d1 _ _)
  have xd' : x.Le x.top GnZ d := xz.then zd.no
  -- its binders
  obtain ⟨k1, -⟩ := hrow xd' c hc i (by omega) (by omega)
  refine wp_ev (a := nw PB.length) ((d.dm _ _ (by decide)).trans (congrArg some (hA.mv xd' fun _ h => h).cp.rp)) (wp_ev (a := nw (Y (cB Ms c + i)).nF) (by exact k1.nF.1) (wp_seqS ?_))
  have hnF := k1.nF.2
  show wp (PM.call (Nm.l_xo_strip C 5 (nw PB.length + nw (Y (cB Ms c + i)).nF) w 0) _ _) _ _ _
  rw [nwA]
  refine wp_call ((d.dec.strip bdrLam (n := PB.length + (Y (cB Ms c + i)).nF) (by omega) ((d.le_dec (k := 0) (Z := NoW)).den ((d1 0 NoW).den hdb)) (.inl rfl) (k := d.top) (.inl rfl)).imp (fun w3 s9 ⟨g, g1', gt, g3'⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine show wp _ _ _ _ from wp_ite (fun _ => wp_throw (G.hE _ _)) fun h3 => ?_
  obtain ⟨-, bs, bd, st, -⟩ := g3'.resolve_left fun h => h3 h.1
  have zg : z.Le z.top NoW g := zd.then ((d.le_dec (k := d.top)).trans g1' (Nat.le_refl _))
  have dg : ∀ {t T}, d.D t T → g.D t T := fun h => ((d.le_dec (k := 0) (Z := NoW)).trans (g1'.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)).den h
  have hdg := dg ((d1 0 NoW).den hdb)
  -- the store
  have egl := glN_nat (i := o + i) (by omega)
  show wp (PM.upd (fun m => ConPanqueque.Lift.st32 C m (293869715456 + (nw o + nw i) <<< (2 : Nat)) w) _) _ _ _
  rw [nwA]
  obtain ⟨m', u1, u2, u3, -, u, u4, u5⟩ := g.st32P (k := g.top) (a := glN (o + i)) w (by omega) (by omega) (by omega)
  have u4 := u4.mono (Z' := GlZ) (Nat.le_refl _) fun q e => by subst e; have := align8_toNat (glN (o + i)); unfold GlZ; omega
  have eg : ∀ j, j < o + n → ld32 C s9.mem (glN j) = ld32 C s5.mem (glN j) := fun j hj => zg.half (by rw [glN_nat (by omega)]; omega) (by rw [glN_nat (by omega)]; omega) fun _ q => q.elim
  have en : ∀ j, j < o + n → j ≠ o + i → ld32 C m' (glN j) = ld32 C s5.mem (glN j) := fun j hj hne => (u3 _ (by rw [glN_nat (by omega)]; omega) fun q => by have := glN_nat (i := j) (by omega); rw [q] at this; omega).trans (eg j hj)
  refine wp_upd (by exact u1) (wp_pure ⟨hi, ?_, u, z1.trans (zg.no.trans u4 zg.top) z1.top, fun j hj => (en j (by omega) (by omega)).trans (z2 j hj), fun j hj => ?_⟩)
  · show [nw i + 1, rl, nw o, ccN (cB Ms c + i) + 32, _, _, _, _] = _
    rw [e1, ccN_succ (by omega)]; rfl
  · by_cases q : j = i
    · subst q
      exact ⟨w, E, u2.trans (congrArg some (Nd.lo32_of a1.lt32)), u4.den hdg, a2, ⟨hcl', hnf, hlv⟩, bs, bd, st⟩
    · obtain ⟨w', E', q1, q2, q3⟩ := z3 j (by omega)
      exact ⟨w', E', (en (o + j) (by omega) (by omega)).trans q1, u4.den (zg.den q2), q3⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genRules
