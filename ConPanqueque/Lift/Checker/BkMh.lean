import ConPanqueque.Lift.Checker.BkMe
/-! # Inductive blocks: the rules of one recursor -/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_rules_check (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 117, 108, 101, 115, 95, 99, 104, 101, 99, 107]) [a, b, c] = Nm.l_ind_rules_check C a b c := by unfold Fd; rw [Nm.F_ind_rules_check hctx]; rfl

theorem Fd_ind_stream_nested_ok (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 116, 114, 101, 97, 109, 95, 110, 101, 115, 116, 101, 100, 95, 111, 107]) [a, b] = Nm.l_ind_stream_nested_ok C a b := by unfold Fd; rw [Nm.F_ind_stream_nested_ok hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE}
variable {sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor}
variable {ty : Nat → Expr} {el : Level} {PB PV : List Expr} {names : List Name} {tbl : List NestCtorNf} {Y : Nat → ClassCtor} {Ni : Nat → Nat × List (Nat × Nat)} {Er : Nat → Expr} {Rl : Nat → Nat → Expr}

/-- **What the comparison of the recursors reads**: the block, the telescope, the classes, the generated terms. -/
structure Kx.RuS (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (F : Name → Nat → W) (cv : List Expr) (p : W) (cap : Nat) (es : List QE) (Ms : List TargetMajor) (sl : List ClassSlot) (ty : Nat → Expr) (el : Level) (PB : List Expr) (cls : List Nat) (PV : List Expr)
    (names : List Name) (tv : List Expr) (tbl : List NestCtorNf) (Y : Nat → ClassCtor) (Ni : Nat → Nat × List (Nat × Nat)) (Er : Nat → Expr) (Rl : Nat → Nat → Expr) : Prop where
  ph : x.Phs pl B ns F cv p cap es
  gt : x.GnT Ms sl ty el PB cls PV names tv tbl Y Ni
  go : x.GnO B Ms cls Er Rl
  qb : ∃ lpp nlp Lp, QB x (qC es) (qT es) p lpp nlp Lp

/-- It stays. -/
theorem Kx.RuS.qs {x : Kx V G g0 s} (h : x.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl) {y : Kx V G g0 s'} (hl : x.Le x.top QsW y) : y.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl := by
  have hnr := h.ph.tab.nrl
  have far : ∀ {a : W}, a.toNat % 4 = 0 → 293802606592 ≤ a.toNat → a.toNat < 293936824320 → ld32 C s'.mem a = ld32 C s.mem a := fun {a} h4 h1 h2 => by
    refine hl.half h4 (by omega) fun q z hq => ?_
    have : q.toNat = 292057776688 := by obtain rfl := z; rfl
    omega
  refine ⟨h.ph.le hl (Nat.le_refl _) fun q z => ⟨z.phw.1, z.phw.2.1, z.phw.2.2.1⟩, h.gt.mv hl fun q z => .inr (.inl z), ⟨fun r hr => ?_, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨w, w1, w2⟩ := h.go.ty r hr
    have := rxN_nat (r := r) (by omega)
    exact ⟨w, (far (by omega) (by omega) (by omega)).trans w1, hl.den w2⟩
  · obtain ⟨a1, a2, a3⟩ := h.go.ru r hr
    have e : (rxN r + 8).toNat = 293802606592 + 16 * r + 8 := by
      have := rxN_nat (r := r) (by omega)
      rw [BitVec.toNat_add, this, show (8 : W).toNat = 8 from rfl]; omega
    refine ⟨(far (by omega) (by omega) (by omega)).trans a1, a2, fun j hj => ?_⟩
    obtain ⟨w, w1, w2⟩ := a3 j hj
    have hb : oB Ms cls r + j < 2 ^ 24 := by rw [oB_succ] at a2; omega
    have := glN_nat hb
    exact ⟨w, (far (by omega) (by omega) (by omega)).trans w1, hl.den w2⟩
  · obtain ⟨lpp, nlp, Lp, q⟩ := h.qb
    exact ⟨lpp, nlp, Lp, q.qs hl⟩

theorem Kx.RuS.no {x : Kx V G g0 s} (h : x.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl) {y : Kx V G g0 s'} (hl : x.Le x.top NoW y) : y.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl := h.qs hl.no

/-- **What the check of a rule finds.** -/
def RulR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (lps : List Name) (rP : Nat) (r : RecRule) (E : Expr) : Prop :=
  (r.rhs.stripLams (rP + r.nfields)).isSome = true ∧ (r.rhs = E ∨ (r.rhs.looseBVarsBounded 0 = true ∧ r.rhs.hasFvar = false ∧ E.hasFvar = false ∧ r.rhs.allLevelParamsDefined lps = true) ∧ ∃ t, RagR env M q T r.rhs E t)

/-- **`streamRulesCheck` passes.** -/
theorem rulesChk_of {env env' : Env} {M : Name → List Nat → V} {q : QCtx} {T : Nat → Expr} (hI : QIn q env env' none) (hQ : QHasT q T env') {lps : List Name} {rP : Nat} {rs : List RecRule} {gs : List Expr} (hl : rs.length = gs.length)
    (h : ∀ i (h : i < rs.length) (h' : i < gs.length), RulR env M q T lps rP rs[i] gs[i]) (rec : Name) (u : Level) : streamRulesCheck (semOps V env M u) (mkFEnv env') rec lps rP rs gs = .ok () :=
  rules_of hl fun i h1 h2 => by
    obtain ⟨a, b⟩ := h i h1 h2
    refine ⟨by unfold ruleBinds; rw [ite_eq_left a]; rfl, b.imp id fun ⟨⟨c1, c2, c3, c4⟩, t, c5⟩ => ruleAgr_of c5 hI hQ c1 c2 c3 c4 _ _ u⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_rules_check`.** -/
theorem Kx.rulesChk (x : Kx V G g0 s) (Yg : Gy G) (h : x.RuS pl B ns F cv p cap es Ms sl ty el PB cls PV names tv tbl Y Ni Er Rl) {r c : Nat} (hr : r < B.rcs.length) (hcr : cls.getD r 0 = c) (hc : c < Ms.length) (hn : B.rcs[r].rules.length ≤ Ms[c].ctors.length) :
    wp (Nm.l_ind_rules_check C (nw r) (nw c) (nw B.rcs[r].rules.length)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ ∀ i (hi : i < B.rcs[r].rules.length), RulR G.env m.M (qC es) (qT es) B.rcs[r].lps B.rcs[r].rp B.rcs[r].rules[i] (Rl r i)) X s := by
  have hnr := h.ph.tab.nrl
  have R := h.ph.tab.rc r hr
  obtain ⟨a8, b8⟩ := R.np
  obtain ⟨a12, b12⟩ := R.mo
  obtain ⟨a16, b16⟩ := R.mi
  have hrl : B.rcs[r].rules.length < 2 ^ 32 := by obtain ⟨_, _, _, h, _⟩ := R.ru; omega
  have eM : Ms.getD (cls.getD r 0) default = Ms[c] := by rw [hcr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  obtain ⟨o1, o2, -⟩ := h.go.ru r hr
  have hob : oB Ms cls r + Ms[c].ctors.length < 2 ^ 24 := by rw [oB_succ, eM] at o2; exact o2
  have hcb : cB Ms c + Ms[c].ctors.length < 2 ^ 20 := Nat.lt_of_le_of_lt (by rw [← cB_succ hc]; exact cB_le (by omega) (Nat.le_refl _)) h.gt.cl
  dsimp only [Nm.l_ind_rules_check, Nm.s_ind_rules_check]
  refine wp_ev (a := nw B.rcs[r].np) (by exact a8) (wp_ev (a := nw B.rcs[r].nmo) (by exact a12) (wp_ev (a := nw B.rcs[r].nmi) (by exact a16) (wp_ev (a := nw (oB Ms cls r)) (by exact o1) (wp_retS (wp_seqS ?_)))))
  rw [nwA B.rcs[r].np B.rcs[r].nmo, nwA (B.rcs[r].np + B.rcs[r].nmo) B.rcs[r].nmi]
  refine wp_count (a := 0) (b := 5) (n := B.rcs[r].rules.length) (by omega) (fun i vs s5 => i ≤ B.rcs[r].rules.length ∧ vs = [nw i, nw (oB Ms cls r), nw B.rcs[r].rp, nw r, nw c, nw B.rcs[r].rules.length] ∧ ∃ u : Kx V G g0 s5, x.Le x.top QsW u ∧
      ∀ m, u.P m → x.P m ∧ ∀ j (hj : j < B.rcs[r].rules.length), j < i → RulR G.env m.M (qC es) (qT es) B.rcs[r].lps B.rcs[r].rp B.rcs[r].rules[j] (Rl r j))
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, fun m hm => ⟨hm, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s5 hi ⟨-, rfl, u, u1, u2⟩
    have hu := h.qs u1
    have ud := u.le_dec (k := u.top) (Z := NoW)
    have hud := hu.no ud
    have R := hud.ph.tab.rc r hr
    obtain ⟨r0, a0, -, a2, a3⟩ := R.ru
    obtain ⟨-, ⟨b4, b5⟩, ⟨rw1, c1, c2⟩, -⟩ := a3 i hi
    have ea : (292074553344 : W) + (nw r0 + nw i) <<< (4 : Nat) = rwU (r0 + i) := by rw [nwA]
    refine wp_ev (a := nw r0) (by exact a0) (wp_ev (a := rw1) (by show ld32 C s5.dec.mem (292074553344 + (nw r0 + nw i) <<< (4 : Nat) + 8) = _; rw [ea]; exact c1) (wp_ev (a := nw B.rcs[r].rules[i].nfields) (by show ld32 C s5.dec.mem (292074553344 + (nw r0 + nw i) <<< (4 : Nat) + 4) = _; rw [ea]; exact b4) (wp_popS ?_)))
    show wp (PM.call (Nm.l_xo_strip C 5 (nw B.rcs[r].rp + nw B.rcs[r].rules[i].nfields) rw1 0) _ _) _ _ _
    have hrp : B.rcs[r].rp < 3221225472 := by show B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi < _; omega
    rw [nwA]
    have ue := (u.dec.le_dec (k := u.dec.top) (Z := NoW))
    refine wp_call ((u.dec.dec.strip bdrLam (n := B.rcs[r].rp + B.rcs[r].rules[i].nfields) (by omega) (ue.den c2) (.inl rfl) (k := u.top) (.inl rfl)).imp (fun w s6 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
    obtain ⟨-, ds, bd, z4, -⟩ := z3.resolve_left fun q => w0 q.1
    have hbn : (B.rcs[r].rules[i].rhs.stripLams (B.rcs[r].rp + B.rcs[r].rules[i].nfields)).isSome = true := by rw [z4]; rfl
    have uz : u.Le u.top NoW z := (ud.trans ue (Nat.le_refl _)).trans z1 (Nat.le_refl _)
    have hz := hu.no uz
    -- the generated rule
    obtain ⟨gw, g1, g2⟩ := (hz.go.ru r hr).2.2 i (by rw [eM]; omega)
    refine wp_ev (a := gw) (by show ld32 C s6.mem (293869715456 + (nw (oB Ms cls r) + nw i) <<< (2 : Nat)) = _; rw [nwA]; exact g1) (wp_popS (wp_seqS ?_))
    have hrh : z.D rw1 B.rcs[r].rules[i].rhs := (ue.trans z1 (Nat.le_refl _)).den c2
    refine wp.imp (Q := fun rr s7 => rr = .norm [gw, w, rw1, rwU (r0 + i), nw i, nw (oB Ms cls r), nw B.rcs[r].rp, nw r, nw c, nw B.rcs[r].rules.length] ∧ ∃ v : Kx V G g0 s7, z.Le z.top QsW v ∧ ∀ m, v.P m → z.P m ∧ RulR G.env m.M (qC es) (qT es) B.rcs[r].lps B.rcs[r].rp B.rcs[r].rules[i] (Rl r i)) ?_ (fun rr s7 ⟨e1, v, v1, v2⟩ => ?_) fun _ _ _ q => q
    · refine wp_ite (fun hne => ?_) fun e => ?_
      · refine wp_ev (a := nw (cB Ms c)) (by exact hz.gt.c16 c hc) ?_
        show wp (PM.call (Fd C Nm.prog _ [nw r, rw1, gw, nw c, 293735497728 + (nw (cB Ms c) + nw i) <<< (5 : Nat)]) _ _) _ _ _
        rw [Fd_ind_rule_agree G.hctx, nwA]
        have zd := z.le_dec (k := z.top) (Z := NoW)
        have hzd := hz.no zd
        obtain ⟨lpp, nlp, Lp, qb⟩ := hzd.qb
        refine wp_call ((z.dec.ruleAgr Yg qb hzd.ph.tab hr hzd.gt.na.gs hzd.gt.na.cp hc (i0 := cB Ms c + i) (by omega) (hzd.gt.cg c hc i (by omega) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show i < Ms[c].ctors.length by omega) _) (by rw [← cB_succ hc]; exact cB_le (by omega) (Nat.le_refl _)))).1 (zd.den hrh) (zd.den g2)).imp (fun _ s7 ⟨v, v1, v2, v3⟩ => ?_) fun _ _ _ q => wp_throw q)
        refine wp_pure ⟨?_, v, zd.no.trans v1 zd.top, fun m hm => ?_⟩
        · show SR.norm [gw, w, rw1, 292074553344 + (nw r0 + nw i) <<< (4 : Nat), _, _, _, _, _, _] = _; rw [ea]
        · obtain ⟨p1, t, p2⟩ := v3 m hm
          exact ⟨(z.le_dec (k := 0) (Z := NoW)).p m p1, hbn, .inr ⟨v2, t, p2⟩⟩
      · have e := Classical.not_not.1 e
        refine wp_pure ⟨?_, z, .refl _, fun m hm => ⟨hm, hbn, .inl ?_⟩⟩
        · show SR.norm [gw, w, rw1, 292074553344 + (nw r0 + nw i) <<< (4 : Nat), _, _, _, _, _, _] = _; rw [ea]
        · subst e; exact Bst.D.uniq g2 hrh
    subst e1
    refine show wp _ _ _ _ from wp_pure ?_
    refine ⟨hi, ?_, v, u1.trans (uz.no.trans v1 uz.top) u1.top, fun m hm => ?_⟩
    · show [nw i + 1, _, _, _, _, _] = _; rw [nw_succ]
    · obtain ⟨p1, p2⟩ := v2 m hm
      obtain ⟨p3, p4⟩ := u2 m (uz.p m p1)
      refine ⟨p3, fun j hj hlt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with c | rfl
      · exact p4 j hj c
      · exact p2
  · rintro vs s5 ⟨-, rfl, u, u1, u2⟩
    exact wp_pure (X := X) ⟨u, u1, fun m hm => ⟨(u2 m hm).1, fun i hi => (u2 m hm).2 i hi hi⟩⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rulesChk_of
#print axioms ConPanqueque.Lift.Front.Kx.rulesChk
