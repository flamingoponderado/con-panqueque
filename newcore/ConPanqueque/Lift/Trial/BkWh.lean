import ConPanqueque.Lift.Trial.BkQc
import ConPanqueque.Lift.Trial.GtNat
import ConPanqueque.Lift.Trial.BkTk
import ConPanqueque.NM.Blk.WhnfQ

/-!
# Trial: head reduction

**`Kx.whnf`**: the answer of `nw_whnf` is that of con-leche's `whnf`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN kindOf)
open NM.Blk (WhR NatOp StkH NoDl EnvX)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- The length of a list of levels, read. -/
theorem Kx.lsLen (x : Kx V G g0 s) {w : W} {us : List Level} (h : x.Lz w us) : ld32 C s.mem (91268055040 + w <<< (4 : Nat) + 4) = some (nw us.length) ∧ us.length < 2 ^ 32 := by
  obtain ⟨j, rfl, hj, rfl⟩ := h
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨hR, -⟩ : RepsN C x.Q.S s.mem x.Q.fs.atoms := hp0.evm.lvl
  obtain ⟨r, P, hP, -, hl, -⟩ := hR.ls
  have hr := hl.room j hj
  have e : (x.Q.fs.atoms.lvls j).length = (r j).l.length := by
    rcases hl.den j hj with ⟨-, -, e⟩ | ⟨-, p, -, -, e⟩ <;> rw [e] <;> simp
  rw [e]
  exact ⟨(hl.rows j hj).w4, by omega⟩

/-- A constant's node, read. -/
theorem Kx.D.cst {x : Kx V G g0 s} {N : W} {n : Name} {us : List Level} (h : x.D N (.const n us)) : ∃ (k : Nat) (b : W), ld32 C s.mem (N <<< (4 : Nat)) = some (nw k) ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ k < 2 ^ 27 ∧ x.Q.fs.atoms.name k = n ∧ x.Lz b us := by
  obtain ⟨_, a, b, _, r, -, v⟩ := Den.view h
  cases v with
  | const e1 e2 h1 h2 h3 => exact ⟨_, b, e1 ▸ r.a, r.b, h1, rfl, _, e2, h3, rfl⟩

/-- The tag of a term. -/
theorem Kx.D.tag4 {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ tg : Nat, ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ (nw tg = 4 ↔ ∃ f a, t = .app f a) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, r.tg, ?_⟩
  have e : nw tg = 4 ↔ tg = 4 := ⟨fun q => nw_inj (by omega) (by decide) q, fun q => by rw [q]; rfl⟩
  rw [e]
  cases v <;> first | exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩ | (refine ⟨fun q => ?_, fun ⟨_, _, q⟩ => nomatch q⟩; first | exact absurd q (by decide) | omega)

/-- **A stored definition, read.** -/
theorem Kx.defn (x : Kx V G g0 s) {c : Nat} (hc : c < 2 ^ 27) {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} (h : G.env.find? (x.Q.fs.atoms.name c) = some (.defnInfo cv v hint)) :
    ∃ w n q, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 8) = some n ∧ x.D n v ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧ x.Nms q cv.levelParams ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw cv.levelParams.length) ∧ cv.levelParams.length < 2 ^ 32 := by
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := x.Q.inv.pre.tab
  obtain ⟨w, w1, r⟩ := hct c hc
  obtain ⟨d1, d2, d3, d4⟩ := x.Q.inv.ct.defn c cv v hint h
  have k : (x.Q.fs.ct c).kind = 2 := by rw [x.Q.inv.ct.kind c, h]; rfl
  obtain ⟨v1, v2⟩ := r.val k
  refine ⟨w, _, _, w1, v1, d4 ▸ x.Q.dn v2, r.lps.1, ⟨_, rfl, d1 ▸ r.lps.2⟩, d2 ▸ r.nlps.1, d2 ▸ r.nlps.2⟩

/-- **`nw_natop`.** -/
theorem Kx.natop (x : Kx V G g0 s) (hw : x.Wc) {c : Nat} (_hc : c < 2 ^ 27) : wp (Nm.l_nw_natop C (nw c)) (fun r s' => (s'.mem = s.mem ∧ s'.ffi = s.ffi) ∧ (r = 0 → ¬ NatOp (x.Q.fs.atoms.name c))) X s := by
  have cel : ∀ {a : W} {n : Name}, (a, n) ∈ pinCells → ∃ i, ld64 C s.mem a = some (nw i) ∧ (nw c ≠ nw i → x.Q.fs.atoms.name c ≠ n) := fun {a n} h => by
    obtain ⟨i, _, i2, i3⟩ := hw a n h
    exact ⟨i, i2, fun h1 h2 => h1 (by rw [x.Q.inv.inj.name c i (h2.trans i3.symm)])⟩
  dsimp only [Nm.l_nw_natop, Nm.s_nw_natop]
  obtain ⟨a, a1, a2⟩ := cel (a := 68719477264) (n := natSuccName) (by decide)
  refine wp_ev a1 (wp_ite (fun _ => wp_pure ⟨⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩) fun q1 => ?_)
  obtain ⟨b, b1, b2⟩ := cel (a := 68719477512) (n := byteArraySizeName) (by decide)
  refine wp_ev b1 (wp_ite (fun _ => wp_pure ⟨⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩) fun q2 => ?_)
  obtain ⟨d, d1, d2⟩ := cel (a := 68719477520) (n := byteArrayGetAsNatName) (by decide)
  refine wp_ev d1 (wp_ite (fun _ => wp_pure ⟨⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩) fun q3 => wp_retS (wp_seqS ?_))
  refine wp_while (fun vs s2 => (s2.mem = s.mem ∧ s2.ffi = s.ffi) ∧ ∃ i, vs = [nw i, nw c] ∧ i ≤ 14 ∧ ∀ j, j < i → x.Q.fs.atoms.name c ≠ opN j) ?_ ⟨⟨rfl, rfl⟩, 0, rfl, by decide, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rintro vs s2 ⟨h1, i, rfl, hi, h2⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < 14 := fun h => if1.1 z ((nw_ltI (by omega) (by decide)).2 h)
    obtain rfl : i = 14 := by omega
    refine wp_pure ⟨h1, fun _ hn => ?_⟩
    rcases hn with h | h | h | h
    · exact a2 q1 h
    · exact b2 q2 h
    · exact d2 q3 h
    · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact h2 0 (by decide) h
      · exact h2 1 (by decide) h
      · exact h2 2 (by decide) h
      · exact h2 3 (by decide) h
      · exact h2 4 (by decide) h
      · exact h2 5 (by decide) h
      · exact h2 6 (by decide) h
      · exact h2 7 (by decide) h
      · exact h2 8 (by decide) h
      · exact h2 9 (by decide) h
      · exact h2 10 (by decide) h
      · exact h2 11 (by decide) h
      · exact h2 12 (by decide) h
      · exact h2 13 (by decide) h
  · have hlt : i < 14 := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) (by decide)).1 h'))
    obtain ⟨e, e1, e2⟩ := cel (opN_cell i (by omega))
    refine wp_ev (a := nw e) (by show ld64 C s2.mem _ = _; rw [show s2.mem = s.mem from h1.1]; exact e1) (wp_ite (fun _ => wp_pure ⟨h1, fun h => absurd h (by decide)⟩) fun q => wp_pure ⟨h1, i + 1, ?_, hlt, fun j hj => ?_⟩)
    · show [nw i + nw 1, _] = _
      rw [nwA]
    · by_cases ej : j = i
      · subst ej; exact e2 fun h => q h.symm
      · exact h2 j (by omega)

/-- **The arguments of a term, in new room**: what the callers of `xo_args` do. -/
theorem Kx.getArgs (x : Kx V G g0 s) {e : W} {E : Expr} (hd : x.D e E) {vs : List W} {κ : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s2 (y : Kx V G g0 s2) p n, x.Le x.top NoW y → n = E.getAppArgs.length → n < 2 ^ 32 - 1 → y.Ts p E.getAppArgs → y.Buf p (n + 1) → wp (κ (p :: nw n :: vs)) (popQ List.tail (popQ List.tail Q)) X s2) :
    wp (PM.call (Nm.l_xo_nargs C e) (fun w1 => PM.popS List.tail (PM.call (Nm.l_xalloc C ((w1 + 1) <<< (2 : Nat))) (fun w2 => PM.popS List.tail
      (PM.seqS (PM.call (Nm.l_xo_args C e w2) (fun _ => PM.pure (SR.norm (w2 :: w1 :: vs))) PM.throw) κ)) PM.throw)) PM.throw) Q X s := by
  have hn : E.getAppArgs.length < 2 ^ 32 - 1 := by
    obtain ⟨_, _, _, _, r, -⟩ := Den.view hd
    have := x.args_lt _ hd; have := r.bd; have := x.Q.inv.bB; omega
  refine x.callR (x.dec.nargs hd) fun w1 s1 y y1 y1t _ hw => wp_popS ?_
  subst hw
  rw [show nw E.getAppArgs.length + 1 = nw (E.getAppArgs.length + 1) by rw [← nwA]; rfl]
  refine wp_call ((y.dec.room (n := E.getAppArgs.length + 1) (by omega)).imp (fun p s2 ⟨z, z1, z2, z3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xz : x.Le x.top NoW z := (y1 _ _).trans (y.le_dec.trans z1 (Nat.le_refl _)) (Nat.le_of_eq y1t.symm)
  have pt : p.toNat = x.top := z2.trans y1t
  have b0 : z.dec.Buf p E.getAppArgs.length := ⟨z3.1, z3.2.1, by have := z3.2.2; show _ ≤ z.top; omega⟩
  refine wp_call ((z.dec.args (k := x.top) ((xz.trans z.le_dec xz.top).den hd) b0 (by have := x.t8; omega)).imp (fun _ s3 ⟨_, u, u1, u2, u3⟩ => wp_pure (hk s3 u p _ (xz.trans (z.le_dec.trans u1 (Nat.le_refl _)) (Nat.le_refl _)) rfl hn u3 ⟨z3.1, z3.2.1, by rw [u2]; exact z3.2.2⟩)) fun _ _ _ q => wp_throw q)

/-- The rest of an array. -/
theorem Kx.Ts.tl {x : Kx V G g0 s} {p : W} {t : Expr} {ts : List Expr} (h : x.Ts p (t :: ts)) (hl : ts.length < 2 ^ 32) (hp : p.toNat + 4 * (ts.length + 1) < 2 ^ 63) : x.Ts (p + 4) ts := by
  obtain ⟨ws, h1, h2, h3⟩ := h
  cases ws with
  | nil => exact absurd h2 (by simp)
  | cons w ws =>
    have h2 : ws.length = ts.length := Nat.succ.inj h2
    refine ⟨ws, fun j hj => ?_, h2, fun j hj hj' => h3 (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')⟩
    have := h1 (j + 1) (Nat.succ_lt_succ hj)
    rw [show ad4 (p + 4) j = ad4 p (j + 1) by
      have := ad4_ad4 p (a := 1) (b := j) (by omega) (by omega) (by omega)
      rw [Nat.add_comm] at this
      rw [← this]; congr 1]
    refine ⟨?_, this.2⟩
    have := this.1
    have e : (p + 4).toNat = p.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
    simp only [List.length_cons] at this
    omega

theorem Fd_xo_inst1 (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 49]) [a, b] = Nm.l_xo_inst1 C a b := by unfold Fd; rw [Nm.F_xo_inst1 hctx]; rfl

theorem Fd_xo_instlv (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108, 118]) [a, b, c] = Nm.l_xo_instlv C a b c := by unfold Fd; rw [Nm.F_xo_instlv hctx]; rfl

theorem Fd_nw_whnf (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [110, 119, 95, 119, 104, 110, 102]) [a] = Nm.l_nw_whnf C a := by unfold Fd; rw [Nm.F_nw_whnf hctx]; rfl

/-- A closed spine has a closed head and closed arguments. -/
theorem clos_inv : ∀ {as : List Expr} {f : Expr}, (Expr.mkAppN f as).looseBVarsBounded 0 = true → f.looseBVarsBounded 0 = true ∧ ∀ a ∈ as, a.looseBVarsBounded 0 = true := by
  intro as
  induction as with
  | nil => exact fun h => ⟨h, by simp⟩
  | cons y ys ih =>
    intro f h
    obtain ⟨h1, h2⟩ := ih (f := .app f y) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    exact ⟨h1.1, fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ h1.2) (h2 a)⟩

theorem clos_apps : ∀ {as : List Expr} {f : Expr}, f.looseBVarsBounded 0 = true → (∀ a ∈ as, a.looseBVarsBounded 0 = true) → (Expr.mkAppN f as).looseBVarsBounded 0 = true := by
  intro as
  induction as with
  | nil => exact fun h _ => h
  | cons y ys ih =>
    intro f h h'
    exact ih (f := .app f y) (by simp only [Expr.looseBVarsBounded, h, h' y (.head _), Bool.and_self]) fun a ha => h' a (.tail _ ha)

/-- `w` is the head normal form of `E`. -/
def Kx.WhOf (y : Kx V G g0 s) (E : Expr) (w : W) : Prop := ∃ E', y.D w E' ∧ E'.looseBVarsBounded 0 = true ∧ ∀ env', EnvX G.env env' → ∀ d, whnf .verified false env' d E = .ok E'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`nw_whnf`.** -/
theorem Kx.whnf (x : Kx V G g0 s) (hw : x.Wc) {e : W} {E : Expr} (hd : x.D e E) (hcl : E.looseBVarsBounded 0 = true) : wp (Nm.l_nw_whnf C e) (x.Ret NoW (fun w _ y => y.WhOf E w)) X s := by
  dsimp only [Nm.l_nw_whnf, Nm.s_nw_whnf]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i k : Nat) (e' : W) (E' : Expr), vs = [nw i, e'] ∧ i < 2 ^ 30 ∧ x.Le x.top NoW y ∧ y.D e' E' ∧ E'.looseBVarsBounded 0 = true ∧ k ≤ i ∧ ∀ env', EnvX G.env env' → WhR env' k E E') ?_
    ⟨x, 0, 0, e, E, rfl, by decide, .refl _, hd, hcl, Nat.le_refl _, fun _ _ => .refl _ _⟩))
  rintro vs s2 ⟨y, i, k, e', E', rfl, hi, xy, hd', hcl', hk, hR⟩
  refine ⟨1, rfl, fun z => absurd z (by decide), fun _ => ?_⟩
  -- the end of a round
  have tl : ∀ {t0 h0 : W} {s3 : St σ} (u : Kx V G g0 s3) (w3 : W) (E3 : Expr) (k3 : Nat), x.Le x.top NoW u → u.D w3 E3 → E3.looseBVarsBounded 0 = true → k3 ≤ i + 1 → (∀ env', EnvX G.env env' → WhR env' k3 E E3) →
      wp (if (1073741824 : W) ≤ nw i + 1 then PM.throw (nm [69, 114, 114]) 11 else PM.pure (SR.norm [t0, h0, nw i + 1, w3])) (popQ (fun vs => vs.tail.tail) (loopQ (fun vs s2 => ∃ (y : Kx V G g0 s2) (i k : Nat) (e' : W) (E' : Expr), vs = [nw i, e'] ∧ i < 2 ^ 30 ∧ x.Le x.top NoW y ∧ y.D e' E' ∧ E'.looseBVarsBounded 0 = true ∧ k ≤ i ∧ ∀ env', EnvX G.env env' → WhR env' k E E')
        (seqQ (fun x => PM.pure (SR.retv (x.getD 1 0))) (retQ (x.Ret NoW (fun w _ y => y.WhOf E w))) X))) X s3 := fun {t0 h0 s3} u w3 E3 k3 h1 h2 h3 h4 h5 => by
    rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl]
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨u, i + 1, k3, w3, E3, rfl, ?_, h1, h2, h3, h4, h5⟩
    refine Nat.lt_of_not_le fun h => q (BitVec.le_def.2 ?_)
    rw [nw_toNat (by omega), show (1073741824 : W).toNat = 1073741824 from rfl]; exact h
  have hspine : Expr.mkAppN E'.getAppFn E'.getAppArgs = E' := Expr.mkAppN_getApp E'
  obtain ⟨clH, clA⟩ := clos_inv (hspine.symm ▸ hcl')
  refine y.dec.callR (y.dec.dec.fn (N := e') ((y.le_dec.trans y.dec.le_dec (Nat.le_refl 0) : y.Le 0 NoW _).den hd')) fun h s3 z z1 zt _ hh => ?_
  have xz : x.Le x.top NoW z := xy.trans (y.le_dec.trans (z1 y.top NoW) (Nat.le_refl _)) xy.top
  have hh : z.D h E'.getAppFn := (z1 0 NoW).den hh
  have hz : z.D e' E' := (y.le_dec.trans (z1 0 NoW) (Nat.le_refl _)).den hd'
  have hzw : z.Wc := xz.wc hw
  obtain ⟨tg, a, b, c, r, htg, v⟩ := Den.view hh
  refine wp_ev r.tg (wp_popS (wp_seqS ?_))
  have fin : StkH G.env E'.getAppFn → NoDl G.env E'.getAppFn → ∀ {s4 : St σ} (u : Kx V G g0 s4), x.Le x.top NoW u → u.D e' E' → x.Ret NoW (fun w _ y => y.WhOf E w) e' s4 := fun h3 h4 s4 u h1 h2 =>
    ⟨u, h1, E', h2, hcl', fun env' he d => (hR env' he).done (by omega) (he.stk h3) (he.nodl h4) d⟩
  -- what the three rules have in common: apply the new head
  have app : ∀ {s4 : St σ} (u : Kx V G g0 s4) {w p : W} {F : Expr} {ts : List Expr} {κ : W → PM σ SR} {Φ : SR → St σ → Prop}, x.Le x.top NoW u → u.D w F → u.Ts p ts → ts.length < 2 ^ 32 →
      (∀ s5 (u' : Kx V G g0 s5) w3, x.Le x.top NoW u' → u'.D w3 (F.mkAppN ts) → wp (κ w3) Φ X s5) → wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 97, 112, 112, 115]) [w, p, nw ts.length]) κ PM.throw) Φ X s4 := fun {s4} u {w p F ts κ Φ} h1 h2 h3 h4 h5 => by
    rw [Fd_xo_apps' G.hctx]
    exact u.call (u.dec.apps ((u.le_dec (k := 0) (Z := NoW)).den h2) ((u.le_dec (k := u.top) (Z := NoW)).ts h3 (Nat.le_refl _)) h4) fun w3 s5 u' g1 g2 => h5 s5 u' w3 (h1.trans g1 h1.top) g2
  generalize hf : E'.getAppFn = H at hh v clH fin hspine
  have wf : EnvWF G.env := x.Q.inv.ct.wf
  have hR' : ∀ env', EnvX G.env env' → WhR env' k E (H.mkAppN E'.getAppArgs) := by rw [hspine]; exact hR
  have tk : ∀ {n : Nat}, n < 16 → (nw tg = nw n ↔ tg = n) := fun h => ⟨fun q => nw_inj (by omega) (by omega) q, fun q => by rw [q]⟩
  refine wp_ite (fun t7 => ?_) fun t7 => ?_
  · -- a `let` at the head
    have t7 := (tk (n := 7) (by decide)).1 t7
    cases v with
    | lit e1 _ _ _ => omega
    | @letE F Y B o1 o2 o3 d1 d2 d3 =>
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at clH
      refine z.getArgs hz fun s4 u p n hu hn hl hp hb => ?_
      have xu : x.Le x.top NoW u := xz.trans hu xz.top
      obtain ⟨_, a2, a3, -, l2, l3, -, -, -, -, d2, d3⟩ := (hu.den hh).let3
      refine wp_ev l3 (wp_ev l2 ?_)
      show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 49]) [a3, a2]) _ _) _ _ _
      rw [Fd_xo_inst1 G.hctx]
      subst hn
      refine u.call (u.dec.inst1 ((u.le_dec (k := 0) (Z := NoW)).den d3) ((u.le_dec (k := 0) (Z := NoW)).den d2)) fun w s5 u' g1 g2 => wp_popS ?_
      have g2 : u'.D w (B.instantiateLift [Y]) := g2
      rw [NM.Blk.instLift_one clH.1.2] at g2
      exact app u' (xu.trans g1 xu.top) g2 (g1.ts hp (Nat.le_refl _)) (by omega) fun s6 u2 w3 j1 j2 => wp_pure (tl u2 w3 _ k j1 j2 (clos_apps (Expr.looseBVarsBounded_instantiate1_gen clH.1.2 clH.2) clA) (by omega) fun env' he => (hR' env' he).zeta)
    | _ => exact absurd t7 (by decide)
  obtain ⟨tg', q1, q2⟩ := hz.tag4
  refine wp_ev q1 (wp_ite (fun nb => ?_) fun nb => ?_)
  · -- no β-redex at the head
    refine wp_ite (fun t3 => ?_) fun t3 => ?_
    · have t3 := (tk (n := 3) (by decide)).1 t3
      cases v with
      | lit e1 _ _ _ => omega
      | @const kc ls e1 e2 k1 k2 k3 =>
        obtain ⟨c, b1, l1, l2, c27, cn, cl⟩ := hh.cst
        refine wp_ev l1 (wp_popS (wp_seqS (wp_call ((z.dec.natop ((z.le_dec (k := 0) (Z := NoW)).wc hzw) c27).imp (fun ro s4 ⟨⟨m1, m2⟩, no⟩ => wp_ite (fun ro0 => wp_pure ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ q => wp_throw q))))
        have no := no ro0
        obtain ⟨u, zu⟩ : ∃ u : Kx V G g0 s4, ∀ k, z.Le k NoW u := ⟨z.still m1 m2, fun k => z.le_still m1 m2⟩
        have xu : x.Le x.top NoW u := xz.trans (zu _) xz.top
        have hu := (zu 0).den hh
        have hu' := (zu 0).den hz
        have nmE : u.Q.fs.atoms.name c = z.Q.fs.atoms.name kc := by rw [(zu 0).q.name]; exact cn
        have no : ¬ NatOp (z.Q.fs.atoms.name kc) := cn ▸ no
        obtain ⟨w, w1, w2, -⟩ := (u.via (Z := NoW) (L := []) fun _ h => nomatch h).row (c := c) c27
        rw [nmE] at w2
        show wp _ _ _ _
        refine wp_ev (a := w) w1 (wp_ev w2 (wp_ite (fun kd => ?_) fun kd => ?_))
        · -- a definition
          obtain ⟨cv, vl, hint, hfd⟩ : ∃ cv vl hint, G.env.find? (z.Q.fs.atoms.name kc) = some (.defnInfo cv vl hint) := by
            have kd := nw_inj (Nat.lt_trans (kindOf_lt _) (by decide)) (show 2 < 2 ^ 32 by decide) kd
            cases h : G.env.find? (z.Q.fs.atoms.name kc) with
            | none => rw [h] at kd; exact absurd kd (by simp [kindOf])
            | some ci => rw [h] at kd; cases ci <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd kd (by simp [kindOf])
          obtain ⟨c', b2, l1', l2', c27', cn', cl'⟩ := hu.cst
          obtain ⟨n1, n2⟩ := u.lsLen cl'
          obtain ⟨w', nv, q, r1, r2, r3, r4, r5, r6, r7⟩ := u.defn c27 (by rw [nmE]; exact hfd)
          refine wp_ev l2' (wp_ev n1 (wp_ev r1 (wp_ev r6 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hle => ?_))))
          have hle := nw_inj n2 r7 (Classical.byContradiction hle)
          refine u.getArgs hu' fun s5 u1 p n g1 hn hl hp hb => ?_
          have xu1 : x.Le x.top NoW u1 := xu.trans g1 xu.top
          obtain ⟨w'', nv, q, r1, r2, r3, r4, r5, r6, r7⟩ := u1.defn (hint := hint) (cv := cv) (v := vl) c27 (by rw [g1.q.name, nmE]; exact hfd)
          obtain ⟨_, b3, -, l2', -, -, cl'⟩ := (g1.den hu).cst
          refine wp_ev r1 (wp_ev r2 (wp_ev r1 (wp_ev r4 (wp_ev l2' ?_))))
          show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108, 118]) [nv, q, b3]) _ _) _ _ _
          rw [Fd_xo_instlv G.hctx]
          subst hn
          refine u1.call (u1.dec.instlvZ ((u1.le_dec (k := 0) (Z := NoW)).den r3) ((u1.le_dec (k := 0) (Z := NoW)).nms r5) cl' hle) fun w s6 u2 g3 g4 => wp_popS ?_
          have cv0 : vl.looseBVarsBounded 0 = true := ((wf.consts _ (Env.find?_mem hfd)).2.2.2.2.1 cv vl hint rfl).2.2.2
          exact app u2 (xu1.trans g3 xu1.top) g4 (g3.ts hp (Nat.le_refl _)) (by omega) fun s7 u3 w3 j1 j2 => wp_pure (tl u3 w3 _ (k + 1) j1 j2 (clos_apps (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact cv0) clA) (by omega) fun env' he => (hR' env' he).delta (he.1 _ _ hfd) no hle)
        · refine wp_ev (a := w) w1 (wp_ev w2 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun kr => wp_pure (fin ⟨no, fun cv mI rP isK rules q => kr (by rw [q]; rfl)⟩ (fun cv v r q => kd (by rw [q]; rfl)) u xu hu')))
      | _ => exact absurd t3 (by decide)
    · refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun t12 => wp_pure ?_
      have t3 : tg ≠ 3 := fun q => t3 (by rw [q]; rfl)
      have t7 : tg ≠ 7 := fun q => t7 (by rw [q]; rfl)
      have t12 : tg ≠ 12 := fun q => t12 (by rw [q]; rfl)
      cases v with
      | bvar e1 k1 => exact absurd clH (by simp [Expr.looseBVarsBounded])
      | const => exact absurd rfl t3
      | letE => exact absurd rfl t7
      | proj => exact absurd rfl t12
      | app =>
        have : ∀ e : Expr, ∀ f a, e.getAppFn ≠ .app f a := fun e => by induction e <;> simp_all [Expr.getAppFn]
        exact absurd hf (this E' _ _)
      | lam o1 o2 d1 d2 =>
        have hna : nw tg' ≠ 4 := fun q => absurd nb (by rw [q]; decide)
        have h0 : E'.getAppArgs = [] := by
          cases E' <;> first | rfl | exact absurd (q2.2 ⟨_, _, rfl⟩) hna
        rw [h0] at hR' hspine
        exact ⟨z, xz, E', hz, hcl', fun env' he d => by rw [← hspine]; exact (hR' env' he).lam (by omega) d⟩
      | _ => exact fin trivial trivial z xz hz
  · have t5 : tg = 5 := (tk (n := 5) (by decide)).1 (Classical.byContradiction fun q => nb (by rw [ite_eq_right (show ¬ nw tg = 5 from q)]; exact BitVec.zero_and))
    have t4 : nw tg' = 4 := Classical.byContradiction fun q => nb (by rw [ite_eq_right q]; exact BitVec.and_zero)
    obtain ⟨f0, a0, he⟩ := q2.1 t4
    obtain ⟨y0, ys, hA⟩ : ∃ y0 ys, E'.getAppArgs = y0 :: ys := by
      cases h : E'.getAppArgs with
      | nil => rw [he, Expr.getAppArgs] at h; simp at h
      | cons y ys => exact ⟨y, ys, rfl⟩
    cases v with
    | lit e1 _ _ _ => omega
    | @lam F B o1 o2 d1 d2 =>
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at clH
      refine z.getArgs hz fun s4 u p n hu hn hl hp hb => ?_
      have xu : x.Le x.top NoW u := xz.trans hu xz.top
      rw [hA] at hn hp hR' clA
      have hn : n = ys.length + 1 := hn
      obtain ⟨_, a2, -, l2, -, -, -, d2⟩ := (hu.den hh).two (.inr (.inl rfl))
      obtain ⟨w0, v1, v2⟩ := hp.ld (j := 0) (Nat.succ_pos _)
      rw [show p + nw 0 <<< (2 : Nat) = p from by unfold nw; simp] at v1
      refine wp_ev l2 (wp_ev v1 ?_)
      show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 49]) [a2, w0]) _ _) _ _ _
      rw [Fd_xo_inst1 G.hctx]
      subst hn
      have cy : y0.looseBVarsBounded 0 = true := clA _ (.head _)
      refine u.call (u.dec.inst1 ((u.le_dec (k := 0) (Z := NoW)).den d2) ((u.le_dec (k := 0) (Z := NoW)).den v2)) fun w s5 u' g1 g2 => wp_popS ?_
      have g2 : u'.D w (B.instantiateLift [y0]) := g2
      rw [NM.Blk.instLift_one cy] at g2
      have ht : u.Ts (p + 4) ys := hp.tl (by omega) (by have := hb.2.2; have := u.th; omega)
      show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 97, 112, 112, 115]) [w, p + 4, nw (ys.length + 1) - 1]) _ _) _ _ _
      rw [show nw (ys.length + 1) - 1 = nw ys.length by rw [← nwA]; exact BitVec.add_sub_cancel _ _]
      exact app u' (xu.trans g1 xu.top) g2 (g1.ts ht (Nat.le_refl _)) (by omega) fun s6 u2 w3 j1 j2 => wp_pure (tl u2 w3 _ k j1 j2 (clos_apps (Expr.looseBVarsBounded_instantiate1_gen cy clH.2) fun a ha => clA a (.tail _ ha)) (by omega) fun env' he => (hR' env' he).beta)
    | _ => exact absurd t5 (by decide)
end
end ConPanqueque.Lift.Front
