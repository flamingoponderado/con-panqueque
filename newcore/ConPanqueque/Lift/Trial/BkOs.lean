import ConPanqueque.Lift.Trial.BkCh
import ConPanqueque.Lift.Trial.BkFs

/-!
# Trial: the sorts of the walked fields

**`Kx.outSorts`** (`nest_out_sorts` = `nestFrameSorts`): the fields of the walked telescopes have sorts at most the block's.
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

/-- The type of a variable of a question is in the environment, and closed. -/
theorem Asked.sty {V : Type _} [ConLeche.SetTheory V] {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d mode : Nat} {us : List Level} {a b : Expr} (h : Asked env M Q T cx d mode us a b) (hQ : QIn Q env env' none)
    (hd : ∀ i, d ≤ i → cx i = none) {i : Nat} {U : Expr} (hi : cx i = some U) : U.constsResolve env' = true ∧ U.looseBVarsBounded 0 = true := by
  have hid : i < d := Nat.lt_of_not_le fun q => by rw [hd i q] at hi; exact nomatch hi
  have e : domQ Q.nq T cx (Q.nq + i) = U := by
    unfold domQ
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hi]; rfl
  have h1 := (h.sco hQ).1 (Q.nq + i) (by omega)
  obtain ⟨rs, ra, rb, g1, g2, -⟩ := h
  have h2 := g1.cl (Q.nq + i) (by omega)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- **The test as `checkStructFieldSortsI`**, for variables whose types the question covers. -/
theorem FsR.runQ {V : Type _} [ConLeche.SetTheory V] {env env' : Env} {M : Name → List Nat → V} {q : QCtx} {T : Nat → Expr} {isp lg : Bool} {s0 : Level} {ts is : List Expr} (h : FsR env M q T isp lg s0 ts is) {ps : List Name} (hq : Stg q T env env' ps) {nP : Nat}
    (hv : ∀ j (hj : j < ts.length), ∃ U, ts[j] = .fvar (nP + j) U) : checkStructFieldSortsI (semOps V env M s0) env' isp lg s0 nP ts is ts.length = .ok () := by
  by_cases h0 : ts = []
  · subst h0; rfl
  have key : ∀ t ∈ ts, t.fvarTypeD.constsResolve env' = true ∧ t.fvarTypeD.looseBVarsBounded 0 = true := by
    obtain ⟨cx, d, us, h1, h2, h3, h4⟩ := h h0
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨U, e⟩ := hv j hj
    have hc : cx (nP + j) = some U := h3 _ ht (nP + j, U) (by rw [e, Expr.fvarLeaves]; exact List.mem_cons_self)
    rw [e]
    exact Asked.sty h1 (hq.qin none fun _ e => nomatch e) h2 hc
  exact h.run hq.has hv (fun t ht => (key t ht).1) fun t ht => (key t ht).2

theorem nestFrameSorts_ok {ops : CheckerOps CheckM} {env : Env} {sort : Level} {hi : Nat} : ∀ {cs : List (ConstantVal × Nat)} {os : List (List NestFieldKind × Expr)}, (∀ (k : Nat) c o, cs[k]? = some c → os[k]? = some o → ∃ fvs B, openPisAtFvars c.2 o.2 hi = some (fvs, B) ∧ checkStructFieldSortsI ops env false false sort hi fvs [] c.2 = .ok ()) →
    nestFrameSorts ops env sort hi cs os = .ok ()
  | [], _, _ => by unfold nestFrameSorts; rfl
  | _ :: _, [], _ => by unfold nestFrameSorts; rfl
  | c :: cs, o :: os, h => by
    obtain ⟨fvs, B, h1, h2⟩ := h 0 c o rfl rfl
    have ih := nestFrameSorts_ok (cs := cs) (os := os) fun k c' o' a b => h (k + 1) c' o' a b
    unfold nestFrameSorts
    simp only [h1, h2, ih, unwrapOr, bind, Except.bind, pure, Except.pure]

theorem FldR.len {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {base : Nat} : ∀ {vs : List Expr} {j : Nat} {st st1 : NestState} {ks : List NestFieldKind} {nds : List Expr}, FldR rec prog base vs j st ks nds st1 → ks.length = vs.length ∧ nds.length = vs.length
  | [], _, _, _, _, _, ⟨h1, h2, _⟩ => by subst h1 h2; exact ⟨rfl, rfl⟩
  | _ :: _, _, _, _, _, _, ⟨_, _, _, _, _, h1, h2, _, h4⟩ => by subst h1 h2; exact ⟨congrArg (· + 1) (FldR.len h4).1, congrArg (· + 1) (FldR.len h4).2⟩

theorem CtsR.len {ctx : NestCtx} {ops : CheckerOps CheckM} {env : Env} {rec : Expr → List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr} {names : List Name} {holes : List Expr} :
    ∀ {cs : List (ConstantVal × Nat)} {st st' : NestState} {os : List (List NestFieldKind × Expr)}, CtsR ctx ops env rec prog hi us ds names holes cs st os st' → os.length = cs.length ∧ ∀ (k : Nat) c o, cs[k]? = some c → os[k]? = some o → o.1.length = c.2
  | [], _, _, _, ⟨h1, _⟩ => by subst h1; exact ⟨rfl, fun _ _ _ q => nomatch q⟩
  | c :: cs, _, _, _, ⟨ks, cl, st1, os', h1, h2, h3⟩ => by
    subst h1
    obtain ⟨i1, i2⟩ := CtsR.len h3
    refine ⟨congrArg (· + 1) i1, fun k c' o a b => ?_⟩
    cases k with
    | zero =>
      obtain rfl := Option.some.inj a
      obtain rfl := Option.some.inj b
      obtain ⟨-, _, _, _, vs, _, _, _, -, -, -, q4, q5, -⟩ := h2
      exact (FldR.len q5).1.trans (ConLeche.Model.openPisAtFvars_vars _ q4).1
    | succ k => exact i2 k c' o a b

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 s1 : St σ}

/-- `fe_within` only reads. -/
theorem Kx.within (x : Kx V G g0 s) {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} (h : QB x q T p lpp nlp Lp) {N : W} {t : Expr} (hd : x.D N t) : wp (Nm.l_fe_within C N lpp nlp) (x.Rd fun r => r ≠ 0 → t.allLevelParamsDefined (nms x.Q.fs.atoms Lp) = true) X s := by
  obtain ⟨_, _, _, _, _, _, q⟩ := x.Q.inv.nd
  exact (within_wp (q.all.par q.pv.sets) hd h.lp.arr.ids h.lp.arr.len).imp (fun r s' ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩) fun _ _ _ q => q

/-- **The sorts of the fields** of the walked telescopes. -/
def OsR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (isp : Bool) (s0 : Level) (hi : Nat) (os : List (List NestFieldKind × Expr)) : Prop :=
  ∀ o ∈ os, ∃ fvs B, openPisAtFvars o.1.length o.2 hi = some (fvs, B) ∧ FsR env M q T isp false s0 fvs []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`nest_out_sorts`**. -/
theorem Kx.outSorts (x : Kx V G g0 s) (Y : Gy G) {q : QCtx} {T : Nat → Expr} {p : W} {Lp : List W} (h : QB x q T p (s.mem 292057776192) (s.mem 292057776200) Lp) {iw : W} {isp : Bool} (hisp : iw = 0 ↔ isp = false) {u0 : Level} (hs : x.Lv (s.mem 292057776224) u0) {ou : W} {lo hi : Nat} {os : List (List NestFieldKind × Expr)}
    (ho : x.OsA ou lo os) (hol : os.length < 2 ^ 28) (ho8 : ou.toNat % 8 = 0) (ho1 : 283467841536 ≤ ou.toNat) (ho2 : ou.toNat + 16 * os.length ≤ x.top) (hhi : hi < 2 ^ 32) :
    wp (Nm.l_nest_out_sorts C ou (nw os.length) (nw hi) iw) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ (∀ o ∈ os, o.2.allLevelParamsDefined (nms x.Q.fs.atoms Lp) = true) ∧ ∀ m, y.P m → x.P m ∧ OsR G.env m.M q T isp u0 hi os) X s := by
  dsimp only [Nm.l_nest_out_sorts, Nm.s_nest_out_sorts]
  have hxh := x.th
  have qa : ¬ QsW (292057776192 : W) := by unfold QsW; decide
  have qb : ¬ QsW (292057776200 : W) := by unfold QsW; decide
  have qc : ¬ QsW (292057776224 : W) := by unfold QsW; decide
  refine wp_retS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 2) (n := os.length) (by omega) (fun i vs s5 => i ≤ os.length ∧ ∃ (y : Kx V G g0 s5), vs = [nw i, ou, nw os.length, nw hi, iw] ∧ x.Le x.top QsW y ∧ (∀ o ∈ os.take i, o.2.allLevelParamsDefined (nms x.Q.fs.atoms Lp) = true) ∧ ∀ m, y.P m → x.P m ∧ OsR G.env m.M q T isp u0 hi (os.take i))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, (fun o q => nomatch q), fun m hm => ⟨hm, fun o q => nomatch q⟩⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, xy, yl, y1⟩
    have xd : x.Le x.top QsW y.dec := xy.trans (y.le_dec) xy.top
    obtain ⟨kp, c, o1, o2, o3, o4, o5, -⟩ := (ho.le xd (Nat.le_refl _) (by omega) (by omega) (by omega)) i hi'
    have hB := h.qs xd
    have e1 : s5.dec.mem 292057776192 = s.mem 292057776192 := xd.ps _ (by unfold Pst; decide) qa
    have e2 : s5.dec.mem 292057776200 = s.mem 292057776200 := xd.ps _ (by unfold Pst; decide) qb
    have e3 : s5.dec.mem 292057776224 = s.mem 292057776224 := xd.ps _ (by unfold Pst; decide) qc
    have dm : ∀ a : W, 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s5.dec.mem a = some (s5.dec.mem a) := fun a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
    have hkl := o5.1.2.2; have hkm := o5.1.2.1; have hyh := y.dec.th
    refine wp_ev o3 (wp_ev o2 (wp_ev ((dm _ (by decide)).trans (congrArg some e1)) (wp_ev ((dm _ (by decide)).trans (congrArg some e2)) (wp_popS ?_))))
    refine y.dec.callR (y.dec.dec.within (hB.no (y.dec.le_dec (k := y.dec.top)) (Nat.le_refl _)) ((y.dec.le_dec (k := 0) (Z := NoW)).den o4)) fun w s6 a a1 a2 _ hwl => ?_
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hw0 => wp_popS ?_
    have hv8 := a.t8
    have da : y.dec.Le y.dec.top NoW a := a1 _ _
    show wp (PM.call (Nm.l_xalloc C ((nw os[i].1.length + 1) <<< (2 : Nat))) _ _) _ _ _
    refine wp_call ((a.dec.room1 (n := os[i].1.length) (by omega)).imp (fun fv s7 ⟨b, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)
    have b2 : fv.toNat = a.top := b2
    have ab : a.Le a.top NoW b := a.le_dec.trans b1 (Nat.le_refl _)
    have db := da.trans ab da.top
    have xb : x.Le x.top QsW b := xd.trans (db.mono (Nat.le_refl _) fun _ q => q.elim) xd.top
    obtain ⟨kp', c', -, p2, -, p4, -⟩ := (ho.le xb (Nat.le_refl _) (by omega) (by omega) (by omega)) i hi'
    refine wp_ev p2 (wp_popS ?_)
    show wp (PM.call (Fd C Nm.prog _ [nw os[i].1.length, c', nw hi, fv]) _ _) _ _ _
    rw [Fd_ix_open_pis G.hctx]
    refine wp_call ((b.dec.openPis (n := os[i].1.length) (i := hi) (by omega) hhi ((b.le_dec (k := 0) (Z := NoW)).den p4) (out := fv) ⟨b3.1, b3.2.1, by have := b3.2.2; show _ ≤ b.top; omega⟩ (k := a.top) (by rw [b2]; omega)).imp (fun w2 s8 ⟨c, c1, c2⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
    obtain ⟨fvs, B, c3, c4, -, c5⟩ := (c2.resolve_left fun q => w0 q.1).2
    have ac : a.Le a.top NoW c := ab.trans (b.le_dec.trans c1 (Nat.le_refl _)) (Nat.le_refl _)
    have xc : x.Le x.top QsW c := xd.trans ((da.trans ac da.top).mono (Nat.le_refl _) fun _ q => q.elim) xd.top
    have e4 : s8.mem 292057776224 = s.mem 292057776224 := xc.ps _ (by unfold Pst; decide) qc
    refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some e4)) (wp_popS (wp_seqS ?_))
    show wp (PM.call (Fd C Nm.prog _ [iw, 0, s.mem 292057776224, fv, nw os[i].1.length, 0, 0]) _ _) _ _ _
    rw [Fd_fieldSorts G.hctx, ← c4]
    have cd := c.le_dec (k := c.top) (Z := NoW)
    have xcd := xc.trans (cd.mono (Nat.le_refl _) fun _ q => q.elim) xc.top
    have hxv := (ConLeche.Model.openPisAtFvars_vars _ c3).2
    refine wp_call ((c.dec.fieldSorts Y (h.qs xcd) (isp := isp) (lg := false) (is := []) (idx := 0) hisp (by decide) (xcd.lv hs) (cd.ts c5 (Nat.le_refl _)) (by omega) (fun t ht => ?_) Kx.Ts.nil (by decide)).imp
      (fun _ s9 ⟨f, f1, f2⟩ => wp_pure (wp_pure ⟨hi', f, ?_, xcd.trans f1 xcd.top, ?_, fun m hm => ?_⟩)) fun _ _ _ q => wp_throw q)
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
      exact ⟨_, hxv k t hk⟩
    · rw [c4]; exact congrArg (· :: _) (nw_succ i)
    · intro o ho
      rw [List.take_succ_eq_append_getElem hi'] at ho
      rcases List.mem_append.1 ho with q | q
      · exact yl o q
      · obtain rfl := List.mem_singleton.1 q
        have := hwl hw0
        unfold nms at this ⊢
        rwa [((y.dec.le_dec (k := 0) (Z := NoW)).q.name), xd.q.name] at this
    · obtain ⟨g1, g2⟩ := f2 m hm
      obtain ⟨g3, g4⟩ := y1 m ((y.le_dec (k := 0) (Z := NoW)).p m (da.p m (ac.p m g1)))
      refine ⟨g3, fun o ho => ?_⟩
      rw [List.take_succ_eq_append_getElem hi'] at ho
      rcases List.mem_append.1 ho with q | q
      · exact g4 o q
      · obtain rfl := List.mem_singleton.1 q
        exact ⟨fvs, B, c3, g2⟩
  · rintro vs s5 ⟨-, y, rfl, xy, yl, y1⟩
    rw [List.take_length] at y1 yl
    exact wp_pure ⟨y, xy, yl, y1⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FsR.runQ
#print axioms ConPanqueque.Lift.Front.CtsR.len
#print axioms ConPanqueque.Lift.Front.Kx.within
#print axioms ConPanqueque.Lift.Front.Kx.outSorts
