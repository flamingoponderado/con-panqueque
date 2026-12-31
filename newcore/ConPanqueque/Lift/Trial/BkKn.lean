import ConPanqueque.Lift.Trial.BkKm
import ConPanqueque.Lift.Trial.BkFt
import ConPanqueque.Lift.Trial.BkFs
import ConLeche.Verify.Inductives.TyLane

/-!
# Trial: the shape of a generated recursor type

A minor premise ends in a motive applied to the constructor (`CapP`), a motive's type in a sort; opening and closing binders keep both.  **`tyLane_of`**: the rows `TyLane` of a generated type from one fact per minor premise (`LnD`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- **A property that no substitution touches.** -/
structure Sbs (P : Expr → Prop) : Prop where
  inst : ∀ {e}, P e → ∀ v k, P (e.instantiate1 v k)
  abs : ∀ {e}, P e → ∀ i m c, P (e.abstractRange i m c)

/-- `P` holds behind `n` binders. -/
def TlP (P : Expr → Prop) : Nat → Expr → Prop
  | 0, e => P e
  | n + 1, e => ∃ t b, e = .forallE t b ∧ TlP P n b

/-- `Q` holds of the domain of the binder `k`. -/
def DomP (Q : Expr → Prop) : Nat → Expr → Prop
  | 0, e => ∃ t b, e = .forallE t b ∧ Q t
  | k + 1, e => ∃ t b, e = .forallE t b ∧ DomP Q k b

theorem TlP.sbs {P : Expr → Prop} (h : Sbs P) : ∀ n, Sbs (TlP P n)
  | 0 => h
  | n + 1 => ⟨fun ⟨t, b, e, q⟩ v k => ⟨t.instantiate1 v k, b.instantiate1 v (k + 1), by rw [e]; rfl, (TlP.sbs h n).inst q v _⟩,
      fun ⟨t, b, e, q⟩ i m c => ⟨t.abstractRange i m c, b.abstractRange i m (c + 1), by rw [e]; rfl, (TlP.sbs h n).abs q _ _ _⟩⟩

theorem DomP.sbs {Q : Expr → Prop} (h : Sbs Q) : ∀ n, Sbs (DomP Q n)
  | 0 => ⟨fun ⟨t, b, e, q⟩ v k => ⟨t.instantiate1 v k, b.instantiate1 v (k + 1), by rw [e]; rfl, h.inst q _ _⟩,
      fun ⟨t, b, e, q⟩ i m c => ⟨t.abstractRange i m c, b.abstractRange i m (c + 1), by rw [e]; rfl, h.abs q _ _ _⟩⟩
  | n + 1 => ⟨fun ⟨t, b, e, q⟩ v k => ⟨t.instantiate1 v k, b.instantiate1 v (k + 1), by rw [e]; rfl, (DomP.sbs h n).inst q v _⟩,
      fun ⟨t, b, e, q⟩ i m c => ⟨t.abstractRange i m c, b.abstractRange i m (c + 1), by rw [e]; rfl, (DomP.sbs h n).abs q _ _ _⟩⟩

theorem TlP.close {P : Expr → Prop} (h : Sbs P) (i : Nat) {body : Expr} (hb : P body) : ∀ (ds : List Expr) (m : Nat), TlP P ds.length (closeB .forallE i ds m body)
  | [], _m => h.abs hb _ _ _
  | _ :: ds, m => ⟨_, _, rfl, TlP.close h i hb ds (m + 1)⟩

theorem DomP.close {Q : Expr → Prop} (h : Sbs Q) (i : Nat) {body D : Expr} (hD : Q D) : ∀ (ds : List Expr) (m k : Nat), ds[k]? = some D → DomP Q k (closeB .forallE i ds m body)
  | [], _, _, e => nomatch e
  | d :: ds, m, 0, e => ⟨_, _, rfl, by obtain rfl := Option.some.inj e; exact h.abs hD _ _ _⟩
  | d :: ds, m, k + 1, e => ⟨_, _, rfl, DomP.close h i hD ds (m + 1) k (by simpa using e)⟩

theorem TlP.add {P : Expr → Prop} {a : Nat} : ∀ {n : Nat} {e : Expr}, TlP (TlP P a) n e → TlP P (n + a) e
  | 0, e, h => by rw [Nat.zero_add]; exact h
  | n + 1, e, ⟨t, b, q, h⟩ => by rw [show n + 1 + a = n + a + 1 by omega]; exact ⟨t, b, q, h.add⟩

theorem TlP.cnt {P : Expr → Prop} : ∀ {n : Nat} {e : Expr}, TlP P n e → n ≤ e.piBinders.1.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, _, ⟨t, b, rfl, h⟩ => by simp only [Expr.piBinders, List.length_cons]; exact Nat.succ_le_succ h.cnt

/-- **An opening that ends in no binder has opened them all.** -/
theorem TlP.opened {P : Expr → Prop} (hP : Sbs P) (hn : ∀ t b, ¬ P (.forallE t b)) : ∀ {n N d : Nat} {e r : Expr} {fvs : List Expr}, TlP P n e → openPisAtFvars N e d = some (fvs, r) → (∀ t b, r ≠ .forallE t b) → N = n ∧ P r
  | 0, 0, d, e, r, fvs, h, o, _ => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at o
    exact ⟨rfl, o.2 ▸ h⟩
  | n + 1, 0, d, e, r, fvs, ⟨t, b, q, _⟩, o, hr => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at o
    exact absurd (o.2.symm.trans q) (hr t b)
  | 0, N + 1, d, e, r, fvs, h, o, _ => by
    cases e with
    | forallE t b => exact absurd h (hn t b)
    | _ => simp [openPisAtFvars] at o
  | n + 1, N + 1, d, e, r, fvs, ⟨t, b, q, h⟩, o, hr => by
    subst q
    simp only [openPisAtFvars] at o
    split at o
    · next fvs' r' o' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at o
      obtain ⟨-, rfl⟩ := o
      obtain ⟨h1, h2⟩ := TlP.opened hP hn ((TlP.sbs hP n).inst h _ _) o' hr
      exact ⟨by rw [h1], h2⟩
    · exact nomatch o

theorem DomP.opened {Q : Expr → Prop} (hQ : Sbs Q) : ∀ {k N d : Nat} {e r : Expr} {fvs : List Expr}, DomP Q k e → openPisAtFvars N e d = some (fvs, r) → k < N → Q (fvs.getD k default).fvarTypeD
  | k, N + 1, d, e, r, fvs, h, o, hk => by
    cases e with
    | forallE t b =>
      simp only [openPisAtFvars] at o
      split at o
      · next fvs' r' o' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at o
        obtain ⟨rfl, -⟩ := o
        cases k with
        | zero => obtain ⟨t', b', q, h⟩ := h; obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q; exact h
        | succ k =>
          obtain ⟨t', b', q, h⟩ := h; obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q
          simpa using DomP.opened hQ ((DomP.sbs hQ k).inst h _ _) o' (Nat.lt_of_succ_lt_succ hk)
      · exact nomatch o
    | _ => simp [openPisAtFvars] at o

/-- Two openings at one place agree on the binders. -/
theorem openPis_doms : ∀ {n n' k d : Nat} {e r r' : Expr} {fvs fvs' : List Expr}, openPisAtFvars n e d = some (fvs, r) → openPisAtFvars n' e d = some (fvs', r') → k < n → k < n' → fvs.getD k default = fvs'.getD k default
  | n + 1, n' + 1, k, d, e, r, r', fvs, fvs', o, o', hk, hk' => by
    cases e with
    | forallE t b =>
      simp only [openPisAtFvars] at o o'
      split at o
      · next f1 r1 o1 =>
        split at o'
        · next f2 r2 o2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at o o'
          obtain ⟨rfl, -⟩ := o
          obtain ⟨rfl, -⟩ := o'
          cases k with
          | zero => rfl
          | succ k => simpa using openPis_doms o1 o2 (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk')
        · exact nomatch o'
      · exact nomatch o
    | _ => simp [openPisAtFvars] at o

/-! ### The two ends -/

/-- An application to a term with the constant `C` at its head. -/
def CapP (C : Name) (us : List Level) (e : Expr) : Prop := ∃ r a, e = .app r a ∧ a.getAppFn = .const C us

/-- A sort. -/
def SortP (e : Expr) : Prop := ∃ s, e = .sort s

theorem headC_inst {C : Name} {us : List Level} : ∀ {a : Expr}, a.getAppFn = .const C us → ∀ v k, (a.instantiate1 v k).getAppFn = .const C us
  | .const _ _, h, _, _ => h
  | .app f _, h, v, k => headC_inst (a := f) h v k
  | .bvar _, h, _, _ | .fvar _ _, h, _, _ | .sort _, h, _, _ | .lam _ _, h, _, _ | .forallE _ _, h, _, _ | .letE _ _ _, h, _, _ | .lit _, h, _, _ | .proj _ _ _, h, _, _ => nomatch h

theorem headC_abs {C : Name} {us : List Level} : ∀ {a : Expr}, a.getAppFn = .const C us → ∀ i m c, (a.abstractRange i m c).getAppFn = .const C us
  | .const _ _, h, _, _, _ => h
  | .app f _, h, i, m, c => headC_abs (a := f) h i m c
  | .bvar _, h, _, _, _ | .fvar _ _, h, _, _, _ | .sort _, h, _, _, _ | .lam _ _, h, _, _, _ | .forallE _ _, h, _, _, _ | .letE _ _ _, h, _, _, _ | .lit _, h, _, _, _ | .proj _ _ _, h, _, _, _ => nomatch h

theorem CapP.sbs (C : Name) (us : List Level) : Sbs (CapP C us) :=
  ⟨fun ⟨r, a, e, h⟩ v k => ⟨r.instantiate1 v k, a.instantiate1 v k, by rw [e]; rfl, headC_inst h v k⟩,
    fun ⟨r, a, e, h⟩ i m c => ⟨r.abstractRange i m c, a.abstractRange i m c, by rw [e]; rfl, headC_abs h i m c⟩⟩

theorem SortP.sbs : Sbs SortP := ⟨fun ⟨s, e⟩ _ _ => ⟨s, by rw [e]; rfl⟩, fun ⟨s, e⟩ _ _ _ => ⟨s, by rw [e]; rfl⟩⟩

/-! ### The rows -/

theorem spineRow_of {ops : CheckerOps CheckM} {env : Env} {d : Nat} : ∀ {ds bs : List Expr} {T : Expr}, checkSpineAt ops env d T (ds ++ bs) = .ok () → SpineRow ops env d T ds
  | [], _, _, _ => by unfold SpineRow; trivial
  | a :: ds, bs, T, h => by
    cases T with
    | forallE ty b =>
      simp only [List.cons_append, checkSpineAt] at h
      cases h1 : ops.hasType env d a ty with
      | error e => rw [h1] at h; exact nomatch h
      | ok v =>
        rw [h1] at h
        cases v with
        | false => exact nomatch h
        | true => exact ⟨.inl h1, spineRow_of h⟩
    | _ => simp [checkSpineAt, throw, throwThe, MonadExceptOf.throw] at h

/-- **The fact of one minor premise** `D`, of `n` binders: opened at `P`, the binders are types, and the constructor at the end is applied to arguments that fit its type. -/
def LnD (ops : CheckerOps CheckM) (env : Env) (P n : Nat) (D : Expr) : Prop :=
  ∀ ys r, openPisAtFvars n D P = some (ys, r) → (∀ i, i < n → DomOk ops env (P + i) (ys.getD i default).fvarTypeD) ∧
    ∀ r1 a C us, r = .app r1 a → a.getAppFn = .const C us → ∃ ci, env.find? C = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
      checkSpineAt ops env (P + n) (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) a.getAppArgs = .ok ()

/-- **The rows of a generated type.** -/
theorem tyLane_of {ops : CheckerOps CheckM} {env : Env} {nP n0 : Nat} {PB rest fvs0 : List Expr} {body o0 T : Expr} (hT : T = closeB .forallE 0 (PB ++ rest) 0 body) (h0 : openPisAtFvars n0 T 0 = some (fvs0, o0)) (hn : PB.length ≤ n0)
    (hs : ∀ k (hk : k < PB.length), nP ≤ k → (∃ n, TlP SortP n PB[k]) ∨ ∃ n C us, TlP (CapP C us) n PB[k] ∧ LnD ops env PB.length n (fvs0.getD k default).fvarTypeD) : TyLane ops env nP PB.length T := by
  have key : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) → ∀ k, k < n → nP ≤ k → k < PB.length → ∀ {N : Nat} {ys : List Expr} {r1 : Expr} {C : Name} {us : List Level} {as : List Expr},
      openPisAtFvars N (fvs.getD k default).fvarTypeD PB.length = some (ys, .app r1 (Expr.mkAppN (.const C us) as)) →
      (∀ i, i < N → DomOk ops env (PB.length + i) (ys.getD i default).fvarTypeD) ∧ ∃ ci, env.find? C = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
        checkSpineAt ops env (PB.length + N) (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) as = .ok () := by
    intro n fvs o hop k hk hnp hP N ys r1 C us as h2
    have ek : (PB ++ rest)[k]? = some PB[k] := by rw [List.getElem?_append_left hP]; exact List.getElem?_eq_getElem hP
    have nopi : ∀ t b, (Expr.app r1 (Expr.mkAppN (.const C us) as)) ≠ .forallE t b := fun _ _ h => nomatch h
    rcases hs k hP hnp with ⟨m, h⟩ | ⟨m, C', us', h, hL⟩
    · exfalso
      have hd := DomP.opened (TlP.sbs SortP.sbs m) (hT ▸ DomP.close (TlP.sbs SortP.sbs m) 0 h (PB ++ rest) 0 k ek) hop hk
      obtain ⟨-, s, e⟩ := TlP.opened SortP.sbs (fun _ _ ⟨_, e⟩ => nomatch e) hd h2 nopi
      exact nomatch e
    · have hd := DomP.opened (TlP.sbs (CapP.sbs C' us') m) (hT ▸ DomP.close (TlP.sbs (CapP.sbs C' us') m) 0 h (PB ++ rest) 0 k ek) hop hk
      obtain ⟨rfl, -⟩ := TlP.opened (CapP.sbs C' us') (fun _ _ ⟨_, _, e, _⟩ => nomatch e) hd h2 nopi
      rw [openPis_doms hop h0 hk (by omega)] at h2
      obtain ⟨q1, q2⟩ := hL _ _ h2
      refine ⟨q1, ?_⟩
      obtain ⟨ci, c1, c2, c3⟩ := q2 r1 _ C us rfl (by rw [Expr.getAppFn_mkAppN]; rfl)
      rw [Expr.getAppArgs_mkAppN] at c3
      exact ⟨ci, c1, c2, c3⟩
  refine ⟨fun hop k hk hnp hP N ys r1 C us as h2 i hi => (key hop k hk hnp hP h2).1 i hi, fun hop k hk hnp hP N ys r1 C us ds bs h2 => ?_⟩
  rw [← mkN_app] at h2
  obtain ⟨ci, c1, c2, c3⟩ := (key hop k hk hnp hP h2).2
  exact ⟨ci, c1, c2, fun _ => spineRow_of c3⟩

/-! ### The slots -/

variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level} {Y : Nat → ClassCtor} {sl : List ClassSlot} {Yc : Nat → ClassCtor}

theorem MinT.cap {j : Nat} {M : TargetMajor} {Z : ClassCtor} {d : Nat} {E : Expr} (h : MinT Ms js nP j M Z d E) : ∃ n, TlP (CapP Z.cv.name M.lvls) n E := by
  obtain ⟨fvs, R, ws, ihs, -, -, -, rfl⟩ := h
  refine ⟨_, TlP.close (CapP.sbs _ _) d ⟨_, _, rfl, ?_⟩ _ 0⟩
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN]; rfl

theorem SlE.motive {s d : Nat} {E : Expr} {k : ClassKey} (h : SlE Ms js ty nP el Y sl s d E) (hk : sl[s]? = some (.motive k)) : ∃ n, TlP SortP n E := by
  unfold SlE at h
  rw [hk] at h
  obtain ⟨ds, r, -, rfl⟩ := h
  exact ⟨_, (TlP.close (TlP.sbs SortP.sbs 1) d ⟨_, _, rfl, _, rfl⟩ _ 0).add⟩

theorem SlE.cap {s d c : Nat} {E : Expr} {K : Name} {ihs : List (Nat × Nat)} (h : SlE Ms js ty nP el Y sl s d E) (hk : sl[s]? = some (.minor c K ihs)) : ∃ n, TlP (CapP K (Ms.getD c default).lvls) n E := by
  unfold SlE at h
  rw [hk] at h
  obtain ⟨j, -, rfl, -, h⟩ := h
  exact h.cap

/-! ### The two functions -/

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_lane_slot (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 108, 97, 110, 101, 95, 115, 108, 111, 116]) [a, b] = Nm.l_ind_lane_slot C a b := by unfold Fd; rw [Nm.F_ind_lane_slot hctx]; rfl

/-- **The environment has the listed constructors** of the name `K`. -/
def LnEnv (env' : Env) (K : Name) (cs : List (ConstantVal × Nat)) : Prop :=
  ∀ c ∈ cs, c.1.name = K → ∃ ci : ConstantInfo, env'.find? K = some ci ∧ ci.toConstantVal.type = c.1.type ∧ ci.toConstantVal.levelParams = c.1.levelParams ∧ c.1.type.constsResolve env' = true

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The binders are types**, from the question about their sorts. -/
theorem sorts_rows {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d P n : Nat} {us : List Level} {D r : Expr} {ys : List Expr} (h : Asked env M Q T cx d 0 us (.sort .zero) (.sort .zero)) (hQ : QHasT Q T env')
    (hd : ∀ i, d ≤ i → cx i = none) (hc : ∀ t ∈ ys, CovX cx t) (o : openPisAtFvars n D P = some (ys, r)) (hr : D.constsResolve env' = true) (hb : D.looseBVarsBounded 0 = true) (s0 : Level) :
    ∀ i, i < n → DomOk (semOps V env M s0) env' (P + i) (ys.getD i default).fvarTypeD := by
  intro i hi
  obtain ⟨ds, rfl, hl⟩ := fvL_of o
  have hi' : i < (fvL ds).length := by rw [fvL_len]; omega
  have e : (fvL ds).getD i default = .fvar ds[i].1 ds[i].2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact fvL_get (by omega)
  have hm : Expr.fvar ds[i].1 ds[i].2 ∈ fvL ds := by rw [← fvL_get (by omega)]; exact List.getElem_mem hi'
  rw [e]
  have hx : cx ds[i].1 = some ds[i].2 := hc _ hm (ds[i].1, ds[i].2) (by rw [Expr.fvarLeaves]; exact List.mem_cons_self)
  obtain ⟨t', v, e1, e2, -⟩ := semSort_ok (s := s0) (h.dom hQ hd hx ((openPis_res o hr).1 _ hm).2 ((ConLeche.Verify.openPisAtFvars_bounded _ o hb).2 _ hm) (P + i))
  exact ⟨t', v, e1, e2⟩

variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_lane_slot`**: the fact of one minor premise. -/
theorem Kx.laneSlot (x : Kx V G g0 s) (Y : Gy G) (qb : QB x q T p lpp nlp Lp) {lo : Nat} (hS : x.SlT lo (s.mem 292057776448) sl) {hi0 n : Nat} (hM : x.MsT (s.mem 292057776472) hi0 n Ms js) {P : Nat} (hP : s.mem 292057776512 = nw P) (hPl : P < 2 ^ 28)
    {i : Nat} (hi : i < sl.length) {c : Nat} {K : Name} {ihs : List (Nat × Nat)} (hk : sl[i] = .minor c K ihs) (hc : c < Ms.length) (hlv : ∀ ct ∈ Ms[c].ctors, Ms[c].lvls.length = ct.1.levelParams.length)
    {dom : W} {D : Expr} (hd : x.D dom D) (hb : D.looseBVarsBounded 0 = true) {n0 : Nat} (hcap : TlP (CapP K Ms[c].lvls) n0 D) :
    wp (Nm.l_ind_lane_slot C (nw i) dom) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ ∀ env' ps s0, Stg q T G.env env' ps → LnEnv env' K Ms[c].ctors → D.constsResolve env' = true → LnD (semOps V G.env m.M s0) env' P n0 D) X s := by
  have hSo := hS.2.2.2.2 i hi
  rw [hk] at hSo
  obtain ⟨-, s4, ⟨kn, s8, s8'⟩, -⟩ := hSo
  have own : ld64 C s.mem 292057776448 = some (s.mem 292057776448) := x.dm _ _ (by decide)
  dsimp only [Nm.l_ind_lane_slot, Nm.s_ind_lane_slot]
  refine wp_ev own (wp_ev (a := nw c) (by exact s4) (wp_ev own (wp_ev (a := kn) (by exact s8) (wp_retS ?_))))
  refine x.callR (x.dec.piCount ((x.le_dec (k := 0) (Z := NoW)).den hd)) fun mm s1 u u1 ut um hmm => wp_popS ?_
  subst hmm
  have hml : D.piBinders.1.length < 2 ^ 32 := by have := x.pis_lt _ hd; omega
  generalize D.piBinders.1.length = m at hml ⊢
  refine wp_call ((u.dec.room1 (n := m) (by omega)).imp (fun ya s2 ⟨v, v1', a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have v1 : u.Le u.top NoW v := u.le_dec.trans v1' (Nat.le_refl _)
  have a1 : ya.toNat = u.top := a1
  clear v1'
  have u8 := u.t8
  have xv := (u1 x.top NoW).trans v1 (Nat.le_of_eq ut.symm)
  refine wp_ev (a := nw P) ((v.dm _ _ (by decide)).trans (congrArg some ((xv.ps _ (by unfold Pst; decide) id).trans hP))) (wp_popS ?_)
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((v.dec.openPisB hml (by omega) ((v.le_dec (k := 0) (Z := NoW)).den (xv.den hd)) (out := ya) ⟨a2.1, a2.2.1, by have := a2.2.2; show _ ≤ v.top; omega⟩ (k := u.top) (by omega)).imp (fun cc s3 ⟨z, z1', hz⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z1 : v.Le u.top NoW z := (v.le_dec (k := u.top)).trans z1' (Nat.le_refl _)
  clear z1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hne => ?_
  rcases hz with ⟨h0, -⟩ | ⟨-, ys, B, ho, hyl, z2, z3, -⟩
  · exact absurd h0 hne
  have xz : x.Le x.top NoW z := xv.trans (z1.mono (Nat.le_of_eq ut.symm) fun _ q => q) (Nat.le_refl _)
  refine wp_popS (wp_seqS ?_)
  -- the question about the binders
  refine wp.imp (Q := fun r s4 => r = SR.norm [cc, ya, nw m, kn, nw c, nw i, dom] ∧ ∃ (o : Kx V G g0 s4), z.Le z.top QsW o ∧ ∀ mo, o.P mo → z.P mo ∧ ∀ env' ps s0, Stg q T G.env env' ps → D.constsResolve env' = true → ∀ j, j < m → DomOk (semOps V G.env mo.M s0) env' (P + j) (ys.getD j default).fvarTypeD) ?_ ?_ fun _ _ _ q => q
  · refine wp_ite (fun e => wp_pure ⟨rfl, z, .refl _, fun mo hm => ⟨hm, fun _ _ _ _ _ j hj => ?_⟩⟩) fun _ => ?_
    · have := (nwZ hml).1 e; omega
    rw [Fd_q_sorts G.hctx, ← hyl]
    refine wp_call ((z.dec.qSorts Y ((qb.no xz (Nat.le_refl _)).no z.le_dec (Nat.le_refl _)) ((z.le_dec (k := z.top) (Z := NoW)).ts z3 (Nat.le_refl _)) (by omega)).imp (fun r s1 ⟨o, cx, d, us, o1, o2, o3, o4, o5, o6⟩ => wp_pure ⟨rfl, o, (z.le_dec (k := z.top)).trans o1 (Nat.le_refl _), fun mo hm => ⟨(o6 mo hm).1, fun env' ps s0 h1 h2 => ?_⟩⟩) fun _ _ _ q => wp_throw q)
    rw [hyl]
    exact sorts_rows (o6 mo hm).2 h1.has o3 o5 ho h2 hb s0
  rintro _ s4 ⟨rfl, o, o1, o2⟩
  have xo : x.Le x.top QsW o := xz.no.trans o1 xz.top
  obtain ⟨tg, g1, g2⟩ := (o1.den z2).tag4
  refine wp_ev g1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun h4 => ?_)
  obtain ⟨F, A, rfl⟩ := g2.1 (Classical.not_not.1 h4)
  obtain ⟨nF, nA, -, b2, -, -, -, b4⟩ := (o1.den z2).two (.inl rfl)
  obtain ⟨hmn, hcp⟩ := TlP.opened (CapP.sbs _ _) (fun _ _ ⟨_, _, e, _⟩ => nomatch e) hcap ho fun _ _ h => nomatch h
  have hA : A.getAppFn = .const K Ms[c].lvls := by
    obtain ⟨r, a, e, h⟩ := hcp
    obtain ⟨-, rfl⟩ := Expr.app.inj e; exact h
  have hBb := (ConLeche.Verify.openPisAtFvars_bounded _ ho hb).1
  have hAb : A.looseBVarsBounded 0 = true := by simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hBb; exact hBb.2
  refine wp_ev (a := nA) b2 (wp_popS ?_)
  refine o.callR (o.dec.nargs ((o.le_dec (k := 0) (Z := NoW)).den b4)) fun na s5 e e1 et em hna => wp_popS ?_
  subst hna
  have hal : A.getAppArgs.length < 2 ^ 32 := by have := o.args_lt _ b4; omega
  refine wp_call ((e.dec.room1 (n := A.getAppArgs.length) (by omega)).imp (fun ar s6 ⟨f, f1', c1, c2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have f1 : e.Le e.top NoW f := e.le_dec.trans f1' (Nat.le_refl _)
  have c1 : ar.toNat = e.top := c1
  clear f1'
  have e8 := e.t8
  have of := (e1 o.top NoW).trans f1 (Nat.le_of_eq et.symm)
  refine wp_call ((f.dec.args ((f.le_dec (k := 0) (Z := NoW)).den (of.den b4)) (p := ar) ⟨c2.1, c2.2.1, by have := c2.2.2; show _ ≤ f.top; omega⟩ (k := e.top) (by omega)).imp (fun _ s7 ⟨_, b, b1', _, b3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have ob : o.Le o.top NoW b := (of.trans (f.le_dec (k := o.top)) (Nat.le_refl _)).trans (b1'.mono (Nat.le_of_eq et.symm) fun _ q => q) (Nat.le_refl _)
  clear b1'
  have xb : x.Le x.top QsW b := xo.trans ob.no xo.top
  have nq : ∀ a : W, a.toNat < 292057776688 → ¬ QsW a := fun a h e => by unfold QsW at e; subst e; exact absurd h (by decide)
  have e472 : s7.mem 292057776472 = s.mem 292057776472 := xb.ps _ (by unfold Pst; decide) (nq _ (by decide))
  have hMb := xb.msT (Nat.le_refl _) hM
  rw [← e472] at hMb
  have r := hMb.2.2.2.2.2 c hc
  have r32 := ((hMb.wd (.refl (k := b.top) (Z := NoW) b) (Nat.le_refl _) hc).2 32 (by decide) (by decide)).2
  have own' : ld64 C s7.mem 292057776472 = some (s7.mem 292057776472) := b.dm _ _ (by decide)
  show wp _ _ _ _
  refine wp_ev own' (wp_ev (by exact r32) (wp_ev own' (wp_ev (a := nw Ms[c].ctors.length) (by exact r.nc.1) (wp_popS (wp_seqS ?_)))))
  have hnc := r.nc.2
  generalize hcd : s7.mem (msA (s7.mem 292057776472) c + 32) = cd at r
  have hcd' : cd = s7.mem (msA (s7.mem 292057776472) c + 32) := hcd.symm
  refine wp_while (fun vs s8 => ∃ (g : Kx V G g0 s8) (k : Nat), vs = [nw k, nw Ms[c].ctors.length, cd + nw k <<< (4 : Nat), ar, nw A.getAppArgs.length, nA, cc, ya, nw m, kn, nw c, nw i, dom] ∧ k ≤ Ms[c].ctors.length ∧ b.Le b.top NoW g) ?_
    ⟨b, 0, by rw [hcd', show ∀ a : W, a + nw 0 <<< (4 : Nat) = a from fun a => BitVec.add_zero a]; rfl, Nat.zero_le _, .refl _⟩
  rintro vs s8 ⟨g, k, rfl, hk', bg⟩
  refine ⟨_, rfl, fun z => wp_throw (G.hE _ _), fun z => ?_⟩
  have hlt : k < Ms[c].ctors.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
  have xg : x.Le x.top QsW g := xb.trans bg.no xb.top
  have gd : g.Le g.top NoW g.dec := g.le_dec
  have hct : Ms[c].ctors[k]? = some Ms[c].ctors[k] := List.getElem?_eq_getElem hlt
  obtain ⟨nn, tt, qq, d1, d2, d3, d4, -, -, d5, d6⟩ := (bg.trans gd bg.top).dsc (Nat.le_refl _) r.cd.2 r.cd.1.2.1 r.cd.1.2.2.1 r.cd.1.2.2.2 k _ hct
  rw [hcd] at d1 d3 d5
  refine wp_ev (a := nn) d1 (wp_seqS ?_)
  by_cases hnn : nn = kn
  · refine wp_ite (fun _ => ?_) fun q => absurd hnn q
    have hK : Ms[c].ctors[k].1.name = K := (g.dec.nm_iff d2 ((xg.trans gd.no xg.top).nm s8')).1 hnn
    have e472' : s8.mem 292057776472 = s7.mem 292057776472 := bg.ps _ (by unfold Pst; decide) id
    obtain ⟨lv, lv1, lv2⟩ := (hMb.2.2.2.2.2 c hc).lv
    have lv1' : ld32 C s8.mem (msA (s7.mem 292057776472) c + 4) = some lv := ((hMb.wd bg (Nat.le_refl _) hc).1 4 (by decide) (by decide)).trans lv1
    refine wp_ev (a := tt) d3 (wp_ev (a := qq) d5 (wp_ev (a := s7.mem 292057776472) ((g.dm _ _ (by decide)).trans (congrArg some e472')) (wp_ev (a := lv) (by exact lv1') ?_)))
    show wp (PM.call (Fd C Nm.prog _ [tt, qq, lv]) _ _) _ _ _
    rw [Fd_xo_instlv G.hctx]
    have hlen := hlv _ (List.getElem_mem hlt)
    refine g.dec.call (g.dec.dec.instlv (g.dec.le_dec.den (k := 0) (Z := NoW) d4) (g.dec.le_dec.nms (k := 0) (Z := NoW) d6) ((gd.trans g.dec.le_dec gd.top).lvs (bg.lvs lv2)) hlen) fun t s9 w w1 w2 => wp_popS ?_
    show wp (PM.call (Fd C Nm.prog _ [t, ar, nw A.getAppArgs.length]) _ _) _ _ _
    rw [Fd_ind_spine G.hctx]
    have gw : g.Le g.top NoW w := gd.trans w1 gd.top
    have bw : b.Le b.top NoW w := bg.trans gw bg.top
    have xw : x.Le x.top QsW w := xg.trans gw.no xg.top
    have wd := w.le_dec (k := w.top) (Z := NoW)
    refine wp_call ((w.dec.spine Y ((qb.qs xw).no wd (Nat.le_refl _)) (wd.den w2) (wd.ts (bw.ts b3 (Nat.le_refl _)) (Nat.le_refl _)) hal (looseBVarsBounded_getAppArgs hAb)).imp (fun _ s10 ⟨y, y1, y2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    refine ⟨y, xw.trans ((wd.no (Z := QsW)).trans y1 (Nat.le_refl _)) xw.top, fun mo hm => ?_⟩
    obtain ⟨p1, p2⟩ := y2 mo hm
    have pO := (ob.trans bw ob.top).p mo (wd.p mo p1)
    obtain ⟨p3, p4⟩ := o2 mo pO
    refine ⟨xz.p mo p3, fun env' ps s0 h1 h2 h3 => ?_⟩
    obtain ⟨ci, q1, q2, q3, q4⟩ := h2 _ (List.getElem_mem hlt) hK
    intro ys' r' ho'
    rw [← hmn, ho] at ho'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho')
    refine ⟨fun j hj => p4 env' ps s0 h1 h3 j (hmn ▸ hj), fun r1 a C' us' e1 e2 => ?_⟩
    obtain ⟨-, rfl⟩ := Expr.app.inj e1
    obtain ⟨rfl, rfl⟩ := Expr.const.inj (hA.symm.trans e2)
    refine ⟨ci, q1, by rw [q3]; exact hlen, ?_⟩
    rw [q2, q3]
    exact p2 env' ps s0 _ h1 (by rw [Expr.constsResolve_instantiateLevelParams]; exact q4)
  · refine wp_ite (fun q => absurd q hnn) fun _ => wp_pure ?_
    refine wp_pure ⟨g.dec, k + 1, ?_, hlt, bg.trans gd bg.top⟩
    have e1 : nw k + 1 = nw (k + 1) := by rw [← nwA]; rfl
    show [nw k + 1, _, cd + nw k <<< (4 : Nat) + 16, _, _, _, _, _, _, _, _, _, _] = _
    rw [e1, ← e1, BitVec.add_assoc, show (nw k <<< (4 : Nat) + 16 : W) = (nw k + 1) <<< (4 : Nat) by bv_omega]

/-- **The rows of a generated type**, of `P` binders before the major premise. -/
def LnTy (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (Ms : List TargetMajor) (sl : List ClassSlot) (nP P : Nat) (E : Expr) : Prop :=
  ∀ env' ps s0, Stg q T env env' ps → (∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) → E.constsResolve env' = true → TyLane (semOps V env M s0) env' nP P E

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_ty_lane`**: the rows of a generated type. -/
theorem Kx.tyLane (x : Kx V G g0 s) (Y : Gy G) (qb : QB x q T p lpp nlp Lp) {lo : Nat} (hS : x.SlT lo (s.mem 292057776448) sl) {hi0 n : Nat} (hM : x.MsT (s.mem 292057776472) hi0 n Ms js) {PB : List Expr} (hP : s.mem 292057776512 = nw PB.length) (hPl : PB.length < 2 ^ 28)
    (hnp : s.mem 292057776168 = nw nP) (hPB : PB.length = nP + sl.length) (hmin : ∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → c < Ms.length) (hlv : ∀ M ∈ Ms, ∀ ct ∈ M.ctors, M.lvls.length = ct.1.levelParams.length)
    (hE : ∀ i, i < sl.length → SlE Ms js ty nP el Yc sl i (nP + i) (PB.getD (nP + i) default))
    {c : Nat} (hc : c < Ms.length) {e : W} {E : Expr} (hd : x.D e E) (hb : E.looseBVarsBounded 0 = true) {rest : List Expr} (hrl : rest.length = Ms[c].nIdx + 1) {body : Expr} (hT : E = closeB .forallE 0 (PB ++ rest) 0 body) :
    wp (Nm.l_ind_ty_lane C (nw c) e) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ LnTy G.env m.M q T Ms sl nP PB.length E) X s := by
  have r := hM.2.2.2.2.2 c hc
  dsimp only [Nm.l_ind_ty_lane, Nm.s_ind_ty_lane]
  refine wp_ev (a := nw PB.length) ((x.dm _ _ (by decide)).trans (congrArg some hP)) (wp_ev (a := nw nP) ((x.dm _ _ (by decide)).trans (congrArg some hnp)) (wp_ev (x.dm _ _ (by decide)) (wp_ev (a := nw Ms[c].nIdx) (by exact r.ni.1) (wp_retS ?_))))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  rw [show nw PB.length + nw Ms[c].nIdx + 1 = nw (PB.length + Ms[c].nIdx + 1) by rw [nwA, e1]]
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = PB.length + Ms[c].nIdx + 1 := ⟨_, rfl⟩
  rw [← hn0]
  have hn0l : n0 < 2 ^ 32 := by
    have h1 := x.pis_lt _ hd
    have h2 : (PB ++ rest).length ≤ E.piBinders.1.length := TlP.cnt (hT ▸ TlP.close (P := fun _ => True) ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩ 0 trivial (PB ++ rest) 0)
    rw [List.length_append, hrl] at h2; omega
  refine wp_call ((x.dec.room1 (n := n0) hn0l).imp (fun fv s2 ⟨v, v1', a1, a2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xv : x.Le x.top NoW v := x.le_dec.trans v1' (Nat.le_refl _)
  have a1 : fv.toNat = x.top := a1
  clear v1'
  have x8 := x.t8
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((v.dec.openPisB hn0l (i := 0) (by decide) ((v.le_dec (k := 0) (Z := NoW)).den (xv.den hd)) (out := fv) ⟨a2.1, a2.2.1, by have := a2.2.2; show _ ≤ v.top; omega⟩ (k := x.top) (by omega)).imp (fun cc s3 ⟨z, z1', hz⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xz : x.Le x.top NoW z := xv.trans ((v.le_dec (k := x.top)).trans z1' (Nat.le_refl _)) (Nat.le_refl _)
  clear z1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hne => ?_
  rcases hz with ⟨h0, -⟩ | ⟨-, fvs, B, ho, hfl, -, z3, -⟩
  · exact absurd h0 hne
  refine wp_pure (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [fv, nw n0]) _ _) _ _ _
  rw [Fd_q_sorts G.hctx, ← hfl]
  refine wp_call ((z.dec.qSorts Y ((qb.no xz (Nat.le_refl _)).no z.le_dec (Nat.le_refl _)) ((z.le_dec (k := z.top) (Z := NoW)).ts z3 (Nat.le_refl _)) (by omega)).imp (fun r s4 ⟨o, _, _, _, o1, _, _, _, _, o6⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have zo : z.Le z.top QsW o := (z.le_dec (k := z.top)).trans o1 (Nat.le_refl _)
  have xo : x.Le x.top QsW o := xz.no.trans zo xz.top
  have oP : ∀ m, o.P m → x.P m := fun m hm => xz.p m (o6 m hm).1
  clear o1 o6
  have nq : ∀ a : W, a.toNat < 292057776688 → ¬ QsW a := fun a h e => by unfold QsW at e; subst e; exact absurd h (by decide)
  rw [hfl]
  show wp _ _ _ _
  have hP1 : PB.length ≤ n0 := by omega
  refine wp_popS (wp_seqS ?_)
  refine wp_while (fun vs s5 => ∃ (g : Kx V G g0 s5) (k : Nat), vs = [nw k, fv, nw n0, nw nP, nw PB.length, nw c, e] ∧ nP ≤ k ∧ k ≤ PB.length ∧ x.Le x.top QsW g ∧ o.Le o.top QsW g ∧ ∀ m, g.P m → x.P m ∧
      ∀ env' ps s0, Stg q T G.env env' ps → (∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) → E.constsResolve env' = true →
        ∀ j (hj : j < PB.length), nP ≤ j → j < k → (∃ n, TlP SortP n PB[j]) ∨ ∃ n C us, TlP (CapP C us) n PB[j] ∧ LnD (semOps V G.env m.M s0) env' PB.length n (fvs.getD j default).fvarTypeD) ?_
    ⟨o, nP, rfl, Nat.le_refl _, by omega, xo, .refl _, fun m hm => ⟨oP m hm, fun _ _ _ _ _ _ j _ h1 h2 => by omega⟩⟩
  rintro vs s5 ⟨g, k, rfl, hk1, hk2, xg, og, hg⟩
  refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
  · have hge : ¬ k < PB.length := fun h' => if1.1 h ((nw_ltI (by omega) (by omega)).2 h')
    refine wp_pure (show ∃ y : Kx V G g0 s5, x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ LnTy G.env m.M q T Ms sl nP PB.length E from ⟨g, xg, fun m hm => ⟨(hg m hm).1, fun env' ps s0 h1 h2 h3 => ?_⟩⟩)
    exact tyLane_of hT ho hP1 fun j hj h4 => (hg m hm).2 env' ps s0 h1 h2 h3 j hj h4 (by omega)
  have hlt : k < PB.length := Classical.byContradiction fun h' => h (if1.2 fun h2 => h' ((nw_ltI (by omega) (by omega)).1 h2))
  obtain ⟨i, rfl⟩ : ∃ i, k = nP + i := ⟨k - nP, by omega⟩
  have hi : i < sl.length := by omega
  have esub : nw (nP + i) - nw nP = nw i := by rw [nwS (by omega)]; exact congrArg nw (by omega)
  have gd : g.Le g.top NoW g.dec := g.le_dec
  have xgd : x.Le x.top QsW g.dec := xg.trans gd.no xg.top
  have e448 : s5.mem 292057776448 = s.mem 292057776448 := xg.ps _ (by unfold Pst; decide) (nq _ (by decide))
  have hSg : g.dec.SlT lo (s.mem 292057776448) sl := xgd.slT (Nat.le_refl _) hS
  have hSo := hSg.2.2.2.2 i hi
  have hEi := hE i hi
  have ePB : PB.getD (nP + i) default = PB[nP + i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [ePB] at hEi
  have esl : sl[i]? = some sl[i] := List.getElem?_eq_getElem hi
  -- the next slot
  have next : ∀ {s6 : St σ} (w : Kx V G g0 s6), g.Le g.top QsW w → (∀ m, w.P m → g.P m ∧ ∀ env' ps s0, Stg q T G.env env' ps → (∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) → E.constsResolve env' = true →
        (∃ n, TlP SortP n PB[nP + i]) ∨ ∃ n C us, TlP (CapP C us) n PB[nP + i] ∧ LnD (semOps V G.env m.M s0) env' PB.length n (fvs.getD (nP + i) default).fvarTypeD) →
      ∃ (g : Kx V G g0 s6) (k : Nat), [nw (nP + i) + 1, fv, nw n0, nw nP, nw PB.length, nw c, e] = [nw k, fv, nw n0, nw nP, nw PB.length, nw c, e] ∧ nP ≤ k ∧ k ≤ PB.length ∧ x.Le x.top QsW g ∧ o.Le o.top QsW g ∧ ∀ m, g.P m → x.P m ∧
        ∀ env' ps s0, Stg q T G.env env' ps → (∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) → E.constsResolve env' = true →
        ∀ j (hj : j < PB.length), nP ≤ j → j < k → (∃ n, TlP SortP n PB[j]) ∨ ∃ n C us, TlP (CapP C us) n PB[j] ∧ LnD (semOps V G.env m.M s0) env' PB.length n (fvs.getD j default).fvarTypeD :=
    fun w gw hw => ⟨w, nP + i + 1, by rw [e1], by omega, hlt, xg.trans gw xg.top, og.trans gw og.top, fun m hm => ⟨(hg m (hw m hm).1).1, fun env' ps s0 h1 h2 h3 j hj h4 h5 => by
      by_cases q : j = nP + i
      · subst q; exact (hw m hm).2 env' ps s0 h1 h2 h3
      · exact (hg m (hw m hm).1).2 env' ps s0 h1 h2 h3 j hj h4 (by omega)⟩⟩
  refine wp_ev (a := s.mem 292057776448) ((g.dm _ _ (by decide)).trans (congrArg some e448)) ?_
  show wp (PM.ev (fun x_1 => ld32 C x_1.mem (s.mem 292057776448 + (nw (nP + i) - nw nP) <<< (5 : Nat) + 0)) _) _ _ _
  rw [esub]
  cases hk : sl[i] with
  | motive k =>
    rw [hk] at hSo
    refine wp_ev (a := 0) (by exact hSo.1) (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q))
    exact wp_pure (next g.dec gd.no fun m hm => ⟨gd.p m hm, fun _ _ _ _ _ _ => .inl (hEi.motive (by rw [esl, hk]))⟩)
  | minor c' K ihs =>
    rw [hk] at hSo
    have hc' := hmin i c' K ihs (by rw [esl, hk])
    have eM : Ms.getD c' default = Ms[c'] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']; rfl
    refine wp_ev (a := 1) (by exact hSo.1) (wp_seqS (wp_ite (fun q => absurd q (by decide)) fun _ => ?_))
    have hkn : nP + i < fvs.length := by omega
    have zg : z.Le z.top QsW g.dec := (zo.trans og zo.top).trans gd.no (zo.trans og zo.top).top
    obtain ⟨w1, b1, b2⟩ := (zg.ts z3 (Nat.le_refl _)).ld hkn
    obtain ⟨ds, rfl, hdl⟩ := fvL_of ho
    have hkd : nP + i < ds.length := by omega
    have eD : (fvL ds).getD (nP + i) default = .fvar ds[nP + i].1 ds[nP + i].2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn]; exact fvL_get hkd
    rw [fvL_get hkd] at b2
    have hmem : Expr.fvar ds[nP + i].1 ds[nP + i].2 ∈ fvL ds := by rw [← fvL_get hkd]; exact List.getElem_mem hkn
    obtain ⟨w2, b3, b4⟩ := b2.fvT
    obtain ⟨n1, hcap⟩ := hEi.cap (by rw [esl, hk])
    rw [eM] at hcap
    have hdom : TlP (CapP K Ms[c'].lvls) n1 ds[nP + i].2 := by
      have := DomP.opened (TlP.sbs (CapP.sbs K Ms[c'].lvls) n1) (hT ▸ DomP.close (TlP.sbs (CapP.sbs K Ms[c'].lvls) n1) 0 hcap (PB ++ rest) 0 (nP + i) (by rw [List.getElem?_append_left hlt]; exact List.getElem?_eq_getElem hlt)) ho (by omega)
      rw [eD] at this; exact this
    refine wp_ev (a := w1) (by exact b1) (wp_ev (a := w2) (by exact b3) ?_)
    show wp (PM.call (Fd C Nm.prog _ [nw (nP + i) - nw nP, w2]) _ _) _ _ _
    rw [esub, Fd_ind_lane_slot G.hctx]
    have cel : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776688 → s5.mem q = s.mem q := fun q hq => xg.ps _ (by unfold Pst; omega) (nq _ hq.2)
    have xgdd := xgd.trans g.dec.le_dec.no xgd.top
    refine wp_call ((g.dec.dec.laneSlot Y (qb.qs xgdd) (lo := lo) (by show Kx.SlT _ _ (s5.mem _) _; rw [cel _ (by decide)]; exact xgdd.slT (Nat.le_refl _) hS) (hi0 := hi0) (n := n) (by show Kx.MsT _ (s5.mem _) _ _ _ _; rw [cel _ (by decide)]; exact xgdd.msT (Nat.le_refl _) hM)
      (P := PB.length) ((cel _ (by decide)).trans hP) hPl hi hk hc' (hlv _ (List.getElem_mem hc')) (g.dec.le_dec.den (k := 0) (Z := NoW) b4) ((ConLeche.Verify.openPisAtFvars_bounded _ ho hb).2 _ hmem) hdom).imp (fun _ s6 ⟨w, w3, w4⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
    refine next w ((gd.trans g.dec.le_dec gd.top).no.trans w3 (gd.trans g.dec.le_dec gd.top).top) fun m hm => ⟨(gd.trans g.dec.le_dec gd.top).p m (w4 m hm).1, fun env' ps s0 h1 h2 h3 => .inr ⟨n1, K, Ms[c'].lvls, hcap, ?_⟩⟩
    rw [eD]
    exact (w4 m hm).2 env' ps s0 h1 (eM ▸ h2 i c' K ihs (by rw [esl, hk])) ((openPis_res ho h3).1 _ hmem).2

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.tyLane_of
#print axioms ConPanqueque.Lift.Front.SlE.cap
#print axioms ConPanqueque.Lift.Front.Kx.laneSlot
#print axioms ConPanqueque.Lift.Front.Kx.tyLane
