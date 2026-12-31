import ConPanqueque.Lift.Trial.CvLazy

/-!
# Trial: `cv_lazy`, its callees and the first half of a round

`LzM`: the functions of the model that `cv_lazy` calls.  `LzCtx`: their contracts.  `Out`: how a round ends.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM (rankGt)
open NM.L2 (VRec State K VOK rowD AtomOps LvlCmp LitOps lazyStep2 lazyRest2 natRule2 natClosed2 deltaPhase2 stuck2 headOk2 more2 orElse2 extMore2 extRule2 lamRule2 convPi2 extGate2 sortEq2 unfHead2 etaK natLit2 isZeroC succArg mkNatM vdOf headQ headArgs2 oneSided2 end2 projRule2)

variable {σ : Type}

/-- **What `cv_lazy` calls**, in the model. -/
structure LzM where
  Cv : Tr
  Cu : Bi
  Wh : Nat × Nat → Nat → K Nat
  Aa : Nat × Nat → Nat → List Nat → K Nat
  Lt : Nat × Nat → Nat → K (Option Nat)
  Wc : Nat × Nat → Nat → K Nat
  Wf : Nat × Nat → Nat → K Nat
  Um : Nat × Nat → Nat → K Nat
  Ap : Bi
  Os : Nat × Nat → Nat → Nat → K (Option Nat)
  Se : Bi
  Un : Tr
  Lz : Tr
  /-- `app_rule`, `cv_proj` and the last rules, from the knot -/
  At : Bi
  Pj : Nat × Nat → Nat → Nat → Nat → Nat → K Bool
  Fi : Tr
  /-- the field of a structure -/
  Pr : Nat × Nat → Nat → Nat → Nat → K (Option Nat)

namespace LzM
variable (M : LzM) (ops : AtomOps) (cmp : LvlCmp)
def Lam (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := lamRule2 ops k.1 (M.Cv k) (M.Cu k) (M.Wh k) (M.Aa k)
def Mr (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := more2 (extMore2 ops k.1 (M.Cv k) (M.Cu k) (M.Wh k) (M.Aa k)) (M.Se k) (M.Un k)
def Sk (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := stuck2 (headOk2 cmp (M.Pj k)) (M.Wf k) (M.Fi k) (M.Cv k)
/-- The last rules. -/
def Fa (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := end2 (M.Ap k) (M.Lam ops k) (M.Mr ops k)
def Uw (k : Nat × Nat) (v : Nat) : K Nat := M.Um k v >>= M.Wc k
def Dl (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := deltaPhase2 (M.Sk cmp k) (M.Os k) (M.Uw k) (M.Wh k) (M.At k) (M.Lz k)
noncomputable def Nr (k : Nat × Nat) : Nat → Nat → K (Option Bool) := natRule2 litOps (M.Cv k)
def Nc (k : Nat × Nat) : Nat → Nat → K (Option Nat) := natClosed2 (M.Lt k)
noncomputable def Re (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := lazyRest2 (M.Nr k) (M.Nc k) (M.Wc k) (M.Lz k) (M.Dl cmp k)
/-- One round. -/
noncomputable def Arm (k : Nat × Nat) : Nat → Nat → Option Nat → K Bool := lazyStep2 cmp (convPi2 ops k.1 (M.Cv k)) (M.Lam ops k) (M.Fi k) (M.Re cmp k)
/-- One round, behind the budget. -/
noncomputable def Tl (u v : Nat) (A : Option Nat) : Nat × Nat → K Bool := lzT cmp (fun k => convPi2 ops k.1 (M.Cv k)) (fun k => M.Lam ops k) (fun k => M.Re cmp k) u v A
end LzM

theorem or4_zero {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
    (((if P then 1 else 0) ||| if Q then (1 : W) else 0) ||| ((if R then 1 else 0) ||| if S then 1 else 0)) = 0 ↔ ¬ P ∧ ¬ Q ∧ ¬ R ∧ ¬ S := by
  by_cases a : P <;> by_cases b : Q <;> by_cases c : R <;> by_cases d : S <;> simp [a, b, c, d]

theorem or4_zero' {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
    ((((if P then 1 else 0) ||| if Q then (1 : W) else 0) ||| if R then 1 else 0) ||| if S then 1 else 0) = 0 ↔ ¬ P ∧ ¬ Q ∧ ¬ R ∧ ¬ S := by
  by_cases a : P <;> by_cases b : Q <;> by_cases c : R <;> by_cases d : S <;> simp [a, b, c, d]

theorem or2_zero {P Q : Prop} [Decidable P] [Decidable Q] : ((if P then 1 else 0) ||| if Q then (1 : W) else 0) = 0 ↔ ¬ P ∧ ¬ Q := by
  by_cases a : P <;> by_cases b : Q <;> simp [a, b]

theorem and2_zero {P Q : Prop} [Decidable P] [Decidable Q] : ((if P then 1 else 0) &&& if Q then (1 : W) else 0) = 0 ↔ ¬ (P ∧ Q) := by
  by_cases a : P <;> by_cases b : Q <;> simp [a, b]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty1 : Gh} {b : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State} {N : Nat} {cmp : LvlCmp} {M : LzM}

/-- A reduction. -/
def RedAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (f : MlS) (R : Nat × Nat → Nat → K Nat) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog f [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' I' => Runs (fun k => R k v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- **The contracts** of what `cv_lazy` calls. -/
structure LzCtx (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (cmp : LvlCmp) (M : LzM) (nn N : Nat) : Prop where
  env : EnvN (lvlSvc hctx hD hX slot S)
  cmpOK : cmp.OK
  leq : LeqIn C T
  cfg : CfgIn C T
  domB : Big.DomB C
  domS : Big.DomS C
  mj : MjRd (lvlSvc hctx hD hX slot S) T nn
  ct : CtIn hctx hD hX slot S Lp Rl T nn
  more : ∀ {g m φ I fs}, T.J g m φ I fs → CtMore Lp fs.ct
  cv : TriAt hctx hD hX slot S T nCv M.Cv nn N
  cu : BinAt hctx hD hX slot S T nCu M.Cu nn N
  lam : TriAt hctx hD hX slot S T nLam (M.Lam (lvlOps slot)) nn N
  pi : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs u → VOK fs v → (rowD fs u).kind = 6 → (rowD fs v).kind = 6 →
    wp (Fd C Nm.prog (nm [99, 118, 95, 112, 105]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => convPi2 (lvlOps slot) k.1 (M.Cv k) u v) fs r fs' ∧ x = bw r) s') X s
  wh : RedAt hctx hD hX slot S T (nm [119, 104, 110, 102]) M.Wh nn N
  whv : ∀ (fs : State) (v : Nat), (rowD fs v).kind = 6 → Runs (fun k => M.Wh k v) fs v fs
  wc : RedAt hctx hD hX slot S T nWc M.Wc nn N
  wf : RedAt hctx hD hX slot S T nWf M.Wf nn N
  lit : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog nLit [I.V v]) (OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs fun k => M.Lt k v) X s
  unf : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v → unfHead2 fs v ≠ none →
    wp (Fd C Nm.prog nUnf [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' I' => Runs (fun k => M.Um k v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s
  app : BinAt hctx hD hX slot S T nApp M.Ap nn N
  apn : ∀ (fs : State) (u v : Nat), ¬ ((rowD fs u).kind = 7 ∧ (rowD fs v).kind = 7 ∧ (argsD fs u).length = (argsD fs v).length) → Runs (fun k => M.Ap k u v) fs false fs
  one : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v u : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v → VOK fs u →
    wp (Fd C Nm.prog nOne [I.V v, I.V u]) (OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs fun k => M.Os k v u) X s
  hd : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs u → VOK fs v →
    wp (Fd C Nm.prog nHd [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => headOk2 cmp (M.Pj k) u v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s
  seta : BinAt hctx hD hX slot S T nSeta M.Se nn N
  unit : TriAt hctx hD hX slot S T nUnit M.Un nn N
  prj : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (sn j v : Nat), EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v → sn < 2 ^ 27 → j < 2 ^ 32 →
    wp (Nm.l_reduce_proj_core C (nw sn) (nw j) (I.V v)) (OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs fun k => M.Pr k sn j v) X s
  at_ : ∀ (fs : State) (u v : Nat) (r : Bool) (fs' : State), Runs (fun k => M.Ap k u v) fs r fs' → Runs (fun k => M.At k u v) fs r fs'
  fi : ∀ (fs : State) (u v : Nat) (A : Option Nat) (r : Bool) (fs' : State), Runs (fun k => M.Fa (lvlOps slot) k u v A) fs r fs' → Runs (fun k => M.Fi k u v A) fs r fs'
  lz : ∀ (fs : State) (u v : Nat) (A : Option Nat) (r : Bool) (fs' : State), Runs (fun k => M.Arm (lvlOps slot) cmp k u v A) fs r fs' → Runs (fun k => M.Lz k u v A) fs r fs'

/-- **How a round ends**, for a state with the pair `u`, `v`: with the verdict of `Re`; with another pair, whose verdict is that of `Re`; or stuck, `n` words above the five of the loop, whose first is the test for two rigid sides. -/
structure Out (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (cmp : LvlCmp) (M : LzM) (nn N : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (A : Option Nat) (wt : W) (Re : Nat × Nat → K Bool) (n : Nat) (Q : SR → St σ → Prop) : Prop where
  ret : ∀ s' r fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs Re fs r fs' → Q (.retv (bw r)) s'
  cont : ∀ s' u' v' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → VOK fs' u' → VOK fs' v' →
    (∀ r fs2, Runs (fun k => M.Lz k u' v' A) fs' r fs2 → Runs Re fs r fs2) → ∀ l : List W, l.getD n 1 = 0 → l.drop (n + 2) = [I'.V u', I'.V v', wt] → Q (.cont l) s' ∧ Q (.norm l) s'
  brk : ∀ s' u' v' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → VOK fs' u' → VOK fs' v' → u' ≠ v' →
    (∀ r fs2, Runs (fun k => M.Sk cmp k u' v' A) fs' r fs2 → Runs Re fs r fs2) → ∀ l : List W, l.getD n 1 = 0 → l.drop (n + 2) = [I'.V u', I'.V v', wt] → Q (.brk l) s'

variable {A : Option Nat} {wt : W} {Re Re1 : Nat × Nat → K Bool} {n : Nat} {Q : SR → St σ → Prop}

theorem Out.step (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re n Q) (st : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) (h : ∀ r fs2, Runs Re1 fs1 r fs2 → Runs Re fs r fs2) :
    Out hctx hD hX slot S T cmp M nn N ty1 b s1 I1 fs1 A wt Re1 n Q where
  ret s' r fs' I' ty' c st' hr := o.ret s' r fs' I' ty' c (st.trans st') (h r fs' hr)
  cont s' u' v' fs' I' ty' c st' hu hv hr := o.cont s' u' v' fs' I' ty' c (st.trans st') hu hv fun r fs2 q => h r fs2 (hr r fs2 q)
  brk s' u' v' fs' I' ty' c st' hu hv hne hr := o.brk s' u' v' fs' I' ty' c (st.trans st') hu hv hne fun r fs2 q => h r fs2 (hr r fs2 q)

theorem Out.same (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re n Q) (h : ∀ r fs2, Runs Re1 fs r fs2 → Runs Re fs r fs2) : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re1 n Q where
  ret s' r fs' I' ty' c st' hr := o.ret s' r fs' I' ty' c st' (h r fs' hr)
  cont s' u' v' fs' I' ty' c st' hu hv hr := o.cont s' u' v' fs' I' ty' c st' hu hv fun r fs2 q => h r fs2 (hr r fs2 q)
  brk s' u' v' fs' I' ty' c st' hu hv hne hr := o.brk s' u' v' fs' I' ty' c st' hu hv hne fun r fs2 q => h r fs2 (hr r fs2 q)

theorem getD_tail (l : List W) (n : Nat) : l.tail.getD n 1 = l.getD (n + 1) 1 := by cases l <;> simp

theorem Out.pop (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re n Q) : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re (n + 1) (popQ List.tail Q) where
  ret := o.ret
  cont s' u' v' fs' I' ty' c st' hu hv hr l hz hl := o.cont s' u' v' fs' I' ty' c st' hu hv hr l.tail (by rw [getD_tail]; exact hz) (by rw [List.drop_tail]; exact hl)
  brk s' u' v' fs' I' ty' c st' hu hv hne hr l hz hl := o.brk s' u' v' fs' I' ty' c st' hu hv hne hr l.tail (by rw [getD_tail]; exact hz) (by rw [List.drop_tail]; exact hl)

theorem Out.pop2 (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re n Q) : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re (n + 2) (popQ (fun vs => vs.tail.tail) Q) where
  ret := o.ret
  cont s' u' v' fs' I' ty' c st' hu hv hr l hz hl := o.cont s' u' v' fs' I' ty' c st' hu hv hr l.tail.tail (by rw [getD_tail, getD_tail]; exact hz) (by rw [List.drop_tail, List.drop_tail]; exact hl)
  brk s' u' v' fs' I' ty' c st' hu hv hne hr l hz hl := o.brk s' u' v' fs' I' ty' c st' hu hv hne hr l.tail.tail (by rw [getD_tail, getD_tail]; exact hz) (by rw [List.drop_tail, List.drop_tail]; exact hl)

/-! ### `unfoldable` -/

/-- What `unfoldable` answers. -/
def UnfW (fs : State) (v : Nat) (x : W) : Prop :=
  (unfHead2 fs v = none ∧ x = 0) ∨ ∃ c, unfHead2 fs v = some ((fs.ct c).rank, (fs.ct c).reg, c) ∧ x = nw c ∧ 0 < c ∧ c < 2 ^ 27 ∧ (fs.ct c).kind = 2

set_option maxHeartbeats 1000000 in
theorem unfoldable_wp (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hM : ∀ {g m φ I fs}, T.J g m φ I fs → CtMore Lp fs.ct) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_unfoldable C (I.V v)) (fun x s' => s' = s ∧ UnfW fs v x) X s := by
  obtain ⟨hd, t, hh, hhd, ht, hw⟩ := h.headArgs hv
  obtain ⟨rh, hr⟩ := NM.L2.get_of_lt hhd.2
  obtain ⟨th, rngh⟩ := h.vtag hhd.1 hr
  have hU : unfHead2 fs v = match rh with
      | .const c ls => if (fs.ct c).kind = 2 ∧ (fs.ct c).nlps = (fs.atoms.lvls ls).length then some ((fs.ct c).rank, (fs.ct c).reg, c) else none
      | _ => none := by unfold unfHead2; rw [hh, NM.L2.rowD_of hr]; cases rh <;> rfl
  dsimp only [Nm.l_unfoldable, Nm.s_unfoldable]
  refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = [I.V hd, I.V v]) ?_ ?_))
  · rcases hw with ⟨q, hw⟩ | ⟨q, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := I.V hd) (by exact hw) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd q e
    · exact wp_ite (fun e => absurd e q) fun _ => wp_pure ⟨rfl, rfl⟩
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun q => wp_pure ⟨rfl, .inl ⟨?_, rfl⟩⟩) fun q => ?_)
  · rw [hU]; cases rh with
    | const c ls => exact absurd rfl q
    | _ => rfl
  obtain ⟨c, ls, rfl⟩ := tagW_const rngh (Decidable.byContradiction q)
  have hc : c < 2 ^ 27 := rngh.1
  have hls : ls < fs.atoms.nls := h.wf.rows hd _ hr
  obtain ⟨w1, w2, -⟩ := h.vrow hhd.1 hr rfl
  obtain ⟨w, k1, q'⟩ := hT _ _ _ _ _ h.tab c hc
  obtain ⟨k2, k3⟩ := q'.kind
  obtain ⟨l1, l2⟩ := hT.rd.len _ _ _ _ _ ls h hls
  dsimp only at hU
  refine wp_ev (a := nw c) (by exact w1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact k2) (wp_ite (fun q => wp_pure ⟨rfl, .inl ⟨?_, rfl⟩⟩) fun q => ?_)))
  · rw [hU, ite_eq_right fun e => q (by rw [e.1]; rfl)]
  have hk : (fs.ct c).kind = 2 := (kW k3 (j := 2) (by decide)).mp (Decidable.not_not.mp q)
  refine wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).nlps) (by exact q'.nlps.1) (wp_ev (a := nw ls) (by exact w2) (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact l1)
    (wp_ite (fun q => wp_pure ⟨rfl, .inl ⟨?_, rfl⟩⟩) fun q => wp_pure ⟨rfl, .inr ⟨c, ?_, rfl, ?_, hc, hk⟩⟩))))
  · rw [hU, ite_eq_right fun e => q (by rw [e.2])]
  · rw [hU, ite_eq_left ⟨hk, nw_inj q'.nlps.2 l2 (Decidable.not_not.mp q)⟩]
  · refine Nat.pos_of_ne_zero fun e => ?_
    rw [e, (hM h.tab).zero] at hk; exact absurd hk (by decide)

/-! ### The rule of `Nat` -/

theorem natLit2_kind {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (h : r.kind ≠ 2) : natLit2 fs v = none := natLit2_no hr fun k x e => h (by rw [e]; rfl)

theorem succArg_kind {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (h : r.kind ≠ 7) : succArg fs v = none := by
  unfold succArg NM.L2.litShape; rw [NM.L2.rowD_of hr]
  cases r <;> first | rfl | exact absurd rfl h

/-- `Nat.succ x` stays what it is. -/
theorem succArg_le (hwf : fs.WF) (hle : fs.Le fs1) {v : Nat} (hv : VOK fs v) : succArg fs1 v = succArg fs v := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  have hw := hwf.rows v r hr
  unfold succArg NM.L2.litShape; rw [NM.L2.rowD_of hr, NM.L2.rowD_of (hle.vals v r hr)]
  cases r with
  | app hd as =>
    obtain ⟨⟨hhd, -⟩, -, -⟩ := hw
    have hd' : hd < fs.vals.size := Nat.lt_trans hhd.2 hv.2
    obtain ⟨rh, hrh⟩ := NM.L2.get_of_lt hd'
    have hwh := hwf.rows hd rh hrh
    dsimp only
    rw [NM.L2.rowD_of hrh, NM.L2.rowD_of (hle.vals hd rh hrh)]
    cases rh with
    | const c ls => simp only [NM.L2.litHead, hle.atoms.name]
    | _ => rfl
  | _ => rfl

/-- The tag of a number. -/
theorem lit_tag {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) : (tagW r = 2 ∨ tagW r = 3 → ∃ k x, r = .lit k x ∧ (k = 2 ∨ k = 3)) ∧ (¬ (tagW r = 2 ∨ tagW r = 3) → ∀ k x, r = .lit k x → k ≠ 2 ∧ k ≠ 3) := by
  constructor
  · rintro (q | q)
    · obtain ⟨x, e⟩ := tagW_num h (.inl rfl) q; exact ⟨2, x, e, .inl rfl⟩
    · obtain ⟨x, e⟩ := tagW_num h (.inr rfl) q; exact ⟨3, x, e, .inr rfl⟩
  · rintro q k x rfl
    exact ⟨fun e => q (.inl (by rw [e]; rfl)), fun e => q (.inr (by rw [e]; rfl))⟩

set_option maxHeartbeats 4000000 in
theorem lzNat_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hnl : ¬ (ru.kind = 2 ∧ rv.kind = 2)) {Q : SR → St σ → Prop} {g x9 : W}
    (hQ : ∀ s' r fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => M.Nr k u v) fs (some r) fs' → Q (.retv (bw r)) s') :
    wp (lzNat C [tagW rv, tagW ru, g, x9, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ lb la fs' I' ty', vs = [lb, la, tagW rv, tagW ru, g, x9, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Nr k u v) fs none fs') Q) X s := by
  obtain ⟨-, gu⟩ := h.vtag hu.1 hru; obtain ⟨-, gv⟩ := h.vtag hv.1 hrv
  obtain ⟨lu, nu⟩ := lit_tag gu; obtain ⟨lv, nv⟩ := lit_tag gv
  have nlu : ¬ (tagW ru = 2 ∨ tagW ru = 3) → natLit2 fs u = none := fun q => by
    by_cases k : ru.kind = 2
    · obtain ⟨j, x, rfl⟩ : ∃ j x, ru = .lit j x := by cases ru <;> first | exact ⟨_, _, rfl⟩ | exact absurd k (by simp [VRec.kind])
      obtain ⟨a, c⟩ := nu q j x rfl
      exact (natLit2_num h hru).2.2 a c
    · exact natLit2_kind hru k
  have nlv : ¬ (tagW rv = 2 ∨ tagW rv = 3) → natLit2 fs v = none := fun q => by
    by_cases k : rv.kind = 2
    · obtain ⟨j, x, rfl⟩ : ∃ j x, rv = .lit j x := by cases rv <;> first | exact ⟨_, _, rfl⟩ | exact absurd k (by simp [VRec.kind])
      obtain ⟨a, c⟩ := nv q j x rfl
      exact (natLit2_num h hrv).2.2 a c
    · exact natLit2_kind hrv k
  have slu : (tagW ru = 2 ∨ tagW ru = 3) → ru.kind = 2 ∧ ∃ m, natLit2 fs u = some m := fun q => by
    obtain ⟨j, x, rfl, e⟩ := lu q
    refine ⟨rfl, ?_⟩
    obtain ⟨n1, n2, -⟩ := natLit2_num h hru
    rcases e with e | e
    · exact ⟨x, n1 e⟩
    · obtain ⟨n, z⟩ := n2 e; exact ⟨_, z⟩
  have slv : (tagW rv = 2 ∨ tagW rv = 3) → rv.kind = 2 ∧ ∃ m, natLit2 fs v = some m := fun q => by
    obtain ⟨j, x, rfl, e⟩ := lv q
    refine ⟨rfl, ?_⟩
    obtain ⟨n1, n2, -⟩ := natLit2_num h hrv
    rcases e with e | e
    · exact ⟨x, n1 e⟩
    · obtain ⟨n, z⟩ := n2 e; exact ⟨_, z⟩
  unfold lzNat
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain ⟨q1, q2, q3, q4⟩ := or4_zero.mp q
    exact wp_pure ⟨_, _, fs, I, ty, rfl, hN, .refl h, runs_nr_no (.inl ⟨nlu fun c => c.elim q1 q2, nlv fun c => c.elim q3 q4⟩)⟩
  -- exactly one side is a number
  have one : ((∃ m, natLit2 fs u = some m) ∧ ru.kind = 2 ∧ rv.kind ≠ 2 ∧ natLit2 fs v = none) ∨ (natLit2 fs u = none ∧ ru.kind ≠ 2 ∧ rv.kind = 2 ∧ ∃ m, natLit2 fs v = some m) := by
    by_cases c1 : tagW ru = 2 ∨ tagW ru = 3
    · obtain ⟨a1, a2⟩ := slu c1
      have a3 : rv.kind ≠ 2 := fun e => hnl ⟨a1, e⟩
      exact .inl ⟨a2, a1, a3, natLit2_kind hrv a3⟩
    · by_cases c2 : tagW rv = 2 ∨ tagW rv = 3
      · obtain ⟨a1, a2⟩ := slv c2
        have a3 : ru.kind ≠ 2 := fun e => hnl ⟨e, a1⟩
        exact .inr ⟨natLit2_kind hru a3, a3, a1, a2⟩
      · exact absurd (or4_zero.mpr ⟨fun e => c1 (.inl e), fun e => c1 (.inr e), fun e => c2 (.inl e), fun e => c2 (.inr e)⟩) q
  clear nlu nlv slu slv lu lv nu nv q
  have zu : ru.kind = 2 → isZeroC fs u = false := fun e => isZeroC_no hru fun _ _ e' => by rw [e'] at e; exact absurd e (by simp [VRec.kind])
  have zv : rv.kind = 2 → isZeroC fs v = false := fun e => isZeroC_no hrv fun _ _ e' => by rw [e'] at e; exact absurd e (by simp [VRec.kind])
  refine wp_call ((nat_zero_like_wp (s := s.dec) H.cfg H.mj h.dec hu).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ _ ⟨rfl, rfl⟩
  have c1 : s.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hN
  refine wp_popS (wp_seqI (fun vs s' => ∃ w lb la, vs = [w, lb, la, tagW rv, tagW ru, g, x9, I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (zeroLike fs u && zeroLike fs v) = false) (wp_ite (fun q => ?_) fun q => ?_) ?_)
  · refine wp_pure ⟨_, _, _, rfl, c1, rfl, rfl, ?_⟩
    cases e : zeroLike fs u with
    | false => rfl
    | true => rw [e] at q; exact absurd q (by decide)
  · have eu : zeroLike fs u = true := by
      cases e : zeroLike fs u with
      | true => rfl
      | false => rw [e] at q; exact absurd rfl q
    refine wp_call ((nat_zero_like_wp (s := s.dec.dec) H.cfg H.mj h.dec.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_ite (fun q => wp_pure ⟨_, _, _, rfl, Nat.le_trans (Nat.sub_le _ _) c1, rfl, rfl, ?_⟩) fun q => wp_pure ?_
    · cases e : zeroLike fs v with
      | false => rw [Bool.and_false]
      | true => rw [e] at q; exact absurd q (by decide)
    · have ev : zeroLike fs v = true := by
        cases e : zeroLike fs v with
        | true => rfl
        | false => rw [e] at q; exact absurd rfl q
      refine hQ s.dec.dec true fs I ty (Nat.le_trans (Nat.sub_le _ _) c1) ((EStep.refl h).at rfl rfl) (runs_nr_zero ?_)
      unfold zeroLike at eu ev
      rw [Bool.or_eq_true, decide_eq_true_iff] at eu ev
      rcases one with ⟨-, k1, -, k3⟩ | ⟨k1, -, k2, -⟩
      · refine .inl ⟨eu.resolve_right fun e => by rw [zu k1] at e; exact Bool.false_ne_true e, k3, ev.resolve_left fun e => by rw [k3] at e; exact nomatch e⟩
      · exact .inr ⟨k1, ev.resolve_right fun e => by rw [zv k2] at e; exact Bool.false_ne_true e, eu.resolve_left fun e => by rw [k1] at e; exact nomatch e⟩
  rintro _ s2 ⟨w, lb, la, rfl, c2, m1, m2, hz⟩
  have st0 := (EStep.refl h).at (s' := s2) m1 m2
  refine wp_callC (N := N) c2 (fun _ => nat_pred_of_wp (s := s2.dec) H.env H.cfg H.domB H.domS H.mj st0.pre.dec hu) ?_
  rintro _ s3 c3 ⟨o, fs3, I3, ty3, ⟨hp, hpv, rfl⟩, st3'⟩
  have st3' : EStep (lvlSvc hctx hD hX slot S) T nn ty b s2.mem s2.ffi I fs ty3 s3 I3 fs3 := st3'
  have st3 := st0.trans st3'
  cases o with
  | none =>
    refine wp_ite (fun _ => wp_pure ⟨lb, la, fs3, I3, ty3, by rw [st3.ext.V u hu.2, st3.ext.V v hv.2]; rfl, c3, st3, ?_⟩) fun q => absurd rfl q
    obtain ⟨h1, rfl, h3⟩ : (∀ n, natLit2 fs u ≠ some (n + 1)) ∧ fs3 = fs ∧ none = succArg fs u := by
      rcases hp with ⟨n, p, -, e, -⟩ | hp
      · exact nomatch e
      · exact hp
    rcases one with ⟨⟨m, k0⟩, -, -, k3⟩ | ⟨k1, -, -, ⟨m, k3⟩⟩
    · cases m with
      | succ n => exact absurd k0 (h1 n)
      | zero =>
        have e1 : zeroLike fs3 u = true := by unfold zeroLike; rw [k0]; rfl
        rw [e1, Bool.true_and] at hz
        exact runs_nr_no (.inr (.inl ⟨k0, k3, (Bool.or_eq_false_iff.mp hz).2⟩))
    · cases m with
      | succ n => exact runs_nr_no (.inr (.inr (.inr ⟨k1, ⟨n, k3⟩, h3.symm⟩)))
      | zero =>
        have e1 : zeroLike fs3 v = true := by unfold zeroLike; rw [k3]; rfl
        rw [e1, Bool.and_true] at hz
        exact runs_nr_no (.inr (.inr (.inl ⟨k1, k3, (Bool.or_eq_false_iff.mp hz).2⟩)))
  | some p =>
  have hp' := hpv p rfl
  refine wp_ite (fun q => absurd q (st3.pre.V_ne hp')) fun _ => wp_popS ?_
  have z := nat_pred_of_wp (s := s3.dec) H.env H.cfg H.domB H.domS H.mj st3.pre.dec (vokUp st3.le hv)
  rw [st3.ext.V v hv.2] at z
  refine wp_callC (N := N) c3 (fun _ => z) ?_
  rintro _ s4 c4 ⟨o', fs4, I4, ty4, ⟨hq, hqv, rfl⟩, st4'⟩
  have st4' : EStep (lvlSvc hctx hD hX slot S) T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4'
  have st4 := st3.trans st4'
  -- the answer of the second one, in terms of the first state
  have key : (o' = none → Runs (fun k => M.Nr k u v) fs none fs4) ∧ ∀ x, o' = some x → ∀ r fs', Runs (fun k => M.Cv k p x none) fs4 r fs' → Runs (fun k => M.Nr k u v) fs (some r) fs' := by
    rcases hp with ⟨n, p', h1, e, h3⟩ | ⟨h1, rfl, h3⟩
    · obtain rfl := Option.some.inj e
      obtain ⟨k2, k3⟩ : rv.kind ≠ 2 ∧ natLit2 fs v = none := by
        rcases one with ⟨-, -, a, c⟩ | ⟨a, -⟩
        · exact ⟨a, c⟩
        · rw [a] at h1; exact nomatch h1
      have k3' : natLit2 fs3 v = none := natLit2_kind (st3.le.vals _ _ hrv) k2
      obtain ⟨-, rfl, h5⟩ : (∀ n, natLit2 fs3 v ≠ some (n + 1)) ∧ fs4 = fs3 ∧ o' = succArg fs3 v := by
        rcases hq with ⟨_, _, a, -, -⟩ | hq
        · rw [k3'] at a; exact nomatch a
        · exact hq
      rw [succArg_le h.wf st3.le hv] at h5
      exact ⟨fun e => runs_nr_left_no h1 k3 (h5.symm.trans e) h3, fun x e r fs' hr => runs_nr_left h1 k3 (h5.symm.trans e) h3 hr⟩
    · obtain ⟨k1, m, k3⟩ : natLit2 fs3 u = none ∧ ∃ m, natLit2 fs3 v = some m := by
        rcases one with ⟨-, a, -⟩ | ⟨a, -, -, c⟩
        · rw [succArg_kind hru (by rw [a]; decide)] at h3; exact nomatch h3
        · exact ⟨a, c⟩
      have k2 : rv.kind = 2 := by
        by_cases e : rv.kind = 2
        · exact e
        · rw [natLit2_kind hrv e] at k3; exact nomatch k3
      cases m with
      | zero =>
        obtain ⟨-, rfl, h5⟩ : (∀ n, natLit2 fs3 v ≠ some (n + 1)) ∧ fs4 = fs3 ∧ o' = succArg fs3 v := by
          rcases hq with ⟨_, _, a, -, -⟩ | hq
          · rw [k3] at a; exact nomatch a
          · exact hq
        have e1 : zeroLike fs4 v = true := by unfold zeroLike; rw [k3]; rfl
        rw [e1, Bool.and_true] at hz
        refine ⟨fun _ => runs_nr_no (.inr (.inr (.inl ⟨k1, k3, (Bool.or_eq_false_iff.mp hz).2⟩))), fun x e => ?_⟩
        rw [succArg_kind hrv (by rw [k2]; decide)] at h5; rw [h5] at e; exact nomatch e
      | succ n =>
        obtain ⟨p', rfl, h6⟩ : ∃ p', o' = some p' ∧ mkNatM litOps n fs3 = .ok (p', fs4) := by
          rcases hq with ⟨n', p', a, e, c⟩ | ⟨a, -⟩
          · obtain rfl : n = n' := by rw [k3] at a; have := Option.some.inj a; omega
            exact ⟨p', e, c⟩
          · exact absurd k3 (a n)
        exact ⟨fun e => (nomatch e), fun x e r fs' hr => by obtain rfl := Option.some.inj e; exact runs_nr_right k1 k3 h3.symm h6 hr⟩
  cases o' with
  | none => exact wp_ite (fun _ => wp_pure ⟨lb, la, fs4, I4, ty4, by rw [st4.ext.V u hu.2, st4.ext.V v hv.2]; rfl, c4, st4, key.1 rfl⟩) fun q => absurd rfl q
  | some x =>
    have hx := hqv x rfl
    refine wp_ite (fun q => absurd q (st4.pre.V_ne hx)) fun _ => wp_popS ?_
    have z := fun (hl : s4.dec.clock < N) => H.cv ty4 b s4.dec I4 fs4 p x none hl st4.pre.dec (vokUp st4'.le hp') hx fun _ e => nomatch e
    rw [st4'.ext.V p hp'.2] at z
    refine wp_callC (N := N) c4 z ?_
    rintro _ s5 c5 ⟨r, fs5, I5, ty5, ⟨r5, rfl⟩, st5⟩
    exact wp_pure (hQ s5 r fs5 I5 ty5 c5 (st4.trans st5) (key.2 x rfl r fs5 r5))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.unfoldable_wp
#print axioms ConPanqueque.Lift.Stores.lzNat_wp
