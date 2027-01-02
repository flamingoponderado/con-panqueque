import ConPanqueque.Lift.Checker.NmBack
import ConPanqueque.Lift.Checker.RecStep
import ConPanqueque.Lift.Checker.ShCts
import ConPanqueque.Lift.Checker.ShTry
import ConPanqueque.Lift.Checker.SameTry
import ConPanqueque.NM.L2.ValQ

/-!
# the core on shared terms, in the driver

**`FInv.old`**, **`FInv.enter`**: between two records, all holds that the core asks for.  **`try_wp`**: so its answer settles the check, and however it ends (but where a store is full), its invariant holds.
**`FInv.tried`**: then the engine's invariant holds as well, with the core's new levels.  **`check_wp`**: `nm_check` returns only if the core settles the check (`Settled`) or the model's record check answers `true`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK CtOK' kindOf Bnd NR RowOf PlainC typeLeaf2 Carry EnvLe recStart setT)
open NM.Sh (Settled)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty ty' : Gh} {b b' : W} {s s' : St σ} {I I' : IdMap} {fs fs' g : State} {l : List (Nat × Nat)} {c c' : Lsp}

/-- The literals are of their kinds. -/
theorem FInv.litK (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : LitK fs.atoms := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  obtain ⟨_, _, _, _, _, _, _, _, -, -, L⟩ := hp0.evm.lvl.2.2
  refine fun k x hx => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases e with rfl | rfl
    · exact ⟨_, L.natV x ((L.nat x).1 hx)⟩
    · obtain ⟨a, b⟩ := (L.big x).1 hx; exact ⟨_, L.bigV x a b⟩
  · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.str x).1 hx; obtain ⟨z, z1, -⟩ := L.strV x a b d; exact ⟨z, z1⟩
  · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.byt x).1 hx; obtain ⟨z, z1, -⟩ := L.bytV x a b d; exact ⟨z, z1⟩

theorem FInv.natK (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (x : Nat) (hx : fs.atoms.litR 2 x) : fs.atoms.lit 2 x = .natVal x := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  obtain ⟨_, _, _, _, _, _, _, _, -, -, L⟩ := hp0.evm.lvl.2.2
  exact L.natV x ((L.nat x).1 hx)

/-- The permanent terms of the driver. -/
noncomputable abbrev pD (C : Ctx) (s : St σ) (fs : State) (B : Nat) : Nat → Option Expr := Sh.permD C s.mem fs.atoms B

/-- The core's parameters at this state. -/
noncomputable abbrev pK (C : Ctx) (S : SPar) (s : St σ) (fs : State) (env : Env) (B : Nat) : Sh.Pm := Sh.pq C S s.mem fs.atoms env B (pD C s fs B)

/-- The terms of the nodes. -/
theorem FInv.denN (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : ∀ n, n < nn → Den C s.mem fs.atoms B (I.N n) (absN fs.atoms fs.nodes n) := by
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hN := h.bN
  exact den_of_rep hA hp.evm.nod h.pre.wf.nodes (fun n q => ⟨by have := h.hi n q; omega, h.hi n q⟩) h.mono

/-- **What the core needs to know of the old program's state.** -/
theorem FInv.old (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : Sh.Old C S Lp Rl nn I fs.nodes fs.ct fs.cfg s.ffi s.mem fs.atoms env B (pD C s fs B) := by
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hJ := h.pre.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
  have hN := h.bN
  have hpos := q.t.pos
  have hb := q.b
  have dz := h.denN
  refine ⟨hA, hct, h.ct, hcfg.toCfgTab, h.inj, h.fr.dep.lits, hp.evm.lvl, hp.evm.nod.sz, fun n hn => by have := h.hi n hn; omega, fun n hn hf => ?_,
    Sh.perm_of hA hp.evm.nod h.pre.wf.nodes h.hi h.mono ⟨by omega, by omega⟩ (by omega) q.all h.dens h.sur h.z h.litK h.natK, fun n e hd => ?_, q.wm⟩
  · exact Sh.permD_iff.2 ⟨Sh.den_lo h.z (dz n hn), by rw [Sh.nw_self]; exact dz n hn, hf⟩
  · exact (q.all _ _ (Sh.permD_iff.1 hd).2.1).mask

/-- **The core's invariant holds.** -/
theorem FInv.enter (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : ∃ g', Sh.Inv (pK C S s fs env B) s.mem g' ∧ g'.A = fs.atoms := by
  have O := h.old
  exact Sh.Core.enter h.core (Sh.dm_of hA) O.perm (fun n e h1 h2 h3 h4 => Sh.permD_iff.2 ⟨by
    have := Sh.den_lo h.z h3; rw [Sh.nw64 (by omega)] at this; exact this, h3, h4⟩) (Sh.Lvs.start O.rep ((recSvc_leq hA).get h.pre.tab))

/-- **The core's answer**, from a state between two records where the scratch stack is empty. -/
theorem try_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty 143881404416 s I fs g l c) {tn vn : Nat} (ht : tn < nn) (hv : vn < nn) (hT : (absN fs.atoms fs.nodes tn).hasFvar = false)
    (hV : (absN fs.atoms fs.nodes vn).hasFvar = false) {kd : W} {Y : MlS → W → St σ → Prop} :
    wp (Nm.l_sc_try C (I.N tn) (I.N vn) kd) (fun w s' => SameF s.ffi s'.ffi ∧ (∃ g', Sh.Inv (pK C S s fs env B) s'.mem g') ∧
      (w ≠ 0 → Settled env (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (kd = 3))))
      (fun i e s' => SameF s.ffi s'.ffi ∧ i = nm [69, 114, 114] ∧ ((e ≠ 22 ∧ e ≠ 0) ∨ ∃ g', Sh.Inv (pK C S s fs env B) s'.mem g')) s := by
  have O := h.old
  obtain ⟨g0, i0, -⟩ := h.enter
  obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
  have hN := h.bN
  refine wp_same (F_same prog_tryG (by decide +kernel) (Nm.F_sc_try hctx _ _ _)) (.of h.drop) ?_
  have K : Sh.Kx (pK C S s fs env B) s.ffi (fun i e (s' : St σ) => i = nm [69, 114, 114] ∧ ((e ≠ 22 ∧ e ≠ 0) ∨ ∃ g', Sh.Inv (pK C S s fs env B) s'.mem g')) :=
    ⟨hctx, ⟨Sh.Lvs.fr hA.domL, Sh.dm_of hA, fun _ _ g' i _ => ⟨rfl, .inr ⟨g', i⟩⟩, fun _ _ e => ⟨rfl, .inl e⟩⟩, Sh.svc hctx hA h.pre.wf.atoms q.t q.b hN, Sh.cts O, h.drop⟩
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hg : s.mem (nw 68719477760) = nw 143881404416 := hp.evm.ss
  have := Sh.sc_try_wp K i0 (.refl _) (fun n e hd => by have := (Sh.permD_iff.1 hd).1; omega) hg (O.dn tn ht hT) (O.dn vn hv hV) (k := kd.toNat) kd.isLt
  rw [Sh.nw_self, Sh.nw_self, Sh.nw_self] at this
  refine this.imp ?_ ?_
  · rintro w s' ⟨-, a2, a3⟩ e
    refine ⟨e, a2, fun x => ?_⟩
    obtain ⟨u, u1, u2, u3⟩ := a3 x
    exact ⟨u, u1, u3, fun z => u2 (by rw [of_decide_eq_true z]; rfl)⟩
  · rintro i e s' a x
    exact ⟨x, a⟩

/-! ## The model -/

/-- A boundary, and more atoms. -/
theorem bnd_atoms {s s' : State} {a' : Atoms} (h : Bnd s s') (hx : s'.atoms.Ext a') (hi : a'.Inj) : Bnd s { s' with atoms := a' } := by
  cases h with
  | reset hI hc =>
    obtain ⟨hle, hwf⟩ := hI.wf.setAtoms hx
    exact .reset (hI.grow hle hwf (hI.cok.mono hI.wf hle rfl) hi rfl (hI.cov.plain hI.wf hle (.of_vals rfl))) hc
  | keep h1 h2 h3 h4 h5 h6 h7 => exact .keep (h1.trans hx) h2 h3 h4 h5 (h6.setAtoms hx).2 hi

/-- **The engine has not run**: what was known of its tables is known. -/
def Skp (env : Env) (g g' : State) : Prop := ∀ t, Carry env g t → ∃ t0, t0.Sub t ∧ t0.clk = t.clk ∧ Carry env g' t0

theorem skp_bnd {g fs0 : State} (h : Bnd g fs0) (hct : CtOK env fs0) : Skp env g (recStart fs0) := fun t hC => by
  obtain ⟨hI, t0, h1, h2, h3⟩ := h.rel hC
  exact ⟨{ t0 with sip := [] }, ⟨h1.wcc, h1.w, h1.red, h1.tyio, h1.tyf, h1.pos, h1.prf, h1.chk, h1.org, h1.guard⟩, h2, (hI.setSip [] (fun _ hp => nomatch hp)).1, env, EnvLe.refl _, ((h3.rel hct).setSip [] [] rfl).toN⟩

/-- **The model's record check answers `true`**, behind a boundary. -/
def Chk0 (slot : Nat → Nat → Nat) (cmp : LvlCmp) (env : Env) (g fs' : State) (tn vn : Nat) (T V : Expr) (thm : Bool) : Prop :=
  ∃ fs0, Bnd g fs0 ∧ CtOK env fs0 ∧ NR fs0 tn T ∧ NR fs0 vn V ∧ Runs (towRec slot cmp tn vn thm) (recStart fs0) true fs'

/-- **What a check says**: the model's record check answers `true`, where the core has not settled it; or the core has settled it. -/
def Chk (slot : Nat → Nat → Nat) (cmp : LvlCmp) (env : Env) (g fs' : State) (tn vn : Nat) (T V : Expr) (thm : Bool) : Prop :=
  (∃ g1, Skp env g g1 ∧ Chk0 slot cmp env g1 fs' tn vn T V thm) ∨ (Skp env g fs' ∧ Settled env T V thm)

/-- The model's check as a record of con-leche's. -/
theorem Chk0.rec {tn vn : Nat} {cv : ConstantVal} {value : Expr} {thm : Bool} {g1 : State} (h : Chk0 slot cmp env g1 fs' tn vn cv.type value thm) (hg : NM.HeaderG env cv) (gv : NM.ValueGuards env cv value) :
    ∃ fs0 seg, Bnd g1 fs0 ∧ NM.L2.Rec2G (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' cv value thm seg := by
  obtain ⟨fs0, h1, h2, h3, h4, N, seg, mh, mhl, hr⟩ := h
  exact ⟨fs0, seg, h1, hg, gv, tn, vn, N, N, N, mh ++ [], h2, h3, h4, hr (N, N) (Nat.le_refl _) (Nat.le_refl _) []⟩

/-- Related tables go on being there. -/
theorem Chk0.car {tn vn : Nat} {cv : ConstantVal} {value : Expr} {thm : Bool} {g1 : State} (h : Chk0 slot cmp env g1 fs' tn vn cv.type value thm) (hcmp : cmp.OK) (hg : NM.HeaderG env cv) (gv : NM.ValueGuards env cv value)
    (hc : ∃ t, Carry env g1 t) : ∃ t, Carry env fs' t := by
  obtain ⟨fs0, seg, h1, r⟩ := h.rec hg gv
  obtain ⟨t, hc⟩ := hc
  obtain ⟨hI0, t0, -, -, hT0⟩ := h1.rel hc
  exact r.carry (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok hcmp ⟨t0, hI0, env, EnvLe.refl _, hT0⟩

theorem Skp.car {g1 : State} (sk : Skp env g g1) (hc : ∃ t, Carry env g t) : ∃ t, Carry env g1 t := by
  obtain ⟨t, hc⟩ := hc
  obtain ⟨t0, -, -, q⟩ := sk t hc
  exact ⟨t0, q⟩

theorem Skp.refl : Skp env g g := fun t h => ⟨t, .refl t, rfl, h⟩

universe w
/-- **The rows of the record**, whoever checked it; and related tables go on being there. -/
theorem Chk.val {V : Type w} [ConLeche.SetTheory V] {tn vn : Nat} {cv : ConstantVal} {value : Expr} {thm : Bool} {T : Expr} (h : Chk slot cmp env g fs' tn vn T value thm) (e : T = cv.type) (hcmp : cmp.OK) (hg : NM.HeaderG env cv) (gv : NM.ValueGuards env cv value)
    (hc : ∃ t, Carry env g t) : NM.L2.ValQ V env g fs' cv value thm ∧ ∃ t, Carry env fs' t := by
  subst e
  rcases h with ⟨g1, sk, h⟩ | ⟨h1, h2⟩
  · obtain ⟨fs0, seg, h1, r⟩ := h.rec hg gv
    exact ⟨⟨_, ((NM.L2.QP2.skp sk).seq ((NM.L2.QP2.bnd h1).seq (NM.L2.QP2.recG (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok hcmp r))).mono fun m _ x => x.2.2⟩, h.car hcmp hg gv (sk.car hc)⟩
  · exact ⟨.settled h1 h2 hg gv, h1.car hc⟩

/-! ## The program -/

theorem gN : GCHP.toNat = 68719477808 := rfl

/-- The words of the front end are none of those that the core and the functions on levels write. -/
theorem areaG_nwm {q : W} (h : AreaG q) : ¬ Sh.Wm q ∧ q ≠ GSS ∧ q ≠ GCHP := by
  unfold AreaG at h
  have g1 := GSS_nat; have g2 := gN
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rcases c with c | c | c | c
    · have := c.num; omega
    · have := c.num; omega
    · unfold Sh.OwnK at c; omega
    · have := congrArg BitVec.toNat c; have r : Sh.Rem.toNat = 149253259296 := rfl; omega
  · rw [c] at h; omega
  · rw [c] at h; omega

/-- **The state after the core**, the scratch stack empty again. -/
theorem FInv.tried (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty 143881404416 s I fs g l c) {m2 : W → W} {g' : Sh.Gs} (hi : Sh.Inv (pK C S s fs env B) m2 g') {s3 : St σ} (hφ : SameF s.ffi s3.ffi)
    (e : ∀ q, q ≠ GSS → q ≠ GCHP → s3.mem q = m2 q) (e1 : s3.mem GSS = 143881404416) (e2 : s3.mem GCHP = 0) :
    fs.atoms.Ext g'.A ∧ g'.A.Inj ∧ (∀ q, AreaG q → s3.mem q = s.mem q) ∧ Sh.CoreI C env s3.mem g'.A B ∧
      ∃ ty', EPre (lvlSvc hctx hA.domL hX slot { S with fe := s3.mem }) (recSvc hctx hA hX slot { S with fe := s3.mem } Lp Rl nn cmp l c) nn ty' 143881404416 s3 I { fs with atoms := g'.A } := by
  have gs := GSS_nat; have gc := gN
  have hN := h.bN
  have O := h.old
  have chp : s.mem GCHP = 0 := by
    have q := h.pre.tab.1.1.1.1.1.1.1.1.1.1.1.1.1.chp
    exact Option.some.inj ((ld64_dom (hA.reg.glob _ (by decide) (by decide) (by decide))).symm.trans q)
  have hv0 : Sh.Lvs C S s.mem fs.atoms m2 g'.A := hi.old
  have nG : ¬ Sh.Wm GCHP := fun c => by
    rcases c with c | c | c | c
    · have := c.num; omega
    · have := c.num; omega
    · unfold Sh.OwnK at c; omega
    · have := congrArg BitVec.toNat c; have r : Sh.Rem.toNat = 149253259296 := rfl; omega
  have hv : Sh.Lvs C S s.mem fs.atoms s3.mem g'.A := hv0.own hA.domL fun q hq => by
    by_cases c : q = GCHP
    · rw [c, e2, hv0.same _ nG, chp]
    · exact e q (fun x => hq (by rw [x, gs]; unfold Sh.OwnK; omega)) c
  have hG : ∀ q, AreaG q → s3.mem q = s.mem q := fun q hq => hv.same q (areaG_nwm hq).1
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 4026531840 → s3.mem q = s.mem q := fun q q1 q2 => hG q (by unfold AreaG; omega)
  refine ⟨hv.ext, hv.inj h.inj, hG, ?_, ?_⟩
  · refine Sh.Core.mem (Sh.Inv.core (T := fun n e => Den C s3.mem g'.A B (nw n) e) hi fun n t hn hd => ?_) (fun q hq => e q (fun x => ?_) fun x => ?_) (.refl _) fun _ _ _ x => x
    · have := (Sh.permD_iff.1 (O.perm0 hi n t hn hd)).2.1
      exact (Nd.den_memB hN mn this).keep hv.ext (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    · rw [x, gs] at hq; unfold CoreW at hq; omega
    · rw [x, gc] at hq; unfold CoreW at hq; omega
  · exact h.pre.tried hA hφ hv e1 h.fr.dep.lits (Nd.LitI_keep h.fr.dep.lits fun q q1 _ q3 => by
      by_cases c : 68719476816 ≤ q.toNat ∧ q.toNat < 68719477248
      · exact hG q (by unfold AreaG; omega)
      · exact hG q (by unfold AreaG; omega)) h.tbl0 h.tok fun n hn => by have := h.hi n hn; omega

/-- The terms of the nodes, where the numbers of a region are dropped. -/
theorem FInv.abK (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {a' : Atoms} (hx : (cutN fs.atoms S.keep).Ext a') {n : Nat} (hn : n < nn) : absN a' fs.nodes n = absN fs.atoms fs.nodes n := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hp0.evm.nod.sz]; exact hn)⟩
  exact (NM.L2.absN_ext (nodesOK_cut h.pre.wf.nodes h.lt) hx (fun _ _ q => q) n e he).trans (absN_cut _ _ _ _)

/-- **What a part of a check leaves**: the driver's invariant, at a state `fs'` of which `P` holds. -/
def Aft (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat)
    (I : IdMap) (fs : State) (P : State → Prop) (s s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, AreaG q → s'.mem q = s.mem q) ∧ ∃ f fs' I' ty' b' c',
      P fs' ∧ (cutN fs.atoms S.keep).Ext fs'.atoms ∧ fs'.nodes = fs.nodes ∧ fs'.ct = fs.ct ∧ fs'.cfg = fs.cfg ∧ I'.N = I.N ∧
      ((∃ t, Carry env fs' t) → FInv hctx hA hX slot cmp B nnm env { S with fe := f } Lp Rl nn ty' b' s' I' fs' fs' [] c')

/-- **What `nm_check` leaves.** -/
def CkQ (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat)
    (I : IdMap) (fs g : State) (tn vn : Nat) (thm : Bool) (s s' : St σ) : Prop :=
  Aft hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' => Chk slot cmp env g fs' tn vn (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) thm) s s'

/-- The names of a state that is cut, and grows, and is cut again. -/
theorem cut_ext {a a' : Atoms} {k : Nat} (h : (cutN a k).Ext a') {a'' : Atoms} (h' : (cutN a' k).Ext a'') : (cutN a k).Ext a'' :=
  (⟨h.nl, h.lvl, h.nls, h.lvls, h.nin, h.inst, h.name, fun j x y => ⟨⟨(h.lit j x y).1, y.2⟩, (h.lit j x y).2⟩⟩ : (cutN a k).Ext (cutN a' k)).trans h'

/-- The parts of a check one after the other. -/
theorem Aft.trans {fs1 : State} {P P' : State → Prop} {f : W → W} {I1 : IdMap} {s1 s2 : St σ} (h1 : SameF s.ffi s1.ffi) (h2 : ∀ q, AreaG q → s1.mem q = s.mem q) (h3 : (cutN fs.atoms S.keep).Ext fs1.atoms) (h4 : fs1.nodes = fs.nodes) (h5 : fs1.ct = fs.ct)
    (h6 : fs1.cfg = fs.cfg) (h7 : I1.N = I.N) (h : Aft hctx hA hX slot cmp B nnm env { S with fe := f } Lp Rl nn I1 fs1 P s1 s2) (hP : ∀ x, P x → P' x) : Aft hctx hA hX slot cmp B nnm env S Lp Rl nn I fs P' s s2 := by
  obtain ⟨a1, a2, f', fs', I', ty', b', c', a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨h1.trans a1, fun q hq => (a2 q hq).trans (h2 q hq), f', fs', I', ty', b', c', hP _ a3, cut_ext h3 a4, a5.trans h4, a6.trans h5, a7.trans h6, a8.trans h7, a9⟩

/-- **A boundary, and the registers' words set**: what both parts of a check start with. -/
theorem start_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) :
    wp (Nm.l_nm_boundary C) (fun _ s1 => ∀ {κ : PM σ SR} {Q : SR → St σ → Prop},
      (∀ (x : St σ) (fs0 : State) (I0 : IdMap) (ty0 : Gh), SameF s.ffi x.ffi → (∀ q, AreaGc q → x.mem q = s.mem q) → Bnd g fs0 → CtOK env fs0 → (cutN fs.atoms S.keep).Ext fs0.atoms → fs0.nodes = fs.nodes → fs0.ct = fs.ct → fs0.cfg = fs.cfg → I0.N = I.N →
        FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty0 143881404416 x I0 (recStart fs0) (recStart fs0) [] ⟨0, fun _ => 0⟩ → wp κ Q X x) →
      wp (PM.upd (fun x => st64 C x 68719477760 143881404416) (PM.upd (fun x => st64 C x 68719477808 0) (PM.upd (fun x => st64 C x 68719479336 65536) (PM.upd (fun x => st64 C x 68719479344 0)
        (PM.upd (fun x => st64 C x 68719479352 512) (PM.upd (fun x => st64 C x 68719479328 18446744073709551615) (PM.upd (fun x => st64 C x 68719477848 0) (PM.upd (fun x => st64 C x 68719477928 0) κ)))))))) Q X s1) X s.dec := by
  have gl := hA.reg.glob
  refine (boundary_wp (s := s.dec) hA hz h.pre.dec h.lt h.inj h.stat.stat).imp ?_ fun _ _ _ q => q
  rintro _ s1 ⟨r1, fs0, I0, ty0, r2, r8, r3, r4, r5, r6, r7⟩ κ Q hκ
  refine wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide)))
    (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_)))))))
  generalize hm : upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 s1.mem 68719477760 143881404416) 68719477808 0) 68719479336 65536) 68719479344 0) 68719479352 512) 68719479328 18446744073709551615) 68719477848 0) 68719477928 0 = m
  have hp := r7 ⟨m, s1.clock, s1.ffi⟩ 143881404416 ⟨0, fun _ => 0⟩ ⟨by decide, by decide, by decide⟩ (.refl _) (fun q q1 q2 => by
      show m q = _
      rw [← hm, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne]
      · intro x; subst x; exact q1 (by unfold Few; decide)
      · exact q2
      all_goals intro x; subst x; exact q1 (by unfold Few; decide)) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) rfl
  clear r7 hm
  show wp _ _ _ (⟨m, s1.clock, s1.ffi⟩ : St σ)
  obtain ⟨x, hx⟩ : ∃ x : St σ, x = ⟨m, s1.clock, s1.ffi⟩ := ⟨_, rfl⟩
  have xf : SameF s.ffi x.ffi := by rw [hx]; exact r1
  rw [← hx] at hp ⊢
  clear hx
  -- between the two
  have bd : Bnd g fs0 := h.near.bnd r2
  have ct0 : CtOK env fs0 := by
    have q := CtOK'.cut h.ct S.keep
    have hI := regState_inv h.pre.wf h.inj h.lt
    have hle : (regState fs S.keep).Le { regState fs S.keep with atoms := fs0.atoms } := (hI.wf.setAtoms r8).1
    have := CtOK.mono (env := env) (s := regState fs S.keep) q hI.wf hle
    unfold CtOK at this ⊢
    rw [r3, r4, r5]; exact this
  have car0 : ∃ t, Carry env (recStart fs0) t := by
    obtain ⟨t, ht⟩ := h.car; obtain ⟨t0, -, -, q⟩ := skp_bnd bd ct0 t ht; exact ⟨t0, q⟩
  have xm : ∀ q, AreaGc q → x.mem q = s.mem q := fun q hq => (hp.tab.1.1.1.1.2.fe q hq).trans (h.pre.tab.1.1.1.1.2.fe q hq).symm
  have H := h.check xf xm (fs' := recStart fs0) r8 r3 r4 r5 r6 hp car0
  exact hκ x fs0 I0 ty0 xf xm bd ct0 r8 r3 r4 r5 r6 H

set_option maxHeartbeats 1600000 in
/-- **`nm_first`**: the core on shared terms; other than 0, and the record is settled. -/
theorem first_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (hE : ∀ e s, X (nm [69, 114, 114]) e s) {tn vn : Nat} (ht : tn < nn) (hv : vn < nn) (hT : (absN fs.atoms fs.nodes tn).hasFvar = false) (hV : (absN fs.atoms fs.nodes vn).hasFvar = false) {kd : W} :
    wp (Nm.l_nm_first C (I.N tn) (I.N vn) kd) (fun w s' => (w ≠ 0 → Settled env (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (kd = 3))) ∧
      Aft hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' => Skp env g fs') s s') X s := by
  have gl := hA.reg.glob
  show wp (Nm.s_nm_first C (I.N tn) (I.N vn) kd).1 _ _ _
  dsimp only [Nm.s_nm_first]
  refine wp_retS (wp_seqS (wp_call ((start_wp h hz).imp (fun _ s1 F => wp_pure (F ?_)) fun _ _ _ q => wp_throw q)))
  intro x fs0 I0 ty0 xf xm bd ct0 r8 r3 r4 r5 r6 H
  have aT : absN (recStart fs0).atoms (recStart fs0).nodes tn = absN fs.atoms fs.nodes tn := by show absN fs0.atoms fs0.nodes tn = _; rw [r3]; exact h.abK r8 ht
  have aV : absN (recStart fs0).atoms (recStart fs0).nodes vn = absN fs.atoms fs.nodes vn := by show absN fs0.atoms fs0.nodes vn = _; rw [r3]; exact h.abK r8 hv
  have TR := try_wp (s := x.dec) (fs := recStart fs0) { H with pre := H.pre.dec } ht hv (by rw [aT]; exact hT) (by rw [aV]; exact hV) (kd := kd) (Y := X)
  rw [aT, aV, r6] at TR
  -- what follows the core
  have cont : ∀ (w : W) (s2 : St σ) (g' : Sh.Gs), SameF x.ffi s2.ffi → Sh.Inv (pK C S x (recStart fs0) env B) s2.mem g' → (w ≠ 0 → Settled env (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (kd = 3))) → ∀ e0 : W,
      wp (PM.upd (fun x => st64 C x 68719477760 143881404416) (PM.upd (fun x => st64 C x 68719477808 0) (PM.pure (SR.retv w))))
        (popQ (fun vs => vs.tail.tail) (retQ fun w s' => (w ≠ 0 → Settled env (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (kd = 3))) ∧ Aft hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' => Skp env g fs') s s')) X s2 := by
    intro w s2 g' f2 i2 hw e0
    refine wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_)
    generalize hm3 : upd1 (upd1 s2.mem 68719477760 143881404416) 68719477808 0 = m3
    show wp _ _ _ (⟨m3, s2.clock, s2.ffi⟩ : St σ)
    obtain ⟨s3, hs3⟩ : ∃ s3 : St σ, s3 = ⟨m3, s2.clock, s2.ffi⟩ := ⟨_, rfl⟩
    have f3 : SameF x.ffi s3.ffi := by rw [hs3]; exact f2
    obtain ⟨t1, t2, t3, t4, ty3, t5⟩ := H.tried i2 (s3 := s3) f3 (fun q q1 q2 => by rw [hs3]; show m3 q = _; rw [← hm3]; exact (upd1_ne _ _ q2).trans (upd1_ne _ _ q1)) (by rw [hs3]; show m3 _ = _; rw [← hm3]; rfl) (by rw [hs3]; show m3 _ = _; rw [← hm3]; rfl)
    rw [← hs3]
    clear hs3 hm3
    have bd3 : Bnd g { fs0 with atoms := g'.A } := bnd_atoms bd t1 t2
    have ex3 : (cutN fs.atoms S.keep).Ext g'.A := r8.trans t1
    have G3 : ∀ q, AreaG q → s3.mem q = s.mem q := fun q hq => (t3 q hq).trans (xm q hq.c)
    have ct3 : CtOK env { fs0 with atoms := g'.A } := ct0.mono (by cases bd with | reset a _ => exact a.wf | keep _ _ _ _ _ a _ => exact a) (by
      cases bd with | reset a _ => exact (a.wf.setAtoms t1).1 | keep _ _ _ _ _ a _ => exact (a.setAtoms t1).1)
    have sk3 : Skp env g (recStart { fs0 with atoms := g'.A }) := skp_bnd bd3 ct3
    have hf := xf.trans f3
    exact wp_pure ⟨hw, hf, G3, s3.mem, recStart { fs0 with atoms := g'.A }, I0, ty3, _, _, sk3, ex3, r3, r4, r5, r6, fun hc => h.checkF (f := s3.mem) hf G3 ex3 r3 r4 r5 r6 t5 hc t4⟩
  have eT : ∀ x y z : W, (Fd C Nm.prog (nm [115, 99, 95, 116, 114, 121]) [x, y, z] : PM σ W) = Nm.l_sc_try C x y z := fun x y z => by unfold Fd; rw [Nm.F_sc_try hctx]; rfl
  rw [eT]
  refine wp_popS (wp_seqS (wp_call (TR.imp ?_ ?_)))
  · rintro w s2 ⟨a1, ⟨g', a2⟩, a3⟩
    exact wp_pure (wp_seqS (wp_ite (fun _ => wp_pure (cont w s2 g' a1 a2 a3 0)) fun q => absurd rfl q))
  · rintro i e s2 ⟨a1, rfl, a2⟩
    refine wp_ite (fun _ => wp_pure (wp_seqS ?_)) fun q => absurd rfl q
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_ite (fun _ => wp_throw (hE _ _)) fun q2 => wp_pure ?_
    all_goals
      rcases a2 with ⟨a3, a4⟩ | ⟨g', a3⟩
      · first | exact absurd q a4 | exact absurd a3 q2
      · exact cont 0 s2 g' a1 a3 (fun q => absurd rfl q) 0

set_option maxHeartbeats 1600000 in
/-- **`nm_check0`**: the engine on values. -/
theorem check0_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hcmp : cmp.OK) (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (hE : ∀ e s, X (nm [69, 114, 114]) e s) {tn vn : Nat} (ht : tn < nn) (hv : vn < nn) {c0 kd : W} :
    wp (Nm.l_nm_check0 C c0 (I.N tn) (I.N vn) kd) (fun _ s' => Aft hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' => Chk0 slot cmp env g fs' tn vn (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (kd = 3))) s s') X s := by
  have hnn : fs.nodes.size = nn := h.pre.far.elim fun _ q => q.1.evm.nod.sz
  show wp (Nm.s_nm_check0 C c0 (I.N tn) (I.N vn) kd).1 _ _ _
  dsimp only [Nm.s_nm_check0]
  refine wp_retS (wp_seqS (wp_call ((start_wp h hz).imp (fun _ s1 F => wp_pure (F ?_)) fun _ _ _ q => wp_throw q)))
  intro x fs0 I0 ty0 xf xm bd ct0 r8 r3 r4 r5 r6 H
  show wp (recBody C [c0, I.N tn, I.N vn, kd]) _ _ _
  have TL := nm_tail_wp (c0 := c0) (kd := kd) hA hcmp (fun s => hE 1 s) (fun s => hE 11 s) (fs0 := fs0) H.pre ht hv
  rw [r6] at TL
  refine TL.imp (fun r s' a => ?_) fun _ _ _ x => x
  cases r with
  | retv w =>
    obtain ⟨u1, fs', I', ty', b', c', u2, u3, u4, u5, u6, u7, u8, u9⟩ := a
    have hf := xf.trans u1
    have hg : ∀ q, AreaG q → s'.mem q = s.mem q := fun q hq => (u9 q hq.c).trans (xm q hq.c)
    refine ⟨hf, hg, S.fe, fs', I', ty', b', c', ⟨_, bd, ct0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, u2⟩, r8.trans u3, u4.trans r3, u5.trans r4, u6.trans r5, u7, fun hc =>
      h.checkF (f := S.fe) hf hg (r8.trans u3) (u4.trans r3) (u5.trans r4) (u6.trans r5) u7 u8 hc ?_⟩
    · show tn < fs0.nodes.size; rw [r3, hnn]; exact ht
    · show absN fs0.atoms fs0.nodes tn = _; rw [r3]; exact h.abK r8 ht
    · show vn < fs0.nodes.size; rw [r3, hnn]; exact hv
    · show absN fs0.atoms fs0.nodes vn = _; rw [r3]; exact h.abK r8 hv
    · refine H.core.step (fun q hq => u9 q (CoreW.c hq)) (.refl _) (.of u3) (Nat.le_refl _) fun N t hd => ?_
      exact (Nd.den_memB h.bN (fun q q1 q2 => u9 q (AreaG.c (by unfold AreaG; omega))) hd).keep u3 (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact a

/-- **`nm_check`**: the core, then the engine. -/
theorem check_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hcmp : cmp.OK) (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (hE : ∀ e s, X (nm [69, 114, 114]) e s) {tn vn : Nat} (ht : tn < nn) (hv : vn < nn) (hT : (absN fs.atoms fs.nodes tn).hasFvar = false) (hV : (absN fs.atoms fs.nodes vn).hasFvar = false) {c0 kd : W} :
    wp (Nm.l_nm_check C c0 (I.N tn) (I.N vn) kd) (fun _ s' => CkQ hctx hA hX slot cmp B nnm env S Lp Rl nn I fs g tn vn (decide (kd = 3)) s s') X s := by
  show wp (Nm.s_nm_check C c0 (I.N tn) (I.N vn) kd).1 _ _ _
  dsimp only [Nm.s_nm_check]
  unfold Fd
  rw [Nm.F_nm_first hctx, Nm.F_nm_check0 hctx]
  refine wp_retS (wp_call ((first_wp (s := s.dec) { h with pre := h.pre.dec } hz hE ht hv hT hV).imp (fun w s1 a => ?_) fun _ _ _ q => wp_throw q))
  obtain ⟨hw, a1, a2, f, fs1, I1, ty1, b1, c1, sk, e1, e2, e3, e4, e5, hF⟩ := a
  have h1 := hF (sk.car h.car)
  refine wp_ite (fun _ => wp_popS ?_) fun q => wp_pure ⟨a1, a2, f, fs1, I1, ty1, b1, c1, .inr ⟨sk, hw q⟩, e1, e2, e3, e4, e5, hF⟩
  have K := check0_wp (s := s1.dec) (c0 := c0) (kd := kd) { h1 with pre := h1.pre.dec } hcmp hz hE ht hv
  rw [e5] at K
  refine wp_call (K.imp (fun _ s2 a => wp_pure (Aft.trans a1 a2 e1 e2 e3 e4 e5 a fun x y => .inl ⟨fs1, sk, ?_⟩)) fun _ _ _ q => wp_throw q)
  rw [e2, h.abK e1 ht, h.abK e1 hv] at y; exact y
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.try_wp
#print axioms ConPanqueque.Lift.Front.first_wp
#print axioms ConPanqueque.Lift.Front.check_wp
#print axioms ConPanqueque.Lift.Front.Chk.val
