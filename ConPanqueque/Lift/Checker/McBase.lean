import ConPanqueque.Lift.Checker.McMem
import ConPanqueque.Lift.Checker.MRun
import ConPanqueque.Lift.Checker.MPut
import ConPanqueque.Lift.Checker.WhCore

/-!
# steps of the running machine

**`MPre`**: the engine's invariant while the machine runs.  **`MStep`**: what a function of the machine has done: `EStep`, but it may leave the top of the scratch stack elsewhere, there
may be more objects (`Gh.pool`), and the model follows (`MR`).  **`Rea`**: a value that the machine meets on its way from `v0`; it is well formed (`Rea.ok`) and may be handed to the
general engine (`Rea.met`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF CtOK Atoms AtomOps Inv RCov CovF Met)
open NM (MRed Eqv Eqvs Reach clo slot uses CloW)

variable {σ : Type}

/-! ## The model grows -/

/-- `fs'` is a later state of the stores, for the model. -/
def Mv (fs fs' : State) : Prop := ∀ env, CtOK env fs → Inv fs → NM.L2.Later fs fs'

theorem Mv.trans {a b c : State} (h1 : Mv a b) (h2 : Mv b c) : Mv a c := fun env hc hI =>
  have g := h1 env hc hI
  g.trans (h2 env (hc.mono hI.wf g.le) (hI.grow g.le g.wf g.cok g.inj g.t g.cov))

theorem Mv.refl (fs : State) : Mv fs fs := fun _ _ hI => ⟨.refl _, hI.wf, hI.cok, hI.inj, rfl, rfl, hI.cov⟩

/-- No new closure. -/
theorem Mv.plain {fs fs' : State} (hle : fs.Le fs') (hwf : fs'.WF) (hcok : fs'.COK) (hi : fs.atoms.Inj → fs'.atoms.Inj) (ht : fs'.c.t = fs.c.t) (ho : fs'.c.org = fs.c.org)
    (hp : NM.L2.Plain fs fs') : Mv fs fs' := fun _ _ hI => ⟨hle, hwf, hcok, hi hI.inj, ht, ho, hI.cov.plain hI.wf hle hp⟩

/-- A row that is no closure. -/
theorem Mv.intern {fs fs' : State} {r : VRec} {v : Nat} (hwf : fs.WF) (hc : fs.COK) (hr : NM.L2.RowOK fs fs.vals.size r) (hk : r.isClos = false) (hn : r ≠ .none) (h : NM.L2.internV r fs = .ok (v, fs')) :
    Mv fs fs' := by
  obtain ⟨hle, hwf', -, -, ha, -, -⟩ := NM.L2.internV_spec hwf hr hn h
  have hc' := NM.L2.internV_c h
  exact .plain hle hwf' (hc.mono hwf hle hc') (fun q => by rw [ha]; exact q) (by rw [hc']) (by rw [hc']) (NM.L2.internV_plain hk h)

/-- **`eval`**, either copy, under a frame that covers the node. -/
theorem laterO_eval {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {wr : Bool} {n f v : Nat} {fs fs' : State} {fr : FRec} (h : Evals ops wr n f fs v fs') (hf : fs.frames[f]? = some fr)
    (hcv : ∀ env, CtOK env fs → Inv fs → CovF fs n f) {env : ConLeche.Env} (hct : CtOK env fs) (hI : Inv fs) :
    NM.L2.LaterO fs fs' (NM.orgsOf (absN fs.atoms fs.nodes n) (absF fs f)) := by
  obtain ⟨K, h⟩ := h
  have h := h K (Nat.le_refl _)
  obtain ⟨a1, a2, a3, -, -, -, a7⟩ := NM.L2.eval_sim hops hI.wf hI.cok hf h
  obtain ⟨more, o1, -, o3⟩ := a7.org
  exact ⟨a1, a2, a3, a7.inj hk hI.inj, a7.t, ⟨more, o1, fun p hp => o3 p hp _ (.refl _)⟩, NM.L2.eval_rcov hops hI.wf hI.cok hI.cov hf (hcv env hct hI) h⟩

/-! ## What the machine meets -/

/-- **`D` is met on the way from `v0`.** -/
def Rea (v0 : Nat) (fs : State) (D : NM.Val) : Prop := ∀ env, EnvAt env fs → Reach env (rowsA fs) (absV fs v0) D

section
variable {v0 : Nat} {fs fs' : State} {D R : NM.Val}

theorem Rea.start (v0 : Nat) (fs : State) : Rea v0 fs (absV fs v0) := fun _ _ _ _ h => h

theorem Rea.later (h : Rea v0 fs D) (hv : VOK fs v0) (hl : Later fs fs') (hwf : fs.WF) : Rea v0 fs' D := fun env q => by
  rw [hl.absV hwf hv.2]; exact (h env (q.back hl)).mono fun _ _ => hl.rowsA hwf

theorem Rea.fact (h : Rea v0 fs D) (f : Fact fs D R) : Rea v0 fs R := fun env q G hG hv => hG.red (f env q) (h env q G hG hv)
theorem Rea.feqv (h : Rea v0 fs D) (f : FEqv fs D R) : Rea v0 fs R := h.fact f.fact
theorem Rea.mkApp {H : NM.Val} {Ds : List NM.Val} (h : Rea v0 fs H) (ha : ∀ x ∈ Ds, Rea v0 fs x) : Rea v0 fs (.app H Ds) := fun env q G hG hv =>
  hG.app (h env q G hG hv) fun x hx => ha x hx env q G hG hv
theorem Rea.head {H : NM.Val} {Ds : List NM.Val} (h : Rea v0 fs (.app H Ds)) : Rea v0 fs H := fun env q G hG hv => hG.head (h env q G hG hv)
theorem Rea.arg {H : NM.Val} {Ds : List NM.Val} (h : Rea v0 fs (.app H Ds)) {x : NM.Val} (hx : x ∈ Ds) : Rea v0 fs x := fun env q G hG hv => hG.arg (h env q G hG hv) x hx
theorem Rea.sub {s : ConLeche.Name} {i : Nat} {x : NM.Val} (h : Rea v0 fs (.proj s i x)) : Rea v0 fs x := fun env q G hG hv => hG.sub (h env q G hG hv)

/-- The value of a `let`. -/
theorem Rea.letV {t v b : ConLeche.Expr} {i : NM.Inst} {l : List NM.Val} (h : Rea v0 fs (clo (.letE t v b) i l)) : Rea v0 fs (clo v i l) := fun env q G hG hv => by
  have h1 : G (.thunk v (NM.instFor (.letE t v b) i) (NM.pick (uses (.letE t v b)) 0 l)) := hG.letV (h env q G hG hv)
  have h2 := hG.red (NM.thunk_clo (env := env) _ _ _).red h1
  rwa [NM.clo_congr (e := v) (j := i) (t := l) (fun hp => by unfold NM.instFor; rw [show (ConLeche.Expr.letE t v b).hasLevelParam = true by simp [ConLeche.Expr.hasLevelParam, hp]]; rfl)
    fun k hk => NM.slot_uses (NM.uses_let.1 hk)] at h2

/-- An entry that a closure uses. -/
theorem Rea.slot {e : ConLeche.Expr} {i : NM.Inst} {l : List NM.Val} (h : Rea v0 fs (clo e i l)) {k : Nat} (hk : uses e k = true) (hn : (NM.slot l k).isDummy = false) :
    Rea v0 fs (NM.slot l k) := fun env q G hG hv => by
  have e1 := NM.slot_uses (s := l) hk
  rw [← e1] at hn ⊢
  exact hG.slot (h env q G hG hv) _ (List.mem_of_getElem? (NM.get_slot hn)) hn

/-- **It is well formed.** -/
theorem Rea.ok (h : Rea v0 fs D) (hv : VOK fs v0) {env : ConLeche.Env} (hc : CtOK env fs) (hI : Inv fs) : D.Ok := by
  have ok : ∀ v, VOK fs v → (absV fs v).Ok := fun v hv => ⟨hI.vwf v, hI.wf.absV_ne_dummy hv.1 hv.2⟩
  refine (h env (.of hI.wf hc)).ok hc.wf ?_ (ok v0 hv)
  rintro x y ⟨k, r, -, h2, -, -, rfl⟩
  exact ok r h2

/-- **The general engine may have it.** -/
theorem Rea.met (h : Rea v0 fs D) {k : Nat} (hk : VR fs k D) : Met v0 k D fs := ⟨hk, fun env hc hI => (h env (.of hI.wf hc)).mono fun _ _ => rowsA_rows2⟩
end

/-! ## Steps -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (v0 : Nat)

/-- **What holds while the machine runs.** -/
structure MPre (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) : Prop where
  pre : EPre L T nn ty b s I fs
  md : ty.pool.ms.md = true

/-- **What a function of the machine has done**: the words of the scratch stack below `kb` are as they were, and the objects still are what they were. -/
structure MStep (kb : W) (ty : Gh) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : State) : Prop where
  sf : SameF φ s'.ffi
  ext : IdExt I I' fs
  nodes : fs'.nodes = fs.nodes
  grow : Grow fs fs'
  le : fs.Le fs'
  sp : ty'.sp = ty.sp
  pw : ty'.pool.w = ty.pool.w
  pm : ty.pool.ms.at_.Le ty'.pool.ms.at_
  pre : MPre L T nn ty' b' s' I' fs'
  keep : Keep C kb m s'.mem
  mr : MR ops Sx v0 fs fs'
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {nn v0 : Nat}
  {ty ty' ty1 ty2 : Gh} {b b' b1 b2 kb kb' : W} {s s' s1 s2 : St σ} {m : W → W} {φ : HolFfiState σ} {I I' I1 I2 : IdMap} {fs fs' fs1 fs2 : State}

theorem Keep.refl (C : Ctx) (b : W) (m : W → W) : Keep C b m m := fun _ _ _ _ => rfl
theorem Keep.trans {C : Ctx} {b b1 : W} {m m1 m2 : W → W} (h : Keep C b m m1) (h' : Keep C b1 m1 m2) (hb : b.toNat ≤ b1.toNat) : Keep C b m m2 := fun a a1 a2 a3 =>
  (h' a a1 a2 (by omega)).trans (h a a1 a2 a3)

theorem MPre.refl (h : MPre L T nn ty b s I fs) (kb : W) : MStep L T Sx nn v0 kb ty s.mem s.ffi I fs ty b s I fs :=
  ⟨SameF.refl _, IdExt.refl _ _, rfl, Grow.refl _, .refl _, rfl, rfl, .refl _, h, .refl _ _ _, .refl⟩

theorem MStep.trans (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (h' : MStep L T Sx nn v0 kb' ty1 s1.mem s1.ffi I1 fs1 ty2 b2 s2 I2 fs2) (hb : kb.toNat ≤ kb'.toNat) :
    MStep L T Sx nn v0 kb ty m φ I fs ty2 b2 s2 I2 fs2 :=
  ⟨h.sf.trans h'.sf, h.ext.trans h'.ext h.grow, h'.nodes.trans h.nodes, h.grow.trans h'.grow, h.le.trans h'.le, h'.sp.trans h.sp, h'.pw.trans h.pw, h.pm.trans h'.pm, h'.pre,
    h.keep.trans h'.keep hb, h.mr.trans h'.mr⟩

/-- A call of the general engine. -/
theorem MStep.eng (h : MPre L T nn ty b s I fs) (e : EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs') (hm : MR ops Sx v0 fs fs') :
    MStep L T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I' fs' :=
  ⟨e.sf, e.ext, e.nodes, e.grow, e.le, e.gh.1, by rw [e.gh.2], by rw [e.gh.2]; exact .refl _, ⟨e.pre, by rw [e.gh.2]; exact h.md⟩, e.keep, hm⟩

theorem MPre.dec (h : MPre L T nn ty b s I fs) : MPre L T nn ty b s.dec I fs := ⟨h.pre.dec, h.md⟩
theorem MStep.later (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) : Later fs fs1 := .of_le h.le

/-! ### Meanings survive a step -/

theorem MStep.ref (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) {r : W} {V : NM.Val} (q : RefM ty.pool.ms.at_ I fs r V) : RefM ty1.pool.ms.at_ I1 fs1 r V :=
  q.mono h.pm h.ext.V h.later hwf
theorem MStep.refs (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) {ws : List W} {Vs : List NM.Val} (q : RefsM ty.pool.ms.at_ I fs ws Vs) :
    RefsM ty1.pool.ms.at_ I1 fs1 ws Vs := q.mono h.pm h.ext.V h.later hwf
theorem MStep.env (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) {y : W} {ii : Nat} {l : List NM.Val} (q : EnvM ty.pool.ms.at_ I fs y ii l) :
    EnvM ty1.pool.ms.at_ I1 fs1 y ii l := q.mono h.pm h.ext.F h.later hwf
theorem MStep.rea (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) (hv : VOK fs v0) {D : NM.Val} (q : Rea v0 fs D) : Rea v0 fs1 D := q.later hv h.later hwf
theorem MStep.fact (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) {D R : NM.Val} (q : Fact fs D R) : Fact fs1 D R := q.later h.later hwf
theorem MStep.feqv (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) {D R : NM.Val} (q : FEqv fs D R) : FEqv fs1 D R := q.later h.later
theorem MStep.vok (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) {v : Nat} (q : VOK fs v) : VOK fs1 v := h.later.vok q
end

/-- The machine's words, in the memory. -/
def DomMa (C : Ctx) : Prop := ∀ a : W, a.toNat % 8 = 0 → MaOwn a → C.dom a = true

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {v0 : Nat}

theorem MaOwn.not_scr {q : W} (h : MaOwn q) : ¬ AreaT q ∧ q ≠ GSS := by
  have e5 := GSS_nat
  unfold MaOwn at h
  refine ⟨fun c => by unfold AreaT SSBn at c; omega, fun c => by rw [c] at h; omega⟩

/-- **The machine's memory, opened.** -/
theorem MPre.open (hI : MIn C T) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    ∃ σ mp ep sh, ty.pool.ms.at_.Le σ ∧ MW C σ mp ep sh s.mem I fs ∧ ld64 C s.mem MPc = some (nw mp) := (hI.get h.pre.tab).open h.md

/-- **The machine has written its own words and the scratch stack.** -/
theorem MPre.put (hV : EnvN (lvlSvc hctx hD hX slot S)) (hI : MIn C T) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ MaOwn q → ¬ AreaT q → q ≠ GSS → s'.mem q = s.mem q) (hg : s'.mem GSS = b') (hb : TopOK b') (hk : Keep C kb s.mem s'.mem) {σm : MSt} {mp : Nat} {ep sh : W}
    (hW : MW C σm mp ep sh s'.mem I fs) (hp : ld64 C s'.mem MPc = some (nw mp)) (hle : ty.pool.ms.at_.Le σm) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b' s' I fs := by
  -- first the machine's words, then the stack
  classical
  have m1 : ∀ q, MaOwn q → (if MaOwn q then s'.mem q else s.mem q) = s'.mem q := fun q hq => ite_eq_left hq
  have hW1 : MW C σm mp ep sh (fun q => if MaOwn q then s'.mem q else s.mem q) I fs := hW.frame h.pre.wf fun q hq => m1 q (by
    have hhi := hW.hi
    unfold MUse at hq; unfold MaOwn
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    have e4 : MTNc.toNat = 68719479416 := rfl
    rcases hq with q | q | q | rfl | rfl | rfl | rfl <;> omega)
  have hp1 : ld64 C (fun q => if MaOwn q then s'.mem q else s.mem q) MPc = some (nw mp) := by
    rw [← hp]; unfold ld64; dsimp only; rw [m1 MPc (.inr (.inl (by decide)))]
  have h1 := h.pre.mput hV hI (s' := ⟨fun q => if MaOwn q then s'.mem q else s.mem q, s'.clock, s'.ffi⟩) hφ (ms := ⟨σm, true⟩) (fun q hq => ite_eq_right hq) (hW1.inv hp1)
  have h2 := h1.scr hV (m' := s'.mem) (fun q a1 a2 => by
    show _ = ite _ _ _
    by_cases c : MaOwn q
    · exact (ite_eq_left c).symm
    · exact (hm q c a1 a2).trans (ite_eq_right c).symm) hg hb
  exact ⟨hφ, .refl _ _, rfl, .refl _, .refl _, rfl, rfl, hle, ⟨h2, rfl⟩, hk, .refl⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.MPre.put
#print axioms ConPanqueque.Lift.Stores.Rea.ok
