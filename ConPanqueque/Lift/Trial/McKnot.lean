import ConPanqueque.Lift.Trial.McRead
import ConPanqueque.Lift.Trial.InferKnot

/-!
# Trial: the contracts of the machine's functions

**`Stk`**: words on the scratch stack, the top first.  **`MRes`**: the outcome of a function of the machine.  **`RbAt`**, **`CloseAt`**, **`ForceAt`**, **`RunAt`**, **`WrefAt`**: what the
functions do that call each other, below a clock; **`MK`** has them all.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met)
open NM (MRed Eqv Eqvs Reach clo uses CloW)

variable {σ : Type}

/-! ## The scratch stack -/

/-- The word `j` below `sp` (0 is the top). -/
def stA (sp : W) (j : Nat) : W := BitVec.ofNat 64 (sp.toNat - 4 * (j + 1))

/-- **The words `ws` are on the stack**, the top first. -/
structure Stk (C : Ctx) (m : W → W) (sp : W) (ws : List W) : Prop where
  len : SSBn + 4 * ws.length ≤ sp.toNat
  rd : ∀ (j : Nat) (w : W), ws[j]? = some w → ld32 C m (stA sp j) = some w

theorem stA_toNat {sp : W} {j : Nat} (h : 4 * (j + 1) ≤ sp.toNat) : (stA sp j).toNat = sp.toNat - 4 * (j + 1) := by
  unfold stA; rw [BitVec.toNat_ofNat]; have := sp.isLt; omega

section
variable {C : Ctx} {m m' : W → W} {sp : W} {ws : List W}

theorem Stk.nil (h : SSBn ≤ sp.toNat) : Stk C m sp [] := ⟨by simpa using h, fun j w q => by simp at q⟩

theorem Stk.keep (h : Stk C m sp ws) (hal : sp.toNat % 4 = 0) {kb : W} (hk : Keep C kb m m') (hb : sp.toNat ≤ kb.toNat) : Stk C m' sp ws :=
  ⟨h.len, fun j w q => by
    have hj := (List.getElem?_eq_some_iff.mp q).1
    have hl := h.len
    have e := stA_toNat (sp := sp) (j := j) (by omega)
    rw [hk _ (by omega) (by omega) (by omega)]; exact h.rd j w q⟩

/-- The words below the first `k`. -/
theorem Stk.drop (h : Stk C m sp ws) {k : Nat} (hk : k ≤ ws.length) {sp' : W} (e : sp'.toNat + 4 * k = sp.toNat) : Stk C m sp' (ws.drop k) :=
  ⟨by have := h.len; rw [List.length_drop]; omega, fun j w q => by
    rw [List.getElem?_drop] at q
    have := h.rd (k + j) w q
    unfold stA at this ⊢
    rwa [show sp.toNat - 4 * (k + j + 1) = sp'.toNat - 4 * (j + 1) by omega] at this⟩

theorem Stk.take (h : Stk C m sp ws) (k : Nat) : Stk C m sp (ws.take k) :=
  ⟨by have := h.len; rw [List.length_take]; omega, fun j w q => h.rd j w (by
    rw [List.getElem?_take] at q; split at q
    · exact q
    · exact nomatch q)⟩

/-- A word is pushed. -/
theorem Stk.push (h : Stk C m sp ws) (hal : sp.toNat % 4 = 0) (hk : Keep C sp m m') {w : W} (hw : ld32 C m' sp = some w) {sp' : W} (e : sp'.toNat = sp.toNat + 4) :
    Stk C m' sp' (w :: ws) := by
  have h1 := h.keep hal hk (Nat.le_refl _)
  refine ⟨by have := h.len; rw [List.length_cons]; omega, fun j v q => ?_⟩
  cases j with
  | zero =>
    obtain rfl := Option.some.inj q
    rw [show stA sp' 0 = sp from BitVec.eq_of_toNat_eq (by rw [stA_toNat (by omega)]; omega)]; exact hw
  | succ j =>
    have := h1.rd j v q
    unfold stA at this ⊢
    rwa [show sp'.toNat - 4 * (j + 1 + 1) = sp.toNat - 4 * (j + 1) by omega]

/-- The top word. -/
theorem Stk.pop {w : W} (h : Stk C m sp (w :: ws)) {sp' : W} (e : sp'.toNat + 4 = sp.toNat) : ld32 C m sp' = some w ∧ Stk C m sp' ws := by
  refine ⟨?_, h.drop (k := 1) (by simp) (by omega)⟩
  have := h.rd 0 w rfl
  rwa [show stA sp 0 = sp' from BitVec.eq_of_toNat_eq (by have := h.len; rw [List.length_cons] at this; rw [stA_toNat (by omega)]; omega)] at this
end

/-! ## The contracts -/

/-- The hypotheses: the memory, and what the tables say. -/
structure McE (C : Ctx) (X : MlS → W → St σ → Prop) (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (Lp : Nat → Nat) (Rl : Nat → W) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) : Prop where
  dom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true
  env : EnvN (lvlSvc hctx hD hX slot S)
  ma : MIn C T
  ct : CtIn hctx hD hX slot S Lp Rl T nn
  cfg : Lit.CfgIn C T
  ar : ArIn T
  dB : Big.DomB C
  dBl : Blob.DomBl C
  dS : Big.DomS C
  z0 : ∀ (ty : Gh) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State), T.J ty m φ I fs → (fs.ct 0).kind = 0
  nd : ∀ (ty : Gh) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State), T.J ty m φ I fs → ∀ n, n < fs.nodes.size → (I.N n).toNat < 2 ^ 31 + 2 ^ 27

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat)

/-- **The outcome of a function of the machine**: a step to a state with the top `b'`, and `P` of the result. -/
def MRes (v0 : Nat) (kb : W) (ty : Gh) (s : St σ) (I : IdMap) (fs : State) (b' : W) (P : W → MSt → IdMap → State → Prop) (x : W) (s' : St σ) : Prop :=
  ∃ ty' I' fs', MStep L T Sx nn v0 kb ty s.mem s.ffi I fs ty' b' s' I' fs' ∧ P x ty'.pool.ms.at_ I' fs'

/-- What a function of the machine starts from. -/
structure MIni (N v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) : Prop where
  clk : s.clock < N
  pre : MPre L T nn ty b s I fs
  v0 : VOK fs v0

/-- The node `n` under the environment `e`. -/
def CloR (σm : MSt) (I : IdMap) (fs : State) (n e : W) (V : NM.Val) : Prop :=
  ∃ a ii l, a < fs.nodes.size ∧ n = I.N a ∧ EnvM σm I fs e ii l ∧ V = clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l

/-- `x` is a value that means the same as `V`. -/
def ValR (V : NM.Val) (x : W) (_ : MSt) (I : IdMap) (fs : State) : Prop := ∃ v, VOK fs v ∧ x = I.V v ∧ FEqv fs V (absV fs v)
/-- `x` is a reference to what the machine's steps make of `V`. -/
def RedR (V : NM.Val) (x : W) (σm : MSt) (I : IdMap) (fs : State) : Prop := ∃ R, RefM σm I fs x R ∧ Fact fs V R

/-- `m_rb`: a reference is read back. -/
def RbAt (N : Nat) : Prop := ∀ (v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (r : W) (V : NM.Val), MIni L T nn N v0 ty b s I fs → RefM ty.pool.ms.at_ I fs r V → Rea v0 fs V →
  wp (Nm.l_m_rb C r) (MRes L T Sx nn v0 b ty s I fs b (ValR V)) X s

/-- `m_close`: the value of a node under an environment. -/
def CloseAt (N : Nat) : Prop := ∀ (v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (n e : W) (V : NM.Val), MIni L T nn N v0 ty b s I fs → CloR ty.pool.ms.at_ I fs n e V → Rea v0 fs V →
  wp (Nm.l_m_close C n e) (MRes L T Sx nn v0 b ty s I fs b (ValR V)) X s

/-- `m_force`: a reference is evaluated. -/
def ForceAt (N : Nat) : Prop := ∀ (v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (r : W) (V : NM.Val), MIni L T nn N v0 ty b s I fs → RefM ty.pool.ms.at_ I fs r V → Rea v0 fs V →
  wp (Nm.l_m_force C r) (MRes L T Sx nn v0 b ty s I fs b (RedR V)) X s

/-- `m_wref`, called by the running machine. -/
def WrefAt (N : Nat) : Prop := ∀ (v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), MIni L T nn N v0 ty b s I fs → WedV fs v → FitsV fs (NM.L2.rowD fs v) → Rea v0 fs (absV fs v) →
  wp (Nm.l_m_wref C (I.V v)) (MRes L T Sx nn v0 b ty s I fs b (RedR (absV fs v))) X s

/-- `m_stab`: a reference that denotes the same, or 0. -/
def StabAt (N : Nat) : Prop := ∀ (v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (r : W) (V : NM.Val), MIni L T nn N v0 ty b s I fs → RefM ty.pool.ms.at_ I fs r V →
  wp (Nm.l_m_stab C r) (MRes L T Sx nn v0 b ty s I fs b fun x σm I' fs' => x = 0 ∨ RefM σm I' fs' x V) X s

/-- The head of a state. -/
inductive HeadM (σm : MSt) (I : IdMap) (fs : State) : Nat → W → W → NM.Val → Prop
  | node {n e : W} {V : NM.Val} : CloR σm I fs n e V → HeadM σm I fs 0 n e V
  | ref {n e : W} {V : NM.Val} : RefM σm I fs n V → HeadM σm I fs 1 n e V
  | const {hk c ls : Nat} : hk = 2 ∨ hk = 3 → c < 2 ^ 27 → ls < fs.atoms.nls → ls < 2 ^ 32 → HeadM σm I fs hk (nw c) (nw ls) (.const (fs.atoms.name c) (fs.atoms.lvls ls))

/-- `m_run`: the machine, on a head and the arguments on the stack above `base`, some of which were there before (`ws`, at the call). -/
def RunAt (N : Nat) : Prop := ∀ (v0 : Nat) (ty : Gh) (b base : W) (s : St σ) (I : IdMap) (fs : State) (hk : Nat) (w n e : W) (ws : List W) (H : NM.Val) (Ds : List NM.Val),
  MIni L T nn N v0 ty b s I fs → w.toNat = hk + 16 * ws.length → HeadM ty.pool.ms.at_ I fs hk n e H → Stk C s.mem b ws → b.toNat = base.toNat + 4 * ws.length → TopOK base →
    RefsM ty.pool.ms.at_ I fs ws Ds → Rea v0 fs (.app H Ds) →
  wp (Nm.l_m_run C w n e) (MRes L T Sx nn v0 base ty s I fs base (RedR (.app H Ds))) X s

/-- **The functions that call each other**, below the clock `N`. -/
structure MK (N : Nat) : Prop where
  rb : RbAt L T Sx nn N
  close : CloseAt L T Sx nn N
  force : ForceAt L T Sx nn N
  wref : WrefAt L T Sx nn N
  stab : StabAt L T Sx nn N
  run : RunAt L T Sx nn N
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {nn N v0 : Nat}
  {ty ty1 : Gh} {b b1 b' kb kb' : W} {s s1 s' : St σ} {I I1 : IdMap} {fs fs1 : State} {P Q : W → MSt → IdMap → State → Prop} {x : W}

theorem MK.zero : MK L T Sx nn 0 :=
  ⟨fun _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _),
    fun _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _)⟩

theorem MIni.wf (h : MIni L T nn N v0 ty b s I fs) : fs.WF := h.pre.pre.wf
theorem MIni.dec {N' : Nat} (h : MIni L T nn N v0 ty b s I fs) (hN : s.dec.clock < N') : MIni L T nn N' v0 ty b s.dec I fs := ⟨hN, h.pre.dec, h.v0⟩

/-- The state after a step. -/
theorem MStep.ini {m : W → W} {φ : HolFfiState σ} {N' : Nat} (h : MStep L T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hv : VOK fs v0) (hN : s1.clock < N') : MIni L T nn N' v0 ty1 b1 s1 I1 fs1 :=
  ⟨hN, h.pre, h.vok hv⟩

theorem MRes.imp (h : MRes L T Sx nn v0 kb ty s I fs b' P x s') (hq : ∀ ty' I' fs', MStep L T Sx nn v0 kb ty s.mem s.ffi I fs ty' b' s' I' fs' → P x ty'.pool.ms.at_ I' fs' → Q x ty'.pool.ms.at_ I' fs') :
    MRes L T Sx nn v0 kb ty s I fs b' Q x s' := by
  obtain ⟨ty', I', fs', h1, h2⟩ := h; exact ⟨ty', I', fs', h1, hq _ _ _ h1 h2⟩

/-- The outcome after an earlier step. -/
theorem MRes.after (h : MStep L T Sx nn v0 kb ty s.mem s.ffi I fs ty1 b1 s1 I1 fs1) (hb : kb.toNat ≤ kb'.toNat) (h' : MRes L T Sx nn v0 kb' ty1 s1 I1 fs1 b' P x s') :
    MRes L T Sx nn v0 kb ty s I fs b' P x s' := by
  obtain ⟨ty', I', fs', h1, h2⟩ := h'; exact ⟨ty', I', fs', h.trans h1 hb, h2⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.Stk.push
