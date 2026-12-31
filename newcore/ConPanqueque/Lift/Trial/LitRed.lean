import ConPanqueque.Lift.Trial.LitSmall

/-!
# Trial: reduction of operations on literals

**`litAt_of`**: `reduce_nat` is `lit2`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat slot4 slot4_shift)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche ConLeche.Rules
open NM.L2 (Atoms LitOps LitCfg VRec VOK K rowD mkNatM mkNatK rawNat2 rawBytes2 natRes2 bools2 litShape litHead natRed2 byteRed2 lit2 whnf2)

variable {σ : Type}

/-! ### The model's side -/

def NatOff (fs : NM.L2.State) (M : Name) (as : List Nat) : Prop := ¬ (as.length = 1 ∧ M = natSuccName ∧ fs.cfg.natLit = true) ∧
  ¬ (as.length = 2 ∧ M ∈ natBinOpNames ∧ fs.cfg.natLit = true ∧ (M = natBeqName ∨ M = natBleName → bools2 fs = true))

def BytOff (fs : NM.L2.State) (M : Name) (as : List Nat) : Prop := ¬ (as.length = 1 ∧ M = byteArraySizeName ∧ fs.cfg.byteLit = true) ∧
  ¬ (as.length = 2 ∧ M = byteArrayGetAsNatName ∧ fs.cfg.byteLit = true)

theorem byte_off {fs : NM.L2.State} {M : Name} {as : List Nat} (h : M = natSuccName ∨ M ∈ natBinOpNames) : BytOff fs M as := by
  refine ⟨fun ⟨_, e, _⟩ => ?_, fun ⟨_, e, _⟩ => ?_⟩ <;> rw [e] at h <;> exact absurd h (by decide)

section
variable {wh : Nat × Nat → Nat → K Nat} {fs fs1 fs2 : NM.L2.State} {v : Nat}

theorem runs_ite_l {α : Type} {c : Prop} [Decidable c] {k k' : Nat × Nat → K α} {o : α} (hc : c) (h : Runs k fs o fs1) : Runs (fun i => if c then k i else k' i) fs o fs1 :=
  h.eq fun _ => congrArg (fun z : K α => z fs) (ite_eq_left hc)

theorem runs_ite_r {α : Type} {c : Prop} [Decidable c] {k k' : Nat × Nat → K α} {o : α} (hc : ¬ c) (h : Runs k' fs o fs1) : Runs (fun i => if c then k i else k' i) fs o fs1 :=
  h.eq fun _ => congrArg (fun z : K α => z fs) (ite_eq_right hc)

theorem runs_natOff (h : ∀ M as, litShape fs v = some (M, as) → NatOff fs M as) : Runs (fun i => natRed2 litOps (wh i) v) fs none fs := by
  refine (Runs.read (fun s => (litShape s v, s.cfg.natLit, bools2 s)) fs).bind ?_
  dsimp only
  split
  · rename_i M a e
    have := (h _ _ e).1
    exact runs_ite_r (fun c => this ⟨rfl, c.1, c.2⟩) (.pure _ _)
  · rename_i M a b e
    have := (h _ _ e).2
    exact runs_ite_r (fun c => this ⟨rfl, c.1, c.2.1, c.2.2⟩) (.pure _ _)
  · exact .pure _ _

theorem runs_bytOff (h : ∀ M as, litShape fs v = some (M, as) → BytOff fs M as) : Runs (fun i => byteRed2 litOps (wh i) v) fs none fs := by
  refine (Runs.read (fun s => (litShape s v, s.cfg.byteLit)) fs).bind ?_
  dsimp only
  split
  · rename_i M a e
    have := (h _ _ e).1
    exact runs_ite_r (fun c => this ⟨rfl, c.1, c.2⟩) (.pure _ _)
  · rename_i M a b e
    have := (h _ _ e).2
    exact runs_ite_r (fun c => this ⟨rfl, c.1, c.2⟩) (.pure _ _)
  · exact .pure _ _

theorem runs_lit_some {r : Nat} (h : Runs (fun i => natRed2 litOps (wh i) v) fs (some r) fs1) : Runs (fun i => lit2 litOps (wh i) v) fs (some r) fs1 :=
  h.bind (.pure _ _)

theorem runs_lit_byte {o : Option Nat} (h : Runs (fun i => natRed2 litOps (wh i) v) fs none fs1) (h' : Runs (fun i => byteRed2 litOps (wh i) v) fs1 o fs2) :
    Runs (fun i => lit2 litOps (wh i) v) fs o fs2 := h.bind h'

/-- `Nat.succ`. -/
theorem runs_succ {a w : Nat} (hs : litShape fs v = some (natSuccName, [a])) (hl : fs.cfg.natLit = true) (h1 : Runs (fun i => wh i a) fs w fs1) :
    (rawNat2 fs1 w = none → Runs (fun i => natRed2 litOps (wh i) v) fs none fs1) ∧
    ∀ n r, rawNat2 fs1 w = some n → Runs (fun _ => mkNatK litOps (n + 1)) fs1 (some r) fs2 → Runs (fun i => natRed2 litOps (wh i) v) fs (some r) fs2 := by
  have key : ∀ {o : Option Nat} {fs' : NM.L2.State}, Runs (fun _ => match rawNat2 fs1 w with | some n => mkNatK litOps (n + 1) | none => (pure none : K (Option Nat))) fs1 o fs' →
      Runs (fun i => natRed2 litOps (wh i) v) fs o fs' := fun {o fs'} h => by
    refine (Runs.read (fun s => (litShape s v, s.cfg.natLit, bools2 s)) fs).bind ?_
    dsimp only
    rw [hs, hl]
    dsimp only
    refine runs_ite_l ⟨rfl, rfl⟩ ?_
    exact h1.bind ((Runs.read (fun s => rawNat2 s w) fs1).bind h)
  refine ⟨fun e => key ?_, fun n r e h => key ?_⟩
  · rw [e]; exact .pure _ _
  · rw [e]; exact h

/-- An operation on two numbers. -/
theorem runs_bin {M : Name} {a b wa : Nat} (hs : litShape fs v = some (M, [a, b])) (hM : M ∈ natBinOpNames) (hl : fs.cfg.natLit = true)
    (hb : M = natBeqName ∨ M = natBleName → bools2 fs = true) (h1 : Runs (fun i => wh i a) fs wa fs1) :
    (rawNat2 fs1 wa = none → Runs (fun i => natRed2 litOps (wh i) v) fs none fs1) ∧
    ∀ n, rawNat2 fs1 wa = some n → ∀ {wb : Nat}, Runs (fun i => wh i b) fs1 wb fs2 →
      (rawNat2 fs2 wb = none → Runs (fun i => natRed2 litOps (wh i) v) fs none fs2) ∧
      ∀ n' r fs3, rawNat2 fs2 wb = some n' → Runs (fun _ => natRes2 litOps (natOpResult M n n')) fs2 (some r) fs3 → Runs (fun i => natRed2 litOps (wh i) v) fs (some r) fs3 := by
  have key : ∀ {o : Option Nat} {fs' : NM.L2.State}, Runs (fun i => match rawNat2 fs1 wa with
      | none => (pure none : K (Option Nat))
      | some n₁ => wh i b >>= fun wb => K.read (fun s => rawNat2 s wb) >>= fun o₂ => match o₂ with | none => pure none | some n₂ => natRes2 litOps (natOpResult M n₁ n₂)) fs1 o fs' →
      Runs (fun i => natRed2 litOps (wh i) v) fs o fs' := fun {o fs'} h => by
    refine (Runs.read (fun s => (litShape s v, s.cfg.natLit, bools2 s)) fs).bind ?_
    dsimp only
    rw [hs, hl]
    dsimp only
    refine runs_ite_l ⟨hM, rfl, hb⟩ ?_
    exact h1.bind ((Runs.read (fun s => rawNat2 s wa) fs1).bind h)
  refine ⟨fun e => key ?_, fun n e wb h2 => ⟨fun e2 => key ?_, fun n' r fs3 e2 h3 => key ?_⟩⟩
  · rw [e]; exact .pure _ _
  · rw [e]; refine h2.bind ((Runs.read (fun s => rawNat2 s wb) fs2).bind ?_); rw [e2]; exact .pure _ _
  · rw [e]; refine h2.bind ((Runs.read (fun s => rawNat2 s wb) fs2).bind ?_); rw [e2]; exact h3

/-- `ByteArray.size`. -/
theorem runs_size {a w : Nat} (hs : litShape fs v = some (byteArraySizeName, [a])) (hl : fs.cfg.byteLit = true) (h1 : Runs (fun i => wh i a) fs w fs1) :
    (rawBytes2 fs1 w = none → Runs (fun i => byteRed2 litOps (wh i) v) fs none fs1) ∧
    ∀ d r, rawBytes2 fs1 w = some d → Runs (fun _ => mkNatK litOps d.size) fs1 (some r) fs2 → Runs (fun i => byteRed2 litOps (wh i) v) fs (some r) fs2 := by
  have key : ∀ {o : Option Nat} {fs' : NM.L2.State}, Runs (fun _ => match rawBytes2 fs1 w with | some b => mkNatK litOps b.size | none => (pure none : K (Option Nat))) fs1 o fs' →
      Runs (fun i => byteRed2 litOps (wh i) v) fs o fs' := fun {o fs'} h => by
    refine (Runs.read (fun s => (litShape s v, s.cfg.byteLit)) fs).bind ?_
    dsimp only
    rw [hs, hl]
    dsimp only
    refine runs_ite_l ⟨rfl, rfl⟩ ?_
    exact h1.bind ((Runs.read (fun s => rawBytes2 s w) fs1).bind h)
  refine ⟨fun e => key ?_, fun n r e h => key ?_⟩
  · rw [e]; exact .pure _ _
  · rw [e]; exact h

/-- A byte of an array. -/
theorem runs_get {a b wa : Nat} (hs : litShape fs v = some (byteArrayGetAsNatName, [a, b])) (hl : fs.cfg.byteLit = true) (h1 : Runs (fun i => wh i a) fs wa fs1) :
    (rawBytes2 fs1 wa = none → Runs (fun i => byteRed2 litOps (wh i) v) fs none fs1) ∧
    ∀ d, rawBytes2 fs1 wa = some d → ∀ {wb : Nat}, Runs (fun i => wh i b) fs1 wb fs2 →
      (rawNat2 fs2 wb = none → Runs (fun i => byteRed2 litOps (wh i) v) fs none fs2) ∧
      ∀ n r fs3, rawNat2 fs2 wb = some n → Runs (fun _ => mkNatK litOps (byteGetAsNat d n)) fs2 (some r) fs3 → Runs (fun i => byteRed2 litOps (wh i) v) fs (some r) fs3 := by
  have key : ∀ {o : Option Nat} {fs' : NM.L2.State}, Runs (fun i => match rawBytes2 fs1 wa with
      | none => (pure none : K (Option Nat))
      | some d => wh i b >>= fun wi => K.read (fun s => rawNat2 s wi) >>= fun o₂ => match o₂ with | none => pure none | some n => mkNatK litOps (byteGetAsNat d n)) fs1 o fs' →
      Runs (fun i => byteRed2 litOps (wh i) v) fs o fs' := fun {o fs'} h => by
    refine (Runs.read (fun s => (litShape s v, s.cfg.byteLit)) fs).bind ?_
    dsimp only
    rw [hs, hl]
    dsimp only
    refine runs_ite_l ⟨rfl, rfl⟩ ?_
    exact h1.bind ((Runs.read (fun s => rawBytes2 s wa) fs1).bind h)
  refine ⟨fun e => key ?_, fun n e wb h2 => ⟨fun e2 => key ?_, fun n' r fs3 e2 h3 => key ?_⟩⟩
  · rw [e]; exact .pure _ _
  · rw [e]; refine h2.bind ((Runs.read (fun s => rawNat2 s wb) fs2).bind ?_); rw [e2]; exact .pure _ _
  · rw [e]; refine h2.bind ((Runs.read (fun s => rawNat2 s wb) fs2).bind ?_); rw [e2]; exact h3
end

/-! ### The machine's side -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- One is a number. -/
theorem _root_.ConPanqueque.Lift.Stores.EPre.one (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) : NumL fs.atoms 1 1 := by
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  exact ⟨2, 1, .inl ⟨rfl, rfl, by decide⟩, (h3.nat 1).mpr (by decide), h3.natV 1 (by decide)⟩

/-- The words of a byte array. -/
theorem _root_.ConPanqueque.Lift.Stores.EPre.byt (hB : DomBl C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v x : Nat} (h0 : 0 < v) (hr : fs.vals[v]? = some (.lit 5 x)) :
    ∃ p d, ld32 C s.mem (I.V v <<< (5 : Nat)) = some (nw x) ∧ ld64 C s.mem (126701535232 + nw x <<< (3 : Nat)) = some p ∧ rawBytes2 fs v = some d ∧
      ld32 C s.mem p = some (nw d.size) ∧ d.size < 2 ^ 32 ∧ ∀ n, n < d.size → ld32 C s.mem (p + 8 + nw n <<< (2 : Nat)) = some (nw (byteGetAsNat d n)) := by
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  have hl : fs.atoms.litR 5 x := h.wf.rows v _ hr
  obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.byt x).mp hl
  obtain ⟨d, d1, d2⟩ := h3.bytV x x0 x1 x2
  obtain ⟨g3, -⟩ := h.vrow h0 hr rfl
  have n1 := h2.n1; have e2 := h2.e2
  obtain ⟨r1, r2, r3⟩ := h2.rg x x0 x1
  obtain ⟨a1, a2, a3⟩ := h2.adr x0 x1
  have hb := bli_toNat (i := x) (by omega)
  have hlen : (B x).length = d.size := by rw [d2, List.length_map, Array.length_toList]; rfl
  refine ⟨nw (P x), d, g3, ?_, ?_, ?_, by omega, fun n hn => ?_⟩
  · show ld64 C s.mem (bli x) = _
    rw [ld64, ite_eq_left (hB.pool _ (by omega) (by omega) (by omega)), h2.row x x0 x1]
  · unfold rawBytes2; rw [NM.L2.rowD_of hr]; dsimp only; rw [d1]
  · rw [ld32_eq C _ (by omega), align8_lo (by omega), ite_eq_left (hB.pool _ (by omega) (by omega) (by omega)), ite_eq_left (by omega), h2.hd x x0 x1, hdW,
      lo32_or_shl (by rw [nw_toNat (by omega)]; omega), hlen]
  · rw [slot4_shift, nw_toNat (by omega)]
    have hg : (B x)[n]? = some (byteGetAsNat d n) := by
      rw [d2, List.getElem?_map, Array.getElem?_toList]
      unfold byteGetAsNat
      rw [dite_eq_left hn]
      have : d.data[n]? = some (d.data[n]'hn) := Array.getElem?_eq_getElem hn
      rw [this]; rfl
    exact (h2.el x x0 x1 n _ hg).1

theorem _root_.ConPanqueque.Lift.Stores.EPre.notByt (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (hk : ∀ x, r ≠ .lit 5 x) : rawBytes2 fs v = none := by
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  unfold rawBytes2; rw [NM.L2.rowD_of hr]
  cases r with
  | lit k x =>
    have hl : fs.atoms.litR k x := h.wf.rows v _ hr
    dsimp only
    rcases h3.oth k x hl with rfl | rfl | rfl | rfl
    · rw [h3.natV x ((h3.nat x).mp hl)]
    · obtain ⟨x0, x1⟩ := (h3.big x).mp hl
      rw [h3.bigV x x0 x1]
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.str x).mp hl
      obtain ⟨z, z1, -⟩ := h3.strV x x0 x1 x2
      rw [z1]
    · exact absurd rfl (hk x)
  | _ => rfl

theorem raw_le (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {fs1 : NM.L2.State} (hle : fs.Le fs1) {v x : Nat} (hr : fs.vals[v]? = some (.lit 5 x)) : rawBytes2 fs1 v = rawBytes2 fs v := by
  have hl : fs.atoms.litR 5 x := h.wf.rows v _ hr
  unfold rawBytes2
  rw [NM.L2.rowD_of hr, NM.L2.rowD_of (hle.vals v _ hr)]
  dsimp only
  rw [(hle.atoms.lit 5 x hl).2]

theorem ops_mem {i : Nat} {M : Name} (h : opNs[i]? = some M) : M ∈ natBinOpNames ∧ ((i = 4 ∨ i = 5) ↔ (M = natBeqName ∨ M = natBleName)) := by
  have ho : i < 14 := (List.getElem?_eq_some_iff.mp h).1
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := Option.some.inj h <;> decide

theorem mem_ops {M : Name} (h : M ∈ natBinOpNames) : ∃ i : Nat, i < 14 ∧ opNs[i]? = some M := by
  have h : M ∈ opNs := (by decide : ∀ M ∈ natBinOpNames, M ∈ opNs) M h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  exact ⟨i, (List.getElem?_eq_some_iff.mp hi).1, hi⟩

set_option maxHeartbeats 8000000 in
/-- **`reduce_nat`**. -/
theorem litAtV_of (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn)
    (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) {Sx : Nat → NM.L2.Steps} (hSx : ∀ i wh v, (Sx i).lit wh v = lit2 litOps wh v) {N : Nat}
    (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N) : 
    ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v →
      wp (Nm.l_reduce_nat C (I.V v)) (OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v)) X s := by
  intro ty b s I fs v hN h hv
  have hN := Nat.le_of_lt hN
  have hR : ∀ {o : Option Nat} {fs' : NM.L2.State}, Runs (fun i => lit2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs o fs' → Runs (litR (lvlOps slot) Sx v) fs o fs' :=
    fun h => h.eq fun i => congrArg (fun z : K (Option Nat) => z fs) (hSx i.1 _ v)
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  -- the ends
  have noE : ∀ {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh}, EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 →
      Runs (fun i => lit2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs none fs1 → OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s1 :=
    fun hst hr => ⟨none, _, _, _, ⟨hR hr, fun _ e => (nomatch e), rfl⟩, hst⟩
  have yesE : ∀ {s1 s2 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh} {z : W} {P : Nat → NM.L2.State → IdMap → Prop}, EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 →
      ERes (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 P s2 →
      (∀ r fs' I', P r fs' I' → Runs (fun i => lit2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs (some r) fs' ∧ VOK fs' r ∧ z = I'.V r) →
      OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) z s2 := fun hst ⟨r, fs', I', ty', p, q⟩ hP => by
    obtain ⟨p1, p2, p3⟩ := hP _ _ _ p
    exact ⟨some r, fs', I', ty', ⟨hR p1, fun r' e => by obtain rfl := Option.some.inj e; exact p2, p3⟩, hst.trans q⟩
  have no0 : (∀ M as, litShape fs v = some (M, as) → NatOff fs M as ∧ BytOff fs M as) → OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s := fun q =>
    noE (.refl h) (runs_lit_byte (runs_natOff fun M as e => (q M as e).1) (runs_bytOff fun M as e => (q M as e).2))
  dsimp only [Nm.l_reduce_nat, Nm.s_reduce_nat]
  refine wp_ev (a := tagW r) (by exact g1) (wp_ite (fun q => wp_pure (no0 fun M as e => ?_)) fun q => ?_)
  · unfold litShape at e
    rw [NM.L2.rowD_of hr] at e
    cases r with
    | app hd as => exact absurd rfl q
    | _ => exact nomatch e
  obtain ⟨hd, as, rfl⟩ := tagW_app g2 (Decidable.byContradiction q)
  clear q g1 g2
  obtain ⟨l1, ⟨w', w1, w2⟩, p, p1, p2, p3⟩ := h.vspine hv.1 hr
  have ln : ∀ {n : Nat}, n < 2 ^ 32 → (nw as.length = nw n ↔ as.length = n) := fun hn => ⟨fun e => nw_inj (by omega) hn e, fun e => by rw [e]⟩
  obtain ⟨⟨hhd, hargs⟩, -, -⟩ := h.wf.rows v _ hr
  have hhv : VOK fs hd := ⟨hhd.1, Nat.lt_trans hhd.2 hv.2⟩
  have hrh : fs.vals[hd]? = some (fs.vals[hd]'hhv.2) := Array.getElem?_eq_getElem hhv.2
  generalize fs.vals[hd]'hhv.2 = rh at hrh
  have hsh : litShape fs v = (litHead fs rh).map (·, as) := by unfold litShape; rw [NM.L2.rowD_of hr]; dsimp only; rw [NM.L2.rowD_of hrh]
  refine wp_ev (a := w') (by exact w1) ?_
  rw [w2]
  refine wp_ite (fun q => wp_pure (no0 fun M as' e => ?_)) fun q => ?_
  · have q : 2 < as.length := by
      have q := BitVec.lt_def.mp q
      rw [nw_toNat (by omega), show (2 : W).toNat = 2 from rfl] at q; exact q
    rw [hsh] at e
    obtain ⟨M', -, e⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨⟨fun c => by have := c.1; omega, fun c => by have := c.1; omega⟩, ⟨fun c => by have := c.1; omega, fun c => by have := c.1; omega⟩⟩
  have l2 : as.length ≤ 2 := by
    rw [BitVec.lt_def, nw_toNat (by omega), show (2 : W).toNat = 2 from rfl] at q; omega
  clear q
  obtain ⟨t1, t2⟩ := h.vtag hhv.1 hrh
  refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_ev (a := tagW rh) (by exact t1) (wp_ite (fun q => wp_pure (no0 fun M as' e => ?_)) fun q => ?_))
  · rw [hsh] at e
    cases rh with
    | const c ls => exact absurd rfl q
    | _ => exact nomatch e
  obtain ⟨c, ls, rfl⟩ := tagW_const t2 (Decidable.byContradiction q)
  clear q t1
  obtain ⟨c1, c2, -⟩ := h.vrow hhv.1 hrh rfl
  have hc27 : c < 2 ^ 27 := t2.1
  refine wp_ev (a := nw ls) (by exact c2) (wp_ite (fun q => ?_) fun q => wp_pure (no0 fun M as' e => ?_))
  case refine_2 =>
    rw [hsh, litHead, ite_eq_right fun e => q (by rw [e]; rfl)] at e
    exact nomatch e
  obtain rfl : ls = 0 := nw_inj (by have := t2.2; omega) (by decide) q
  clear q c2
  replace hsh : litShape fs v = some (fs.atoms.name c, as) := by rw [hsh, litHead, ite_eq_left rfl]; rfl
  have nmE : ∀ {c' : Nat} {M : Name}, c' < 2 ^ 27 → fs.atoms.name c' = M → (nw c = nw c' ↔ fs.atoms.name c = M) := fun h1 h2 =>
    ⟨fun e => by rw [nw_inj (by omega) (by omega) e, h2], fun e => by rw [hMj.name _ _ _ _ _ h _ _ (e.trans h2.symm)]⟩
  have no1 : NatOff fs (fs.atoms.name c) as → BytOff fs (fs.atoms.name c) as → OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s := fun q1 q2 =>
    no0 fun M as' e => by rw [hsh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨q1, q2⟩
  -- the shape survives the steps
  have shL : ∀ {fs1 : NM.L2.State}, fs.Le fs1 → litShape fs1 v = some (fs.atoms.name c, as) := fun hle => by
    unfold litShape
    rw [NM.L2.rowD_of (hle.vals v _ hr)]; dsimp only
    rw [NM.L2.rowD_of (hle.vals hd _ hrh), litHead, ite_eq_left rfl, hle.atoms.name]; rfl
  -- `whnf` of an argument
  have wn : ∀ {ty1 : Gh} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {x : Nat} {α : Type} {k : W → PM σ α} {Q : α → St σ → Prop}, s1.clock ≤ N →
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 → VOK fs1 x →
      (∀ w ty2 s2 I2 fs2, s2.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 → Runs (fun i => whnf2 (lvlOps slot) (Sx i.1) i.2 x) fs1 w fs2 → VOK fs2 w →
        wp (k (I2.V w)) Q X s2) → wp ((Fd C Nm.prog (nm [119, 104, 110, 102]) [I1.V x]).call k PM.throw) Q X s1 := fun {ty1 s1 I1 fs1 x α k Q} hc hst hx hk => by
    rw [Fd_whnf hctx]
    refine wp_callC (N := N) hc (fun hl => hWn ty1 b s1.dec I1 fs1 x hl hst.pre.dec hx) ?_
    rintro _ s2 hc2 ⟨w, fs2, I2, ty2, ⟨r1, r2, rfl⟩, r3⟩
    exact hk w ty2 s2 I2 fs2 hc2 r3 r1 r2
  have hcfg := hG h.tab
  obtain ⟨fN, fN1, fN2⟩ := hcfg.natLit
  obtain ⟨fB, fB1, fB2⟩ := hcfg.byteLit
  refine wp_ev (a := nw c) (by exact c1) (wp_retS (wp_seqI (fun vs s' => vs = [nw c, I.V hd, nw as.length, I.V v] ∧ s = s' ∧ as.length ≠ 1)
    (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun e => q ((ln (n := 1) (by decide)).mpr e)⟩) ?_))
  · -- one argument
    have q := (ln (n := 1) (by decide)).mp q
    obtain ⟨a, rfl⟩ : ∃ a, as = [a] := List.length_eq_one_iff.mp q
    have ha : VOK fs a := ⟨(hargs a (List.mem_singleton_self a)).1, Nat.lt_trans (hargs a (List.mem_singleton_self a)).2 hv.2⟩
    have hla := h.vlast hv.1 hr (x := a) rfl
    obtain ⟨⟨u1, u2⟩, u3⟩ := hcfg.succ
    obtain ⟨cz, ⟨z1, z2⟩, z3⟩ := hcfg.size
    refine wp_ev (a := nw fs.cfg.natSucc) (by exact u1) (wp_seqI (fun vs s' => vs = [nw c, I.V hd, nw [a].length, I.V v] ∧ s = s' ∧ fs.atoms.name c ≠ natSuccName)
      (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun e => q ((nmE u2 u3).mpr e)⟩) ?_)
    · -- `Nat.succ`
      have hM := (nmE u2 u3).mp q
      rw [hM] at hsh shL no1
      have bo : BytOff fs natSuccName [a] := byte_off (.inl rfl)
      refine wp_ev (a := fN) (by exact fN1) (wp_ite (fun q => wp_pure (no1 ⟨fun e => ?_, fun e => absurd e.1 (by simp)⟩ bo)) fun q => ?_)
      · rw [fN2.mp q] at e; exact nomatch e.2.2
      have hl : fs.cfg.natLit = true := by
        cases e : fs.cfg.natLit with
        | true => rfl
        | false => exact absurd (fN2.mpr e) q
      refine wp_ev (a := I.V a) (by exact hla) (wn hN (.refl h) ha fun w ty1 s1 I1 fs1 hc1 hst run hw1 => ?_)
      have bo1 : Runs (fun i => byteRed2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs1 none fs1 := runs_bytOff fun M as' e => by
        rw [shL hst.le] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact byte_off (.inl rfl)
      refine wp_popS (wp_call ((nat_num_eng (s := s1.dec) hG hMj hst.pre.dec hw1).imp ?_ fun _ _ _ x => wp_throw x))
      rintro x _ ⟨rfl, hx⟩
      have hst1 := hst.at (s' := s1.dec) rfl rfl
      cases hn : rawNat2 fs1 w with
      | none =>
        rw [hn] at hx
        obtain rfl : x = _ := hx
        exact wp_ite (fun _ => wp_pure (noE hst1 (runs_lit_byte ((runs_succ (fs2 := fs1) hsh hl run).1 hn) bo1))) fun q => absurd rfl q
      | some n =>
        rw [hn] at hx
        obtain ⟨x1, x2⟩ := hx
        refine wp_ite (fun q => absurd q x1) fun _ => ?_
        have done : ∀ {z : W} {s2 : St σ}, ERes (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 (fun r fs' I' => Runs (fun _ => mkNatK litOps (n + 1)) fs1 (some r) fs' ∧ VOK fs' r ∧ z = I'.V r) s2 →
            OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) z s2 := fun hr2 =>
          yesE hst hr2 fun r fs' I' ⟨m1, m2, m3⟩ => ⟨runs_lit_some ((runs_succ hsh hl run).2 n r hn m1), m2, m3⟩
        refine wp_ite (fun q => ?_) fun q => ?_
        · obtain ⟨-, rfl, n1⟩ := (EPre.numV hV hst.pre x2).resolve_right (by have q := BitVec.lt_def.mp q; rw [show (4294967295 : W).toNat = 4294967295 from rfl] at q; omega)
          have q := BitVec.lt_def.mp q
          rw [nw_toNat n1, show (4294967295 : W).toNat = 4294967295 from rfl] at q
          have e1 : nw n + 1 = nw (n + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, nw_toNat n1, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
          rw [e1]
          exact wp_popS (wp_call ((intern_nat_eng (s := s1.dec.dec) hV hst1.pre.dec (n := n + 1) (by omega)).imp
            (fun z s2 hr2 => wp_pure (done (hr2.imp fun r fs' I' ⟨m1, m2, m3⟩ => ⟨runs_mk m1, m2, m3⟩))) fun _ _ _ x => wp_throw x))
        · refine wp_popS ?_
          show wp (PM.call (Fd C Nm.prog (nm [110, 97, 116, 95, 98, 105, 103, 95, 111, 112]) [0, x, 1]) _ _) _ _ _
          rw [Fd_nat_big_op hctx]
          exact (wp_call ((nat_big_op_eng (s := s1.dec.dec) hV hG hB hS hst1.pre.dec (op := 0) (N := natAddName) rfl x2 hst.pre.one (fun e => absurd e (by decide))).imp
            (fun z s2 hr2 => wp_pure (done (hr2.imp fun r fs' I' ⟨m1, m2, m3⟩ => ⟨m1, m2, m3⟩))) fun _ _ _ x => wp_throw x))
    · -- `ByteArray.size`
      rintro _ _ ⟨rfl, rfl, hM⟩
      have no : NatOff fs (fs.atoms.name c) [a] := ⟨fun e => hM e.2.1, fun e => absurd e.1 (by simp)⟩
      refine wp_ev (a := nw cz) (by exact z1) (wp_seqI (fun vs s' => OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s')
        (wp_ite (fun q => ?_) fun q => wp_pure (no1 no ⟨fun e => q ((nmE z2 z3).mpr e.2.1), fun e => absurd e.1 (by simp)⟩)) fun vs s' e => wp_pure e)
      have hM' := (nmE z2 z3).mp q
      rw [hM'] at hsh shL no1 no
      refine wp_ev (a := fB) (by exact fB1) (wp_ite (fun q => wp_pure (no1 no ⟨fun e => ?_, fun e => absurd e.1 (by simp)⟩)) fun q => ?_)
      · rw [fB2.mp q] at e; exact nomatch e.2.2
      have hl : fs.cfg.byteLit = true := by
        cases e : fs.cfg.byteLit with
        | true => rfl
        | false => exact absurd (fB2.mpr e) q
      have no2 : Runs (fun i => natRed2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs none fs := runs_natOff fun M as' e => by
        rw [hsh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact no
      refine wp_ev (a := I.V a) (by exact hla) (wn hN (.refl h) ha fun w ty1 s1 I1 fs1 hc1 hst run hw1 => ?_)
      have hrw : fs1.vals[w]? = some (fs1.vals[w]'hw1.2) := Array.getElem?_eq_getElem hw1.2
      generalize fs1.vals[w]'hw1.2 = rw' at hrw
      obtain ⟨k1, k2⟩ := hst.pre.vtag hw1.1 hrw
      refine wp_ev (a := tagW rw') (by exact k1) (wp_ite (fun q => ?_) fun q => wp_pure (noE hst (runs_lit_byte no2 ((runs_size (fs2 := fs1) hsh hl run).1 (hst.pre.notByt hrw fun x e => q (by rw [e]; rfl))))))
      obtain ⟨x, rfl⟩ : ∃ x, rw' = .lit 5 x := by
        cases rw' with
        | lit k x => exact ⟨x, by rw [nw_inj (a := k) (b := 5) (by have := k2.2.1; omega) (by decide) q]⟩
        | _ => exact absurd q (by simp only [tagW]; decide)
      obtain ⟨p, d, y1, y2, y3, y4, y5, -⟩ := hst.pre.byt hBl hw1.1 hrw
      refine wp_ev (a := nw x) (by exact y1) (wp_popS (wp_call ?_))
      dsimp only [Nm.l_blob_ptr, Nm.s_blob_ptr]
      refine wp_ev (a := p) (by exact y2) (wp_pure (wp_ev (a := nw d.size) (by exact y4) (wp_popS (wp_call ((mk_small_eng (s := s1.dec.dec) hV hB hS hst.pre.dec.dec (nw d.size)).imp
        (fun z s2 hr2 => wp_pure ?_) fun _ _ _ x => wp_throw x)))))
      refine yesE hst hr2 fun r fs' I' ⟨m1, m2, m3⟩ => ⟨runs_lit_byte no2 ((runs_size hsh hl run).2 d r y3 (runs_mk ?_)), m2, m3⟩
      rw [nw_toNat y5] at m1; exact m1
  -- two arguments
  rintro _ _ ⟨rfl, rfl, l3⟩
  refine wp_ite (fun q => wp_pure (no1 ⟨fun e => l3 e.1, fun e => q (by show nw as.length = 2; rw [e.1]; rfl)⟩ ⟨fun e => l3 e.1, fun e => q (by show nw as.length = 2; rw [e.1]; rfl)⟩)) fun q => ?_
  have l4 : as.length = 2 := (ln (n := 2) (by decide)).mp (Decidable.byContradiction q)
  obtain ⟨a, a', rfl⟩ : ∃ a a', as = [a, a'] := by
    match as, l4 with
    | [a, a'], _ => exact ⟨a, a', rfl⟩
  clear q l3 l2 l1 w1 w2
  have ha : VOK fs a := ⟨(hargs a (by simp)).1, Nat.lt_trans (hargs a (by simp)).2 hv.2⟩
  have ha' : VOK fs a' := ⟨(hargs a' (by simp)).1, Nat.lt_trans (hargs a' (by simp)).2 hv.2⟩
  -- the second argument, later
  have la' : ∀ {ty1 : Gh} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State}, EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 →
      ld32 C s1.mem (I.V v <<< (5 : Nat) + 4) = some (I1.V a') ∧ VOK fs1 a' := fun {ty1 s1 I1 fs1} hst => by
    have := hst.pre.vlast hv.1 (hst.le.vals v _ hr) (x := a') rfl
    rw [hst.ext.V v hv.2] at this
    exact ⟨this, ha'.1, Nat.lt_of_lt_of_le ha'.2 hst.grow.vals⟩
  obtain ⟨cg, ⟨z1, z2⟩, z3⟩ := hcfg.get
  refine wp_popS (wp_seqI (fun vs s' => ∃ i : Nat, vs = [nw i, nw c, I.V hd, nw [a, a'].length, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧
      ((i < 14 ∧ opNs[i]? = some (fs.atoms.name c)) ∨ (i = 14 ∧ fs.atoms.name c ∉ natBinOpNames))) (wp_popS ?_) ?_)
  · refine wp_while (fun vs s' => ∃ i : Nat, i < 14 ∧ vs = [68719477272 + nw i <<< (3 : Nat), nw i, nw c, I.V hd, nw [a, a'].length, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧
      ∀ j, j < i → opNs[j]? ≠ some (fs.atoms.name c)) ?_ ⟨0, by decide, rfl, rfl, rfl, hN, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rintro _ s' ⟨i, hi, rfl, e1, e2, e3, e4⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    obtain ⟨M, hM⟩ : ∃ M, opNs[i]? = some M := ⟨_, List.getElem?_eq_getElem (l := opNs) (show i < opNs.length from hi)⟩
    obtain ⟨c', ⟨v1, v2⟩, v3, -⟩ := hcfg.ops i M hM
    have e3' : s'.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) e3
    refine wp_ev (a := nw c') (by show ld64 C s'.mem _ = _; rw [e1]; exact v1) (wp_seqI (fun vs s2 => vs = [68719477272 + nw i <<< (3 : Nat), nw i, nw c, I.V hd, nw [a, a'].length, I.V v] ∧
      s'.dec = s2 ∧ opNs[i]? ≠ some (fs.atoms.name c)) (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨rfl, rfl, fun e => ?_⟩) ?_)
    · exact ⟨i, rfl, e1, e2, e3', .inl ⟨hi, by rw [hM, (nmE v2 v3).mp q.symm]⟩⟩
    · rw [hM] at e
      exact q ((nmE v2 v3).mpr (Option.some.inj e).symm).symm
    · rintro _ _ ⟨rfl, rfl, e5⟩
      have ei : nw i + 1 = nw (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
      have ep : 68719477272 + nw i <<< (3 : Nat) + 8 = 68719477272 + nw (i + 1) <<< (3 : Nat) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat (show i < 2 ^ 32 by omega), nw_toNat (show i + 1 < 2 ^ 32 by omega),
          show (68719477272 : W).toNat = 68719477272 from rfl, show (8 : W).toNat = 8 from rfl]; omega
      have e6 : ∀ j, j < i + 1 → opNs[j]? ≠ some (fs.atoms.name c) := fun j hj => by
        by_cases e : j = i
        · rw [e]; exact e5
        · exact e4 j (by omega)
      show wp (if nw i + 1 = 14 then PM.pure (SR.brk [68719477272 + nw i <<< (3 : Nat) + 8, nw i + 1, nw c, I.V hd, nw [a, a'].length, I.V v])
        else PM.pure (SR.norm [68719477272 + nw i <<< (3 : Nat) + 8, nw i + 1, nw c, I.V hd, nw [a, a'].length, I.V v])) _ _ _
      rw [ei, ep]
      refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨i + 1, ?_, rfl, e1, e2, e3', e6⟩
      · have q : i + 1 = 14 := nw_inj (by omega) (by decide) q
        refine ⟨i + 1, rfl, e1, e2, e3', .inr ⟨q, fun hm => ?_⟩⟩
        obtain ⟨j, j1, j2⟩ := mem_ops hm
        exact e6 j (by omega) j2
      · have : i + 1 ≠ 14 := fun e => q (by rw [e]; rfl)
        omega
  rintro _ s1 ⟨i, rfl, e1, e2, hc1, hop⟩
  have hst0 := (EStep.refl h).at e1 e2
  have hi14 : i ≤ 14 := by omega
  have no1' : NatOff fs (fs.atoms.name c) [a, a'] → BytOff fs (fs.atoms.name c) [a, a'] → OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s1 := fun q1 q2 =>
    noE hst0 (runs_lit_byte (runs_natOff fun M as' e => by rw [hsh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact q1)
      (runs_bytOff fun M as' e => by rw [hsh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact q2))
  have p4 := p3 0 a rfl
  refine wp_ev (a := p) (by show ld32 C s1.mem _ = _; rw [e1]; exact p1) (wp_ev (a := I.V a) (by show ld32 C s1.mem _ = _; rw [e1]; rw [slot4_zero] at p4; exact p4) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [I.V a, nw i, nw c, I.V hd, nw [a, a'].length, I.V v] ∧ s1 = s' ∧ i < 14 ∧ opNs[i]? = some (fs.atoms.name c)) (wp_ite (fun q => ?_) fun q => ?_) ?_
  · -- `ByteArray.get`
    obtain ⟨-, hm⟩ := hop.resolve_left fun e => by have := nw_inj (a := i) (b := 14) (by omega) (by decide) q; omega
    have no : NatOff fs (fs.atoms.name c) [a, a'] := ⟨fun e => absurd e.1 (by simp), fun e => hm e.2.1⟩
    refine wp_ev (a := nw cg) (by show ld64 C s1.mem _ = _; rw [e1]; exact z1) (wp_ite (fun q => wp_pure (no1' no ⟨fun e => absurd e.1 (by simp), fun e => q ((nmE z2 z3).mpr e.2.1)⟩)) fun q => ?_)
    have hM' := (nmE z2 z3).mp (Decidable.byContradiction q)
    clear q
    rw [hM'] at hsh shL no1' no
    refine wp_ev (a := fB) (by show ld64 C s1.mem _ = _; rw [e1]; exact fB1) (wp_ite (fun q => wp_pure (no1' no ⟨fun e => absurd e.1 (by simp), fun e => ?_⟩)) fun q => ?_)
    · rw [fB2.mp q] at e; exact nomatch e.2.2
    have hl : fs.cfg.byteLit = true := by
      cases e : fs.cfg.byteLit with
      | true => rfl
      | false => exact absurd (fB2.mpr e) q
    have no2 : Runs (fun i => natRed2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs none fs := runs_natOff fun M as' e => by
      rw [hsh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact no
    refine wn hc1 hst0 ha fun w ty2 s2 I2 fs2 hc2 hst run hw2 => ?_
    have hrw : fs2.vals[w]? = some (fs2.vals[w]'hw2.2) := Array.getElem?_eq_getElem hw2.2
    generalize fs2.vals[w]'hw2.2 = rw' at hrw
    obtain ⟨k1, k2⟩ := hst.pre.vtag hw2.1 hrw
    have hst2 := hst0.trans hst
    refine wp_ev (a := tagW rw') (by exact k1) (wp_ite (fun q => wp_pure (noE hst2 (runs_lit_byte no2 ((runs_get (fs2 := fs2) hsh hl run).1 (hst.pre.notByt hrw fun x e => q (by rw [e]; rfl)))))) fun q => ?_)
    obtain ⟨x, rfl⟩ : ∃ x, rw' = .lit 5 x := by
      have q := Decidable.byContradiction q
      cases rw' with
      | lit k x => exact ⟨x, by rw [nw_inj (a := k) (b := 5) (by have := k2.2.1; omega) (by decide) q]⟩
      | _ => exact absurd q (by simp only [tagW]; decide)
    clear q
    obtain ⟨-, d, -, -, y3, -⟩ := hst.pre.byt hBl hw2.1 hrw
    obtain ⟨n1, n2⟩ := la' hst2
    refine wp_ev (a := I2.V a') (by exact n1) (wp_popS (wn hc2 hst2 n2 fun w3 ty3 s3 I3 fs3 hc3 hst' run' hw3 => ?_))
    have hst3 := hst2.trans hst'
    refine wp_popS (wp_call ((nat_num_eng (s := s3.dec) hG hMj hst'.pre.dec hw3).imp ?_ fun _ _ _ x => wp_throw x))
    rintro m _ ⟨rfl, hx⟩
    cases hn : rawNat2 fs3 w3 with
    | none =>
      rw [hn] at hx
      obtain rfl : m = _ := hx
      exact wp_ite (fun _ => wp_pure (noE (hst3.at (s' := s3.dec) rfl rfl) (runs_lit_byte no2 (((runs_get (fs2 := fs3) hsh hl run).2 d y3 run').1 hn)))) fun q => absurd rfl q
    | some n =>
      rw [hn] at hx
      obtain ⟨m1, m2⟩ := hx
      refine wp_ite (fun q => absurd q m1) fun _ => ?_
      have hw3' : 0 < w := hw2.1
      obtain ⟨p', d', y1, y2, y3', y4, y5, y6⟩ := hst'.pre.byt hBl hw2.1 (hst'.le.vals w _ hrw)
      obtain rfl : d' = d := by rw [raw_le hst.pre hst'.le hrw, y3] at y3'; exact (Option.some.inj y3').symm
      rw [hst'.ext.V w hw2.2] at y1
      refine wp_ev (a := nw x) (by exact y1) (wp_popS (wp_call ?_))
      dsimp only [Nm.l_blob_ptr, Nm.s_blob_ptr]
      refine wp_ev (a := p') (by exact y2) (wp_pure (wp_ev (a := nw d'.size) (by exact y4) (wp_popS (wp_seqI (fun vs s' => vs.getD 0 0 = nw (byteGetAsNat d' n) ∧ s3.dec.dec = s') ?_ ?_))))
      · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨?_, rfl⟩
        · have q := BitVec.lt_def.mp q
          rw [nw_toNat y5] at q
          obtain ⟨-, rfl, n32⟩ := (EPre.numV hV hst'.pre m2).resolve_right (by omega)
          rw [nw_toNat n32] at q
          exact wp_ev (a := nw (byteGetAsNat d' n)) (by exact y6 n q) (wp_pure ⟨rfl, rfl⟩)
        · have : ¬ n < d'.size := fun c => q (by
            rcases EPre.numV hV hst'.pre m2 with ⟨-, rfl, n32⟩ | h2
            · rw [BitVec.lt_def, nw_toNat y5, nw_toNat n32]; exact c
            · omega)
          show 0 = nw _
          unfold byteGetAsNat; rw [dite_eq_right this]; rfl
      · rintro vs _ ⟨e5, rfl⟩
        rw [e5]
        refine wp_call ((mk_small_eng (s := s3.dec.dec.dec) hV hB hS hst'.pre.dec.dec.dec _).imp (fun z s4 hr2 => wp_pure ?_) fun _ _ _ x => wp_throw x)
        refine yesE hst3 hr2 fun r fs' I' ⟨m1, m2, m3⟩ => ⟨runs_lit_byte no2 (((runs_get hsh hl run).2 d' y3 run').2 n r _ hn (runs_mk ?_)), m2, m3⟩
        rw [nw_toNat (by unfold byteGetAsNat; split; · exact Nat.lt_trans (UInt8.toNat_lt _) (by decide)
                         · decide)] at m1; exact m1
  · obtain ⟨o1, o2⟩ := hop.resolve_right fun e => q (by show nw i = 14; rw [e.1]; rfl)
    exact wp_pure ⟨rfl, rfl, o1, o2⟩
  rintro _ _ ⟨rfl, rfl, o1, o2⟩
  clear hop hi14
  obtain ⟨hmem, h45⟩ := ops_mem o2
  have bo : BytOff fs (fs.atoms.name c) [a, a'] := byte_off (.inr hmem)
  have c0 : c ≠ 0 := by
    obtain ⟨c', ⟨-, v2⟩, v3, v4⟩ := hcfg.ops i _ o2
    rw [hMj.name _ _ _ _ _ h _ _ v3.symm]; omega
  refine wp_ite (fun q => absurd (nw_inj (a := c) (b := 0) (by omega) (by decide) q) c0) fun _ => ?_
  refine wp_ev (a := fN) (by show ld64 C s1.mem _ = _; rw [e1]; exact fN1) (wp_ite (fun q => wp_pure (no1' ⟨fun e => absurd e.1 (by simp), fun e => ?_⟩ bo)) fun q => ?_)
  · rw [fN2.mp q] at e; exact nomatch e.2.2.1
  have hl : fs.cfg.natLit = true := by
    cases e : fs.cfg.natLit with
    | true => rfl
    | false => exact absurd (fN2.mpr e) q
  clear q
  refine wp_seqI (fun vs s' => vs = [I.V a, nw i, nw c, I.V hd, nw [a, a'].length, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ (i = 4 ∨ i = 5 → bools2 fs = true)) (wp_ite (fun q => ?_) fun q => ?_) ?_
  · obtain ⟨q1, q2⟩ := or_ite.mp q
    exact wp_pure ⟨rfl, e1, e2, hc1, fun e => (e.elim (fun e => q1 (by show nw i = 4; rw [e]; rfl)) fun e => q2 (by show nw i = 5; rw [e]; rfl)).elim⟩
  · have q45 : i = 4 ∨ i = 5 := Decidable.byContradiction fun e => q (or_ite.mpr ⟨fun c => e (.inl (nw_inj (a := i) (b := 4) (by omega) (by decide) c)),
      fun c => e (.inr (nw_inj (a := i) (b := 5) (by omega) (by decide) c))⟩)
    refine wp_callC (N := N) hc1 (fun _ => nat_bool_ok_eng (s := s1.dec) hG hK hst0.pre.dec) ?_
    rintro z s2 hc2 ⟨rfl, hz⟩
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨rfl, e1, e2, hc2, fun _ => ?_⟩
    · refine (fun ⟨o, fs', I', ty', p, q⟩ => ⟨o, fs', I', ty', p, q.at rfl rfl⟩ : OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s1 →
        OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (litR (lvlOps slot) Sx v) 0 s1.dec) (no1' ⟨fun e => absurd e.1 (by simp), fun e => ?_⟩ bo)
      have := e.2.2.2 (h45.mp q45)
      rw [hz.mp q] at this; exact nomatch this
    · cases e : bools2 fs with
      | true => rfl
      | false => exact absurd (hz.mpr e) q
  rintro _ s2 ⟨rfl, f1, f2, hc2, hbo⟩
  have hst0 := (EStep.refl h).at f1 f2
  refine wn hc2 hst0 ha fun w ty3 s3 I3 fs3 hc3 hst run hw3 => ?_
  have hst3 := hst0.trans hst
  have RB := fun fs2 => runs_bin (fs2 := fs2) hsh hmem hl (fun e => hbo (h45.mpr e)) run
  have bo1 : ∀ {fs1 : NM.L2.State}, fs.Le fs1 → Runs (fun i => byteRed2 litOps (whnf2 (lvlOps slot) (Sx i.1) i.2) v) fs1 none fs1 := fun hle => runs_bytOff fun M as' e => by
    rw [shL hle] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact byte_off (.inr hmem)
  refine wp_popS (wp_callC (N := N) hc3 (fun _ => nat_num_eng (s := s3.dec) hG hMj hst.pre.dec hw3) ?_)
  rintro x _ hc3' ⟨rfl, hx⟩
  cases hn : rawNat2 fs3 w with
  | none =>
    rw [hn] at hx
    obtain rfl : x = _ := hx
    exact wp_ite (fun _ => wp_pure (noE (hst3.at (s' := s3.dec) rfl rfl) (runs_lit_byte ((RB fs3).1 hn) (bo1 hst3.le)))) fun q => absurd rfl q
  | some n =>
    rw [hn] at hx
    obtain ⟨x1, x2⟩ := hx
    refine wp_ite (fun q => absurd q x1) fun _ => ?_
    have hst3' := hst3.at (s' := s3.dec) rfl rfl
    obtain ⟨n1, n2⟩ := la' hst3'
    refine wp_ev (a := I3.V a') (by exact n1) (wp_popS (wn hc3' hst3' n2 fun w4 ty4 s4 I4 fs4 hc4 hst' run' hw4 => ?_))
    have hst4 := hst3'.trans hst'
    refine wp_popS (wp_callC (N := N) hc4 (fun _ => nat_num_eng (s := s4.dec) hG hMj hst'.pre.dec hw4) ?_)
    rintro x' _ hc4' ⟨rfl, hx'⟩
    cases hn' : rawNat2 fs4 w4 with
    | none =>
      rw [hn'] at hx'
      obtain rfl : x' = _ := hx'
      exact wp_ite (fun _ => wp_pure (noE (hst4.at (s' := s4.dec) rfl rfl) (runs_lit_byte (((RB fs4).2 n hn run').1 hn') (bo1 hst4.le)))) fun q => absurd rfl q
    | some n' =>
      rw [hn'] at hx'
      obtain ⟨x3, x4⟩ := hx'
      refine wp_ite (fun q => absurd q x3) fun _ => wp_popS ?_
      have hb4 : i = 4 ∨ i = 5 → bools2 fs4 = true := fun e => by
        have := hbo e
        unfold bools2 at this ⊢
        rw [hst4.le.cfg, hst4.le.ct]; exact this
      show wp (PM.call (Fd C Nm.prog (nm [110, 97, 116, 95, 111, 112]) [nw i, x, x']) _ _) _ _ _
      rw [Fd_nat_op hctx]
      refine wp_call ((nat_op_wp (s := s4.dec.dec) hV hG hB hS hst'.pre.dec.dec o2 (x2.mono hst'.le.atoms) x4 hb4).imp ?_ fun _ _ _ q => wp_throw q)
      intro z s5 hr5
      exact wp_pure (yesE hst4 hr5 fun r fs' I' ⟨m1, m2, m3⟩ => ⟨runs_lit_some (((RB fs4).2 n hn run').2 n' r fs' hn' m1), m2, m3⟩)

theorem litAt_of (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn)
    (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) {_ops : NM.L2.AtomOps} {Sx : Nat → NM.L2.Steps} (hSx : ∀ i wh v, (Sx i).lit wh v = lit2 litOps wh v) {N : Nat}
    (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N) : LitAt (lvlSvc hctx hD hX slot S) T Sx nn N :=
  fun ty b s I fs v hN h hw => litAtV_of hV hG hB hBl hS hMj hK hSx hWn ty b s I fs v hN h hw.1

end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.litAt_of
