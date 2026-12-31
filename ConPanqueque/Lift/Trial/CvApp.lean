import ConPanqueque.Lift.Trial.CvSeta
import ConPanqueque.NM.L2.SpineTel

/-!
# Trial: `app_rule`, one argument of the walk

`app_rule` walks two lists of arguments with the type of the head.  At `b` it has the block of an open telescope: the number of arguments, the node, the frame, up to 16 values (**`TelS`**).
Between its steps the walk has a type (**`ApA`**), an open telescope (**`ApO`**), or no type (**`ApU`**).  The four parts of a round are **`apS1_wp`** (a telescope that is closed is
evaluated), **`apS2_wp`** (the type is reduced; at a `∀` a telescope is opened, or the pair is compared at the domain), **`apS3_wp`** (the pair at an open telescope) and
**`apS4_wp`** (the pair without a type).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 nodeRow telRd evalN ovfN usesVar rowD whnf2 piKids piCod2 domM convArgs2 headArgs2 headOk2 headTy2 LvlCmp SpSt spStop2 spArg2 spTel2 spTy2 spineP2 appRuleP2 first2 pick2)

variable {σ : Type}

/-- A telescope that cannot go on is evaluated. -/
noncomputable def apS1 (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 4 0 = 0 then PM.pure (SR.norm x)
  else PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + 8)) fun v_6 => PM.ev (fun s => ld8 C s.mem (v_6 <<< (4 : Nat) + 12)) fun v_7 =>
    PM.popS (fun vs => vs.tail.tail)
      ((if v_7 ≠ 6 then PM.pure (SR.norm (1 :: v_6 :: x))
        else PM.ev (fun s => ld32 C s.mem (v_6 <<< (4 : Nat) + 4)) fun v_8 => PM.ev (fun s => ld32 C s.mem (v_8 <<< (2 : Nat))) fun v_9 =>
          (if v_9 >>> (30 : Nat) = 3 then PM.pure (SR.norm (1 :: v_6 :: x)) else PM.pure (SR.norm (0 :: v_6 :: x))).seqS fun x =>
            PM.ev (fun s => ld32 C s.mem (x.getD 7 0)) fun y => if 16 ≤ y then PM.pure (SR.norm (x.set 0 1)) else PM.pure (SR.norm x)).seqS fun x =>
        if x.getD 0 0 = 0 then PM.pure (SR.norm x)
        else PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + 16)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 7 0)) fun v_8 =>
          ((Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110]) [x.getD 1 0, v, x.getD 7 0 + 24, v_8]).call (fun w => PM.pure (SR.norm (x.set 9 w))) PM.throw).seqS fun x =>
            PM.pure (SR.norm (x.set 6 0)))

/-- The pair at a `∀` that opens no telescope. -/
noncomputable def apPi (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 4 0 ≠ x.getD 3 0 then
      (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x.getD 2 0]).call (fun w => PM.popS List.tail
        ((Fd C Nm.prog (nm [99, 118]) [x.getD 4 0, x.getD 3 0, w]).call (fun w_1 => if w_1 = 0 then PM.pure (SR.brk (w :: x.set 5 0)) else PM.pure (SR.norm (w :: x))) PM.throw)) PM.throw
    else PM.pure (SR.norm x)).seqS fun x =>
  (if x.getD 6 0 + 1 < x.getD 11 0 then
      (Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [x.getD 2 0, x.getD 4 0]).call (fun w => PM.pure (SR.norm (x.set 10 w))) PM.throw
    else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.cont (x.set 6 (x.getD 6 0 + 1)))

/-- A telescope is opened. -/
noncomputable def apOpen (C : Ctx) (x : List W) : PM σ SR :=
  PM.upd (fun x_1 => st32 C x_1 (x.getD 8 0) 0) (PM.upd (fun x_1 => st32 C x_1 (x.getD 8 0 + 8) (x.getD 1 0)) (PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 <<< (5 : Nat) + 4)) fun v =>
    PM.upd (fun x_1 => st32 C x_1 (x.getD 8 0 + 16) v) (PM.pure (SR.norm (x.set 7 1)))))

/-- The type is reduced, and used. -/
noncomputable def apS2 (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 6 0 = 0 then PM.pure (SR.norm x)
  else if x.getD 4 0 = 0 then
    PM.ev (fun s => ld8 C s.mem (x.getD 7 0 <<< (5 : Nat) + 20)) fun v => PM.popS List.tail
      ((if v ≠ 9 then (Fd C Nm.prog (nm [119, 104, 110, 102]) [x.getD 7 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (x.getD 7 0 :: x))).seqS fun x =>
        PM.ev (fun s => ld8 C s.mem (x.getD 0 0 <<< (5 : Nat) + 20)) fun y =>
          if y = 9 then
            PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (5 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (2 : Nat))) fun v_6 =>
              PM.popS (fun vs => vs.tail.tail)
                ((if v_6 >>> (30 : Nat) = 3 then PM.pure (SR.norm (0 :: v :: x))
                  else PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 4)) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (2 : Nat))) fun y =>
                    if y >>> (30 : Nat) = 3 then PM.pure (SR.norm (0 :: v :: x)) else PM.pure (SR.norm (1 :: v :: x))).seqS fun x =>
                  if x.getD 0 0 = 0 then apPi C x else apOpen C x)
          else PM.pure (SR.norm (x.set 7 0)))
  else PM.pure (SR.norm x)

/-- The pair at an open telescope. -/
noncomputable def apS3 (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 4 0 = 0 then PM.pure (SR.norm x)
  else PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + 8)) fun v => PM.popS List.tail
    ((if x.getD 1 0 ≠ x.getD 0 0 then
        PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + 16)) fun y_1 => PM.ev (fun s => ld32 C s.mem (x.getD 5 0)) fun y_2 =>
          (Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110]) [y, y_1, x.getD 5 0 + 24, y_2]).call (fun w => PM.popS List.tail
            ((Fd C Nm.prog (nm [99, 118]) [x.getD 1 0, x.getD 0 0, w]).call (fun w_1 => if w_1 = 0 then PM.pure (SR.brk (w :: v :: x.set 2 0)) else PM.pure (SR.norm (w :: v :: x))) PM.throw)) PM.throw
      else PM.pure (SR.norm (v :: x))).seqS fun x =>
    PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0)) fun v_6 => PM.ev (fun s => ld32 C s.mem (v <<< (2 : Nat))) fun v_7 =>
      PM.popS (fun vs => vs.tail.tail)
        ((if v_7 &&& 1 = 0 then PM.upd (fun x_1 => st32 C x_1 (x.getD 6 0 + 24 + v_6 <<< (2 : Nat)) 0) (PM.pure (SR.norm (v_6 :: v :: x)))
          else PM.upd (fun x_1 => st32 C x_1 (x.getD 6 0 + 24 + v_6 <<< (2 : Nat)) (x.getD 2 0)) (PM.pure (SR.norm (v_6 :: v :: x)))).seqS fun x =>
        PM.upd (fun x_1 => st32 C x_1 (x.getD 8 0) (x.getD 0 0 + 1)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 8 0 + 8) (x.getD 1 0)) (PM.pure (SR.cont (x.set 6 (x.getD 6 0 + 1)))))))

/-- The pair without a type. -/
noncomputable def apS4 (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 1 0 ≠ x.getD 0 0 then
    (Fd C Nm.prog (nm [99, 118]) [x.getD 1 0, x.getD 0 0, 0]).call (fun w => if w = 0 then PM.pure (SR.brk (x.set 2 0)) else PM.pure (SR.norm x)) PM.throw
  else PM.pure (SR.norm x)

/-- A round. -/
noncomputable def apBody (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 7 0 <<< (5 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem ((y + x.getD 1 0) <<< (2 : Nat))) fun v =>
  PM.ev (fun s => ld32 C s.mem (x.getD 8 0 <<< (5 : Nat))) fun v_4 => PM.ev (fun s => ld32 C s.mem ((v_4 + x.getD 1 0) <<< (2 : Nat))) fun v_5 =>
    PM.popS (fun vs => vs.tail.tail) ((apS1 C (v_5 :: v :: x)).seqS fun x => (apS2 C x).seqS fun x => (apS3 C x).seqS fun x => (apS4 C x).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 1))))

/-- `app_rule` after the tests of the heads. -/
noncomputable def apE (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x => ld64 C x.mem 68719477760) fun v =>
    if 148176367616 < v then PM.throw (nm [69, 114, 114]) 11
    else PM.upd (fun x => st64 C x 68719477760 (v + 88)) (PM.popS (fun vs => vs.tail.tail.tail.tail)
      ((PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 6 0 then 1 else 0)) (fun x => apBody C x) (1 :: 0 :: 0 :: v :: x)).seqS fun x =>
        PM.upd (fun x_1 => st64 C x_1 68719477760 (x.getD 3 0)) (PM.pure (SR.retv (x.getD 0 0)))))

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat} {ty ty1 ty2 : Gh} {b : W} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I I1 I2 : IdMap}
  {fs fs1 fs2 : State} {N : Nat}

/-- The block, in numbers. -/
structure ApB (b : W) : Prop where
  lo : SSBn ≤ b.toNat
  al : b.toNat % 4 = 0
  hi : b.toNat ≤ SSE

theorem ApB.k (h : ApB b) (k : W) (hk : k.toNat ≤ 104) : (b + k).toNat = b.toNat + k.toNat := by
  have := h.hi
  have : SSE = 148176367616 := rfl
  rw [BitVec.toNat_add]; omega

/-- **An open telescope in the block.** -/
structure TelS (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (fs : State) (b : W) (pn pf : Nat) (P : List Nat) : Prop where
  wpk : ld32 C m b = some (nw P.length)
  wpn : ld32 C m (b + 8) = some (I.N pn)
  wpf : ld32 C m (b + 16) = some (I.F pf)
  buf : ArgsAt C m (b + 24) (P.map I.V)
  len : P.length ≤ 16
  lt : ∀ x ∈ P, x < fs.vals.size
  fr : ∃ fr, fs.frames[pf]? = some fr
  nlt : pn < nn

theorem TelS.step {pn pf : Nat} {P : List Nat} (h : TelS C s1.mem I1 nn fs1 b pn pf P) (hB : ApB b) (st : EStep L T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) : TelS C s2.mem I2 nn fs2 b pn pf P := by
  have hal := hB.al; have hl := h.len; have hlo := hB.lo
  have e8 := hB.k 8 (by decide); have e16 := hB.k 16 (by decide); have e24 := hB.k 24 (by decide); have e88 := hB.k 88 (by decide)
  have c8 : (8 : W).toNat = 8 := rfl
  have c16 : (16 : W).toNat = 16 := rfl
  have c24 : (24 : W).toNat = 24 := rfl
  have c88 : (88 : W).toNat = 88 := rfl
  have hm : ∀ a : W, a.toNat % 4 = 0 → b.toNat ≤ a.toNat → a.toNat + 4 ≤ b.toNat + 88 → ld32 C s2.mem a = ld32 C s1.mem a := fun a a1 a2 a3 => st.keep a (by omega) a1 (by omega)
  obtain ⟨fr, hfr⟩ := h.fr
  have eV : P.map I2.V = P.map I1.V := List.map_congr_left fun x hx' => st.ext.V x (h.lt x hx')
  refine ⟨(hm _ hal (Nat.le_refl _) (by omega)).trans h.wpk, ?_, ?_, ?_, hl, fun x hx' => st.le.vlt (h.lt x hx'), ⟨fr, st.le.frames _ _ hfr⟩, h.nlt⟩
  · rw [st.ext.N]; exact (hm _ (by omega) (by omega) (by omega)).trans h.wpn
  · rw [st.ext.F _ (Array.getElem?_eq_some_iff.mp hfr).1]; exact (hm _ (by omega) (by omega) (by omega)).trans h.wpf
  · rw [eV]
    exact argsAt_congr h.buf fun a a1 a2 a3 => hm a a1 (by omega) (by rw [List.length_map] at a3; omega)

theorem TelS.src {pn pf : Nat} {P : List Nat} (h : TelS C s1.mem I1 nn fs1 b pn pf P) (hB : ApB b) (sp : Nat) : ArgSrc C sp (b + 88) s1.mem I1 (b + 24) P := by
  have e24 := hB.k 24 (by decide); have e88 := hB.k 88 (by decide)
  have c24 : (24 : W).toNat = 24 := rfl
  have c88 : (88 : W).toNat = 88 := rfl
  have := h.len; have := hB.lo
  exact ⟨h.buf, .inr ⟨by omega, by omega⟩⟩

/-- **The walk has a type.** -/
def ApA (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (N : Nat) (whole : Nat × Nat → K Bool) (KT : Nat → Nat × Nat → K Bool)
    (t : W) (s1 : St σ) : Prop :=
  ∃ ty1 I1 fs1 tv, EMid L T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1 ∧ s1.clock ≤ N ∧ VOK fs1 tv ∧ t = I1.V tv ∧ Goes whole fs (KT tv) fs1

/-- **The walk has an open telescope.** -/
def ApO (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (N : Nat) (whole : Nat × Nat → K Bool) (R : State → Nat → List Nat → Prop)
    (KO : Nat → Nat → List Nat → Nat × Nat → K Bool) (s1 : St σ) : Prop :=
  ∃ ty1 I1 fs1 pn pf P, EMid L T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1 ∧ s1.clock ≤ N ∧ TelS C s1.mem I1 nn fs1 b pn pf P ∧ R fs1 pn P ∧ Goes whole fs (KO pn pf P) fs1

/-- **The walk has no type.** -/
def ApU (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (N : Nat) (whole KU : Nat × Nat → K Bool) (s1 : St σ) : Prop :=
  ∃ ty1 I1 fs1, EMid L T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1 ∧ s1.clock ≤ N ∧ Goes whole fs KU fs1

/-- **The answer is known.** -/
def ApE (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (N : Nat) (whole : Nat × Nat → K Bool) (r : Bool) (s1 : St σ) : Prop :=
  ∃ ty1 I1 fs1, EMid L T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1 ∧ s1.clock ≤ N ∧ Runs whole fs r fs1

/-- The telescope goes on. -/
def ApOn (fs : State) (pn : Nat) (P : List Nat) : Prop := (∃ pd pb, nodeRow fs pn = some (.pi pd pb)) ∧ P.length < 16

theorem spStop2_iff {s : State} {pn j : Nat} : spStop2 s pn j = false ↔ ∃ d b, nodeRow s pn = some (.pi d b) ∧ ovfN s b = false ∧ j < 16 := by
  unfold spStop2
  split
  · rename_i d b h
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun q => ⟨d, b, h, q.1, by omega⟩, fun ⟨d', b', e, q1, q2⟩ => by cases h.symm.trans e; exact ⟨q1, by omega⟩⟩
  · rename_i h
    exact ⟨fun q => (nomatch q), fun ⟨d', b', e, _⟩ => absurd e (h d' b')⟩
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I : IdMap} {fs : State} {N : Nat} {Sx : Nat → NM.L2.Steps} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {Wh : Nat × Nat → Nat → K Nat} {whole : Nat × Nat → K Bool}

/-- **What the walk calls.** -/
structure ApCtx (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat)
    (Sx : Nat → NM.L2.Steps) (Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool) (Wh : Nat × Nat → Nat → K Nat) (N : Nat) : Prop where
  ops : (lvlOps slot).OK
  env : EnvN (lvlSvc hctx hD hX slot S)
  ev : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)
  cv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N
  wn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N
  wh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v
  /-- a value and itself -/
  refl : ∀ a fs, Runs (fun k => Cv k a a none) fs true fs

local notation "𝓐" => ApA (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole
local notation "𝓞" => ApO (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole
local notation "𝓤" => ApU (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole
local notation "𝓔" => ApE (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole

/-- The test before an argument, in the model. -/
noncomputable def stopK (slot : Nat → Nat → Nat) (KT : Nat → Nat × Nat → K Bool) (KO : Nat → Nat → List Nat → Nat × Nat → K Bool) (pn pf : Nat) (P : List Nat) (k : Nat × Nat) : K Bool :=
  K.read (fun s => spStop2 s pn P.length) >>= fun st => if st = true then K.lift (evalN (lvlOps slot) false k.1 pn pf P) >>= fun t => KT t k else KO pn pf P k

set_option maxHeartbeats 2000000 in
/-- **A telescope that is closed is evaluated.** -/
theorem apS1_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) (hB : ApB b) {KT : Nat → Nat × Nat → K Bool} {KO : Nat → Nat → List Nat → Nat × Nat → K Bool} {q0 p k tel typed t n u v : W} {Q : SR → St σ → Prop}
    (h : (tel = 0 ∧ Q (.norm [q0, p, 1, k, tel, b, typed, t, n, u, v]) s1) ∨ (tel = 1 ∧ 𝓞 (fun _ _ _ => True) (stopK slot KT KO) s1))
    (hQA : ∀ t' s2, 𝓐 KT t' s2 → Q (.norm [q0, p, 1, k, 0, b, typed, t', n, u, v]) s2)
    (hQO : ∀ s2, 𝓞 ApOn KO s2 → Q (.norm [q0, p, 1, k, 1, b, typed, t, n, u, v]) s2) :
    wp (apS1 C [q0, p, 1, k, tel, b, typed, t, n, u, v]) Q X s1 := by
  unfold apS1
  rcases h with ⟨rfl, h⟩ | ⟨rfl, ty1, I1, fs1, pn, pf, P, hP, hc, hT, -, hG⟩
  · exact wp_ite (fun _ => wp_pure h) fun q => absurd rfl q
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  have hpre := hP.pre
  obtain ⟨r, tg, n1, n2, n3, -, -, n6⟩ := hpre.ntag hT.nlt
  refine wp_ev (a := I1.N pn) (by exact hT.wpn) (wp_ev (a := tg) (by exact n3) (wp_popS (wp_seqM (fun vs s' => s' = s1 ∧ ∃ st : W, vs = [st, I1.N pn, q0, p, 1, k, 1, b, typed, t, n, u, v] ∧
    ((st = 0 ∧ ApOn fs1 pn P ∧ spStop2 fs1 pn P.length = false) ∨ (st = 1 ∧ spStop2 fs1 pn P.length = true))) ?_ ?_)))
  · refine wp_ite (fun q => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, ?_⟩⟩) fun q => ?_
    · refine Bool.not_eq_false _ |>.mp fun e => ?_
      obtain ⟨d, b', e1, -⟩ := spStop2_iff.mp e
      exact q (n6.mpr ⟨d, b', Option.some.inj (n1.symm.trans e1)⟩)
    have q : tg = 6 := Decidable.byContradiction q
    obtain ⟨pd, bb, rfl⟩ := n6.mp q
    obtain ⟨-, -, r3, -, r5⟩ := n2
    obtain ⟨wm, w1, w2⟩ := hpre.ovf r5
    refine wp_ev (a := I1.N bb) (by exact r3) (wp_ev (a := wm) (by exact w1) (wp_seqM (fun vs s' => s' = s1 ∧ ∃ st : W, vs = [st, I1.N pn, q0, p, 1, k, 1, b, typed, t, n, u, v] ∧
      ((st = 0 ∧ ovfN fs1 bb = false) ∨ (st = 1 ∧ ovfN fs1 bb = true))) ?_ ?_))
    · exact wp_ite (fun q => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, w2.mp q⟩⟩) fun q => wp_pure ⟨rfl, 0, rfl, .inl ⟨rfl, Bool.eq_false_iff.mpr fun e => q (w2.mpr e)⟩⟩
    rintro _ _ ⟨rfl, st, rfl, hst⟩
    have h16 : (16 : W) ≤ nw P.length ↔ 16 ≤ P.length := by rw [BitVec.le_def, nw_toNat (by have := hT.len; omega), show (16 : W).toNat = 16 from rfl]
    refine wp_ev (a := nw P.length) (by exact hT.wpk) (wp_ite (fun q => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, ?_⟩⟩) fun q => wp_pure ⟨rfl, st, rfl, ?_⟩)
    · have q := h16.mp q
      refine Bool.not_eq_false _ |>.mp fun e => ?_
      obtain ⟨_, _, _, _, e4⟩ := spStop2_iff.mp e
      omega
    · have q : ¬ 16 ≤ P.length := fun e => q (h16.mpr e)
      rcases hst with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · exact .inl ⟨rfl, ⟨⟨pd, bb, n1⟩, by omega⟩, spStop2_iff.mpr ⟨pd, bb, n1, ho, by omega⟩⟩
      · refine .inr ⟨rfl, Bool.not_eq_false _ |>.mp fun e => ?_⟩
        obtain ⟨d, b', e1, e3, -⟩ := spStop2_iff.mp e
        cases e1.symm.trans n1
        rw [ho] at e3; cases e3
  rintro _ _ ⟨rfl, st, rfl, hst⟩
  rcases hst with ⟨rfl, hon, hstop⟩ | ⟨rfl, hstop⟩
  · refine wp_ite (fun _ => wp_pure (hQO _ ⟨ty1, I1, fs1, pn, pf, P, hP, hc, hT, hon, fun r fs' hr => hG r fs' ?_⟩)) fun q => absurd rfl q
    refine runs_rd (g := fun s => spStop2 s pn P.length) (G := fun k st => if st = true then K.lift (evalN (lvlOps slot) false k.1 pn pf P) >>= fun t => KT t k else KO pn pf P k) ?_
    rw [hstop]; exact runs_el Bool.false_ne_true hr
  · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
    obtain ⟨fr, hfr⟩ := hT.fr
    refine wp_ev (a := I1.F pf) (by exact hT.wpf) (wp_ev (a := nw P.length) (by exact hT.wpk) (wp_seqS ?_))
    rw [Fd_eval_n hctx]
    refine wp_callC (N := N) hc (fun _ => evalN_engw (s := St.dec _) H.ops hctx H.env false H.ev hP.pre.dec hT.nlt hfr (hT.src hB _) hT.lt) ?_
    rintro _ s2 hc2 ⟨w, fs2, I2, ty2, ⟨⟨K0, q1⟩, q2, rfl⟩, q3⟩
    refine wp_pure (wp_pure (hQA _ s2 ⟨ty2, I2, fs2, w, hP.dec.step q3, hc2, q2, rfl, fun r fs' hr => hG r fs' ?_⟩))
    refine runs_rd (g := fun s => spStop2 s pn P.length) (G := fun k st => if st = true then K.lift (evalN (lvlOps slot) false k.1 pn pf P) >>= fun t => KT t k else KO pn pf P k) ?_
    rw [hstop]
    exact runs_if rfl ((runs_lift (m := fun k => evalN (lvlOps slot) false k pn pf P) q1).bind (g := fun k t => KT t k) hr)

theorem runs_sparg_eq {D : Nat × Nat → K Nat} {a : Nat} {fs1 : State} (h : Runs (fun k => Cv k a a none) fs1 true fs1) : Runs (fun k => spArg2 (Cv k) (D k) a a) fs1 true fs1 := by
  unfold spArg2; exact runs_if rfl h
theorem runs_sparg_ne {D : Nat × Nat → K Nat} {a b d : Nat} {r : Bool} {fs1 fs2 fs3 : State} (hne : a ≠ b) (h : Runs D fs1 d fs2) (h' : Runs (fun k => Cv k a b (some d)) fs2 r fs3) :
    Runs (fun k => spArg2 (Cv k) (D k) a b) fs1 r fs3 := by
  unfold spArg2; exact runs_el hne (h.bind (g := fun k d => Cv k a b (some d)) h')

/-- **A pair without a type.** -/
theorem apS4_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) {a c : Nat} {as bs : List Nat} (ha : VOK fs a) (hc : VOK fs c) {k t n u v : W} {Q : SR → St σ → Prop} (h : 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s1)
    (hQU : ∀ s2, 𝓤 (fun k => convArgs2 (Cv k) as bs) s2 → Q (.norm [I.V c, I.V a, 1, k, 0, b, 0, t, n, u, v]) s2)
    (hQF : ∀ l s2, l.getD 2 0 = 0 → l.getD 5 0 = b → 𝓔 false s2 → Q (.brk l) s2) :
    wp (apS4 C [I.V c, I.V a, 1, k, 0, b, 0, t, n, u, v]) Q X s1 := by
  obtain ⟨ty1, I1, fs1, hP, hc1, hG⟩ := h
  have ha1 := vokUp hP.le ha; have hv1 := vokUp hP.le hc
  unfold apS4
  refine wp_ite (fun q => ?_) fun q => ?_
  · show wp ((Fd C Nm.prog (nm [99, 118]) [I.V a, I.V c, 0]).call _ _) _ _ _
    rw [← hP.ext.V a ha.2, ← hP.ext.V c hc.2]
    refine wp_callC (N := N) hc1 (fun hl => H.cv ty1 _ s1.dec I1 fs1 a c none hl hP.pre.dec ha1 hv1 noTy) ?_
    rintro _ s2 c2 ⟨r, fs2, I2, ty2, ⟨b1, rfl⟩, st2⟩
    have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
    rw [hP.ext.V a ha.2, hP.ext.V c hc.2]
    cases r with
    | false => exact wp_ite (fun _ => wp_pure (hQF _ s2 rfl rfl ⟨ty2, I2, fs2, hP.step st2, c2, hG _ _ (runs_cargs_f b1)⟩)) fun q => absurd rfl q
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (hQU s2 ⟨ty2, I2, fs2, hP.step st2, c2, fun r fs' hr => hG _ _ (runs_cargs_t b1 hr)⟩)
  · have q : I.V a = I.V c := Decidable.not_not.mp q
    rw [← hP.ext.V a ha.2, ← hP.ext.V c hc.2] at q
    obtain rfl := hP.pre.V_inj ha1 hv1 q
    exact wp_pure (hQU s1 ⟨ty1, I1, fs1, hP, hc1, fun r fs' hr => hG _ _ (runs_cargs_t (H.refl a fs1) hr)⟩)

/-- What follows a pair at a `∀`. -/
noncomputable def piR (slot : Nat → Nat → Nat) (CK : SpSt → Nat × Nat → K Bool) (last : Bool) (pb pf a : Nat) (k : Nat × Nat) : Bool → K Bool
  | true => if last = true then K.snap >>= fun _ => pure true else piCod2 (lvlOps slot) k.1 pb pf a >>= fun t' => K.snap >>= fun _ => CK (.ty t') k
  | false => pure false

/-- The pair at a `∀` that opens no telescope, in the model. -/
noncomputable def piK (slot : Nat → Nat → Nat) (Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool) (CK : SpSt → Nat × Nat → K Bool) (last : Bool) (w pd pb pf a c : Nat) (k : Nat × Nat) : K Bool :=
  spArg2 (Cv k) (K.lift (domM (lvlOps slot) k.1 (.val w) pd pf)) a c >>= piR slot CK last pb pf a k

/-- What follows a pair at an open telescope. -/
noncomputable def telR (CK : SpSt → Nat × Nat → K Bool) (pb pf : Nat) (P : List Nat) (a : Nat) (k : Nat × Nat) : Bool → K Bool
  | true => K.snap >>= fun _ => K.read (fun s => usesVar s pb) >>= fun u => CK (.tel pb pf (P ++ [if u = true then a else 0])) k
  | false => pure false

set_option maxHeartbeats 4000000 in
/-- **The pair at a `∀`** that opens no telescope. -/
theorem apPi_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) {CK : SpSt → Nat × Nat → K Bool} {last : Bool} (hnil : last = true → ∀ S k, CK S k = pure true) {a c n0 f pd pb w : Nat} (ha : VOK fs a) (hcv : VOK fs c)
    {ty1 : Gh} {I1 : IdMap} {fs1 : State} (hP : EMid (lvlSvc hctx hD hX slot S) T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1) (hc1 : s1.clock ≤ N) (hw : VOK fs1 w) (hr : fs1.vals[w]? = some (.pi n0 f)) (hk : PiRd C s1 I1 nn fs1 w pd pb f)
    {tv : Nat} (htv : VOK fs1 tv) {op v1 k n u v : W} (hl : last = true ↔ ¬ k + 1 < n) {Q : SR → St σ → Prop} (hG : Goes whole fs (piK slot Cv CK last w pd pb f a c) fs1)
    (hQC : ∀ l t' s2, 𝓐 (fun tv => CK (.ty tv)) t' s2 → l.tail.tail.tail = [I.V c, I.V a, 1, k + 1, 0, b, 1, t', n, u, v] → Q (.cont l) s2)
    (hQF : ∀ l s2, l.tail.tail.tail.getD 2 0 = 0 → l.tail.tail.tail.getD 5 0 = b → 𝓔 false s2 → Q (.brk l) s2) :
    wp (apPi C [op, v1, I1.V w, I.V c, I.V a, 1, k, 0, b, 1, I1.V tv, n, u, v]) Q X s1 := by
  have ha1 := vokUp hP.le ha; have hv1 := vokUp hP.le hcv
  unfold apPi
  refine wp_seqI (fun vs s2 => ∃ fs2 I2 ty2, vs = [op, v1, I2.V w, I.V c, I.V a, 1, k, 0, b, 1, I2.V tv, n, u, v] ∧ s2.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 ∧
    Runs (fun k => spArg2 (Cv k) (K.lift (domM (lvlOps slot) k.1 (.val w) pd f)) a c) fs1 true fs2) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hne : a ≠ c := fun e => q (by rw [e]; rfl)
      refine wp_callC (N := N) hc1 (fun _ => pi_dom_wp (s := s1.dec) hctx H.ops H.env H.ev hP.pre.dec hw hr ⟨hk.kids, hk.tag, hk.wf, hk.wd, hk.dlt, hk.blt, hk.fr⟩) ?_
      rintro _ s2 c2 ⟨d, fs2, I2, ty2, ⟨r1, hd, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      have hP2 := hP.step st2
      refine wp_popS ?_
      show wp ((Fd C Nm.prog (nm [99, 118]) [I.V a, I.V c, I2.V d]).call _ _) _ _ _
      rw [← hP2.ext.V a ha.2, ← hP2.ext.V c hcv.2]
      refine wp_callC (N := N) c2 (fun hl => H.cv ty2 _ s2.dec I2 fs2 a c (some d) hl hP2.pre.dec (vokUp hP2.le ha) (vokUp hP2.le hcv) (someTy hd)) ?_
      rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨r2, rfl⟩, st3⟩
      have st3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 (b + 88) s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
      rw [hP2.ext.V a ha.2, hP2.ext.V c hcv.2]
      have run := runs_sparg_ne (Cv := Cv) (D := fun k => K.lift (domM (lvlOps slot) k.1 (.val w) pd f)) hne r1 r2
      cases r with
      | false =>
        refine wp_ite (fun _ => wp_pure (hQF _ s3 rfl rfl ⟨ty3, I3, fs3, hP2.step st3, c3, hG _ _ ?_⟩)) fun q => absurd rfl q
        exact run.bind (g := piR slot CK last pb f a) (Runs.pure _ _)
      | true =>
        have st := st2.trans st3
        refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨fs3, I3, ty3, ?_, c3, st, run⟩
        rw [st.ext.V w hw.2, st.ext.V tv htv.2]; rfl
    · have q : I.V a = I.V c := Decidable.not_not.mp q
      rw [← hP.ext.V a ha.2, ← hP.ext.V c hcv.2] at q
      obtain rfl := hP.pre.V_inj ha1 hv1 q
      exact wp_pure ⟨fs1, I1, ty1, rfl, hc1, .refl hP.pre, runs_sparg_eq (H.refl a fs1)⟩
  rintro _ s2 ⟨fs2, I2, ty2, rfl, c2, st2, run⟩
  have hP2 := hP.step st2
  have hG2 : Goes whole fs (fun k => if last = true then K.snap >>= fun _ => pure true else piCod2 (lvlOps slot) k.1 pb f a >>= fun t' => K.snap >>= fun _ => CK (.ty t') k) fs2 := fun r fs' q =>
    hG _ _ (run.bind (g := piR slot CK last pb f a) q)
  refine wp_seqM (fun vs s3 => ∃ t', vs = [op, v1, I2.V w, I.V c, I.V a, 1, k, 0, b, 1, t', n, u, v] ∧ 𝓐 (fun tv => CK (.ty tv)) t' s3) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hlf : ¬ last = true := fun e => hl.mp e q
      show wp ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I2.V w, I.V a]).call _ _) _ _ _
      rw [← hP2.ext.V a ha.2]
      obtain ⟨pd', pb', hk2⟩ := st2.pre.piRd (vokUp st2.le hw) (st2.le.vals _ _ hr)
      obtain ⟨-, rfl, -⟩ : pd = pd' ∧ pb = pb' ∧ f = f := by
        have := (NM.L2.piKids_le st2.le hk.kids).symm.trans hk2.kids
        cases this; exact ⟨rfl, rfl, rfl⟩
      refine wp_callC (N := N) c2 (fun _ => pi_cod_wp (s := s2.dec) hctx H.ops H.env H.ev hP2.pre.dec (vokUp hP2.le ha) ⟨hk2.kids, hk2.tag, hk2.wf, hk2.wd, hk2.dlt, hk2.blt, hk2.fr⟩) ?_
      rintro _ s3 c3 ⟨t', fs3, I3, ty3, ⟨r1, ht', rfl⟩, st3⟩
      have st3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 (b + 88) s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
      refine wp_pure ⟨I3.V t', ?_, ty3, I3, fs3, t', hP2.step st3, c3, ht', rfl, fun r fs' q => hG2 _ _ (runs_el hlf (r1.bind (g := fun k t' => K.snap >>= fun _ => CK (.ty t') k) (runs_sn (G := fun k _ => CK (.ty t') k) q)))⟩
      rw [hP2.ext.V a ha.2]; rfl
    · have hlt := hl.mpr q
      refine wp_pure ⟨I2.V tv, rfl, ty2, I2, fs2, tv, hP2, c2, vokUp st2.le htv, rfl, fun r fs' q => hG2 _ _ (runs_if hlt (runs_sn (G := fun _ _ => pure true) (q.eq fun k => congrFun (hnil hlt (.ty tv) k).symm fs2)))⟩
  rintro _ s3 ⟨t', rfl, h3⟩
  exact wp_pure (hQC _ t' s3 h3 rfl)

/-- The type is a `∀`, its telescope is opened. -/
theorem apOpen_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) (hB : ApB b) {KO : Nat → Nat → List Nat → Nat × Nat → K Bool}
    {ty1 : Gh} {I1 : IdMap} {fs1 : State} (hP : EMid (lvlSvc hctx hD hX slot S) T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1) (hc1 : s1.clock ≤ N) {w n0 f pd pb : Nat} (hw : VOK fs1 w) (hr : fs1.vals[w]? = some (.pi n0 f)) (hk : PiRd C s1 I1 nn fs1 w pd pb f)
    (hnn : n0 < nn) (hnr : nodeRow fs1 n0 = some (.pi pd pb)) {op q0 p k typed t n u v : W} {Q : SR → St σ → Prop} (hG : Goes whole fs (KO n0 f []) fs1)
    (hQO : ∀ s2, 𝓞 ApOn KO s2 → Q (.norm [op, I1.N n0, I1.V w, q0, p, 1, k, 1, b, typed, t, n, u, v]) s2) :
    wp (apOpen C [op, I1.N n0, I1.V w, q0, p, 1, k, 0, b, typed, t, n, u, v]) Q X s1 := by
  have hal := hB.al; have hlo := hB.lo; have hhi := hB.hi
  have e8 := hB.k 8 (by decide); have e16 := hB.k 16 (by decide); have e24 := hB.k 24 (by decide)
  have c8 : (8 : W).toNat = 8 := rfl
  have c16 : (16 : W).toNat = 16 := rfl
  have c24 : (24 : W).toNat = 24 := rfl
  have ose : SSE = 148176367616 := rfl
  obtain ⟨frp, hfrp⟩ := hk.fr
  unfold apOpen
  obtain ⟨m1, x1, x2, x3, x4⟩ := hP.wr H.env (p := b) (w := 0) hal (Nat.le_refl _) hlo (by omega) (by decide)
  obtain ⟨m2, y1, y2, y3, y4⟩ := x2.wr H.env (p := b + 8) (w := I1.N n0) (by omega) (by omega) hlo (by omega) (hP.pre.N32 hnn)
  obtain ⟨m3, z1, z2, z3, z4⟩ := y2.wr H.env (p := b + 16) (w := I1.F f) (by omega) (by omega) hlo (by omega) (hP.pre.F32 (Array.getElem?_eq_some_iff.mp hfrp).1)
  refine wp_upd (by exact x1) (wp_upd (by exact y1) (wp_ev (a := I1.F f) (by exact (y2.pre.vrow hw.1 hr rfl).2.1) (wp_upd (by exact z1) (wp_pure ?_))))
  refine hQO _ ⟨ty1, I1, fs1, n0, f, [], z2, hc1, ⟨?_, ?_, z3, ⟨by omega, by show _ + 4 * 0 < _; omega, (fun j x hj => nomatch hj)⟩, by decide, (fun x hx => nomatch hx), ⟨frp, hfrp⟩, hnn⟩, ⟨⟨pd, pb, hnr⟩, by decide⟩, hG⟩
  · exact (z4 b hal (ne_of_toNat (by omega))).trans ((y4 b hal (ne_of_toNat (by omega))).trans x3)
  · exact (z4 _ (by omega) (ne_of_toNat (by omega))).trans y3

set_option maxHeartbeats 4000000 in
/-- **The type is reduced, and used.** -/
theorem apS2_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) (hB : ApB b) {CK : SpSt → Nat × Nat → K Bool} {a c : Nat} {as bs : List Nat} (hnil : as.isEmpty = true → ∀ S k, CK S k = pure true) (ha : VOK fs a) (hcv : VOK fs c)
    {t k n u v : W} (hl : as.isEmpty = true ↔ ¬ k + 1 < n) {Q : SR → St σ → Prop} (h : 𝓐 (fun tv k => spTy2 (lvlOps slot) k.1 (Cv k) (Wh k) tv a c as bs fun S => CK S k) t s1)
    (hQO : ∀ t' s2, 𝓞 ApOn (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => CK S k) s2 → Q (.norm [I.V c, I.V a, 1, k, 1, b, 1, t', n, u, v]) s2)
    (hQU : ∀ t' s2, 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s2 → Q (.norm [I.V c, I.V a, 1, k, 0, b, 0, t', n, u, v]) s2)
    (hQC : ∀ t' s2, 𝓐 (fun tv => CK (.ty tv)) t' s2 → Q (.cont [I.V c, I.V a, 1, k + 1, 0, b, 1, t', n, u, v]) s2)
    (hQF : ∀ l s2, l.getD 2 0 = 0 → l.getD 5 0 = b → 𝓔 false s2 → Q (.brk l) s2) :
    wp (apS2 C [I.V c, I.V a, 1, k, 0, b, 1, t, n, u, v]) Q X s1 := by
  obtain ⟨ty1, I1, fs1, tv, hP, hc1, htv, rfl, hG⟩ := h
  unfold apS2
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
  obtain ⟨rt, hrt⟩ := NM.L2.get_of_lt htv.2
  obtain ⟨t1, t2⟩ := hP.pre.vtag htv.1 hrt
  refine wp_ev (a := tagW rt) (by exact t1) (wp_popS (wp_seqM (fun vs s2 => ∃ w fs2 I2 ty2, vs = [I2.V w, I.V c, I.V a, 1, k, 0, b, 1, I2.V tv, n, u, v] ∧ s2.clock ≤ N ∧ VOK fs2 w ∧ Runs (fun k => Wh k tv) fs1 w fs2 ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · show wp ((Fd C Nm.prog (nm [119, 104, 110, 102]) [I1.V tv]).call _ _) _ _ _
      rw [Fd_whnf hctx]
      refine wp_callC (N := N) hc1 (fun hl => H.wn ty1 _ s1.dec I1 fs1 tv hl hP.pre.dec htv) ?_
      rintro _ s2 c2 ⟨w, fs2, I2, ty2, ⟨r1, hw, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      exact wp_pure ⟨w, fs2, I2, ty2, by rw [st2.ext.V tv htv.2], c2, hw, r1.eq fun k => by rw [H.wh], st2⟩
    · obtain ⟨n0, f, rfl⟩ := tagW_pi t2 (Decidable.not_not.mp q)
      exact wp_pure ⟨tv, fs1, I1, ty1, rfl, hc1, htv, (runs_whnf_pi hrt).eq fun k => by rw [H.wh], .refl hP.pre⟩
  rintro _ s2 ⟨w, fs2, I2, ty2, rfl, c2, hw, r1, st2⟩
  have hP2 := hP.step st2
  have htv2 := vokUp st2.le htv
  obtain ⟨rw', hrw⟩ := NM.L2.get_of_lt hw.2
  obtain ⟨t3, t4⟩ := hP2.pre.vtag hw.1 hrw
  -- the model has reduced the type
  have hG2 : ∀ q, (telRd fs2 w, piKids fs2 w) = q → Goes whole fs (fun k => match q.1, q.2 with
      | some (pn, pf), _ => spTel2 (lvlOps slot) k.1 (Cv k) pn pf [] a c fun S => CK S k
      | none, some (pd, pb, pf) => K.snap >>= fun _ => piK slot Cv CK as.isEmpty w pd pb pf a c k
      | none, none => convArgs2 (Cv k) (a :: as) (c :: bs)) fs2 := by
    rintro _ rfl r fs' hr
    refine hG _ _ ?_
    unfold spTy2
    refine r1.bind (g := fun k w => K.read (fun s => (telRd s w, piKids s w)) >>= fun q => _) (runs_rd (g := fun s => (telRd s w, piKids s w)) (hr.eq fun k => ?_))
    cases telRd fs2 w with
    | some q => rfl
    | none =>
      cases piKids fs2 w with
      | none => rfl
      | some q =>
        refine congrArg (fun z => (K.snap >>= z) fs2) (funext fun _ => ?_)
        unfold piK
        refine congrArg (fun z => spArg2 (Cv k) (K.lift (domM (lvlOps slot) k.1 (.val w) q.1 q.2.2)) a c >>= z) (funext fun r => ?_)
        cases r <;> rfl
  refine wp_ev (a := tagW rw') (by exact t3) (wp_ite (fun q9 => ?_) fun q9 => ?_)
  rotate_left
  · have hk6 : rw'.kind ≠ 6 := fun e => q9 ((tagW_sp t4).2.mpr e)
    have e : (telRd fs2 w, piKids fs2 w) = (none, none) := by
      unfold telRd piKids; rw [NM.L2.rowD_of hrw]
      cases rw' <;> first | rfl | exact absurd rfl hk6
    exact wp_pure (hQU _ s2 ⟨ty2, I2, fs2, hP2, c2, hG2 _ e⟩)
  obtain ⟨n0, f, rfl⟩ := tagW_pi t4 q9
  obtain ⟨pd, pb, hk⟩ := hP2.pre.piRd hw hrw
  have hnn : n0 < nn := t4.1
  have hnr : nodeRow fs2 n0 = some (.pi pd pb) := by
    have q := hk.kids
    unfold piKids at q; rw [NM.L2.rowD_of hrw] at q; dsimp only at q
    split at q
    · rename_i d b' e; cases q; exact e
    · cases q
  have r3 : ld32 C s2.mem (I2.V w <<< (5 : Nat)) = some (I2.N n0) := (hP2.pre.vrow hw.1 hrw rfl).1
  obtain ⟨N0, g1, -, g3⟩ := hk.wd
  obtain rfl : N0 = I2.N n0 := Option.some.inj (g1.symm.trans r3)
  obtain ⟨w1, w2, w3⟩ := hP2.pre.ovf hnn
  obtain ⟨w4, w5, w6⟩ := hP2.pre.ovf hk.blt
  have htel : telRd fs2 w = if ovfN fs2 n0 = true ∨ ovfN fs2 pb = true then none else some (n0, f) := by
    unfold telRd; rw [NM.L2.rowD_of hrw]; dsimp only; rw [hnr]
  refine wp_ev (a := I2.N n0) (by exact r3) (wp_ev (a := w1) (by exact w2) (wp_popS (wp_seqM (fun vs s3 => s3 = s2 ∧ ∃ op : W, vs = [op, I2.N n0, I2.V w, I.V c, I.V a, 1, k, 0, b, 1, I2.V tv, n, u, v] ∧
    ((op = 0 ∧ telRd fs2 w = none) ∨ (op = 1 ∧ telRd fs2 w = some (n0, f)))) ?_ ?_)))
  · refine wp_ite (fun q => wp_pure ⟨rfl, 0, rfl, .inl ⟨rfl, by rw [htel, ite_eq_left (.inl (w3.mp q))]⟩⟩) fun q => ?_
    refine wp_ev (a := I2.N pb) (by exact g3) (wp_ev (a := w4) (by exact w5) (wp_ite (fun q' => wp_pure ⟨rfl, 0, rfl, .inl ⟨rfl, by rw [htel, ite_eq_left (.inr (w6.mp q'))]⟩⟩) fun q' => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, ?_⟩⟩))
    rw [htel, ite_eq_right]; rintro (e | e)
    · exact q (w3.mpr e)
    · exact q' (w6.mpr e)
  rintro _ _ ⟨rfl, op, rfl, hop⟩
  rcases hop with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine apPi_wp H (last := as.isEmpty) hnil ha hcv hP2 c2 hw hrw hk htv2 hl (fun r fs' hr => hG2 (none, some (pd, pb, f)) (by rw [e, hk.kids]) _ _ (runs_sn (G := fun k _ => piK slot Cv CK as.isEmpty w pd pb f a c k) hr)) ?_ ?_
    · intro l t' s3 h3 hl3; have := hQC t' s3 h3; rw [← hl3] at this; exact this
    · intro l s3 h1 h2 h3; exact hQF _ s3 h1 h2 h3
  · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
    refine apOpen_wp H hB (KO := fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => CK S k) hP2 c2 hw hrw hk hnn hnr (hG2 (some (n0, f), piKids fs2 w) (by rw [e])) fun s3 h3 => hQO _ s3 h3

set_option maxHeartbeats 4000000 in
/-- **The pair at an open telescope.** -/
theorem apS3_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) (hB : ApB b) {CK : SpSt → Nat × Nat → K Bool} {a c : Nat} (ha : VOK fs a) (hcv : VOK fs c) {t k n u v : W} {Q : SR → St σ → Prop}
    (h : 𝓞 ApOn (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => CK S k) s1)
    (hQC : ∀ s2, 𝓞 (fun _ _ _ => True) (fun pn pf P => CK (.tel pn pf P)) s2 → Q (.cont [I.V c, I.V a, 1, k + 1, 1, b, 1, t, n, u, v]) s2)
    (hQF : ∀ l s2, l.getD 2 0 = 0 → l.getD 5 0 = b → 𝓔 false s2 → Q (.brk l) s2) :
    wp (apS3 C [I.V c, I.V a, 1, k, 1, b, 1, t, n, u, v]) Q X s1 := by
  obtain ⟨ty1, I1, fs1, pn, pf, P, hP, hc1, hT, ⟨⟨pd, pb, hnp⟩, hlen⟩, hG⟩ := h
  have ha1 := vokUp hP.le ha; have hv1 := vokUp hP.le hcv
  obtain ⟨frp, hfrp⟩ := hT.fr
  -- the rows of the telescope's node, in any later state
  have node : ∀ {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : State}, EPre (lvlSvc hctx hD hX slot S) T nn ty' (b + 88) s' I' fs' → fs1.Le fs' → I'.N = I1.N →
      ld32 C s'.mem (I1.N pn <<< (4 : Nat)) = some (I'.N pd) ∧ ld32 C s'.mem (I1.N pn <<< (4 : Nat) + 4) = some (I'.N pb) ∧ pd < nn ∧ pb < nn := by
    intro ty' s' I' fs' hp hle e
    obtain ⟨r, tg, n1, n2, -⟩ := hp.ntag hT.nlt
    cases (nodeRow_le hle hnp).symm.trans n1
    rw [← e]
    exact ⟨n2.2.1, n2.2.2.1, n2.2.2.2.1, n2.2.2.2.2⟩
  have hG1 : Goes whole fs (fun k => spArg2 (Cv k) (K.lift (evalN (lvlOps slot) false k.1 pd pf P)) a c >>= telR CK pb pf P a k) fs1 := by
    intro r fs' hr
    refine hG _ _ ?_
    unfold spTel2
    refine runs_rd (g := fun s => nodeRow s pn) (G := fun k nr => match nr with
      | some (.pi pd pb) => _
      | _ => K.fail .internal) ?_
    rw [hnp]
    refine runs_sn (hr.eq fun k => ?_)
    refine congrArg (fun z => (spArg2 (Cv k) (K.lift (evalN (lvlOps slot) false k.1 pd pf P)) a c >>= z) fs1) (funext fun r => ?_)
    cases r <;> rfl
  unfold apS3
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  refine wp_ev (a := I1.N pn) (by exact hT.wpn) (wp_popS (wp_seqI (fun vs s2 => ∃ fs2 I2 ty2, vs = [I1.N pn, I.V c, I.V a, 1, k, 1, b, 1, t, n, u, v] ∧ s2.clock ≤ N ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 ∧ Runs (fun k => spArg2 (Cv k) (K.lift (evalN (lvlOps slot) false k.1 pd pf P)) a c) fs1 true fs2) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hne : a ≠ c := fun e => q (by rw [e]; rfl)
      obtain ⟨n1, -, n3, -⟩ := node hP.pre (.refl _) rfl
      refine wp_ev (a := I1.N pd) (by exact n1) (wp_ev (a := I1.F pf) (by exact hT.wpf) (wp_ev (a := nw P.length) (by exact hT.wpk) ?_))
      rw [Fd_eval_n hctx]
      refine wp_callC (N := N) hc1 (fun _ => evalN_engw (s := s1.dec) H.ops hctx H.env false H.ev hP.pre.dec n3 hfrp (hT.src hB _) hT.lt) ?_
      rintro _ s2 c2 ⟨d, fs2, I2, ty2, ⟨⟨K0, u1⟩, hd, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 (b + 88) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      have hP2 := hP.step st2
      refine wp_popS ?_
      show wp ((Fd C Nm.prog (nm [99, 118]) [I.V a, I.V c, I2.V d]).call _ _) _ _ _
      rw [← hP2.ext.V a ha.2, ← hP2.ext.V c hcv.2]
      refine wp_callC (N := N) c2 (fun hl => H.cv ty2 _ s2.dec I2 fs2 a c (some d) hl hP2.pre.dec (vokUp hP2.le ha) (vokUp hP2.le hcv) (someTy hd)) ?_
      rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨r2, rfl⟩, st3⟩
      have st3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 (b + 88) s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
      rw [hP2.ext.V a ha.2, hP2.ext.V c hcv.2]
      have run := runs_sparg_ne (Cv := Cv) (D := fun k => K.lift (evalN (lvlOps slot) false k.1 pd pf P)) hne (runs_lift (m := fun k => evalN (lvlOps slot) false k pd pf P) u1) r2
      cases r with
      | false =>
        refine wp_ite (fun _ => wp_pure (hQF _ s3 rfl rfl ⟨ty3, I3, fs3, hP2.step st3, c3, hG1 _ _ ?_⟩)) fun q => absurd rfl q
        exact run.bind (g := telR CK pb pf P a) (Runs.pure _ _)
      | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨fs3, I3, ty3, rfl, c3, st2.trans st3, run⟩
    · have q : I.V a = I.V c := Decidable.not_not.mp q
      rw [← hP.ext.V a ha.2, ← hP.ext.V c hcv.2] at q
      obtain rfl := hP.pre.V_inj ha1 hv1 q
      exact wp_pure ⟨fs1, I1, ty1, rfl, hc1, .refl hP.pre, runs_sparg_eq (H.refl a fs1)⟩
  rintro _ s3 ⟨fs3, I3, ty3, rfl, c3, st3, run⟩
  have hP3 := hP.step st3
  have hT3 := hT.step hB st3
  obtain ⟨-, n2, -, n4⟩ := node st3.pre st3.le st3.ext.N
  obtain ⟨wm, g1, g2⟩ := st3.pre.nm1 n4
  obtain ⟨va, hva⟩ : ∃ va, va = if usesVar fs3 pb = true then a else 0 := ⟨_, rfl⟩
  have hva3 : va < fs3.vals.size := by
    rw [hva]; split
    · exact (vokUp hP3.le ha).2
    · exact NM.L2.lt_of_get st3.pre.wf.v0
  have hal := hB.al; have hlo := hB.lo; have hhi := hB.hi
  have e8 := hB.k 8 (by decide); have e24 := hB.k 24 (by decide); have e16 := hB.k 16 (by decide)
  have c8 : (8 : W).toNat = 8 := rfl
  have c16 : (16 : W).toNat = 16 := rfl
  have c24 : (24 : W).toNat = 24 := rfl
  have ose : SSE = 148176367616 := rfl
  have es := slot4_toNat (b := b + 24) (j := P.length) (n := P.length) (by omega) (Nat.le_refl _)
  have ea : b + 24 + nw P.length <<< (2 : Nat) = slot4 (b + 24) P.length := by rw [slot4_shift, nw_toNat (by omega)]
  have en : nw P.length + 1 = nw (P.length + 1) := (BitVec.ofNat_add _ _).symm
  have hx32 : (I3.V va).toNat < 2 ^ 32 := by
    rw [hva]; split
    · exact st3.pre.vlt (vokUp hP3.le ha)
    · rw [st3.pre.V0]; decide
  obtain ⟨m1, x1, x2, x3, x4⟩ := hP3.wr H.env (p := slot4 (b + 24) P.length) (w := I3.V va) (by omega) (by omega) hlo (by omega) hx32
  obtain ⟨m2, y1, y2, y3, y4⟩ := x2.wr H.env (p := b) (w := nw (P.length + 1)) hal (Nat.le_refl _) hlo (by omega) (by rw [nw_toNat (by omega)]; omega)
  obtain ⟨m3, z1, z2, z3, z4⟩ := y2.wr H.env (p := b + 8) (w := I3.N pb) (by omega) (by omega) hlo (by omega) (st3.pre.N32 n4)
  refine wp_ev (a := I3.N pb) (by exact n2) (wp_ev (a := nw P.length) (by exact hT3.wpk) (wp_ev (a := wm) (by exact g1) (wp_popS (wp_seqM (fun vs s4 => vs = [nw P.length, I3.N pb, I1.N pn, I.V c, I.V a, 1, k, 1, b, 1, t, n, u, v] ∧ s4 = { s3 with mem := m1 }) ?_ ?_))))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hu := g2.mp q
      refine wp_upd (m := m1) ?_ (wp_pure ⟨rfl, rfl⟩)
      show st32 C s3.mem (b + 24 + nw P.length <<< (2 : Nat)) 0 = _
      rw [ea, ← x1, hva, hu]; exact congrArg _ st3.pre.V0.symm
    · have hu : usesVar fs3 pb = true := by cases e : usesVar fs3 pb with | true => rfl | false => exact absurd (g2.mpr e) q
      refine wp_upd (m := m1) ?_ (wp_pure ⟨rfl, rfl⟩)
      show st32 C s3.mem (b + 24 + nw P.length <<< (2 : Nat)) (I.V a) = _
      rw [ea, ← x1, hva, hu, ← hP3.ext.V a ha.2]; rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_upd (m := m2) (by show st32 C m1 b (nw P.length + 1) = _; rw [en]; exact y1) (wp_upd (m := m3) (by exact z1) (wp_pure ?_))
  have hl : (P.map I3.V).length = P.length := List.length_map _
  have far : ∀ q : W, q.toNat % 4 = 0 → q ≠ slot4 (b + 24) P.length → q ≠ b → q ≠ b + 8 → ld32 C m3 q = ld32 C s3.mem q := fun q a1 a2 a3 a4 => (z4 q a1 a4).trans ((y4 q a1 a3).trans (x4 q a1 a2))
  refine hQC _ ⟨ty3, I3, fs3, pb, pf, P ++ [va], z2, c3, ⟨?_, z3, ?_, ?_, ?_, ?_, ⟨frp, st3.le.frames _ _ hfrp⟩, n4⟩, trivial, fun r fs' hr => hG1 r fs' (run.bind (g := telR CK pb pf P a) ?_)⟩
  · rw [List.length_append, List.length_singleton]; exact (z4 b hal (ne_of_toNat (by omega))).trans y3
  · exact (far _ (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans hT3.wpf
  · rw [List.map_append]
    refine argsAt_congr (argsAt_snoc (m' := m1) (w := I3.V va) hT3.buf (by rw [hl]; omega) (by rw [hl]; exact x3) (by rw [hl]; exact x4)) fun q a1 a2 a3 => ?_
    exact (z4 q a1 (ne_of_toNat (by omega))).trans (y4 q a1 (ne_of_toNat (by omega)))
  · rw [List.length_append, List.length_singleton]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT3.lt x hx
    · rw [List.mem_singleton.mp hx]; exact hva3
  · refine runs_sn (G := fun k _ => K.read (fun s => usesVar s pb) >>= fun u => CK (.tel pb pf (P ++ [if u = true then a else 0])) k) (runs_rd (g := fun s => usesVar s pb) (G := fun k u => CK (.tel pb pf (P ++ [if u = true then a else 0])) k) ?_)
    rw [← hva]; exact hr

theorem runs_wp_nil {ops : AtomOps} {S : SpSt} {fs1 : State} : Runs (fun k => spineP2 ops k.1 (Cv k) (Wh k) [] [] S) fs1 true fs1 :=
  (Runs.pure true fs1).eq fun _ => by simp only [spineP2]

/-- One more pair is left. -/
theorem sp_ty {ops : AtomOps} {a c : Nat} {as bs : List Nat} {t : Nat} {k : Nat × Nat} : spineP2 ops k.1 (Cv k) (Wh k) (a :: as) (c :: bs) (.ty t) = spTy2 ops k.1 (Cv k) (Wh k) t a c as bs fun S => spineP2 ops k.1 (Cv k) (Wh k) as bs S := by
  simp only [spineP2]

/-- **What the walk has before the pair `j`.** -/
def ApS (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (ty : Gh) (b : W)
    (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (N : Nat) (whole : Nat × Nat → K Bool) (Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool) (Wh : Nat × Nat → Nat → K Nat) (as bs : List Nat) (tel typed t : W) (s1 : St σ) : Prop :=
  (typed = 1 ∧ tel = 0 ∧ ApA (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole (fun tv k => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs (.ty tv)) t s1) ∨
  (typed = 1 ∧ tel = 1 ∧ ApO (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole (fun _ _ _ => True) (fun pn pf P k => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs (.tel pn pf P)) s1) ∨
  (typed = 0 ∧ tel = 0 ∧ ApU (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs N whole (fun k => convArgs2 (Cv k) as bs) s1)

local notation "𝓢" => ApS hctx hD hX slot S T nn ty b m φ I fs N whole Cv Wh

theorem ApS.nil {tel typed t : W} (h : 𝓢 [] [] tel typed t s1) : 𝓔 true s1 := by
  rcases h with ⟨-, -, ty1, I1, fs1, tv, hP, hc, -, -, hG⟩ | ⟨-, -, ty1, I1, fs1, pn, pf, P, hP, hc, -, -, hG⟩ | ⟨-, -, ty1, I1, fs1, hP, hc, hG⟩
  · exact ⟨ty1, I1, fs1, hP, hc, hG _ _ runs_wp_nil⟩
  · exact ⟨ty1, I1, fs1, hP, hc, hG _ _ runs_wp_nil⟩
  · exact ⟨ty1, I1, fs1, hP, hc, hG _ _ runs_cargs_nil⟩

/-- The invariant at a pair is at least the raised top. -/
theorem ApS.mid {as bs : List Nat} {tel typed t : W} (h : 𝓢 as bs tel typed t s1) : ∃ ty1 I1 fs1, EMid (lvlSvc hctx hD hX slot S) T nn ty b (b + 88) m φ I fs ty1 s1 I1 fs1 ∧ s1.clock ≤ N := by
  rcases h with ⟨-, -, ty1, I1, fs1, tv, hP, hc, -, -, hG⟩ | ⟨-, -, ty1, I1, fs1, pn, pf, P, hP, hc, -, -, hG⟩ | ⟨-, -, ty1, I1, fs1, hP, hc, hG⟩ <;> exact ⟨ty1, I1, fs1, hP, hc⟩

theorem ApS.dec {as bs : List Nat} {tel typed t : W} (h : 𝓢 as bs tel typed t s1) : 𝓢 as bs tel typed t s1.dec := by
  have q : ∀ {n : Nat}, n ≤ N → n - 1 ≤ N := fun h => by omega
  rcases h with ⟨e1, e2, ty1, I1, fs1, tv, hP, hc, hr⟩ | ⟨e1, e2, ty1, I1, fs1, pn, pf, P, hP, hc, hr⟩ | ⟨e1, e2, ty1, I1, fs1, hP, hc, hr⟩
  · exact .inl ⟨e1, e2, ty1, I1, fs1, tv, hP.dec, q hc, hr⟩
  · exact .inr (.inl ⟨e1, e2, ty1, I1, fs1, pn, pf, P, hP.dec, q hc, hr⟩)
  · exact .inr (.inr ⟨e1, e2, ty1, I1, fs1, hP.dec, q hc, hr⟩)

set_option maxHeartbeats 4000000 in
/-- **A round of the walk.** -/
theorem apBody_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) (hB : ApB b) (hwf : fs.WF) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {j n a c : Nat} {as bs : List Nat} (hn : n < 2 ^ 30) (hj : j + 1 + as.length = n) (hlen : as.length = bs.length)
    (ga : (argsD fs u)[j]? = some a) (gc : (argsD fs v)[j]? = some c) {tel typed t : W} {Q : SR → St σ → Prop} (h : 𝓢 (a :: as) (c :: bs) tel typed t s1)
    (hQ : ∀ tel' typed' t' s2, 𝓢 as bs tel' typed' t' s2 → Q (.norm [1, nw (j + 1), tel', b, typed', t', nw n, I.V u, I.V v]) s2 ∧ Q (.cont [1, nw (j + 1), tel', b, typed', t', nw n, I.V u, I.V v]) s2)
    (hQF : ∀ l s2, l.getD 0 0 = 0 → l.getD 3 0 = b → 𝓔 false s2 → Q (.brk l) s2) :
    wp (apBody C [1, nw j, tel, b, typed, t, nw n, I.V u, I.V v]) Q X s1 := by
  obtain ⟨ty1, I1, fs1, hP, hc1⟩ := h.mid
  have hu1 := vokUp hP.le hu; have hv1 := vokUp hP.le hv
  obtain ⟨va, wa, a1, a2⟩ := (hP.pre.argRd hu1).2 j a (by rw [(headArgs_le hP.le hu).2]; exact ga)
  obtain ⟨vc, wc, a3, a4⟩ := (hP.pre.argRd hv1).2 j c (by rw [(headArgs_le hP.le hv).2]; exact gc)
  have ha : VOK fs a := args_ok hwf hu.2 a (List.mem_of_getElem? ga)
  have hc : VOK fs c := args_ok hwf hv.2 c (List.mem_of_getElem? gc)
  rw [hP.ext.V u hu.2] at a1; rw [hP.ext.V v hv.2] at a3
  rw [hP.ext.V a ha.2] at a2; rw [hP.ext.V c hc.2] at a4
  have ej : nw j + 1 = nw (j + 1) := (BitVec.ofNat_add _ _).symm
  have hl : as.isEmpty = true ↔ ¬ nw j + 1 < nw n := by
    rw [ej, lt_nw (by omega) (by omega), List.isEmpty_iff, ← List.length_eq_zero_iff]; omega
  have hnil : as.isEmpty = true → ∀ (Z : SpSt) (k : Nat × Nat), spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs Z = pure true := fun e Z k => by
    obtain rfl := List.isEmpty_iff.mp e
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    simp only [spineP2]
  unfold apBody
  refine wp_ev (by exact a1) (wp_ev (by exact a2) (wp_ev (by exact a3) (wp_ev (by exact a4) (wp_popS (wp_seqI (fun vs s2 => ∃ tel' t', vs = [I.V c, I.V a, 1, nw j, tel', b, typed, t', nw n, I.V u, I.V v] ∧
    ((typed = 1 ∧ tel' = 0 ∧ 𝓐 (fun tv k => spTy2 (lvlOps slot) k.1 (Cv k) (Wh k) tv a c as bs fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) t' s2) ∨
     (typed = 1 ∧ tel' = 1 ∧ 𝓞 ApOn (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) s2) ∨
     (typed = 0 ∧ tel' = 0 ∧ 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s2))) ?_ ?_)))))
  · have hO : tel = 1 → typed = 1 → 𝓞 (fun _ _ _ => True) (stopK slot (fun tv k => spTy2 (lvlOps slot) k.1 (Cv k) (Wh k) tv a c as bs fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S)
        (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S)) s1 := by
      rintro rfl rfl
      rcases h with ⟨-, e, -⟩ | ⟨-, -, h⟩ | ⟨e, -⟩
      · exact absurd e (by decide)
      · obtain ⟨ty1, I1, fs1, pn, pf, P, hP, hc, hT, hR, hG⟩ := h
        exact ⟨ty1, I1, fs1, pn, pf, P, hP, hc, hT, hR, fun r fs' hr => hG r fs' (hr.eq fun k => by simp only [spineP2]; rfl)⟩
      · exact absurd e (by decide)
    have pass : tel = 0 → (∃ tel' t', [I.V c, I.V a, 1, nw j, tel, b, typed, t, nw n, I.V u, I.V v] = [I.V c, I.V a, 1, nw j, tel', b, typed, t', nw n, I.V u, I.V v] ∧
        ((typed = 1 ∧ tel' = 0 ∧ 𝓐 (fun tv k => spTy2 (lvlOps slot) k.1 (Cv k) (Wh k) tv a c as bs fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) t' s1) ∨
         (typed = 1 ∧ tel' = 1 ∧ 𝓞 ApOn (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) s1) ∨
         (typed = 0 ∧ tel' = 0 ∧ 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s1))) → wp (apS1 C [I.V c, I.V a, 1, nw j, tel, b, typed, t, nw n, I.V u, I.V v]) (midQ (fun vs s2 => ∃ tel' t', vs = [I.V c, I.V a, 1, nw j, tel', b, typed, t', nw n, I.V u, I.V v] ∧
        ((typed = 1 ∧ tel' = 0 ∧ 𝓐 (fun tv k => spTy2 (lvlOps slot) k.1 (Cv k) (Wh k) tv a c as bs fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) t' s2) ∨
         (typed = 1 ∧ tel' = 1 ∧ 𝓞 ApOn (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) s2) ∨
         (typed = 0 ∧ tel' = 0 ∧ 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s2))) (popQ (fun vs => vs.tail.tail) Q)) X s1 := by
      rintro rfl h; unfold apS1; exact wp_ite (fun _ => wp_pure h) fun q => absurd rfl q
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · refine pass rfl ⟨0, t, rfl, .inl ⟨rfl, rfl, ?_⟩⟩
      obtain ⟨ty1, I1, fs1, tv, hP, hc, h1, h2, hG⟩ := h
      exact ⟨ty1, I1, fs1, tv, hP, hc, h1, h2, fun r fs' hr => hG r fs' (hr.eq fun k => congrFun sp_ty fs1)⟩
    · exact apS1_wp H hB (KT := fun tv k => spTy2 (lvlOps slot) k.1 (Cv k) (Wh k) tv a c as bs fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S)
        (KO := fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) (.inr ⟨rfl, hO rfl rfl⟩)
        (fun t' s2 h2 => ⟨0, t', rfl, .inl ⟨rfl, rfl, h2⟩⟩) fun s2 h2 => ⟨1, t, rfl, .inr (.inl ⟨rfl, rfl, h2⟩)⟩
    · exact pass rfl ⟨0, t, rfl, .inr (.inr ⟨rfl, rfl, h⟩)⟩
  rintro _ s2 ⟨tel', t', rfl, h2⟩
  refine wp_seqI (fun vs s3 => ∃ tel' typed' t', vs = [I.V c, I.V a, 1, nw j, tel', b, typed', t', nw n, I.V u, I.V v] ∧
     ((typed' = 1 ∧ tel' = 1 ∧ 𝓞 ApOn (fun pn pf P k => spTel2 (lvlOps slot) k.1 (Cv k) pn pf P a c fun S => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) s3) ∨
     (typed' = 0 ∧ tel' = 0 ∧ 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s3))) ?_ ?_
  · rcases h2 with ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩
    · refine apS2_wp H hB (CK := fun S k => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) hnil ha hc hl h2 ?_ ?_ ?_ ?_
      · exact fun t' s3 h3 => ⟨1, 1, t', rfl, .inl ⟨rfl, rfl, h3⟩⟩
      · exact fun t' s3 h3 => ⟨0, 0, t', rfl, .inr ⟨rfl, rfl, h3⟩⟩
      · intro t' s3 h3; have := (hQ 0 1 t' s3 (.inl ⟨rfl, rfl, h3⟩)).2; rw [← ej] at this; exact this
      · exact fun l s3 h1 h2 h3 => hQF _ s3 (by simpa using h1) (by simpa using h2) h3
    · unfold apS2
      exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨1, 1, t', rfl, .inl ⟨rfl, rfl, h2⟩⟩
    · unfold apS2
      exact wp_ite (fun _ => wp_pure ⟨0, 0, t', rfl, .inr ⟨rfl, rfl, h2⟩⟩) fun q => absurd rfl q
  rintro _ s3 ⟨tel', typed', t', rfl, h3⟩
  refine wp_seqI (fun vs s4 => ∃ t', vs = [I.V c, I.V a, 1, nw j, 0, b, 0, t', nw n, I.V u, I.V v] ∧ 𝓤 (fun k => convArgs2 (Cv k) (a :: as) (c :: bs)) s4) ?_ ?_
  · rcases h3 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
    · refine apS3_wp H hB (CK := fun S k => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) as bs S) ha hc h3 ?_ ?_
      · intro s4 h4; have := (hQ 1 1 t' s4 (.inr (.inl ⟨rfl, rfl, h4⟩))).2; rw [← ej] at this; exact this
      · exact fun l s3 h1 h2 h3 => hQF _ s3 (by simpa using h1) (by simpa using h2) h3
    · unfold apS3
      exact wp_ite (fun _ => wp_pure ⟨t', rfl, h3⟩) fun q => absurd rfl q
  rintro _ s4 ⟨t', rfl, h4⟩
  refine wp_seqI (fun vs s5 => vs = [I.V c, I.V a, 1, nw j, 0, b, 0, t', nw n, I.V u, I.V v] ∧ 𝓤 (fun k => convArgs2 (Cv k) as bs) s5) ?_ ?_
  · refine apS4_wp H ha hc h4 (fun s5 h5 => ⟨rfl, h5⟩) ?_
    exact fun l s3 h1 h2 h3 => hQF _ s3 (by simpa using h1) (by simpa using h2) h3
  rintro _ s5 ⟨rfl, h5⟩
  refine wp_pure ?_
  have := (hQ 0 0 t' s5 (.inr (.inr ⟨rfl, rfl, h5⟩))).1; rw [← ej] at this; exact this

set_option maxHeartbeats 2000000 in
/-- **The walk of `app_rule`.** -/
theorem apE_wp (H : ApCtx hctx hD hX slot S T nn Sx Cv Wh N) {s : St σ} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hN : s.clock ≤ N) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hl : (argsD fs u).length = (argsD fs v).length)
    {typed t : W} (h0 : (typed = 1 ∧ ∃ tv, VOK fs tv ∧ t = I.V tv ∧ whole = fun k => spineP2 (lvlOps slot) k.1 (Cv k) (Wh k) (argsD fs u) (argsD fs v) (.ty tv)) ∨ (typed = 0 ∧ whole = fun k => convArgs2 (Cv k) (argsD fs u) (argsD fs v))) :
    wp (apE C [typed, t, nw (argsD fs u).length, I.V u, I.V v]) (retQ fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs whole fs r fs' ∧ x = bw r) s') X s := by
  have hb := h.top
  have hn : (argsD fs u).length < 2 ^ 30 := (h.argRd hu).1
  have ose : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have eG := GSS_nat
  have hb1 := hb.lo; have hb2 := hb.al
  unfold apE
  refine wp_ev (a := b) (by exact h.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_)
  have hcap : b.toNat ≤ SSE := by
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap; omega
  have hB : ApB b := ⟨hb.lo, hb.al, hcap⟩
  have e88 := hB.k 88 (by decide)
  have c88 : (88 : W).toNat = 88 := rfl
  obtain ⟨u1, hm1⟩ := (EMid.refl h).room H.env (b2 := b + 88) ⟨by omega, by omega, by omega⟩ (by omega)
  refine wp_upd (by exact u1) (wp_popS ?_)
  refine wp_seqM (fun vs s2 => ∃ r, vs.getD 0 0 = bw r ∧ vs.getD 3 0 = b ∧ ApE (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs N whole r s2) ?_ ?_
  · refine wp_while (fun vs s2 => ∃ j tel typed t, j ≤ (argsD fs u).length ∧ vs = [1, nw j, tel, b, typed, t, nw (argsD fs u).length, I.V u, I.V v] ∧
      ApS hctx hD hX slot S T nn ty b s.mem s.ffi I fs N whole Cv Wh ((argsD fs u).drop j) ((argsD fs v).drop j) tel typed t s2) ?_ ⟨0, 0, typed, t, Nat.zero_le _, rfl, ?_⟩
    · rintro _ s2 ⟨j, tel, typed, t, hj, rfl, h2⟩
      refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
      · have z : ¬ nw j < nw (argsD fs u).length := if01.mp z
        rw [lt_nw (by omega) (by omega)] at z
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at h2
        exact ⟨true, rfl, rfl, h2.nil⟩
      have z : nw j < nw (argsD fs u).length := Decidable.byContradiction fun c => z (if01.mpr c)
      rw [lt_nw (by omega) (by omega)] at z
      obtain ⟨x, hx⟩ : ∃ x, (argsD fs u)[j]? = some x := ⟨_, List.getElem?_eq_getElem z⟩
      obtain ⟨y, hy⟩ : ∃ y, (argsD fs v)[j]? = some y := ⟨_, List.getElem?_eq_getElem (hl ▸ z)⟩
      have e1 : (argsD fs u).drop j = x :: (argsD fs u).drop (j + 1) := by
        obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp hx
        rw [List.drop_eq_getElem_cons l1, l2]
      have e2 : (argsD fs v).drop j = y :: (argsD fs v).drop (j + 1) := by
        obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp hy
        rw [List.drop_eq_getElem_cons l1, l2]
      rw [e1, e2] at h2
      refine apBody_wp H hB h.wf hu hv hn (by rw [List.length_drop]; omega) (by rw [List.length_drop, List.length_drop]; omega) hx hy h2.dec ?_ ?_
      · exact fun tel' typed' t' s3 h3 => ⟨⟨j + 1, tel', typed', t', z, rfl, h3⟩, ⟨j + 1, tel', typed', t', z, rfl, h3⟩⟩
      · exact fun l s3 g1 g2 g3 => ⟨false, g1, g2, g3⟩
    · rcases h0 with ⟨rfl, tv, htv, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, ty, I, fs, tv, hm1, hN, htv, rfl, fun _ _ q => q⟩
      · exact .inr (.inr ⟨rfl, rfl, ty, I, fs, hm1, hN, fun _ _ q => q⟩)
  rintro vs s2 ⟨r, g1, g2, ty2, I2, fs2, hP, c2, run⟩
  refine wp_upd (m := upd1 s2.mem GSS b) (by show st64 C s2.mem GSS (vs.getD 3 0) = _; rw [g2, st64_upd1, ite_eq_left hP.pre.ss.2]) (wp_pure ⟨r, fs2, I2, ty2, ⟨run, g1⟩, hP.pop H.env hb⟩)

section
variable {s : St σ} {c : Lsp} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Iv : Nat × Nat → Nat → K Nat} {cmp : LvlCmp} {fs' fs1 fs2 : State} {u v : Nat} {ops : AtomOps} {Hd : Nat × Nat → Nat → Nat → K Bool} {Ht : Nat × Nat → Nat → K (Option Nat)}

theorem runs_app_no (h : ¬ ((rowD fs u).kind = 7 ∧ (rowD fs v).kind = 7 ∧ (argsD fs u).length = (argsD fs v).length)) (hu : (headArgs2 fs u).2 = argsD fs u) (hv : (headArgs2 fs v).2 = argsD fs v) :
    Runs (fun k => appRuleP2 ops k.1 (Hd k) (Ht k) (Cv k) (Wh k) u v) fs false fs := by
  unfold appRuleP2
  refine runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, headArgs2 s u, headArgs2 s v)) ?_
  dsimp only
  by_cases h7 : (rowD fs u).kind = 7 ∧ (rowD fs v).kind = 7
  · refine runs_if h7 (runs_el ?_ (Runs.pure _ _))
    rw [hu, hv]; exact fun e => h ⟨h7.1, h7.2, e⟩
  · exact runs_el h7 (Runs.pure _ _)

/-- The walk, given the head's type. -/
def appT (ops : AtomOps) (Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool) (Wh : Nat × Nat → Nat → K Nat) (as bs : List Nat) (k : Nat × Nat) : Option Nat → K Bool
  | some t => spineP2 ops k.1 (Cv k) (Wh k) as bs (.ty t)
  | none => convArgs2 (Cv k) as bs

/-- What follows the pair that is compared first. -/
def appF (ops : AtomOps) (Ht : Nat × Nat → Nat → K (Option Nat)) (Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool) (Wh : Nat × Nat → Nat → K Nat) (hu : Nat) (as bs : List Nat) (k : Nat × Nat) : Bool → K Bool
  | true => Ht k hu >>= appT ops Cv Wh as bs k
  | false => pure false

/-- What follows the test of the heads. -/
def appH (ops : AtomOps) (Ht : Nat × Nat → Nat → K (Option Nat)) (Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool) (Wh : Nat × Nat → Nat → K Nat) (hu : Nat) (as bs : List Nat) (k : Nat × Nat) : Bool → K Bool
  | true => first2 (Cv k) as bs >>= appF ops Ht Cv Wh hu as bs k
  | false => pure false

theorem runs_first_no {as bs : List Nat} : Runs (fun k => first2 (Cv k) as bs) fs true fs := by
  unfold first2
  exact runs_picked (f := fun k c => match c with
    | 0 => pure true
    | j + 1 => match as[j]?, bs[j]? with
      | some p, some q => Cv k p q none
      | _, _ => pure true) 0 (Runs.pure _ _)

theorem runs_first_at {as bs : List Nat} {j p q : Nat} {r : Bool} (ha : as[j]? = some p) (hb : bs[j]? = some q) (h : Runs (fun k => Cv k p q none) fs r fs') : Runs (fun k => first2 (Cv k) as bs) fs r fs' := by
  unfold first2
  refine runs_picked (f := fun k c => match c with
    | 0 => pure true
    | j + 1 => match as[j]?, bs[j]? with
      | some p, some q => Cv k p q none
      | _, _ => pure true) (j + 1) (h.eq fun k => ?_)
  dsimp only
  rw [ha, hb]

/-- The major arguments of two recursor applications, compared first. -/
noncomputable def apMaj (C : Ctx) (v t : W) (x : List W) : PM σ SR :=
  if t = 6 then
    PM.ev (fun s => ld32 C s.mem (v <<< (5 : Nat))) fun v_5 => PM.ev (fun s => ld32 C s.mem (98784247808 + v_5 <<< (2 : Nat))) fun v_6 => PM.ev (fun s => ld8 C s.mem (94489280512 + v_6 <<< (7 : Nat))) fun v_7 =>
      if v_7 = 6 then
        PM.ev (fun s => ld32 C s.mem (v <<< (5 : Nat))) fun v_8 => PM.ev (fun s => ld32 C s.mem (98784247808 + v_8 <<< (2 : Nat))) fun v_9 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_9 <<< (7 : Nat) + 48)) fun v_10 =>
          if v_10 < x.getD 0 0 then
            PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat))) fun v_11 => PM.ev (fun s => ld32 C s.mem ((v_11 + v_10) <<< (2 : Nat))) fun v_12 =>
            PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< (5 : Nat))) fun v_13 => PM.ev (fun s => ld32 C s.mem ((v_13 + v_10) <<< (2 : Nat))) fun v_14 =>
              if v_12 ≠ v_14 then
                PM.popS (fun vs => vs.tail.tail.tail.tail) ((Fd C Nm.prog (nm [99, 118]) [v_12, v_14, 0]).call (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (v_14 :: v_12 :: v_10 :: v :: x))) PM.throw)
              else PM.pure (SR.norm x)
          else PM.pure (SR.norm x)
      else PM.pure (SR.norm x)
  else PM.pure (SR.norm x)

set_option maxHeartbeats 1000000 in
/-- **The major arguments first.** -/
theorem apMaj_wp {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Lp : Nat → Nat} {Rl : Nat → W} (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hCt : CtIn hctx hD hX slot S Lp Rl T nn) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {hd : Nat} {rh : VRec} (hu : VOK fs u) (hv : VOK fs v) (hhd : VOK fs hd) (hrh : fs.vals[hd]? = some rh) (hl : (argsD fs u).length = (argsD fs v).length)
    {Q : SR → St σ → Prop}
    (hQ : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => first2 (Cv k) (argsD fs u) (argsD fs v)) fs true fs' →
      Q (.norm [nw (argsD fs u).length, I.V u, I.V v]) s')
    (hF : ∀ s' fs' I' ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => first2 (Cv k) (argsD fs u) (argsD fs v)) fs false fs' → Q (.retv 0) s') :
    wp (apMaj C (I.V hd) (tagW rh) [nw (argsD fs u).length, I.V u, I.V v]) Q X s := by
  have no := hQ s fs I ty hN (.refl h) runs_first_no
  obtain ⟨-, g1⟩ := h.vtag hhd.1 hrh
  have hlt := (h.argRd hu).1
  unfold apMaj
  refine wp_ite (fun q6 => ?_) fun _ => wp_pure no
  obtain ⟨c, ls, rfl⟩ := tagW_6 g1 q6
  obtain ⟨r1, -, -⟩ := h.vrow hhd.1 hrh rfl
  have r1 : ld32 C s.mem (I.V hd <<< (5 : Nat)) = some (nw c) := r1
  obtain ⟨w, w1, q'⟩ := hCt _ _ _ _ _ h.tab c g1.1
  obtain ⟨k1, k2⟩ := q'.kind
  refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact k1) (wp_ite (fun k6 => ?_) fun _ => wp_pure no)))
  have k6 : (fs.ct c).kind = 6 := (kW k2 (j := 6) (by decide)).mp k6
  obtain ⟨m1, -, -, m2, -⟩ := q'.recu k6
  refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).mi) (by exact m2) (wp_ite (fun ql => ?_) fun _ => wp_pure no)))
  have ql : (fs.ct c).mi < (argsD fs u).length := (lt_nw m1 (by omega)).mp ql
  obtain ⟨x, hx⟩ : ∃ x, (argsD fs u)[(fs.ct c).mi]? = some x := ⟨_, List.getElem?_eq_getElem ql⟩
  obtain ⟨y, hy⟩ : ∃ y, (argsD fs v)[(fs.ct c).mi]? = some y := ⟨_, List.getElem?_eq_getElem (hl ▸ ql)⟩
  obtain ⟨a0, wa, a1, a2⟩ := (h.argRd hu).2 _ _ hx
  obtain ⟨c0, wc, c1, c2⟩ := (h.argRd hv).2 _ _ hy
  refine wp_ev (a := wa) (by exact a1) (wp_ev (a := I.V x) (by exact a2) (wp_ev (a := wc) (by exact c1) (wp_ev (a := I.V y) (by exact c2) (wp_ite (fun _ => wp_popS ?_) fun _ => wp_pure no))))
  refine wp_callC (N := N) hN (fun hl => hCv ty b s.dec I fs x y none hl h.dec a0 c0 noTy) ?_
  rintro _ s1 cl ⟨r, fs1, I1, ty1, ⟨a3, rfl⟩, st1⟩
  have a3 := runs_first_at hx hy a3
  cases r with
  | false => exact wp_ite (fun _ => wp_pure (hF s1 fs1 I1 ty1 st1 a3)) fun q => absurd rfl q
  | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (hQ s1 fs1 I1 ty1 cl st1 a3)

/-- The head's type, with what else its inference gives. -/
theorem infer_full2_wp (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun (q : T2 × Pend2) fs' I' => Runs (fun k => InP k v) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1) s') X s := by
  unfold Fd; rw [Nm.F_infer_val_full hctx]
  show wp (Nm.l_infer_val_full C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val_full, Nm.s_infer_val_full]
  have hg := hG h.tab.1
  refine wp_ev (a := 0) (by exact hg) (wp_upd (m := s.mem) (by exact st64_keep hg) (wp_retS (wp_callC (N := N) hN (fun hl => hIn c ty b s.dec I fs v hl h.dec hv) ?_)))
  rintro _ s1 c1 ⟨q, fs1, I1, ty1, ⟨a1, a2, rfl, -⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  exact wp_upd (m := s1.mem) (by exact st64_keep (hG st1.pre.tab.1)) (wp_pure ⟨q, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩)

theorem runs_app {r : Bool} {hu hv : Nat} {as bs : List Nat} (h7 : (rowD fs u).kind = 7 ∧ (rowD fs v).kind = 7) (e1 : headArgs2 fs u = (hu, as)) (e2 : headArgs2 fs v = (hv, bs)) (hl : as.length = bs.length)
    (h : Runs (fun k => Hd k hu hv >>= appH ops Ht Cv Wh hu as bs k) fs r fs') : Runs (fun k => appRuleP2 ops k.1 (Hd k) (Ht k) (Cv k) (Wh k) u v) fs r fs' := by
  unfold appRuleP2
  refine runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, headArgs2 s u, headArgs2 s v)) ?_
  dsimp only
  rw [e1, e2]
  refine runs_if h7 (runs_if hl (h.eq fun k => ?_))
  refine congrArg (fun z => (Hd k hu hv >>= z) fs) (funext fun ok => ?_)
  cases ok with
  | false => rfl
  | true =>
    refine congrArg (fun z => first2 (Cv k) as bs >>= z) (funext fun ok => ?_)
    cases ok with
    | false => rfl
    | true => exact congrArg (fun z => Ht k hu >>= z) (funext fun o => by cases o <;> rfl)

set_option maxHeartbeats 4000000 in
/-- **`app_rule`** is the model's `appRuleP2`. -/
theorem app_rule_wp {Lp : Nat → Nat} {Rl : Nat → W} {Pj : Nat × Nat → Nat → Nat → Nat → Nat → K Bool} (hPj : PjAt hctx hD hX slot S (T.withLsp c) Pj nn N) (hCt : CtIn hctx hD hX slot S Lp Rl (T.withLsp c) nn) (H : ApCtx hctx hD hX slot S (T.withLsp c) nn Sx Cv Wh N) (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N)
    (hIo : IoPAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Iv nn N) (hEq : LvsEqAt (lvlSvc hctx hD hX slot S) (T.withLsp c) cmp nn) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [97, 112, 112, 95, 114, 117, 108, 101]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => appRuleP2 (lvlOps slot) k.1 (headOk2 cmp (Pj k)) (headTy2 (InP k) (Iv k)) (Cv k) (Wh k) u v) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨hdu, tu, eu, hhu, t1, d1⟩ := h.headArgs hu
  obtain ⟨hdv, tv, ev, hhv, t2, d2⟩ := h.headArgs hv
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1', g1⟩ := h.vtag hu.1 hru
  obtain ⟨t2', g2⟩ := h.vtag hv.1 hrv
  obtain rfl : tu = tagW ru := Option.some.inj (t1.symm.trans t1')
  obtain rfl : tv = tagW rv := Option.some.inj (t2.symm.trans t2')
  have k1 : tagW ru = 11 ↔ (rowD fs u).kind = 7 := by rw [NM.L2.rowD_of hru]; exact (tagW_kind g1).2.2.1
  have k2 : tagW rv = 11 ↔ (rowD fs v).kind = 7 := by rw [NM.L2.rowD_of hrv]; exact (tagW_kind g2).2.2.1
  have no : ¬ ((rowD fs u).kind = 7 ∧ (rowD fs v).kind = 7 ∧ (argsD fs u).length = (argsD fs v).length) → ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => appRuleP2 (lvlOps slot) k.1 (headOk2 cmp (Pj k)) (headTy2 (InP k) (Iv k)) (Cv k) (Wh k) u v) fs r fs' ∧ (0 : W) = bw r) s :=
    fun e => ⟨false, fs, _, _, ⟨runs_app_no e (by rw [eu]) (by rw [ev]), rfl⟩, .refl h⟩
  unfold Fd; rw [Nm.F_app_rule hctx]
  show wp (Nm.l_app_rule C _ _) _ _ _
  dsimp only [Nm.l_app_rule, Nm.s_app_rule]
  refine wp_ev (by exact t1) (wp_ite (fun q => wp_pure (no fun e => q (k1.mpr e.1))) fun q1 => wp_ev (by exact t2) (wp_ite (fun q => wp_pure (no fun e => q (k2.mpr e.2.1))) fun q2 => ?_))
  have q1 : tagW ru = 11 := Decidable.not_not.mp q1
  have q2 : tagW rv = 11 := Decidable.not_not.mp q2
  have dd1 := (d1.resolve_right fun e => e.1 q1).2
  have dd2 := (d2.resolve_right fun e => e.1 q2).2
  have ku := k1.mp q1; have kv := k2.mp q2
  obtain ⟨hdu', as, rfl⟩ : ∃ hd as, ru = .app hd as := by
    have := (tagW_kind g1).2.2.1.mp q1
    cases ru <;> first | exact ⟨_, _, rfl⟩ | exact absurd this (by simp [VRec.kind])
  obtain ⟨hdv', bs, rfl⟩ : ∃ hd as, rv = .app hd as := by
    have := (tagW_kind g2).2.2.1.mp q2
    cases rv <;> first | exact ⟨_, _, rfl⟩ | exact absurd this (by simp [VRec.kind])
  have ea : argsD fs u = as := by unfold argsD; rw [hru]
  have eb : argsD fs v = bs := by unfold argsD; rw [hrv]
  obtain ⟨-, n1, -, a2, a3, -⟩ := h.args hu.1 hru
  obtain ⟨-, n2, -, b2, b3, -⟩ := h.args hv.1 hrv
  have la := (h.argRd hu).1; have lb := (h.argRd hv).1
  rw [ea] at la; rw [eb] at lb
  have hle : n1 >>> (16 : Nat) = n2 >>> (16 : Nat) ↔ as.length = bs.length := by
    rw [a3, b3]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this; omega
  refine wp_ev (by exact a2) (wp_ev (by exact b2) (wp_ite (fun q => wp_pure (no fun e => q (hle.mpr (by rw [← ea, ← eb]; exact e.2.2)))) fun q => ?_))
  have hl : as.length = bs.length := hle.mp (Decidable.not_not.mp q)
  have en : n1 >>> (16 : Nat) = nw (argsD fs u).length := by rw [a3, ea]; rfl
  refine wp_ev (by exact dd1) (wp_ev (by exact dd2) (wp_retS (wp_seqI (fun vs s1 => ∃ fs1 I1 ty1, vs = [n1 >>> (16 : Nat), I.V u, I.V v] ∧ s1.clock ≤ N ∧ Runs (fun k => headOk2 cmp (Pj k) hdu hdv) fs true fs1 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ?_)))
  · refine wp_callC (N := N) hN (fun _ => head_ok_wp (s := s.dec) hEq hPj (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hhu hhv) ?_
    rintro x s1 c1 ⟨r, fs1, I1, ty1, ⟨r1, r2⟩, st1⟩
    have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨fs1, I1, ty1, rfl, c1, ?_, st1⟩
    · obtain rfl := r2.mp q
      exact ⟨false, fs1, I1, ty1, ⟨runs_app ⟨ku, kv⟩ eu ev (by rw [ea, eb]; exact hl) (r1.bind (g := appH (lvlOps slot) (fun k => headTy2 (InP k) (Iv k)) Cv Wh hdu (argsD fs u) (argsD fs v)) (Runs.pure _ _)), rfl⟩, st1⟩
    · cases r with
      | true => exact r1
      | false => exact absurd (r2.mpr rfl) q
  rintro _ s0 ⟨fs0, I0, ty0, rfl, c0, r1, st0⟩
  -- the major arguments
  have hu0 := vokUp st0.le hu; have hv0 := vokUp st0.le hv
  have hh0 := vokUp st0.le hhu
  obtain ⟨rh0, hrh0⟩ := NM.L2.get_of_lt hh0.2
  obtain ⟨t60, -⟩ := st0.pre.vtag hh0.1 hrh0
  have ea0 := (headArgs_le st0.le hu).2; have eb0 := (headArgs_le st0.le hv).2
  obtain ⟨hdu0, tu0, eu0, -, t30, d30⟩ := st0.pre.headArgs hu0
  obtain rfl : hdu0 = hdu := by
    have := (headArgs_le st0.le hu).1; rw [eu0, eu] at this; exact (Prod.mk.inj this).1
  have d30 := (d30.resolve_right fun e => by
    obtain ⟨t5, -⟩ := st0.pre.vtag hu0.1 (st0.le.vals _ _ hru)
    exact e.1 ((Option.some.inj (t30.symm.trans t5)).trans q1)).2
  rw [st0.ext.V u hu.2] at d30
  have maj := apMaj_wp (Q := fun r s1 => (∃ fs1 I1 ty1, r = .norm [n1 >>> (16 : Nat), I.V u, I.V v] ∧ s1.clock ≤ N ∧ Runs (fun k => first2 (Cv k) (argsD fs u) (argsD fs v)) fs0 true fs1 ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ∨ (∃ fs1 I1 ty1, r = .retv 0 ∧ Runs (fun k => first2 (Cv k) (argsD fs u) (argsD fs v)) fs0 false fs1 ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1)) H.cv hCt c0 st0.pre hu0 hv0 hh0 hrh0 (by rw [ea0, eb0, ea, eb]; exact hl)
    (fun s' fs' I' ty' cl st r => .inl ⟨fs', I', ty', by rw [ea0, st0.ext.V u hu.2, st0.ext.V v hv.2, en], cl, by rw [← ea0, ← eb0]; exact r, st0.trans st⟩)
    (fun s' fs' I' ty' st r => .inr ⟨fs', I', ty', rfl, by rw [← ea0, ← eb0]; exact r, st0.trans st⟩)
  rw [ea0, st0.ext.V u hu.2, st0.ext.V v hv.2, ← en] at maj
  refine wp_ev (by exact d30) (wp_ev (by exact t60) (wp_seqS (maj.imp ?_ fun _ _ _ x => x)))
  rintro _ s1 (⟨fs1, I1, ty1, rfl, c1, rf, st1⟩ | ⟨fs1, I1, ty1, rfl, rf, st1⟩)
  rotate_left
  · exact ⟨false, fs1, I1, ty1, ⟨runs_app ⟨ku, kv⟩ eu ev (by rw [ea, eb]; exact hl) (r1.bind (g := appH (lvlOps slot) (fun k => headTy2 (InP k) (Iv k)) Cv Wh hdu0 (argsD fs u) (argsD fs v))
      (rf.bind (g := appF (lvlOps slot) (fun k => headTy2 (InP k) (Iv k)) Cv Wh hdu0 (argsD fs u) (argsD fs v)) (Runs.pure _ _))), rfl⟩, st1⟩
  have hu1 := vokUp st1.le hu; have hv1 := vokUp st1.le hv
  have hh1 := vokUp st1.le hhu
  obtain ⟨hdu2, tu2, eu2, -, t3, d3⟩ := st1.pre.headArgs hu1
  obtain rfl : hdu2 = hdu0 := by
    have := (headArgs_le st1.le hu).1; rw [eu2, eu] at this; exact (Prod.mk.inj this).1
  have d3 := (d3.resolve_right fun e => ?_).2
  rotate_left
  · obtain ⟨t5, -⟩ := st1.pre.vtag hu1.1 (st1.le.vals _ _ hru)
    exact e.1 ((Option.some.inj (t3.symm.trans t5)).trans q1)
  rw [st1.ext.V u hu.2] at d3
  obtain ⟨rh, hrh⟩ := NM.L2.get_of_lt hh1.2
  obtain ⟨t6, g6⟩ := st1.pre.vtag hh1.1 hrh
  have k8 : tagW rh = 12 ↔ (rowD fs1 hdu2).kind = 8 := by rw [NM.L2.rowD_of hrh]; exact (tagW_kind g6).2.2.2.1
  -- the head's type
  refine wp_ev (by exact d3) (wp_ev (by exact t6) (wp_popS (wp_seqM (fun vs s2 => ∃ q fs2 I2 ty2, vs = [tyW I2 q, n1 >>> (16 : Nat), I.V u, I.V v] ∧ s2.clock ≤ N ∧ TyR I2 fs2 q ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 ∧ Runs (fun k => headTy2 (InP k) (Iv k) hdu2) fs1 (match q with | .val t => some t | .lamTy _ _ => none) fs2) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · refine wp_ev (by exact d3) (wp_callC (N := N) c1 (fun hl => hIo ty1 b s1.dec I1 fs1 hdu2 hl st1.pre.dec hh1) ?_)
      rintro _ s2 c2 ⟨t, fs2, I2, ty2, ⟨r2, ht, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      refine wp_pure ⟨.val t, fs2, I2, ty2, rfl, c2, ht, st1.trans st2, ?_⟩
      unfold headTy2
      exact runs_rd (g := fun s => (rowD s hdu2).kind) (runs_if (k8.mp q) (r2.bind (g := fun _ t => pure (some t)) (Runs.pure _ _)))
    · refine wp_ev (by exact d3) (wp_callC (N := N) c1 (fun _ => infer_full2_wp (s := s1.dec) hG hIn (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec hh1) ?_)
      rintro _ s2 c2 ⟨t, fs2, I2, ty2, ⟨r2, ht, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      refine wp_pure ⟨t.1, fs2, I2, ty2, rfl, c2, ht, st1.trans st2, ?_⟩
      have h8 : ¬ (rowD fs1 hdu2).kind = 8 := fun e => q (k8.mpr e)
      unfold headTy2
      refine runs_rd (g := fun s => (rowD s hdu2).kind) (runs_el h8 (r2.bind (g := fun _ p => _) ?_))
      obtain ⟨t, p⟩ := t
      cases t with
      | val t => exact Runs.pure _ _
      | lamTy n f =>
        obtain ⟨-, dn, bn, g1⟩ := ht
        dsimp only
        refine runs_rd (g := fun s => nodeRow s n) ?_
        rw [g1]; exact Runs.pure _ _
  rintro _ s2 ⟨q, fs2, I2, ty2, rfl, c2, hq, st2, r2⟩
  have hu2 := vokUp st2.le hu; have hv2 := vokUp st2.le hv
  have eu2 := (headArgs_le st2.le hu).2; have ev2 := (headArgs_le st2.le hv).2
  have fin : ∀ {typed t : W} {o : Option Nat}, Runs (fun k => headTy2 (InP k) (Iv k) hdu2) fs1 o fs2 →
      ((typed = 1 ∧ ∃ tv, VOK fs2 tv ∧ t = I2.V tv ∧ o = some tv) ∨ (typed = 0 ∧ o = none)) →
      wp (apE C [typed, t, n1 >>> (16 : Nat), I.V u, I.V v]) (retQ fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
        (fun r fs' _ => Runs (fun k => appRuleP2 (lvlOps slot) k.1 (headOk2 cmp (Pj k)) (headTy2 (InP k) (Iv k)) (Cv k) (Wh k) u v) fs r fs' ∧ x = bw r) s') X s2 := by
    intro typed t o ro ho
    rw [en, ← eu2, ← st2.ext.V u hu.2, ← st2.ext.V v hv.2]
    refine (apE_wp (whole := fun k => appT (lvlOps slot) Cv Wh (argsD fs2 u) (argsD fs2 v) k o) H st2.pre c2 hu2 hv2 (by rw [eu2, ev2, ea, eb]; exact hl) ?_).imp ?_ fun _ _ _ x => x
    · rcases ho with ⟨rfl, tv, h1, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, tv, h1, rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · intro x s3 hx
      cases x with
      | retv x =>
        obtain ⟨r, fs3, I3, ty3, ⟨r3, e3⟩, st3⟩ := hx
        have st3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
        refine ⟨r, fs3, I3, ty3, ⟨runs_app ⟨ku, kv⟩ eu ev (by rw [ea, eb]; exact hl) ?_, e3⟩, st2.trans st3⟩
        rw [eu2, ev2] at r3
        exact r1.bind (g := appH (lvlOps slot) (fun k => headTy2 (InP k) (Iv k)) Cv Wh hdu2 (argsD fs u) (argsD fs v))
          (rf.bind (g := appF (lvlOps slot) (fun k => headTy2 (InP k) (Iv k)) Cv Wh hdu2 (argsD fs u) (argsD fs v)) (ro.bind (g := appT (lvlOps slot) Cv Wh (argsD fs u) (argsD fs v)) r3))
      | _ => exact hx
  cases q with
  | val t =>
    obtain ⟨rt, hrt⟩ := NM.L2.get_of_lt hq.2
    obtain ⟨t7, t8⟩ := st2.pre.vtag hq.1 hrt
    refine wp_ev (a := tagW rt) (by exact t7) (wp_popS (wp_seqM (fun vs s3 => s3 = s2 ∧ vs = [1, I2.V t, n1 >>> (16 : Nat), I.V u, I.V v]) (wp_ite (fun q => absurd q (tagW_ne10 t8)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
    rintro _ _ ⟨rfl, rfl⟩
    refine (fin r2 (.inl ⟨rfl, t, hq, rfl, rfl⟩)).imp ?_ fun _ _ _ x => x
    intro x s3 hx
    cases x <;> exact hx
  | lamTy n f =>
    obtain ⟨g0, dn, bn, g1⟩ := hq
    refine wp_ev (a := 10) (by exact (st2.pre.lmRd g0 g1).tag) (wp_popS (wp_seqM (fun vs s3 => s3 = s2 ∧ vs = [0, I2.T n f, n1 >>> (16 : Nat), I.V u, I.V v]) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q) ?_))
    rintro _ _ ⟨rfl, rfl⟩
    refine (fin r2 (.inr ⟨rfl, rfl⟩)).imp ?_ fun _ _ _ x => x
    intro x s3 hx
    cases x <;> exact hx
end
end
end ConPanqueque.Lift.Stores
