import ConPanqueque.Lift.Trial.EvalLvl
import ConPanqueque.Lift.Trial.FrMakeN
import ConPanqueque.NM.L2.EvalN

/-!
# Trial: evaluation under pending bindings

`ResG`: what a step gives that may add far cells.  **`evalN_wp`**: `eval_n` and `evalw_n` are the model's `evalN`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt internV evalN frMake frLookup)

variable {σ : Type}

/-- The model's `evalN` ends with `v`, given enough fuel. -/
def EvalsN (ops : AtomOps) (wr : Bool) (n src : Nat) (P : List Nat) (fs : NM.L2.State) (v : Nat) (fs' : NM.L2.State) : Prop :=
  ∃ K, ∀ k, K ≤ k → evalN ops wr k n src P fs = .ok (v, fs')

theorem EvalsN.step {ops : AtomOps} {wr : Bool} {n src : Nat} {P : List Nat} {fs : NM.L2.State} {v : Nat} {fs' : NM.L2.State} (K : Nat)
    (h : ∀ k, K ≤ k → evalN ops wr (k + 1) n src P fs = .ok (v, fs')) : EvalsN ops wr n src P fs v fs' :=
  ⟨K + 1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact h k (by omega)⟩

/-- The words of the level store are none of the cells' table. -/
def FarSep {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) : Prop :=
  ∀ a, L.A a → ¬ (a = GFC ∨ T64.Own nFAR.d nFAR.p 25 a)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X)
  (nn : Nat) (ty : Gh) (b : W)

/-- **What a step gives that may add far cells.** -/
def ResG (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State) (P : Nat → NM.L2.State → IdMap → Prop) (s' : St σ) : Prop :=
  SameF φ s'.ffi ∧ ∃ v fs' I' cells', P v fs' I' ∧ IdExt I I' fs ∧ fs'.nodes = fs.nodes ∧ Grow fs fs' ∧
    EvM L cells' nn ty b s'.mem s'.ffi I' fs' ∧ FarTab C s'.mem I' cells' ∧ (∀ a, ¬ AreaE L.A a → ¬ FcOwn a → s'.mem a = m a) ∧ Keep C b m s'.mem
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem ResG.imp {m : W → W} {φ : HolFfiState σ} {P P' : Nat → NM.L2.State → IdMap → Prop} {s' : St σ}
    (h : ResG L nn ty b m φ I fs P s') (hP : ∀ v fs' I', P v fs' I' → P' v fs' I') : ResG L nn ty b m φ I fs P' s' := by
  obtain ⟨h1, v, fs', I', c', h2, h3⟩ := h
  exact ⟨h1, v, fs', I', c', hP _ _ _ h2, h3⟩

/-- A step that adds no cell. -/
theorem Res.far {m : W → W} {φ : HolFfiState σ} {P : Nat → NM.L2.State → IdMap → Prop} {s' : St σ} (hG : Region.Dom C) (hA : FarSep L)
    (hR : FarRep C m I fs.vals.size cells) (hT : FarTab C m I cells) (h : Res L cells nn ty b m φ I fs P s') : ResG L nn ty b m φ I fs P s' := by
  obtain ⟨h1, v, fs', I', h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, v, fs', I', cells, h2, h3, h4, h5, h6, hT.frame hG hR h3.V fun a ha => h7.out a fun q => ?_, fun a ha _ => h7.out a ha, h7.keep⟩
  rcases q with q | q | q | q | q | q | q
  · exact fcTab_out ha (.inl q)
  · exact fcTab_out ha (.inr (.inl q))
  · exact fcTab_out ha (.inr (.inr (.inr (.inr (.inl q)))))
  · exact fcTab_out ha (.inr (.inr (.inr (.inr (.inr (.inl q))))))
  · exact fcTab_out ha (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))
  · exact fcTab_out ha (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))))
  · exact hA a q ha

/-- A step after a step. -/
theorem ResG.after {m : W → W} {φ : HolFfiState σ} {s1 s' : St σ} {I1 : IdMap} {fs1 : NM.L2.State}
    {P : Nat → NM.L2.State → IdMap → Prop} (hφ : SameF φ s1.ffi) (hx : IdExt I I1 fs) (hno : fs1.nodes = fs.nodes) (hg : Grow fs fs1)
    (ho : ∀ a, ¬ AreaE L.A a → ¬ FcOwn a → s1.mem a = m a) (hk : Keep C b m s1.mem) (h : ResG L nn ty b s1.mem s1.ffi I1 fs1 P s') :
    ResG L nn ty b m φ I fs P s' := by
  obtain ⟨h1, v, fs', I', c', h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨hφ.trans h1, v, fs', I', c', h2, hx.trans h3 hg, h4.trans hno, hg.trans h5, h6, h7,
    fun a a1 a2 => (h8 a a1 a2).trans (ho a a1 a2), fun a a1 a2 a3 => (h9 a a1 a2 a3).trans (hk a a1 a2 a3)⟩

theorem frMake_all {f n x : Nat} {P : List Nat} {fs fs' : NM.L2.State} (h : frMake f n P fs = .ok (x, fs')) :
    fs'.nodes = fs.nodes ∧ Grow fs fs' ∧ x < fs'.frames.size := by
  unfold frMake at h
  split at h
  · exact ⟨(internF_all h).1, (internF_grow h).1, (Array.getElem?_eq_some_iff.mp (internF_grow h).2).1⟩
  · exact nomatch h

/-- **A new frame** in the evaluator's memory. -/
theorem EvM.internGot (h : EvM L cells nn ty b s.mem s.ffi I fs) (hA : FarSep L) (hb : TopOK b) {S : ValSt} {g : Except NM.L2.Err (Nat × NM.L2.State)}
    (hi : ∀ r, g = .ok r → ∃ fr, NM.L2.internF fr fs = .ok r) {x : W} {s' : St σ} (hg : FrGot C s I S nn fs ty g x s') :
    ResG L nn ty b s.mem s.ffi I fs (fun v fs' I' => g = .ok (v, fs') ∧ x = I'.F v) s' := by
  obtain ⟨u1, f', fs', I', F', cells', u2, u3, u4, u5, u6, u7, u8, u9, u10⟩ := hg
  obtain ⟨fr0, u0⟩ := hi _ u2
  obtain ⟨n1, -⟩ := internF_all u0
  have n2 := (internF_grow u0).1
  have n3 := NM.L2.internF_c u0
  have n4 := NM.L2.internF_atoms u0
  obtain ⟨S0, F0, hM0⟩ := h.mach
  have e1 := GSS_nat; have e2 := GEP_nat
  have apart : ∀ a, (AreaN a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → ¬ AreaS a ∧ ¬ AreaC a ∧ ¬ AreaFC a := fun a ha => by
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
    · have q := q.cases
      rcases ha with ha | ha | ha | ha | rfl | rfl
      · unfold AreaN at ha; omega
      · unfold AreaL at ha; omega
      · unfold AreaK at ha; omega
      · unfold AreaT SSBn at ha; omega
      all_goals omega
    · unfold AreaC at q
      rcases ha with ha | ha | ha | ha | rfl | rfl
      · unfold AreaN at ha; omega
      · unfold AreaL at ha; omega
      · unfold AreaK at ha; omega
      · unfold AreaT SSBn at ha; omega
      all_goals omega
    · unfold AreaFC at q
      rcases ha with ha | ha | ha | ha | rfl | rfl
      · unfold AreaN at ha; omega
      · unfold AreaL at ha; omega
      · unfold AreaK at ha; omega
      · unfold AreaT SSBn at ha; omega
      all_goals omega
  have o : ∀ a, (AreaN a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → s'.mem a = s.mem a := fun a ha => by
    obtain ⟨a1, a2, a3⟩ := apart a ha
    refine u10 a a1 a2 fun q => q.elim a3 fun q => fcTab_out q ?_
    rcases ha with ha | ha | ha | ha | ha | ha <;> simp [ha]
  refine ⟨u1, f', fs', I', cells', ⟨u2, u3⟩, u4, n1, n2, ⟨⟨S, F', u6⟩, u8, u7, ?_, ?_, ?_, ?_, ?_, h.hint.same u1⟩, u9, fun a ha hb => ?_, ?_⟩
  · rw [n1]; exact h.nod.frame (fun n hn => hM0.idr.N_lt n hn) u4.N fun a ha => o a (.inl ha)
  · exact h.lc.frame u4 n2.vals (by rw [n3]) fun a ha => o a (.inr (.inl ha))
  · exact h.kv.frame u4 n2.vals (by rw [n3]) fun a ha => o a (by rcases ha with ha | ha <;> simp [ha])
  · rw [n4]
    refine L.frame _ _ _ (fun a ha => u10 a (fun q => L.sep a ha (.inl q)) (fun q => L.sep a ha (.inr (.inl q))) fun q => ?_) h.lvl
    exact q.elim (fun q => L.sep a ha (.inr (.inr (.inr (.inl q))))) (hA a ha)
  · rw [o GSS (by simp)]; exact h.ss
  · exact u10 a (fun q => ha (.inl q)) (fun q => ha (.inr (.inl q))) hb
  · exact Keep.of_out (Nat.le_trans hb.hi (by decide)) fun a ha => o a (.inr (.inr (.inr (.inl ha))))

theorem EvM.frGot (h : EvM L cells nn ty b s.mem s.ffi I fs) (hA : FarSep L) (hb : TopOK b) {S : ValSt} {f n : Nat} {P : List Nat} {x : W} {s' : St σ}
    (hg : FrGot C s I S nn fs ty (frMake f n P fs) x s') :
    ResG L nn ty b s.mem s.ffi I fs (fun v fs' I' => frMake f n P fs = .ok (v, fs') ∧ x = I'.F v) s' :=
  h.internGot hA hb (fun r q => by
    unfold frMake at q
    split at q
    · exact ⟨_, q⟩
    · exact nomatch q) hg

/-! ### The two copies -/

def evnN (wr : Bool) : MlS := match wr with | false => nm [101, 118, 97, 108, 95, 110] | true => nm [101, 118, 97, 108, 119, 95, 110]
noncomputable def lEvalN (C : Ctx) (wr : Bool) (a b c d : W) : PM σ W := match wr with | false => Nm.l_eval_n C a b c d | true => Nm.l_evalw_n C a b c d

theorem Fd_eval_n (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 95, 110]) [a0, a1, a2, a3] = Nm.l_eval_n C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_eval_n h]; rfl
theorem Fd_evalw_n (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 119, 95, 110]) [a0, a1, a2, a3] = Nm.l_evalw_n C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_evalw_n h]; rfl

/-- The two copies agree on the leaves: they have no origin. -/
theorem eval_leaf {wr : Bool} {n src k : Nat} {e : NEnt} (hn : fs.nodes[n]? = some e)
    (hr : (∃ l, e.row = .sort l) ∨ (∃ c ls, e.row = .const c ls) ∨ ∃ k x, e.row = .lit k x) :
    NM.L2.eval ops wr (k + 1) n src fs = NM.L2.eval ops false (k + 1) n src fs := by
  rw [NM.L2.eval, NM.L2.eval]
  rcases hr with ⟨l, hr⟩ | ⟨c, ls, hr⟩ | ⟨k', x, hr⟩ <;> simp only [hn, hr]

/-- What is assumed of the memory map and the level store. -/
structure EnvN {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) : Prop where
  reg : Region.Dom C
  far : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true
  sep : FarSep L
  /-- the budget cells are no words of the level store -/
  fuel : ∀ a : W, 68719479328 ≤ a.toNat ∧ a.toNat < 68719479360 → ¬ L.A a

/-- The words of the pending bindings. -/
structure PendAt (C : Ctx) (m : W → W) (I : IdMap) (nv : Nat) (pend : W) (P : List Nat) : Prop where
  lt : ∀ x ∈ P, x < nv
  len : P.length < 2 ^ 64
  at_ : ArgsAt C m pend (P.map I.V)
  out : pend.toNat + 4 * P.length ≤ 2 ^ 34 ∨ 2 ^ 34 + 2 ^ 31 ≤ pend.toNat

/-- The tag of a node that needs its frame. -/
theorem NRow.big {m : W → W} {N : W} {r : NM.L2.NRec} (h : NRow C m I nn N r) (h1 : ∀ i, r ≠ .bvar i) (h2 : ∀ l, r ≠ .sort l)
    (h3 : ∀ c ls, r ≠ .const c ls) (h4 : ∀ k x, r ≠ .lit k x) (h5 : ∀ a i e, r ≠ .proj a i e) :
    ∃ t, ld8 C m (N <<< (4 : Nat) + 12) = some t ∧ (t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) := by
  cases r with
  | bvar i => exact absurd rfl (h1 i)
  | sort l => exact absurd rfl (h2 l)
  | const c ls => exact absurd rfl (h3 c ls)
  | lit k x => exact absurd rfl (h4 k x)
  | proj a i e => exact absurd rfl (h5 a i e)
  | app a x hd => exact ⟨4, h.1, by simp⟩
  | lam t b => exact ⟨5, h.1, by simp⟩
  | pi t b => exact ⟨6, h.1, by simp⟩
  | letE t v b => exact ⟨7, h.1, by simp⟩

set_option maxHeartbeats 2000000 in
/-- **`eval_n` and `evalw_n`** are the model's `evalN`. -/
theorem evalN_wp {wr : Bool} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr)) : ∀ (N : Nat) (cells : Array FCell) (s : St σ) (I : IdMap)
    (fs : NM.L2.State) (n src : Nat) (fr : FRec) (P : List Nat) (pend : W), s.clock < N → Pre L cells nn ty b s I fs → FarTab C s.mem I cells →
    n < nn → fs.frames[src]? = some fr → PendAt C s.mem I fs.vals.size pend P →
    wp (lEvalN C wr (I.N n) (I.F src) pend (BitVec.ofNat 64 P.length)) (fun x s' => ResG L nn ty b s.mem s.ffi I fs
      (fun v fs' I' => EvalsN ops wr n src P fs v fs' ∧ x = I'.V v) s') X s := by
  intro N
  induction N with
  | zero => intro _ s _ _ _ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
  intro cells s I fs n src fr P pend hN h hT hnn hf hP
  have hNl : s.clock ≤ N := Nat.le_of_lt_succ hN
  obtain ⟨e, hn⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (h.evm.nod.sz ▸ hnn)⟩
  have hrow := (h.evm.nod.row n e hn).row
  have kn : (BitVec.ofNat 64 P.length).toNat = P.length := by rw [BitVec.toNat_ofNat]; have := hP.len; omega
  -- a call of `eval` on the source frame
  have leaf : ∀ w : Bool, (∀ v fs', Evals ops w n src fs v fs' → EvalsN ops wr n src P fs v fs') →
      wp (Fd C Nm.prog (evN w) [I.N n, I.F src]) (fun x s' => ResG L nn ty b s.mem s.ffi I fs
        (fun v fs' I' => EvalsN ops wr n src P fs v fs' ∧ x = I'.V v) s') X s.dec := fun w hl => by
    rw [Fd_ev hctx]
    refine (hE w cells _ s.dec I fs b n src fr (Nat.lt_succ_self _) ⟨h.evm, h.evc, h.top, h.wf, h.cok⟩ hnn hf).imp ?_ fun _ _ _ x => x
    intro x s' hr
    exact (Res.far hV.reg hV.sep h.evm.far hT hr).imp fun v fs' I' q => ⟨hl v fs' q.1, q.2⟩
  by_cases hP0 : P = []
  · subst hP0
    have key := leaf wr fun v fs' ⟨K, hK⟩ => ⟨K + 1, fun k hk => by
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      unfold evalN; rw [ite_eq_left rfl]; exact hK _ (by omega)⟩
    cases wr
    all_goals
      dsimp only [lEvalN, Nm.l_eval_n, Nm.l_evalw_n, Nm.s_eval_n, Nm.s_evalw_n]
      exact wp_ite (fun _ => wp_retS (wp_call (key.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) fun q => absurd rfl q
  have hPl : 0 < P.length := Nat.pos_of_ne_zero fun q => hP0 (List.length_eq_zero_iff.mp q)
  have hk0 : BitVec.ofNat 64 P.length ≠ 0 := fun q => by
    have := congrArg BitVec.toNat q; rw [kn, show (0 : W).toNat = 0 from rfl] at this; omega
  have lf : ∀ v fs', ((∃ l, e.row = .sort l) ∨ (∃ c ls, e.row = .const c ls) ∨ ∃ k x, e.row = .lit k x) →
      Evals ops false n src fs v fs' → EvalsN ops wr n src P fs v fs' := fun v fs' hr ⟨K, hK⟩ => EvalsN.step K fun k hk => by
    have q := hK (k + 1) (by omega)
    rw [← eval_leaf (wr := wr) hn hr] at q
    unfold evalN
    rw [ite_eq_right hP0]
    rcases hr with ⟨l, hr⟩ | ⟨c, ls, hr⟩ | ⟨k', x, hr⟩ <;> simp only [hn, hr] <;> exact q
  let R0 : W → List W := fun t => [t, I.N n, I.F src, pend, BitVec.ofNat 64 P.length]
  by_cases hbv : ∃ i, e.row = .bvar i
  · -- a variable
    obtain ⟨i, hr⟩ := hbv
    rw [hr] at hrow
    obtain ⟨t1, t2, t3⟩ := hrow
    obtain ⟨S, F, hM⟩ := h.evm.mach
    have hw : (if i < P.length then P.reverse.getD i 0 else frLookup fs src (i - P.length)) < fs.vals.size := by
      split
      · rename_i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hi)]
        exact hP.lt _ (List.mem_reverse.mp (List.getElem_mem _))
      · exact NM.L2.frLookup_lt h.wf hf _
    have hev : ∀ v, v = (if i < P.length then P.reverse.getD i 0 else frLookup fs src (i - P.length)) → v ≠ 0 → EvalsN ops wr n src P fs v fs := by
      rintro v rfl hv
      refine EvalsN.step 0 fun k _ => ?_
      unfold evalN
      rw [ite_eq_right hP0]
      simp only [hn, hr]
      rw [ite_eq_right hv]
    generalize hvd : (if i < P.length then P.reverse.getD i 0 else frLookup fs src (i - P.length)) = v at hw hev
    have hlt : (nw i < BitVec.ofNat 64 P.length) ↔ i < P.length := by rw [BitVec.lt_def, nw_toNat t3, kn]
    have hsub : i < P.length → pend + (BitVec.ofNat 64 P.length - 1 - nw i) <<< (2 : Nat) = slot4 pend (P.length - 1 - i) := fun hi => by
      have : BitVec.ofNat 64 P.length - 1 - nw i = BitVec.ofNat 64 (P.length - 1 - i) := by
        have o1 : (1 : W).toNat = 1 := rfl
        have := hP.len
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_sub, kn, nw_toNat t3, BitVec.toNat_ofNat, o1]; omega
      rw [this, shl_off4]; rfl
    have hrd : i < P.length → ld32 C s.mem (pend + (BitVec.ofNat 64 P.length - 1 - nw i) <<< (2 : Nat)) = some (I.V v) := fun hi => by
      rw [hsub hi]
      refine hP.at_.rd _ _ ?_
      rw [ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_reverse hi, List.getElem?_eq_getElem (by omega)] at hvd
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      exact congrArg (fun z => some (I.V z)) hvd
    have hsi : ¬ i < P.length → (nw i - BitVec.ofNat 64 P.length).toNat = i - P.length := fun hi => by
      rw [BitVec.toNat_sub, kn, nw_toNat t3]; omega
    have fin : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → I.V v ≠ 0 → ResG L nn ty b s.mem s.ffi I fs
        (fun v' fs' I' => EvalsN ops wr n src P fs v' fs' ∧ I.V v = I'.V v') s' := fun s' q1 q2 hv => by
      have hv0 : v ≠ 0 := fun q => hv (by rw [q]; exact hM.v0)
      exact ⟨q2 ▸ SameF.refl _, v, fs, I, cells, ⟨hev v rfl hv0, rfl⟩, IdExt.refl _ _, rfl, Grow.refl _, by rw [q1, q2]; exact h.evm, by rw [q1]; exact hT,
        fun _ _ _ => by rw [q1], fun _ _ _ _ => by rw [q1]⟩
    cases wr
    all_goals
      dsimp only [lEvalN, Nm.l_eval_n, Nm.l_evalw_n, Nm.s_eval_n, Nm.s_evalw_n]
      refine wp_ite (fun q => absurd q hk0) fun _ => wp_ev (a := 1) (by exact t1) (wp_retS (wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_)
        fun q => absurd (by trivial) q) fun _ _ q => q.elim))
      refine wp_ev (a := nw i) (by exact t2) (wp_popS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = I.V v :: nw i :: R0 1) ?_ ?_))
      · refine wp_ite (fun q => wp_ev (a := I.V v) (by exact hrd (hlt.mp q)) (wp_pure ⟨rfl, rfl, rfl⟩)) fun q => ?_
        have q : ¬ i < P.length := fun c => q (hlt.mpr c)
        refine wp_call ((fr_lookup_wp (s := s.dec) hM h.evm.far hf _).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s' ⟨q1, q2, rfl⟩
        refine wp_pure ⟨q1, q2, ?_⟩
        rw [hsi q, ← hvd, ite_eq_right q]
      · rintro vs s' ⟨q1, q2, rfl⟩
        exact wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun hv => wp_pure (fin s' q1 q2 hv)
  by_cases hpj : ∃ sn i e', e.row = .proj sn i e'
  · -- a projection
    obtain ⟨sn, i, e', hr⟩ := hpj
    rw [hr] at hrow
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hrow
    have rec_ := ih cells s.dec I fs e' src fr P pend
    cases wr
    all_goals
      dsimp only [lEvalN, Nm.l_eval_n, Nm.l_evalw_n, Nm.s_eval_n, Nm.s_evalw_n]
      refine wp_ite (fun q => absurd q hk0) fun _ => wp_ev (a := 12) (by exact t1) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = R0 12)
        (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
      rintro vs s' ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd (show (12 : W) ≤ 3 from q) (by decide)) fun _ => ?_
      refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd (show (8 : W) ≤ 12 by decide) q) fun _ _ q => q.elim
      refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => (q (by trivial)).elim) fun _ _ q => q.elim
      refine wp_ev (a := I.N e') (by exact t3) ?_
      first | rw [Fd_eval_n hctx] | rw [Fd_evalw_n hctx]
      refine wp_callC hNl (fun hlt => rec_ hlt ⟨h.evm, h.evc, h.top, h.wf, h.cok⟩ hT t7 hf hP) ?_
      rintro w s1 - ⟨b1, v, fs1, I1, cells1, ⟨b2, rfl⟩, b4, b5, b6, b7, b8, b9, b10⟩
      obtain ⟨K, hK⟩ := b2
      obtain ⟨c1, c2, c3, c4, c5, -⟩ := NM.L2.evalN_sim hops h.wf h.cok hf hP.lt (hK K (Nat.le_refl _))
      have hrow1 := (b7.nod.row n e (b5 ▸ hn)).row
      rw [hr] at hrow1
      obtain ⟨-, u2, -, u4, -⟩ := hrow1
      rw [b4.N] at u2 u4
      refine wp_ev (a := nw sn) (by exact u2) (wp_ev (a := nw i) (by exact u4) (wp_popS (wp_call ?_)))
      obtain ⟨S1, F1, hM1⟩ := b7.mach
      obtain ⟨vd, hvd⟩ := (hM1.vrow c4 c5).2
      refine (b7.intern (s := s1.dec) (h.evc.ext b4) h.top (r := .proj sn i v) (tag := 12) (a := nw sn) (c := I1.V v) (k := nw i) (vd := vd)
        ⟨t5, t6, c4, c5⟩ rfl ⟨fun q => absurd q (by decide), fun _ => hvd, fun _ q => absurd rfl q, fun _ q => absurd (by decide) q⟩).imp
        (fun y s' hy => wp_pure (ResG.after (s1 := s1.dec) b1 b4 b5 b6 b9 b10 ((Res.far hV.reg hV.sep b7.far b8 hy).imp ?_))) fun _ _ _ x => wp_throw x
      rintro v' fs' I' ⟨a1, a2, -⟩
      refine ⟨EvalsN.step K fun k hk => ?_, a2⟩
      unfold evalN
      rw [ite_eq_right hP0]
      simp only [hn, hr]
      exact NM.L2.ebind_ok.mpr ⟨_, hK k hk, a1⟩
  by_cases hlow : (∃ l, e.row = .sort l) ∨ ∃ c ls, e.row = .const c ls
  · -- a sort or a constant
    have key := leaf false fun v fs' => lf v fs' (hlow.imp id fun q => .inl q)
    obtain ⟨t, t1, ht⟩ : ∃ t, ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t ∧ (t = 2 ∨ t = 3) := by
      rcases hlow with ⟨l, hr⟩ | ⟨c, ls, hr⟩ <;> rw [hr] at hrow
      · exact ⟨2, hrow.1, .inl rfl⟩
      · exact ⟨3, hrow.1, .inr rfl⟩
    cases wr
    all_goals
      dsimp only [lEvalN, Nm.l_eval_n, Nm.l_evalw_n, Nm.s_eval_n, Nm.s_evalw_n]
      refine wp_ite (fun q => absurd q hk0) fun _ => wp_ev (a := t) (by exact t1) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = R0 t)
        (wp_ite (fun q => by rcases ht with rfl | rfl <;> exact absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
      rintro vs s' ⟨rfl, rfl⟩
      exact wp_ite (fun _ => wp_call (key.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
        fun q => absurd (show t ≤ 3 by rcases ht with rfl | rfl <;> decide) q
  by_cases hlit : ∃ k x, e.row = .lit k x
  · -- a literal
    have key := leaf false fun v fs' => lf v fs' (.inr (.inr hlit))
    obtain ⟨k, x, hr⟩ := hlit
    rw [hr] at hrow
    obtain ⟨t1, k2, k5, -⟩ := hrow
    have ht : (nw (k + 6)).toNat = k + 6 := nw_toNat (by omega)
    have ne : ∀ j : W, j.toNat < 8 ∨ 11 < j.toNat → nw (k + 6) ≠ j := fun j hj q => by rw [← q, ht] at hj; omega
    cases wr
    all_goals
      dsimp only [lEvalN, Nm.l_eval_n, Nm.l_evalw_n, Nm.s_eval_n, Nm.s_evalw_n]
      refine wp_ite (fun q => absurd q hk0) fun _ => wp_ev (a := nw (k + 6)) (by exact t1) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = R0 (nw (k + 6)))
        (wp_ite (fun q => absurd q (ne 1 (by decide))) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
      rintro vs s' ⟨rfl, rfl⟩
      refine wp_ite (fun q => ?_) fun _ => ?_
      · have q : (nw (k + 6)).toNat ≤ (3 : W).toNat := q
        rw [ht, show (3 : W).toNat = 3 from rfl] at q; omega
      refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => ?_) fun _ _ q => q.elim
      · refine wp_seqI (fun vs s' => s = s' ∧ vs = R0 (nw (k + 6))) (wp_ite (fun q => absurd q (ne 12 (by decide))) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
        rintro vs s' ⟨rfl, rfl⟩
        exact wp_call (key.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)
      · exact absurd (show (8 : W).toNat ≤ (nw (k + 6)).toNat by rw [ht, show (8 : W).toNat = 8 from rfl]; omega) q
  -- a node that needs its frame
  have n1 : ∀ i, e.row ≠ .bvar i := fun i q => hbv ⟨i, q⟩
  have n2 : ∀ l, e.row ≠ .sort l := fun l q => hlow (.inl ⟨l, q⟩)
  have n3 : ∀ c ls, e.row ≠ .const c ls := fun c ls q => hlow (.inr ⟨c, ls, q⟩)
  have n4 : ∀ k x, e.row ≠ .lit k x := fun k x q => hlit ⟨k, x, q⟩
  have n5 : ∀ a i e', e.row ≠ .proj a i e' := fun a i e' q => hpj ⟨a, i, e', q⟩
  obtain ⟨t, t1, ht⟩ := NRow.big hrow n1 n2 n3 n4 n5
  have ht1 : ¬ t = 1 := by rcases ht with rfl | rfl | rfl | rfl <;> decide
  have ht3 : ¬ t ≤ 3 := by rcases ht with rfl | rfl | rfl | rfl <;> decide
  have ht8 : ¬ 8 ≤ t := by rcases ht with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨S, F, hM⟩ := h.evm.mach
  have key := fr_make_n_wp (s := s.dec) hV.reg hV.far h.evc.hX hM h.evm.far hT h.evm.frc h.evm.hint (fun a a1 a2 => h.evc.dom a a1 (.inl a2))
    h.evm.nod hf hn hP.lt hP.len hP.at_ hP.out
  have next : ∀ (w : W) (s1 : St σ), FrGot C s.dec I S nn fs ty (frMake src n P fs) w s1 →
      wp (Fd C Nm.prog (evN wr) [I.N n, w]) (fun x s' => ResG L nn ty b s.mem s.ffi I fs
        (fun v fs' I' => EvalsN ops wr n src P fs v fs' ∧ x = I'.V v) s') X s1.dec := fun w s1 hg => by
    obtain ⟨b1, f, fs1, I1, cells1, ⟨b2, rfl⟩, b4, b5, b6, b7, b8, b9, b10⟩ := EvM.frGot (s := s.dec) h.evm hV.sep h.top hg
    obtain ⟨hle1, hwf1, ⟨fr1, hf1⟩, -, -⟩ := NM.L2.frMake_spec h.wf hn hf hP.lt b2
    rw [Fd_ev hctx, ← b4.N]
    refine (hE wr cells1 _ s1.dec I1 fs1 b n f fr1 (Nat.lt_succ_self _)
      ⟨b7, h.evc.ext b4, h.top, hwf1, h.cok.mono h.wf hle1 (NM.L2.frMake_c b2)⟩ hnn hf1).imp ?_ fun _ _ _ x => x
    intro x s' hr
    refine ResG.after (s1 := s1.dec) b1 b4 b5 b6 b9 b10 ((Res.far hV.reg hV.sep b7.far b8 hr).imp ?_)
    rintro v fs' I' ⟨⟨K, hK⟩, q2⟩
    refine ⟨EvalsN.step K fun k hk => ?_, q2⟩
    unfold evalN
    rw [ite_eq_right hP0]
    cases hr : e.row with
    | bvar i => exact absurd hr (n1 i)
    | sort l => exact absurd hr (n2 l)
    | const c ls => exact absurd hr (n3 c ls)
    | lit k x => exact absurd hr (n4 k x)
    | proj a i e => exact absurd hr (n5 a i e)
    | _ => simp only [hn, hr]; exact NM.L2.ebind_ok.mpr ⟨_, b2, hK _ (by omega)⟩
  cases wr
  all_goals
    dsimp only [lEvalN, Nm.l_eval_n, Nm.l_evalw_n, Nm.s_eval_n, Nm.s_evalw_n]
    refine wp_ite (fun q => absurd q hk0) fun _ => wp_ev (a := t) (by exact t1) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = R0 t)
      (wp_ite (fun q => absurd q ht1) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
    rintro vs s' ⟨rfl, rfl⟩
    refine wp_ite (fun q => absurd q ht3) fun _ => ?_
    refine wp_seqI (fun vs s' => s = s' ∧ vs = R0 t)
      (wp_ite (fun q => absurd q ht8) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s' ⟨rfl, rfl⟩
    refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
    intro w s1 hg
    exact wp_popS (wp_call ((next w s1 hg).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

end
end ConPanqueque.Lift.Stores

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Start

/-- The words of the level store are none of the cells' table. -/
theorem farSep {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C)
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) : FarSep (lvlSvc (σ := σ) hctx hD hX slot S) := fun a ha q => by
  have h := Or.imp LvA.num Lit.LtA.num ha
  have e0 : GFC.toNat = 68719477792 := rfl
  have e3 : nFAR.d.toNat = 68719481856 := rfl
  have e4 : nFAR.p.toNat = 220924477440 := rfl
  rcases q with rfl | q
  · omega
  · unfold T64.Own at q; omega

/-- **`eval_n` and `evalw_n` are the model's `evalN`**: no contract of a function of the program is assumed. -/
theorem evalN_lvl {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C)
    (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) {wr : Bool}
    {nn : Nat} {ty : Gh} {b : W} {cells : Array NM.L2.FCell} {s : St σ} {I : Vals.IdMap} {fs : NM.L2.State} {n src : Nat} {fr : NM.L2.FRec}
    {P : List Nat} {pend : W} (h : Pre (lvlSvc hctx hD hX slot S) cells nn ty b s I fs) (hT : FarTab C s.mem I cells) (hn : n < nn)
    (hf : fs.frames[src]? = some fr) (hP : PendAt C s.mem I fs.vals.size pend P) :
    wp (lEvalN C wr (I.N n) (I.F src) pend (BitVec.ofNat 64 P.length)) (fun x s' => ResG (lvlSvc hctx hD hX slot S) nn ty b s.mem s.ffi I fs
      (fun v fs' I' => EvalsN (lvlOps slot) wr n src P fs v fs' ∧ x = I'.V v) s') X s :=
  evalN_wp hctx (lvlOps_ok slot) ⟨hD.reg, hF, farSep hctx hD hX slot S, fun a ha q => by have := (show AtA a from q).imp LvA.num Lit.LtA.num; omega⟩ (fun _ _ N => eval_lvl hctx hD hX slot S N) _ cells s I fs n src fr P pend
    (Nat.lt_succ_self _) h hT hn hf hP

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.evalN_lvl
#print axioms ConPanqueque.Lift.Stores.evalN_wp
