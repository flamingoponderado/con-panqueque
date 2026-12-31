import ConPanqueque.Lift.Trial.EvalApp2

/-!
# Trial: `eval`

The fast paths: a near variable, an application whose mask is its frame's, a constant without levels, the leaf cache; the rest goes
to `eval_c` and `eval_app1`.  **`eval_all`**: the recursion is closed by induction on the clock.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair slot4 slot4_toNat slot4_succ)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell NEnt AtomOps Atoms absN absF absV frLookup instOf lcGet internF farL)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {I : IdMap} {fs : NM.L2.State} {S : ValSt} {F : FrSt}

/-- `n` in the frame `env`, whose mask is that of `n` and whose instance it needs: `env` is its own trimmed frame. -/
theorem frFor_self {m : W → W} (h : Mach C m I S F cells nn fs ty) {f n : Nat} {fr : FRec} {e : NEnt} (hf : fs.frames[f]? = some fr)
    (hn : fs.nodes[n]? = some e) {M : W} (hk : ∀ i, e.mask.keep i = (NM.L2.Mask.ofWord M.toNat).keep i)
    (hM : ld64 C m (I.F f <<< (3 : Nat) + 8) = some M) (hi : e.lp = true ∨ ld32 C m (I.F f <<< (3 : Nat)) = some 0) :
    NM.L2.frFor f n fs = .ok (f, fs) := by
  unfold NM.L2.frFor
  simp only [hn, hf]
  rw [NM.L2.trimGoI_congr hk, h.same_frame hf hM hi]
  exact h.stored hf

open NM.L2 (fPack fLookupW popLoop popBelow lowClr popLoop_eq popBelow_lowClr popBelow_le fLookupW_pack
  fPack_word_lt kidsF_of) in
/-- **The lookup of a near variable**, in line: the bit of its slot is set in the frame's mask `M`. -/
theorem wp_near {s : St σ} (h : Mach C s.mem I S F cells nn fs ty) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) {i : Nat} (hi : i < 63)
    {M : W} (hM : ld64 C s.mem (I.F f <<< (3 : Nat) + 8) = some M) (hb : (M >>> i) &&& 1 ≠ 0) {r : List W} {Q : SR → St σ → Prop}
    (hQ : frLookup fs f i ≠ 0 → ∀ c, Q (.retv (I.V (frLookup fs f i))) ⟨s.mem, c, s.ffi⟩) :
    wp ((PM.while (fun x1 _x2 => some (x1.getD 1 0))
          (fun x => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 &&& x.getD 1 0 - 1)).set 0 (x.getD 0 0 + 4))))
          ((I.F f <<< (3 : Nat) + 36) :: (M &&& (1 : W) <<< i - 1) :: r)).seqS
        fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0)) fun w => PM.pure (SR.retv w)) Q X s := by
  obtain ⟨w, ⟨w1, w2, w3, w4, w5⟩, hrow⟩ := h.row hf
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  have r0 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have hlook : frLookup fs f i = fLookupW w.mask w.ents (farL cells w.far) i := by
    rw [w2, w3, w5, fLookupW_pack]
    unfold frLookup; rw [kidsF_of hf, List.getD_eq_getElem?_getD]
  have hmask : (BitVec.ofNat 64 w.mask).toNat = w.mask := by
    rw [BitVec.toNat_ofNat, w2, Nat.mod_eq_of_lt (fPack_word_lt _)]
  obtain rfl : M = BitVec.ofNat 64 w.mask := Option.some.inj (hM.symm.trans hrow.fm)
  have hbit : ((BitVec.ofNat 64 w.mask >>> i) &&& 1 = 0) ↔ ((w.mask >>> i) &&& 1 = 0) := by
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hmask] at this; exact this
    · intro e; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hmask]; exact e
  have hne' := fun e => hb (hbit.mpr e)
  unfold fLookupW at hlook
  rw [ite_eq_left hi, ite_eq_right hne'] at hlook
  have hcl := ent_lt fr.slots hi (w2 ▸ hne')
  rw [← w2, ← w3] at hcl
  have hpos : w.ents.getD (popLoop 64 (w.mask &&& ((1 <<< i) - 1))) 0 ≠ 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl]
    have hm := List.getElem_mem hcl
    generalize w.ents[popLoop 64 (w.mask &&& ((1 <<< i) - 1))] = z at hm ⊢
    rw [w3] at hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hQ := hQ (by rw [hlook]; exact hpos)
  rw [hlook] at hQ
  clear hpos
  have hle := hrow.len
  simp only [fkey, List.length_map] at hle
  have hents := hrow.ents
  have p36 : (rowF (I.F f) + 36).toNat = 8 * (I.F f).toNat + 36 := by rw [← r0]; exact addK _ 36 (by omega)
  generalize hx0 : w.mask &&& ((1 <<< i) - 1) = x0 at hcl hQ
  have hxlt : x0 < 2 ^ 64 := by
    rw [← hx0]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by rw [← hmask]; exact BitVec.isLt _)
  have hpop := popLoop_eq 64 x0 64 hxlt (popBelow_le 64 _)
  obtain ⟨cnt, hc0, hc1, hc2⟩ : ∃ cnt : Nat → Nat, popBelow x0 64 = cnt x0 ∧ cnt 0 = 0 ∧
      ∀ x, 0 < x → x < 2 ^ 64 → cnt x = 1 + cnt (lowClr x) :=
    ⟨fun x => popBelow x 64, rfl, NM.L2.popBelow_zero 64, fun x h1 h2 => popBelow_lowClr 64 x h1 h2⟩
  rw [hpop, hc0] at hcl hQ
  clear hpop hc0
  have hxw : (BitVec.ofNat 64 w.mask &&& (1 : W) <<< i - 1).toNat = x0 := by
    have e1 : (1 : W).toNat = 1 := rfl
    have hp : 2 ^ i < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) hi
    have hp0 := Nat.two_pow_pos i
    have e2 : ((1 : W) <<< i).toNat = 2 ^ i := by
      rw [BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_and, hmask, ← hx0, Nat.one_shiftLeft]
    congr 1
    rw [BitVec.toNat_sub, e2, e1]; omega
  refine wp_seqS (wp_while (fun vs s' => ∃ (j : Nat) (x : W), vs = slot4 (rowF (I.F f) + 36) j :: x :: r ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ cnt x.toNat + j = cnt x0) ?_
    ⟨0, _, by rw [slot4_zero]; rfl, rfl, rfl, by rw [hxw, Nat.add_zero]⟩)
  rintro vs ⟨m', clk, f'⟩ ⟨j, x, rfl, rfl, rfl, hj⟩
  refine ⟨x, rfl, fun e => ?_, fun hx => wp_pure ?_⟩
  · subst e
    have hz : cnt (0 : W).toNat = 0 := hc1
    have hjj : j = cnt x0 := by omega
    subst hjj
    have hg : (w.ents.map I.V)[cnt x0]? = some (I.V (w.ents.getD (cnt x0) 0)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hcl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl]; rfl
    exact wp_ev (a := I.V (w.ents.getD (cnt x0) 0)) (hents.rd _ _ hg) (wp_pure (hQ clk))
  · have hx' : 0 < x.toNat := Nat.pos_of_ne_zero fun e => hx (BitVec.eq_of_toNat_eq e)
    have hs := hc2 x.toNat hx' x.isLt
    have el : (x &&& x - 1).toNat = lowClr x.toNat := by
      have e1 : (1 : W).toNat = 1 := rfl
      have := x.isLt
      unfold lowClr
      rw [BitVec.toNat_and, BitVec.toNat_sub, e1]; congr 1; omega
    refine ⟨j + 1, x &&& x - 1, ?_, rfl, rfl, by rw [el]; omega⟩
    have : slot4 (rowF (I.F f) + 36) j + 4 = slot4 (rowF (I.F f) + 36) (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      have e4 : (4 : W).toNat = 4 := rfl
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, e4]; omega
    rw [← this]; rfl

/-- What a call of the evaluator's own functions gives here. -/
theorem wp_tail {m : PM σ W} {s s1 : St σ} {P : Nat → NM.L2.State → IdMap → Prop} {N : Nat} (hc : s1.clock ≤ N) (hm : s1.mem = s.mem)
    (hφ : s1.ffi = s.ffi) (h : ∀ s2 : St σ, s2.clock ≤ N → s2.mem = s.mem → s2.ffi = s.ffi →
      wp m (fun x s' => Res L cells nn ty b s.mem s.ffi I fs (fun v fs' I' => P v fs' I' ∧ x = I'.V v) s') X s2)
    {Q : SR → St σ → Prop} (hQ : ∀ x s', Res L cells nn ty b s.mem s.ffi I fs (fun v fs' I' => P v fs' I' ∧ x = I'.V v) s' → Q (.retv x) s') :
    wp (PM.call m (fun w => PM.pure (SR.retv w)) PM.throw) Q X s1 :=
  wp_callC hc (fun _ => h s1.dec (Nat.le_trans (Nat.sub_le _ _) hc) hm hφ) fun x s' _ hx => wp_pure (hQ x s' hx)

/-- **`eval`**, on runs whose calls are the model's evaluator. -/
theorem eval_wp {wr : Bool} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {N : Nat} (hE : EvalAt L cells nn ty wr N (lEval C wr))
    {s : St σ} (h : Pre L cells nn ty b s I fs) (hN : s.clock ≤ N) {n env : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) :
    wp (lEval C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hl : n < nn := h.evm.nod.sz ▸ lt_of_get? hn
  obtain ⟨hrow, ⟨fl, hfl, hfl'⟩, M, ⟨mw, hmw, hM⟩, hkeep⟩ := h.evm.nod.row n e hn
  obtain ⟨S, F, hMa⟩ := h.evm.mach
  obtain ⟨wf, hwf, hfrow⟩ := hMa.row hf
  obtain ⟨n1, n2, n3⟩ := h.evm.inst hf
  have pre2 : ∀ s2 : St σ, s2.mem = s.mem → s2.ffi = s.ffi → Pre L cells nn ty b s2 I fs := fun s2 e1 e2 =>
    ⟨by rw [e1, e2]; exact h.evm, h.evc, h.top, h.wf, h.cok⟩
  -- the general evaluator
  have hc : Miss ops fs n env e → ∀ s2 : St σ, s2.clock ≤ N → s2.mem = s.mem → s2.ffi = s.ffi →
      wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
        (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s2 := by
    intro hm s2 c1 c2 c3
    have := eval_c_wp hctx hops (pre2 s2 c2 c3) c1 hE hf hn hm
    rw [c2, c3] at this; exact this
  -- the application functions
  have hc2 : ∀ {a x hd}, e.row = .app a x hd → NM.L2.frFor env n fs = .ok (env, fs) → ∀ s2 : St σ, s2.clock ≤ N → s2.mem = s.mem → s2.ffi = s.ffi →
      wp (lApp2 C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
        (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s2 := by
    intro a x hd hr hg s2 c1 c2 c3
    have := eval_app2_wp hctx hops hE (pre2 s2 c2 c3) c1 hf hn hr
    rw [c2, c3] at this
    exact this.imp (fun _ _ q => q.imp fun v fs' I' z => ⟨z.1.evals hg rfl, z.2⟩) fun _ _ _ x => x
  have hc1 : ∀ {a x hd}, e.row = .app a x hd → ∀ s2 : St σ, s2.clock ≤ N → s2.mem = s.mem → s2.ffi = s.ffi →
      wp (lApp1 C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
        (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s2 := by
    intro a x hd hr s2 c1 c2 c3
    have := eval_app1_wp hctx hops hE (pre2 s2 c2 c3) c1 hf hn hr
    rw [c2, c3] at this; exact this
  cases wr
  all_goals
    dsimp only [lEval, Nm.l_eval, Nm.l_evalw, Nm.s_eval, Nm.s_evalw]
    obtain ⟨t, ht⟩ := h.evm.nod.tag hl
    refine wp_ev (a := t) (by exact ht) (wp_retS ?_)
    by_cases hbv : ∃ i, e.row = .bvar i
    · -- a variable
      obtain ⟨i, hr⟩ := hbv
      rw [hr] at hrow
      obtain ⟨t1, t2, t3⟩ := hrow
      obtain rfl : (1 : W) = t := Option.some.inj (t1.symm.trans ht)
      refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => (q rfl).elim) fun _ _ q => q.elim
      refine wp_ev (a := nw i) (by exact t2) (wp_popS ?_)
      have e2 := nw_toNat t3
      have hm : Miss ops fs n env e := ⟨by simp [hr], by simp [hr], by simp [hr], by simp [hr]⟩
      refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw i, 1, I.N n <<< (4 : Nat), I.N n, I.F env]) ?_ ?_
      · refine wp_ite (fun hi => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
        have hi : (nw i).toNat < 63 := hi
        refine wp_ev (a := (fkey I wf).fm) (by exact hfrow.fm) ?_
        rw [e2] at hi ⊢
        refine wp_ite (fun _ => ?_) fun q => absurd (show i < 64 by omega) q
        refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun hb => wp_ite (fun _ => wp_popS ?_) fun q => absurd (show i < 64 by omega) q
        refine wp_near hMa hf hi hfrow.fm hb fun h0 c => ?_
        refine EvM.done (s := ⟨s.mem, c, s.ffi⟩) h.evm ⟨Evals.step 0 fun k _ => ?_, rfl⟩
        rw [NM.L2.eval]; simp only [hn, hr, h0, ↓reduceIte]
      · rintro vs s' ⟨rfl, rfl⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        first | rw [Fd_eval_c hctx] | rw [Fd_evalw_c hctx]
        exact wp_tail hN rfl rfl (hc hm) fun _ _ q => q
    have hbv : ∀ i, e.row ≠ .bvar i := fun i q => hbv ⟨i, q⟩
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F env]) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · subst q
      exfalso
      cases hr : e.row with
      | bvar i => exact hbv i hr
      | lit k x =>
        rw [hr] at hrow
        have := congrArg BitVec.toNat (Option.some.inj (hrow.1.symm.trans ht))
        rw [nw_toNat (by have := hrow.2.2.1; omega)] at this
        have e1 : (1 : W).toNat = 1 := rfl
        omega
      | _ => rw [hr] at hrow; exact absurd (Option.some.inj (hrow.1.symm.trans ht)) (by decide)
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases hap : ∃ a x hd, e.row = .app a x hd
    · -- an application
      obtain ⟨a, x, hd, hr⟩ := hap
      rw [hr] at hrow
      obtain rfl : (4 : W) = t := Option.some.inj (hrow.1.symm.trans ht)
      refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => (q rfl).elim) fun _ _ q => q.elim
      refine wp_ev (a := mw) (by exact hmw) (wp_popS ?_)
      refine wp_seqI (fun vs s' => s = s' ∧ vs = [I.F env <<< (3 : Nat), mw, 4, I.N n <<< (4 : Nat), I.N n, I.F env]) ?_ ?_
      · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
        have q : mw.toNat ≤ 2147483647 := q
        obtain rfl : M = mw := by
          rcases hM with ⟨-, q1⟩ | ⟨q1, -⟩
          · exact q1
          · have q1 : 2147483647 < mw.toNat := q1; omega
        refine wp_ev (a := (fkey I wf).fm) (by exact hfrow.fm) (wp_ite (fun e1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
        refine wp_ev (a := fl) (by exact hfl) (wp_popS ?_)
        have hself : (e.lp = true ∨ ld32 C s.mem (I.F env <<< (3 : Nat)) = some 0) → NM.L2.frFor env n fs = .ok (env, fs) :=
          frFor_self hMa hf hn hkeep (by rw [e1]; exact hfrow.fm)
        refine wp_seqI (fun vs s' => s = s' ∧ ∃ g : W, vs = [g, I.F env <<< (3 : Nat), M, 4, I.N n <<< (4 : Nat), I.N n, I.F env] ∧
          (g ≠ 0 → NM.L2.frFor env n fs = .ok (env, fs))) ?_ ?_
        · refine wp_ite (fun e2 => ?_) fun e2 => wp_pure ⟨rfl, _, rfl, fun _ => hself (.inl ?_)⟩
          · exact wp_ev (a := nw fr.inst) (by exact n1) (wp_ite (fun e3 => wp_pure ⟨rfl, _, rfl, fun _ => hself (.inr (by rw [← e3]; exact n1))⟩)
              fun _ => wp_pure ⟨rfl, _, rfl, fun q => absurd e2 q⟩)
          · cases hlp : e.lp with
            | true => rfl
            | false => rw [hlp] at hfl'; exact absurd hfl' e2
        rintro vs s' ⟨rfl, g, rfl, hg⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun g0 => ?_
        have hg := hg g0
        obtain ⟨-, mn, me, -, k1, k2, k3, -⟩ := h.evm.memoLook (lt_of_get? hf) hl
        refine wp_ev (a := mn) (by exact k1) ?_
        refine wp_seqI (fun vs s' => s = s' ∧ vs = [g, I.F env <<< (3 : Nat), M, 4, I.N n <<< (4 : Nat), I.N n, I.F env]) ?_ ?_
        · refine wp_ite (fun q1 => wp_ev (a := me) (by exact k2) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q2 => ?_)) fun _ => wp_pure ⟨rfl, rfl⟩
          obtain ⟨v, v1, v2⟩ := (h.memoVal (k3 q1)).2 q2
          first
          | exact wp_pure ((h.done0 v1 v2).imp fun v fs' I' z => ⟨z.1.evals hg rfl, z.2⟩)
          | exact h.done1 (lt_of_get? hf) hl v1 v2 rfl fun _ q => q.imp fun v fs' I' z => ⟨z.1.evals hg rfl, z.2⟩
        · rintro vs s' ⟨rfl, rfl⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          first | rw [Fd_eval_app2 hctx] | rw [Fd_evalw_app2 hctx]
          exact wp_tail hN rfl rfl (hc2 hr hg) fun _ _ q => q
      · rintro vs s' ⟨rfl, rfl⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        first | rw [Fd_eval_app1 hctx] | rw [Fd_evalw_app1 hctx]
        exact wp_tail hN rfl rfl (hc1 hr) fun _ _ q => q
    have hap : ∀ a x hd, e.row ≠ .app a x hd := fun a x hd q => hap ⟨a, x, hd, q⟩
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F env]) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · subst q
      exfalso
      cases hr : e.row with
      | app a x hd => exact hap a x hd hr
      | lit k x =>
        rw [hr] at hrow
        have := congrArg BitVec.toNat (Option.some.inj (hrow.1.symm.trans ht))
        rw [nw_toNat (by have := hrow.2.2.1; omega)] at this
        have e1 : (4 : W).toNat = 4 := rfl
        omega
      | _ => rw [hr] at hrow; exact absurd (Option.some.inj (hrow.1.symm.trans ht)) (by decide)
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    -- the leaves
    by_cases hlf : (∃ l, e.row = .sort l) ∨ ∃ c ls, e.row = .const c ls
    · obtain ⟨i1, i2, i3, i4⟩ := h.instW hn hf
      obtain ⟨kw, r1, r2, r3⟩ := h.evm.lcRead h.evc i1 hl
      -- the part after the row's second word is read
      have leaf : ∀ (B : W) (Q : SR → St σ → Prop), (∀ c, e.row ≠ .const c 0) →
          (∀ v, NM.L2.lcGet ops fs (instOf fs env e.lp) n = some v → Q (.retv (I.V v)) s) →
          (Miss ops fs n env e → Q (.norm [t, I.N n <<< (4 : Nat), I.N n, I.F env]) s) →
          wp (PM.ev (fun s => ld8 C s.mem (I.N n <<< (4 : Nat) + 13)) fun v =>
            PM.popS List.tail
              ((if v &&& 1 = 0 then PM.pure (SR.norm [0, B, t, I.N n <<< (4 : Nat), I.N n, I.F env])
                  else
                    PM.ev (fun x_1 => ld32 C x_1.mem (I.F env <<< (3 : Nat))) fun v =>
                      PM.pure (SR.norm [v, B, t, I.N n <<< (4 : Nat), I.N n, I.F env])).seqS
                fun x =>
                PM.ev
                  (fun s =>
                    ld64 C s.mem
                      (148176371712 +
                        (((x.getD 0 0 + 1) <<< (32 : Nat) ||| x.getD 4 0) * 11400714819323198485) >>> BitVec.toNat (64 - 13 : W) <<< (4 : Nat)))
                  fun v =>
                  if v = (x.getD 0 0 + 1) <<< (32 : Nat) ||| x.getD 4 0 then
                    PM.ev
                      (fun x_1 =>
                        ld32 C x_1.mem
                          (148176371712 +
                              (((x.getD 0 0 + 1) <<< (32 : Nat) ||| x.getD 4 0) * 11400714819323198485) >>> BitVec.toNat (64 - 13 : W) <<< (4 : Nat) +
                            8))
                      fun w => PM.pure (SR.retv w)
                  else PM.pure (SR.norm x)))
            (popQ List.tail Q) X s := by
        intro B Q h0 hQ1 hQ2
        refine wp_ev (a := fl) (by exact hfl) (wp_popS ?_)
        refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw (instOf fs env e.lp), B, t, I.N n <<< (4 : Nat), I.N n, I.F env]) ?_ ?_
        · cases hlp : e.lp with
          | false =>
            rw [hlp] at hfl' i4
            rw [i4 rfl]
            exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd hfl' q
          | true =>
            rw [hlp] at hfl' i3
            rw [i3 rfl]
            exact wp_ite (fun q => absurd (hfl'.symm.trans q) (by decide)) fun _ => wp_ev (a := nw fr.inst) (by exact n1) (wp_pure ⟨rfl, rfl⟩)
        rintro vs s' ⟨rfl, rfl⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [LCE_eq]
        refine wp_ev (a := kw) (by exact r1) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
        · obtain ⟨v, v1, v2, v3⟩ := r3 q
          refine wp_ev (a := I.V v) (by exact v3) (wp_pure (hQ1 v v1))
        · have hm := r2 q
          exact hQ2 ⟨hap, fun c q => absurd q (h0 c), fun _ _ => hm, fun _ _ _ _ => hm⟩
      refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F env] ∧ Miss ops fs n env e) ?_ ?_
      · rcases hlf with ⟨l, hr⟩ | ⟨c, ls, hr⟩
        · rw [hr] at hrow
          obtain ⟨q1, -, -, B, q2⟩ := hrow
          obtain rfl : (2 : W) = t := Option.some.inj (q1.symm.trans ht)
          refine wp_ite (fun _ => ?_) fun q => absurd (by decide) q
          refine wp_ev (a := B) (by exact q2) (wp_popS ?_)
          refine wp_seqI (fun vs s' => s = s' ∧ vs = [B, 2, I.N n <<< (4 : Nat), I.N n, I.F env])
            (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
          rintro vs s' ⟨rfl, rfl⟩
          refine leaf B _ (by simp [hr]) (fun v v1 => h.evm.done ⟨Evals.step 0 fun k _ => ?_, rfl⟩) fun hm => ⟨rfl, rfl, hm⟩
          rw [NM.L2.eval]; simp only [hn, hr, v1]
        · rw [hr] at hrow
          obtain ⟨q1, q2, q3, q4, q5⟩ := hrow
          obtain rfl : (3 : W) = t := Option.some.inj (q1.symm.trans ht)
          refine wp_ite (fun _ => ?_) fun q => absurd (by decide) q
          refine wp_ev (a := nw ls) (by exact q3) (wp_popS ?_)
          by_cases h0 : ls = 0
          · subst h0
            refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => (q rfl).elim) fun q => (q rfl).elim) fun _ _ q => q.elim
            obtain ⟨w, g, k1, k2, k3, k4⟩ := h.evm.kvRead h.evc q4
            refine wp_ev (a := nw c) (by exact q2) (wp_ev (a := w) (by exact k1) (wp_ev (a := g) (by exact k2) ?_))
            refine wp_ite (fun q => wp_pure ?_) fun q => wp_popS ?_
            · obtain ⟨v, v1, v2, v3⟩ := k4 q
              refine h.evm.done ⟨Evals.step 0 fun k _ => ?_, v3⟩
              rw [NM.L2.eval]; simp only [hn, hr, v1, ↓reduceIte]
            · have hm : Miss ops fs n env e := ⟨hap, fun c' q' => by
                rw [hr] at q'; obtain ⟨rfl, -⟩ := NM.L2.NRec.const.inj q'; exact k3 q, by simp [hr], fun c' ls q1 q2 => by
                rw [hr] at q1; obtain ⟨-, rfl⟩ := NM.L2.NRec.const.inj q1; exact absurd rfl q2⟩
              first | rw [Fd_eval_c hctx] | rw [Fd_evalw_c hctx]
              exact wp_tail hN rfl rfl (hc hm) fun _ _ q => q
          · have h0' : nw ls ≠ 0 := fun q => h0 (nw_inj q5 (by decide) q)
            refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw ls, 3, I.N n <<< (4 : Nat), I.N n, I.F env])
              (wp_ite (fun _ => wp_ite (fun q => absurd q h0') fun _ => wp_pure ⟨rfl, rfl⟩) fun q => (q rfl).elim) ?_
            rintro vs s' ⟨rfl, rfl⟩
            refine leaf (nw ls) _ (fun c' q => by rw [hr] at q; exact h0 (NM.L2.NRec.const.inj q).2)
              (fun v v1 => h.evm.done ⟨Evals.step 0 fun k _ => ?_, rfl⟩) fun hm => ⟨rfl, rfl, hm⟩
            rw [NM.L2.eval]; simp only [hn, hr, v1, h0, ↓reduceIte]
      · rintro vs s' ⟨rfl, rfl, hm⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        first | rw [Fd_eval_c hctx] | rw [Fd_evalw_c hctx]
        exact wp_tail hN rfl rfl (hc hm) fun _ _ q => q
    -- the rest
    have hm : Miss ops fs n env e := ⟨hap, fun c q => absurd (.inr ⟨c, 0, q⟩) hlf, fun l q => absurd (.inl ⟨l, q⟩) hlf,
      fun c ls q _ => absurd (.inr ⟨c, ls, q⟩) hlf⟩
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F env]) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · exfalso
      cases hr : e.row with
      | bvar i => exact hbv i hr
      | app a x hd => exact hap a x hd hr
      | sort l => exact hlf (.inl ⟨l, hr⟩)
      | const c ls => exact hlf (.inr ⟨c, ls, hr⟩)
      | lit k x =>
        rw [hr] at hrow
        have := congrArg BitVec.toNat (Option.some.inj (hrow.1.symm.trans ht))
        rw [nw_toNat (by have := hrow.2.2.1; omega)] at this
        have q : t.toNat ≤ 3 := q
        omega
      | _ => rw [hr] at hrow; obtain rfl := Option.some.inj (hrow.1.symm.trans ht); exact absurd q (by decide)
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    first | rw [Fd_eval_c hctx] | rw [Fd_evalw_c hctx]
    exact wp_tail hN rfl rfl (hc hm) fun _ _ q => q

/-- **The evaluator is the model's**, on every run that ends. -/
theorem eval_all {wr : Bool} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) : ∀ N, EvalAt L cells nn ty wr N (lEval C wr)
  | 0 => fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => fun s I fs b n env fr hc h hn hf => by
    obtain ⟨e, he⟩ := NM.L2.get_of_lt (h.evm.nod.sz ▸ hn : n < fs.nodes.size)
    exact eval_wp hctx hops (eval_all hctx hops N) h (Nat.le_of_lt_succ hc) hf he

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.wp_near
#print axioms ConPanqueque.Lift.Stores.eval_wp
#print axioms ConPanqueque.Lift.Stores.eval_all
