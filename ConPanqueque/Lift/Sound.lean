import ConPanqueque.Lift.Call

/-!
# Lift kit, part 7: the generic lifting theorem

* `lifts_extCall`: the FFI call.
* `den_sound`: for every statement of the fragment, the evaluator's result is related to `den`
  of the statement.  The proof is the recursion on the syntax that applies the construct lemma
  of each node; nothing in it depends on the program.
* `fn_sound`, `F_sound`: the function meanings are right (`SoundΦ`), by induction on the level.
* `F_unfold`: the level-free meaning satisfies its own unfolding equation.  This is the equation
  a lifted function is normalised with.
* `F_lifts`: the statement about a function of the program.

`CtxOK C P exns` ties the Pancake context to the program: the code table is `P` (all shapes one
word), the exceptions of `exns` carry one word, every body is in the fragment.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

/-! ## The FFI call -/

theorem lifts_extCall (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (f : MlS)
    (a b c d : ExpHOL 64) (ha : WfE a = true) (hb : WfE b = true) (hc : WfE c = true)
    (hd : WfE d = true) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.extCall f a b c d))
      (PM.ev (evalE C ns vs · a) (fun a1 => PM.ev (evalE C ns vs · b) fun l1 =>
        PM.ev (evalE C ns vs · c) fun a2 => PM.ev (evalE C ns vs · d) fun l2 =>
          PM.ffi C f a1 l1 a2 l2 (PM.pure (.norm vs))) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev2 C ns vs s a ha, ev2 C ns vs s b hb, ev2 C ns vs s c hc, ev2 C ns vs s d hd, PM.ev]
  cases evalE C ns vs s a with
  | none => rfl
  | some a1 =>
    cases evalE C ns vs s b with
    | none => rfl
    | some l1 =>
      cases evalE C ns vs s c with
      | none => rfl
      | some a2 =>
        cases evalE C ns vs s d with
        | none => rfl
        | some l2 =>
          simp only [Option.map_some, PM.ffi]
          generalize hr1 : readBytearrayWordHOL (byteWidth := 8) a1 l1.toNat
            (@panMemLoadByteWord8HOL 64 _ (mk C (envOf ns vs) s).memory (mk C (envOf ns vs) s).memaddrs
              (fun a => Classical.propDecidable _) (mk C (envOf ns vs) s).be) = r1
          generalize hr2 : readBytearrayWordHOL (byteWidth := 8) a2 l2.toNat
            (@panMemLoadByteWord8HOL 64 _ (mk C (envOf ns vs) s).memory (mk C (envOf ns vs) s).memaddrs
              (fun a => Classical.propDecidable _) (mk C (envOf ns vs) s).be) = r2
          have hr1' : readBytearrayWordHOL (byteWidth := 8) a1 l1.toNat
            (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C)
              (fun _ => Classical.propDecidable _) false) = r1 := hr1
          have hr2' : readBytearrayWordHOL (byteWidth := 8) a2 l2.toNat
            (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C)
              (fun _ => Classical.propDecidable _) false) = r2 := hr2
          rw [hr1', hr2']
          cases r1 with
          | none => rfl
          | some b1 =>
            cases r2 with
            | none => rfl
            | some b2 =>
              have hf : (mk C (envOf ns vs) s).ffi = s.ffi := rfl
              simp only [hf]
              generalize callFFIHOL s.ffi (HolFfiName.extCall f) b1 b2 = res
              cases res with
              | final ev => exact ⟨_, rfl⟩
              | ret ffi' nb =>
                simp only [PM.pure, Rel, and_true, Prod.mk.injEq, true_and]
                simp only [PanSemStateFiniteExact.ofExact, mk, wrapM_unwM]
                rfl

/-! ## Every statement of the fragment -/

theorem den_sound (C : Ctx) (exns : List MlS) (hex : ExnsOK C exns)
    (Φ : MlS → List W → Option (PM σ W)) (K : Nat) (hΦ : SoundΦ C K Φ) :
    ∀ (p : ProgHOL 64) (ns : List MlS) (vs : List W) (s : St σ),
      WfP exns p = true → ns.length = vs.length → s.clock ≤ K →
      Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) p) (den C Φ ns p vs s)
  | .skip, ns, vs, s, _, _, _ => by simp only [den]; exact lifts_skip C ns vs s
  | .break, ns, vs, s, _, _, _ => by simp only [den]; exact lifts_break C ns vs s
  | .continue, ns, vs, s, _, _, _ => by simp only [den]; exact lifts_continue C ns vs s
  | .annot a b, ns, vs, s, _, _, _ => by simp only [den]; exact lifts_annot C ns vs s a b
  | .tick, ns, vs, s, _, _, _ => by simp only [den]; exact lifts_tick C ns vs s
  | .dec x sh e b, ns, vs, s, hw, hl, hk => by
      obtain ⟨⟨h1, h2⟩, h3⟩ : (isOne sh = true ∧ WfE e = true) ∧ WfP exns b = true := by
        simpa [WfP] using hw
      obtain rfl : sh = .one := by cases sh <;> simp_all [isOne]
      simp only [den]
      exact lifts_dec C ns vs s x e b _ h2 hl
        (fun v _ => den_sound C exns hex Φ K hΦ b (x :: ns) (v :: vs) s h3 (by simp [hl]) hk)
  | .assign k x e, ns, vs, s, hw, hl, _ => by
      obtain ⟨h1, h2⟩ : k = .local ∧ WfE e = true := by simpa [WfP] using hw
      subst h1; simp only [den]
      exact lifts_assign C ns vs s x e h2 hl
  | .store a e, ns, vs, s, hw, _, _ => by
      obtain ⟨h1, h2⟩ : WfE a = true ∧ WfE e = true := by simpa [WfP] using hw
      simp only [den]; exact lifts_store C ns vs s a e h1 h2
  | .store32 a e, ns, vs, s, hw, _, _ => by
      obtain ⟨h1, h2⟩ : WfE a = true ∧ WfE e = true := by simpa [WfP] using hw
      simp only [den]; exact lifts_store32 C ns vs s a e h1 h2
  | .storeByte a e, ns, vs, s, hw, _, _ => by
      obtain ⟨h1, h2⟩ : WfE a = true ∧ WfE e = true := by simpa [WfP] using hw
      simp only [den]; exact lifts_storeByte C ns vs s a e h1 h2
  | .seq p q, ns, vs, s, hw, hl, hk => by
      obtain ⟨h1, h2⟩ : WfP exns p = true ∧ WfP exns q = true := by simpa [WfP] using hw
      simp only [den]
      refine lifts_seq C ns vs.length _ s p q _ _
        (den_sound C exns hex Φ K hΦ p ns vs s h1 hl hk) ?_
      intro vs' s' _ hlen he
      have := mk_clock_le he
      have h := den_sound C exns hex Φ K hΦ q ns vs' s' h2 (by omega) (by omega)
      rw [hlen] at h; exact h
  | .ite c p q, ns, vs, s, hw, hl, hk => by
      obtain ⟨⟨h1, h2⟩, h3⟩ : (WfE c = true ∧ WfP exns p = true) ∧ WfP exns q = true := by
        simpa [WfP] using hw
      simp only [den]
      exact lifts_ite C ns vs vs.length s c p q _ _ h1
        (den_sound C exns hex Φ K hΦ p ns vs s h2 hl hk)
        (den_sound C exns hex Φ K hΦ q ns vs s h3 hl hk)
  | .while c b, ns, vs, s, hw, hl, hk => by
      obtain ⟨h1, h2⟩ : WfE c = true ∧ WfP exns b = true := by simpa [WfP] using hw
      simp only [den, PM.while]
      refine lifts_while C ns vs.length K c b _ h1 ?_ s.clock vs s (Nat.le_refl _) hk rfl
      intro vs' s' hk' hlen
      have h := den_sound C exns hex Φ K hΦ b ns vs' s' h2 (by omega) hk'
      rw [hlen] at h; exact h
  | .call none f args, ns, vs, s, hw, hl, hk => by
      have h1 : WfEs args = true := by simpa [WfP] using hw
      simp only [den]
      exact lifts_call C K Φ hΦ exns hex ns vs s hl hk none f args h1
        (fun _ _ _ h => by simp at h) (fun _ => PM.fault) (fun _ _ _ _ h => by simp at h)
  | .call (some (tgt, none)) f args, ns, vs, s, hw, hl, hk => by
      have h1 : WfEs args = true ∧ ∀ k x, tgt = some (k, x) → k = .local := by
        cases tgt with
        | none => simpa [WfP] using hw
        | some kx => obtain ⟨k, x⟩ := kx; simp only [WfP, Bool.and_eq_true, beq_iff_eq] at hw
                     exact ⟨hw.2, fun k' x' h => by cases h; exact hw.1⟩
      simp only [den]
      exact lifts_call C K Φ hΦ exns hex ns vs s hl hk (some (tgt, none)) f args h1.1
        (fun k x h e => by cases e; exact h1.2 k x rfl) (fun _ => PM.fault)
        (fun _ _ _ _ h => by simp at h)
  | .call (some (tgt, some (hid, hvar, hp))) f args, ns, vs, s, hw, hl, hk => by
      have h1 : (WfEs args = true ∧ exns.contains hid = true ∧ WfP exns hp = true) ∧
          ∀ k x, tgt = some (k, x) → k = .local := by
        cases tgt with
        | none =>
          simp only [WfP, Bool.and_eq_true] at hw
          exact ⟨⟨hw.1.1, hw.1.2, hw.2⟩, fun _ _ h => by simp at h⟩
        | some kx =>
          obtain ⟨k, x⟩ := kx
          simp only [WfP, Bool.and_eq_true, beq_iff_eq] at hw
          exact ⟨⟨hw.1.1.2, hw.1.2, hw.2⟩, fun k' x' h => by cases h; exact hw.1.1.1⟩
      simp only [den]
      refine lifts_call C K Φ hΦ exns hex ns vs s hl hk (some (tgt, some (hid, hvar, hp))) f args
        h1.1.1 (fun k x h e => by cases e; exact h1.2 k x rfl) (den C Φ ns hp) ?_
      intro tgt' hid' hvar' hp' e
      cases e
      refine ⟨h1.1.2.1, fun vs' s' hk' hlen => ?_⟩
      have h := den_sound C exns hex Φ K hΦ hp ns vs' s' h1.1.2.2 (by omega) hk'
      rw [hlen] at h; exact h
  | .decCall x sh f args b, ns, vs, s, hw, hl, hk => by
      obtain ⟨⟨h1, h2⟩, h3⟩ : (isOne sh = true ∧ WfEs args = true) ∧ WfP exns b = true := by
        simpa [WfP] using hw
      obtain rfl : sh = .one := by cases sh <;> simp_all [isOne]
      simp only [den]
      exact lifts_decCall C K Φ hΦ ns vs s hl hk x f args b h2 _
        (fun v s' hk' => den_sound C exns hex Φ K hΦ b (x :: ns) (v :: vs) s' h3 (by simp [hl]) hk')
  | .extCall f a b c d, ns, vs, s, hw, _, _ => by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ :
          ((WfE a = true ∧ WfE b = true) ∧ WfE c = true) ∧ WfE d = true := by
        simpa [WfP] using hw
      simp only [den]; exact lifts_extCall C ns vs s f a b c d h1 h2 h3 h4
  | .raise id e, ns, vs, s, hw, _, _ => by
      obtain ⟨h1, h2⟩ : exns.contains id = true ∧ WfE e = true := by simpa [WfP] using hw
      simp only [den]; exact lifts_raise C ns vs s id e h2 (hex id h1)
  | .return e, ns, vs, s, hw, _, _ => by
      have h1 : WfE e = true := by simpa [WfP] using hw
      simp only [den]; exact lifts_return C ns vs s e h1
  | .primitive _ _ _, _, _, _, hw, _, _ => by simp [WfP] at hw
  | .shMemLoad _ _ _ _, _, _, _, hw, _, _ => by simp [WfP] at hw
  | .shMemStore _ _ _, _, _, _, hw, _, _ => by simp [WfP] at hw

end ConPanqueque.Lift
