import ConPanqueque.Lift.Trial.First2
import ConPanqueque.Lift.Calls

/-!
# Trial: who gives the verdict

Only `main` calls `@verdict`.  `Vq`: the outside world's program is the same and no verdict was given in between.  **`F_quiet`**: every function but `main` keeps this, however it ends (value, exception, time-out, final event):
by a check of the program text.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ α : Type}

/-- `@verdict`. -/
def vdName : MlS := nm [118, 101, 114, 100, 105, 99, 116]

/-- The verdicts given so far. -/
def vdOf (f : HolFfiState σ) : List HolIoEvent := f.ioEvents.filter fun e => decide (e.name = .extCall vdName)

/-- No verdict in between. -/
def Vq (f f' : HolFfiState σ) : Prop := f'.oracle = f.oracle ∧ vdOf f' = vdOf f

theorem Vq.refl (f : HolFfiState σ) : Vq f f := ⟨rfl, rfl⟩
theorem Vq.trans {f g h : HolFfiState σ} (a : Vq f g) (b : Vq g h) : Vq f h := ⟨b.1.trans a.1, b.2.trans a.2⟩

def OutV (f : HolFfiState σ) : Out σ α → Prop
  | .ret _ s => Vq f s.ffi
  | .exn _ _ s => Vq f s.ffi
  | .timeout s => Vq f s.ffi
  | .final _ s => Vq f s.ffi
  | .fault => True

/-- It gives no verdict. -/
def QuietM (m : PM σ α) : Prop := ∀ s, OutV s.ffi (m s)

theorem OutV.trans {f g : HolFfiState σ} {o : Out σ α} (h : Vq f g) (h' : OutV g o) : OutV f o := by
  cases o <;> first | exact h.trans h' | trivial

namespace QuietM

theorem pure (a : α) : QuietM (PM.pure a : PM σ α) := fun _ => .refl _
theorem throw (i : MlS) (w : W) : QuietM (PM.throw i w : PM σ α) := fun _ => .refl _
theorem fault : QuietM (PM.fault : PM σ α) := fun _ => trivial

theorem ev {β : Type} {f : St σ → Option α} {k : α → PM σ β} (h : ∀ a, QuietM (k a)) : QuietM (PM.ev f k) := fun s => by
  unfold PM.ev
  split
  · exact h _ s
  · trivial

theorem upd {f : (W → W) → Option (W → W)} {k : PM σ α} (h : QuietM k) : QuietM (PM.upd f k) := fun s => by
  unfold PM.upd
  split
  · exact h _
  · trivial

theorem seqS {m : PM σ SR} {k : List W → PM σ SR} (h : QuietM m) (hk : ∀ vs, QuietM (k vs)) : QuietM (PM.seqS m k) := fun s => by
  have := h s
  unfold PM.seqS
  split
  · rename_i vs s' e; rw [e] at this; exact .trans this (hk vs s')
  · exact this

theorem popS {f : List W → List W} {m : PM σ SR} (h : QuietM m) : QuietM (PM.popS f m) := fun s => by
  have := h s
  unfold PM.popS
  split
  all_goals first | (rename_i e; rw [e] at this; exact this) | exact this

theorem retS {m : PM σ SR} (h : QuietM m) : QuietM (PM.retS m) := fun s => by
  have := h s
  unfold PM.retS
  split
  all_goals first | trivial | (rename_i e; rw [e] at this; exact this)

theorem tick {k : PM σ SR} (h : QuietM k) : QuietM (PM.tick k) := fun s => by
  unfold PM.tick
  split
  · exact .refl _
  · exact h s.dec

theorem call {m : PM σ W} {a : W → PM σ α} {b : MlS → W → PM σ α} (h : QuietM m) (ha : ∀ w, QuietM (a w)) (hb : ∀ i w, QuietM (b i w)) : QuietM (PM.call m a b) := fun s => by
  have := h s.dec
  unfold PM.call
  split
  · exact .refl _
  · split
    · rename_i e; rw [e] at this; exact .trans this (ha _ _)
    · rename_i e; rw [e] at this; exact .trans this (hb _ _ _)
    · rename_i e; rw [e] at this; exact this
    · rename_i e; rw [e] at this; exact this
    · trivial

theorem whileN {cond : List W → St σ → Option W} {body : List W → PM σ SR} (h : ∀ vs, QuietM (body vs)) : ∀ (n : Nat) (vs : List W), QuietM (PM.whileN cond body n vs)
  | n, vs => fun s => by
    unfold PM.whileN
    split
    · trivial
    · split
      · exact .refl _
      · split
        · exact .refl _
        · cases n with
          | zero => trivial
          | succ n =>
            have := h vs s.dec
            dsimp only
            split
            · rename_i e; rw [e] at this; exact .trans this (whileN h n _ _)
            · rename_i e; rw [e] at this; exact .trans this (whileN h n _ _)
            · rename_i e; rw [e] at this; exact this
            · exact this
  termination_by n => n

theorem «while» {cond : List W → St σ → Option W} {body : List W → PM σ SR} (h : ∀ vs, QuietM (body vs)) (vs : List W) : QuietM (PM.while cond body vs) := fun s => whileN h _ _ s

theorem ffi {C : Ctx} {f : MlS} {a1 l1 a2 l2 : W} {k : PM σ SR} (hf : f ≠ vdName) (h : QuietM k) : QuietM (PM.ffi C f a1 l1 a2 l2 k) := fun s => by
  unfold PM.ffi
  split
  · rename_i b1 b2 _ _
    split
    · exact .refl _
    · rename_i f' nb e
      refine .trans ?_ (h _)
      show Vq s.ffi f'
      unfold callFFIHOL at e
      split at e
      · obtain ⟨rfl, -⟩ := HolFfiResult.ret.inj e; exact .refl _
      · split at e
        · split at e
          · obtain ⟨rfl, -⟩ := HolFfiResult.ret.inj e
            refine ⟨rfl, ?_⟩
            unfold vdOf
            rw [List.filter_append]
            simp [hf]
          · exact nomatch e
        · exact nomatch e
  · trivial

theorem setL {ns : List MlS} {x : MlS} {vs : List W} {w : W} {k : List W → PM σ SR} (h : ∀ vs, QuietM (k vs)) : QuietM (setL ns x vs w k) := by
  unfold ConPanqueque.Lift.setL
  split
  · exact h _
  · exact fault

theorem onRet {ns : List MlS} {vs : List W} : ∀ (t : Option (Option (VarKind × MlS))) (w : W), QuietM (onRet ns vs t w : PM σ SR)
  | none, _ => pure _
  | some none, _ => pure _
  | some (some (_, _)), _ => setL fun _ => pure _

end QuietM

/-- No call of `@verdict` and none of `main`, in a body. -/
def noVd (mn : MlS) : ProgHOL 64 → Bool
  | .dec _ _ _ b => noVd mn b
  | .seq p q => noVd mn p && noVd mn q
  | .ite _ p q => noVd mn p && noVd mn q
  | .while _ b => noVd mn b
  | .call none f _ => decide (f ≠ mn)
  | .call (some (_, none)) f _ => decide (f ≠ mn)
  | .call (some (_, some (_, _, hp))) f _ => decide (f ≠ mn) && noVd mn hp
  | .decCall _ _ f _ b => decide (f ≠ mn) && noVd mn b
  | .extCall f _ _ _ _ => decide (f ≠ vdName)
  | _ => true

theorem arity_noVd {P : Prog} {mn : MlS} (hP : (P.all fun p => decide (p.1 = mn) || noVd mn p.2.2) = true) {f : MlS} {ws : List W} {pb : List MlS × ProgHOL 64} (hf : f ≠ mn) (h : arity P f ws = some pb) : noVd mn pb.2 = true := by
  unfold arity at h
  split at h
  · rename_i ps b e
    split at h
    · obtain rfl := Option.some.inj h
      have hm : (f, ps, b) ∈ P := by
        clear hP
        induction P with
        | nil => simp at e
        | cons x P ih =>
          obtain ⟨g, y⟩ := x
          rw [List.lookup_cons] at e
          split at e
          · rename_i e'; obtain rfl := Option.some.inj e; rw [beq_iff_eq.mp e']; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih e)
      have := List.all_eq_true.mp hP _ hm
      simpa [hf] using this
    · exact nomatch h
  · exact nomatch h

/-- The calls by name are quiet. -/
theorem call_quiet {Φ : MlS → List W → Option (PM σ W)} {mn : MlS} (hΦ : ∀ g ws m, g ≠ mn → Φ g ws = some m → QuietM m) {C : Ctx} {ns : List MlS} {vs : List W} {f : MlS} {args : List (ExpHOL 64)} {a : W → PM σ SR} {b : MlS → W → PM σ SR}
    (hf : f ≠ mn) (ha : ∀ w, QuietM (a w)) (hb : ∀ i w, QuietM (b i w)) :
    QuietM (PM.ev (evalEs C ns vs · args) fun ws => match Φ f ws with | none => PM.fault | some m => PM.call m a b) := .ev fun ws => by
  split
  · exact .fault
  · rename_i m e; exact .call (hΦ f ws m hf e) ha hb

theorem den_quiet {C : Ctx} {Φ : MlS → List W → Option (PM σ W)} {mn : MlS} (hΦ : ∀ g ws m, g ≠ mn → Φ g ws = some m → QuietM m) :
    ∀ (b : ProgHOL 64) (ns : List MlS) (vs : List W), noVd mn b = true → QuietM (den C Φ ns b vs)
  | .skip, _, _, _ => by simp only [den]; exact .pure _
  | .break, _, _, _ => by simp only [den]; exact .pure _
  | .continue, _, _, _ => by simp only [den]; exact .pure _
  | .annot _ _, _, _, _ => by simp only [den]; exact .pure _
  | .tick, _, _, _ => by simp only [den]; exact .tick (.pure _)
  | .dec x sh e b, ns, vs, h => by
    simp only [noVd] at h
    simp only [den]; exact .ev fun v => .popS (den_quiet hΦ b _ _ h)
  | .assign k x e, ns, vs, _ => by simp only [den]; exact .ev fun v => .setL fun _ => .pure _
  | .store a e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .ev fun _ => .upd (.pure _)
  | .store32 a e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .ev fun _ => .upd (.pure _)
  | .storeByte a e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .ev fun _ => .upd (.pure _)
  | .seq p q, ns, vs, h => by
    simp only [noVd, Bool.and_eq_true] at h
    simp only [den]; exact .seqS (den_quiet hΦ p ns vs h.1) fun vs => den_quiet hΦ q ns vs h.2
  | .ite c p q, ns, vs, h => by
    simp only [noVd, Bool.and_eq_true] at h
    simp only [den]
    refine .ev fun w => ?_
    split
    · exact den_quiet hΦ q ns vs h.2
    · exact den_quiet hΦ p ns vs h.1
  | .while c b, ns, vs, h => by
    simp only [noVd] at h
    simp only [den]; exact .while (fun vs => den_quiet hΦ b ns vs h) vs
  | .call none f args, ns, vs, h => by
    simp only [noVd, decide_eq_true_eq] at h
    simp only [den]; exact call_quiet hΦ h (fun w => .onRet _ w) fun _ _ => .throw _ _
  | .call (some (tgt, none)) f args, ns, vs, h => by
    simp only [noVd, decide_eq_true_eq] at h
    simp only [den]; exact call_quiet hΦ h (fun w => .onRet _ w) fun _ _ => .throw _ _
  | .call (some (tgt, some (hid, hvar, hp))) f args, ns, vs, h => by
    simp only [noVd, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [den]
    refine call_quiet hΦ h.1 (fun w => .onRet _ w) fun i w => ?_
    split
    · exact .setL fun vs => den_quiet hΦ hp ns vs h.2
    · exact .throw _ _
  | .decCall x sh f args b, ns, vs, h => by
    simp only [noVd, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [den]; exact call_quiet hΦ h.1 (fun w => .popS (den_quiet hΦ b _ _ h.2)) fun _ _ => .throw _ _
  | .extCall f a b c d, ns, vs, h => by
    simp only [noVd, decide_eq_true_eq] at h
    simp only [den]; exact .ev fun _ => .ev fun _ => .ev fun _ => .ev fun _ => .ffi h (.pure _)
  | .raise id e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .throw _ _
  | .return e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .pure _
  | .primitive .., _, _, _ => by simp only [den]; exact .fault
  | .shMemLoad .., _, _, _ => by simp only [den]; exact .fault
  | .shMemStore .., _, _, _ => by simp only [den]; exact .fault

theorem fn_quiet {C : Ctx} {P : Prog} {mn : MlS} (hP : (P.all fun p => decide (p.1 = mn) || noVd mn p.2.2) = true) : ∀ (n : Nat) (f : MlS) (ws : List W) (m : PM σ W), f ≠ mn → fn C P n f ws = some m → QuietM m
  | 0, f, ws, m, _, h => by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .fault
  | n + 1, f, ws, m, hf, h => by
    obtain ⟨pb, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have := arity_noVd hP hf h1
    exact .retS (den_quiet (fn_quiet hP n) _ _ _ this)

/-- **Every function but `main` leaves the verdicts alone.** -/
theorem F_quiet {C : Ctx} {P : Prog} {mn : MlS} (hP : (P.all fun p => decide (p.1 = mn) || noVd mn p.2.2) = true) {f : MlS} {ws : List W} {m : PM σ W} (hf : f ≠ mn) (h : F C P f ws = some m) : QuietM m := by
  obtain ⟨pb, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fun s => QuietM.retS (den_quiet (fn_quiet hP s.clock) _ _ _ (arity_noVd hP hf h1)) s

end ConPanqueque.Lift
#print axioms ConPanqueque.Lift.F_quiet
