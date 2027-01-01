import ConPanqueque.Lift.Checker.Double
import ConPanqueque.Lift.Calls

/-!
# who leaves the outside world as it is

A function that reaches no calls of the outside but `@release` and `@huge` (its calls stay in a list `G` of functions with this property: a check of the program text, `okG`) leaves the state of the outside world as it was,
also where it ends with an exception: **`F_same`**.  **`wp_same`** adds this to what is proved about it.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConPanqueque.Lift.Memo (relName)

variable {σ α : Type}

/-- The two calls do not change the state of the outside world. -/
def KpS (f : HolFfiState σ) : Prop := ∀ x, x = relName ∨ x = hugeName → ∀ st c bs, ∃ nb, f.oracle (.extCall x) st c bs = .ret st nb

theorem KpS.same {f f' : HolFfiState σ} (h : KpS f) (s : SameF f f') : KpS f' := by unfold KpS; rw [s.1]; exact h

theorem KpS.of {f : HolFfiState σ} (h : DropOk f relName) : KpS f := fun x hx st c bs => by
  rcases hx with rfl | rfl
  · obtain ⟨nb, q, -⟩ := h.1 st c bs; exact ⟨nb, q⟩
  · exact ⟨bs, h.2 st c bs⟩

def OutS (f : HolFfiState σ) : Out σ α → Prop
  | .ret _ s => SameF f s.ffi
  | .exn _ _ s => SameF f s.ffi
  | _ => True

/-- It leaves the state of the outside world as it is. -/
def SameM (m : PM σ α) : Prop := ∀ s, KpS s.ffi → OutS s.ffi (m s)

theorem OutS.trans {f g : HolFfiState σ} {o : Out σ α} (h : SameF f g) (h' : OutS g o) : OutS f o := by
  cases o <;> first | exact h.trans h' | trivial

namespace SameM

theorem pure (a : α) : SameM (PM.pure a : PM σ α) := fun _ _ => .refl _
theorem throw (i : MlS) (w : W) : SameM (PM.throw i w : PM σ α) := fun _ _ => .refl _
theorem fault : SameM (PM.fault : PM σ α) := fun _ _ => trivial

theorem ev {β : Type} {f : St σ → Option α} {k : α → PM σ β} (h : ∀ a, SameM (k a)) : SameM (PM.ev f k) := fun s hk => by
  unfold PM.ev
  split
  · exact h _ s hk
  · trivial

theorem upd {f : (W → W) → Option (W → W)} {k : PM σ α} (h : SameM k) : SameM (PM.upd f k) := fun s hk => by
  unfold PM.upd
  split
  · exact h _ hk
  · trivial

theorem seqS {m : PM σ SR} {k : List W → PM σ SR} (h : SameM m) (hk2 : ∀ vs, SameM (k vs)) : SameM (PM.seqS m k) := fun s hk => by
  have := h s hk
  unfold PM.seqS
  split
  · rename_i vs s' e; rw [e] at this; exact .trans this (hk2 vs s' (hk.same this))
  · exact this

theorem popS {f : List W → List W} {m : PM σ SR} (h : SameM m) : SameM (PM.popS f m) := fun s hk => by
  have := h s hk
  unfold PM.popS
  split
  all_goals first | (rename_i e; rw [e] at this; exact this) | exact this

theorem retS {m : PM σ SR} (h : SameM m) : SameM (PM.retS m) := fun s hk => by
  have := h s hk
  unfold PM.retS
  split
  all_goals first | trivial | (rename_i e; rw [e] at this; exact this)

theorem tick {k : PM σ SR} (h : SameM k) : SameM (PM.tick k) := fun s hk => by
  unfold PM.tick
  split
  · trivial
  · exact h s.dec hk

theorem call {m : PM σ W} {a : W → PM σ α} {b : MlS → W → PM σ α} (h : SameM m) (ha : ∀ w, SameM (a w)) (hb : ∀ i w, SameM (b i w)) : SameM (PM.call m a b) := fun s hk => by
  have := h s.dec hk
  unfold PM.call
  split
  · trivial
  · split
    · rename_i e; rw [e] at this; exact .trans this (ha _ _ (hk.same this))
    · rename_i e; rw [e] at this; exact .trans this (hb _ _ _ (hk.same this))
    · trivial
    · trivial
    · trivial

theorem whileN {cond : List W → St σ → Option W} {body : List W → PM σ SR} (h : ∀ vs, SameM (body vs)) : ∀ (n : Nat) (vs : List W), SameM (PM.whileN cond body n vs)
  | n, vs => fun s hk => by
    unfold PM.whileN
    split
    · trivial
    · split
      · exact .refl _
      · split
        · trivial
        · cases n with
          | zero => trivial
          | succ n =>
            have := h vs s.dec hk
            dsimp only
            split
            · rename_i e; rw [e] at this; exact .trans this (whileN h n _ _ (hk.same this))
            · rename_i e; rw [e] at this; exact .trans this (whileN h n _ _ (hk.same this))
            · rename_i e; rw [e] at this; exact this
            · exact this
  termination_by n => n

theorem «while» {cond : List W → St σ → Option W} {body : List W → PM σ SR} (h : ∀ vs, SameM (body vs)) (vs : List W) : SameM (PM.while cond body vs) := fun s hk => whileN h _ _ s hk

theorem ffi {C : Ctx} {f : MlS} {a1 l1 a2 l2 : W} {k : PM σ SR} (hf : f = relName ∨ f = hugeName) (h : SameM k) : SameM (PM.ffi C f a1 l1 a2 l2 k) := fun s hk => by
  unfold PM.ffi
  split
  · rename_i b1 b2 _ _
    split
    · trivial
    · rename_i f' nb e
      have q : SameF s.ffi f' := by
        unfold callFFIHOL at e
        split at e
        · obtain ⟨rfl, -⟩ := HolFfiResult.ret.inj e; exact .refl _
        · obtain ⟨nb', x⟩ := hk f hf s.ffi.ffiState b1 b2
          rw [x] at e
          dsimp only at e
          split at e
          · obtain ⟨rfl, -⟩ := HolFfiResult.ret.inj e
            exact ⟨rfl, rfl⟩
          · exact nomatch e
      exact .trans q (h _ (hk.same q))
  · trivial

theorem setL {ns : List MlS} {x : MlS} {vs : List W} {w : W} {k : List W → PM σ SR} (h : ∀ vs, SameM (k vs)) : SameM (setL ns x vs w k) := by
  unfold ConPanqueque.Lift.setL
  split
  · exact h _
  · exact fault

theorem onRet {ns : List MlS} {vs : List W} : ∀ (t : Option (Option (VarKind × MlS))) (w : W), SameM (onRet ns vs t w : PM σ SR)
  | none, _ => pure _
  | some none, _ => pure _
  | some (some (_, _)), _ => setL fun _ => pure _

end SameM

/-- The calls stay in `G`, and only the two go outside. -/
def okG (G : List MlS) : ProgHOL 64 → Bool
  | .dec _ _ _ b => okG G b
  | .seq p q => okG G p && okG G q
  | .ite _ p q => okG G p && okG G q
  | .while _ b => okG G b
  | .call none f _ => decide (f ∈ G)
  | .call (some (_, none)) f _ => decide (f ∈ G)
  | .call (some (_, some (_, _, hp))) f _ => decide (f ∈ G) && okG G hp
  | .decCall _ _ f _ b => decide (f ∈ G) && okG G b
  | .extCall f _ _ _ _ => decide (f = relName ∨ f = hugeName)
  | _ => true

/-- The check of the program. -/
def OkP (P : Prog) (G : List MlS) : Prop := (P.all fun p => !decide (p.1 ∈ G) || okG G p.2.2) = true

theorem arity_okG {P : Prog} {G : List MlS} (hP : OkP P G) {f : MlS} {ws : List W} {pb : List MlS × ProgHOL 64} (hf : f ∈ G) (h : arity P f ws = some pb) : okG G pb.2 = true := by
  unfold OkP at hP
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

/-- The calls by name. -/
theorem call_same {Φ : MlS → List W → Option (PM σ W)} {G : List MlS} (hΦ : ∀ g ws m, g ∈ G → Φ g ws = some m → SameM m) {C : Ctx} {ns : List MlS} {vs : List W} {f : MlS} {args : List (ExpHOL 64)} {a : W → PM σ SR} {b : MlS → W → PM σ SR}
    (hf : f ∈ G) (ha : ∀ w, SameM (a w)) (hb : ∀ i w, SameM (b i w)) :
    SameM (PM.ev (evalEs C ns vs · args) fun ws => match Φ f ws with | none => PM.fault | some m => PM.call m a b) := .ev fun ws => by
  split
  · exact .fault
  · rename_i m e; exact .call (hΦ f ws m hf e) ha hb

theorem den_same {C : Ctx} {Φ : MlS → List W → Option (PM σ W)} {G : List MlS} (hΦ : ∀ g ws m, g ∈ G → Φ g ws = some m → SameM m) :
    ∀ (b : ProgHOL 64) (ns : List MlS) (vs : List W), okG G b = true → SameM (den C Φ ns b vs)
  | .skip, _, _, _ => by simp only [den]; exact .pure _
  | .break, _, _, _ => by simp only [den]; exact .pure _
  | .continue, _, _, _ => by simp only [den]; exact .pure _
  | .annot _ _, _, _, _ => by simp only [den]; exact .pure _
  | .tick, _, _, _ => by simp only [den]; exact .tick (.pure _)
  | .dec x sh e b, ns, vs, h => by
    simp only [okG] at h
    simp only [den]; exact .ev fun v => .popS (den_same hΦ b _ _ h)
  | .assign k x e, ns, vs, _ => by simp only [den]; exact .ev fun v => .setL fun _ => .pure _
  | .store a e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .ev fun _ => .upd (.pure _)
  | .store32 a e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .ev fun _ => .upd (.pure _)
  | .storeByte a e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .ev fun _ => .upd (.pure _)
  | .seq p q, ns, vs, h => by
    simp only [okG, Bool.and_eq_true] at h
    simp only [den]; exact .seqS (den_same hΦ p ns vs h.1) fun vs => den_same hΦ q ns vs h.2
  | .ite c p q, ns, vs, h => by
    simp only [okG, Bool.and_eq_true] at h
    simp only [den]
    refine .ev fun w => ?_
    split
    · exact den_same hΦ q ns vs h.2
    · exact den_same hΦ p ns vs h.1
  | .while c b, ns, vs, h => by
    simp only [okG] at h
    simp only [den]; exact .while (fun vs => den_same hΦ b ns vs h) vs
  | .call none f args, ns, vs, h => by
    simp only [okG, decide_eq_true_eq] at h
    simp only [den]; exact call_same hΦ h (fun w => .onRet _ w) fun _ _ => .throw _ _
  | .call (some (tgt, none)) f args, ns, vs, h => by
    simp only [okG, decide_eq_true_eq] at h
    simp only [den]; exact call_same hΦ h (fun w => .onRet _ w) fun _ _ => .throw _ _
  | .call (some (tgt, some (hid, hvar, hp))) f args, ns, vs, h => by
    simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [den]
    refine call_same hΦ h.1 (fun w => .onRet _ w) fun i w => ?_
    split
    · exact .setL fun vs => den_same hΦ hp ns vs h.2
    · exact .throw _ _
  | .decCall x sh f args b, ns, vs, h => by
    simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [den]; exact call_same hΦ h.1 (fun w => .popS (den_same hΦ b _ _ h.2)) fun _ _ => .throw _ _
  | .extCall f a b c d, ns, vs, h => by
    simp only [okG, decide_eq_true_eq] at h
    simp only [den]; exact .ev fun _ => .ev fun _ => .ev fun _ => .ev fun _ => .ffi h (.pure _)
  | .raise id e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .throw _ _
  | .return e, ns, vs, _ => by simp only [den]; exact .ev fun _ => .pure _
  | .primitive .., _, _, _ => by simp only [den]; exact .fault
  | .shMemLoad .., _, _, _ => by simp only [den]; exact .fault
  | .shMemStore .., _, _, _ => by simp only [den]; exact .fault

theorem fn_same {C : Ctx} {P : Prog} {G : List MlS} (hP : OkP P G) : ∀ (n : Nat) (f : MlS) (ws : List W) (m : PM σ W), f ∈ G → fn C P n f ws = some m → SameM m
  | 0, f, ws, m, _, h => by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .fault
  | n + 1, f, ws, m, hf, h => by
    obtain ⟨pb, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have := arity_okG hP hf h1
    exact .retS (den_same (fn_same hP n) _ _ _ this)

/-- **The functions of `G` leave the state of the outside world as it is.** -/
theorem F_same {C : Ctx} {P : Prog} {G : List MlS} (hP : OkP P G) {f : MlS} {ws : List W} {m : PM σ W} (hf : f ∈ G) (h : F C P f ws = some m) : SameM m := by
  obtain ⟨pb, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fun s hk => SameM.retS (den_same (fn_same hP s.clock) _ _ _ (arity_okG hP hf h1)) s hk

/-- **What is proved about such a function, and that the outside world is as it was.** -/
theorem wp_same {m : PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (hm : SameM m) (hk : KpS s.ffi)
    (h : wp m (fun a s' => SameF s.ffi s'.ffi → Q a s') (fun i w s' => SameF s.ffi s'.ffi → X i w s') s) : wp m Q X s := by
  have q := hm s hk
  unfold wp at h ⊢
  cases e : m s with
  | ret a s' => rw [e] at h q; exact ⟨h.1 q, h.2⟩
  | exn i w s' => rw [e] at h q; exact ⟨h.1 q, h.2⟩
  | timeout _ => trivial
  | final _ _ => trivial
  | fault => rw [e] at h; exact h

end ConPanqueque.Lift
#print axioms ConPanqueque.Lift.F_same
#print axioms ConPanqueque.Lift.wp_same
