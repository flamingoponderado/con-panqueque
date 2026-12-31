import ConPanqueque.Lift.Trial.EvalC

/-!
# Trial: the spine of an application on the scratch stack

`Spine`: head and arguments of a node.  `EvL`: the arguments evaluated from the first to the last; `evalSp_of`: head
and arguments give the model's `evalSp`.  **`wp_cnt`**: the loop that counts the arguments.  **`wp_args`**: the loop that
writes their node ids to the scratch stack, last first.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell NEnt AtomOps Atoms absN absF absV)

variable {σ : Type}

/-! ### The model side -/

/-- `n` is the head `h` applied to `xs`. -/
inductive Spine (nodes : Array NEnt) : Nat → Nat → List Nat → Prop
  | head {n : Nat} {e : NEnt} : nodes[n]? = some e → (∀ f x h, e.row ≠ .app f x h) → Spine nodes n n []
  | app {n : Nat} {e : NEnt} {f x h hd : Nat} {xs : List Nat} : nodes[n]? = some e → e.row = .app f x h → Spine nodes f hd xs →
      Spine nodes n hd (xs ++ [x])

theorem spine_exists {a : Atoms} {nodes : Array NEnt} (h : NM.L2.NodesOK a nodes) : ∀ (n : Nat) (e : NEnt), nodes[n]? = some e →
    ∃ hd xs, Spine nodes n hd xs ∧ xs.length ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hn
    by_cases hr : ∃ f x h, e.row = .app f x h
    · obtain ⟨f, x, hh, hr⟩ := hr
      have hf : f < n := h.kids n e hn f (by rw [hr]; simp [NM.L2.NRec.kids])
      obtain ⟨hd, xs, h1, h2⟩ := ih f hf _ (Array.getElem?_eq_getElem (Nat.lt_trans hf (lt_of_get? hn)))
      exact ⟨hd, xs ++ [x], .app hn hr h1, by simp; omega⟩
    · exact ⟨n, [], .head hn fun f x hh q => hr ⟨f, x, hh, q⟩, Nat.zero_le _⟩

theorem Spine.hd_ok {nodes : Array NEnt} {n hd : Nat} {xs : List Nat} (h : Spine nodes n hd xs) :
    ∃ e, nodes[hd]? = some e ∧ ∀ f x h, e.row ≠ .app f x h := by
  induction h with
  | head h1 h2 => exact ⟨_, h1, h2⟩
  | app _ _ _ ih => exact ih

theorem Spine.args_lt {a : Atoms} {nodes : Array NEnt} (hw : NM.L2.NodesOK a nodes) {n hd : Nat} {xs : List Nat} (h : Spine nodes n hd xs) :
    ∀ x ∈ xs, x < nodes.size := by
  induction h with
  | head _ _ => intro x hx; exact nomatch hx
  | app h1 h2 _ ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ih y hy
    · obtain rfl := List.mem_singleton.mp hy
      exact Nat.lt_trans (hw.kids _ _ h1 y (by rw [h2]; simp [NM.L2.NRec.kids])) (lt_of_get? h1)

theorem Spine.appFn {a : Atoms} {nodes : Array NEnt} (hw : NM.L2.NodesOK a nodes) {n hd : Nat} {xs : List Nat} (h : Spine nodes n hd xs) :
    (absN a nodes n).getAppFn = absN a nodes hd := by
  induction h with
  | @head n e h1 h2 =>
    refine NM.L2.getAppFn_of_not_app ?_
    rw [NM.L2.absN_eq (hw.kids n e h1) h1]
    exact NM.L2.absNRow_not_app h2
  | @app n e f x hh hd xs h1 h2 _ ih =>
    rw [NM.L2.absN_eq (hw.kids n e h1) h1, h2, ← ih]; rfl

/-- A strict head is no closure and no thunk. -/
theorem strict_val {e : ConLeche.Expr} {F : NM.Frame} {v : NM.Val} (h : NM.strictHead e F = true) (hv : NM.eval e F = some v) :
    v.isLamOrThunk = false := by
  cases e with
  | bvar i =>
    simp only [NM.eval] at hv
    simp only [NM.strictHead, hv] at h
    simpa using h
  | const c us => simp only [NM.eval] at hv; obtain rfl := Option.some.inj hv; rfl
  | proj s i x =>
    simp only [NM.eval, Option.map_eq_some_iff] at hv
    obtain ⟨w, -, rfl⟩ := hv; rfl
  | _ => simp [NM.strictHead] at h

/-- The arguments evaluated from the first to the last. -/
def EvL (ops : AtomOps) (wr : Bool) (f : Nat) : List Nat → List Nat → NM.L2.State → NM.L2.State → Prop
  | [], vs, fs, fs' => vs = [] ∧ fs' = fs
  | x :: xs, vs, fs, fs' => ∃ v vs' fs1, vs = v :: vs' ∧ Evals ops wr x f fs v fs1 ∧ EvL ops wr f xs vs' fs1 fs'

theorem evL_snoc {ops : AtomOps} {wr : Bool} {f x v : Nat} {fs1 fs' : NM.L2.State} : ∀ {xs vs : List Nat} {fs : NM.L2.State},
    EvL ops wr f xs vs fs fs1 → Evals ops wr x f fs1 v fs' → EvL ops wr f (xs ++ [x]) (vs ++ [v]) fs fs'
  | [], _, _, ⟨e1, e2⟩, h => by subst e1 e2; exact ⟨v, [], fs', rfl, h, rfl, rfl⟩
  | y :: xs, _, _, ⟨w, vs', fs2, rfl, h1, h2⟩, h => ⟨w, vs' ++ [v], fs2, rfl, h1, evL_snoc h2 h⟩

theorem evL_unsnoc {ops : AtomOps} {wr : Bool} {f x : Nat} {fs' : NM.L2.State} : ∀ {xs vs : List Nat} {fs : NM.L2.State},
    EvL ops wr f (xs ++ [x]) vs fs fs' → ∃ vs' v fs1, vs = vs' ++ [v] ∧ EvL ops wr f xs vs' fs fs1 ∧ Evals ops wr x f fs1 v fs'
  | [], _, fs, ⟨v, vs', fs2, e1, h1, e2, e3⟩ => by subst e1 e2 e3; exact ⟨[], v, fs, rfl, ⟨rfl, rfl⟩, h1⟩
  | y :: xs, _, _, ⟨w, vs', fs2, rfl, h1, h2⟩ => by
    obtain ⟨vs2, v, fs3, rfl, h3, h4⟩ := evL_unsnoc (xs := xs) h2
    exact ⟨w :: vs2, v, fs3, rfl, ⟨w, vs2, fs2, rfl, h1, h3⟩, h4⟩

theorem evalSp_of {ops : AtomOps} {wr : Bool} {fs fs1 : NM.L2.State} {f n hd hv : Nat} {xs : List Nat} (h : Spine fs.nodes n hd xs)
    (hh : Evals ops wr hd f fs hv fs1) : ∀ {vs : List Nat} {fs2 : NM.L2.State}, EvL ops wr f xs vs fs1 fs2 →
    ∃ K, ∀ k, K ≤ k → NM.L2.evalSp ops wr k n f fs = .ok ((hv, vs), fs2) := by
  induction h with
  | @head n e h1 h2 =>
    rintro vs fs2 ⟨rfl, rfl⟩
    obtain ⟨K, hK⟩ := hh
    refine ⟨K + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [NM.L2.evalSp]
    simp only [h1]
    exact NM.L2.ebind_ok.mpr ⟨_, hK k (by omega), rfl⟩
  | @app n e a x hd' hd xs h1 h2 _ ih =>
    intro vs fs2 hL
    obtain ⟨vs', v, fs3, rfl, h3, K2, h4⟩ := evL_unsnoc hL
    obtain ⟨K1, h5⟩ := ih hh h3
    refine ⟨max K1 K2 + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [NM.L2.evalSp]
    simp only [h1, h2]
    exact NM.L2.ebind_ok.mpr ⟨_, h5 k (by omega), NM.L2.ebind_ok.mpr ⟨_, h4 k (by omega), rfl⟩⟩

/-! ### Reading nodes -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {nn : Nat} {nodes : Array NEnt}

/-- The tag of an application is 4. -/
theorem NodeRep.tag4 {m : W → W} (h : NodeRep C m I nn nodes) {n : Nat} {e : NEnt} (hn : nodes[n]? = some e) :
    ∃ t, ld8 C m (I.N n <<< (4 : Nat) + 12) = some t ∧ (t = 4 ↔ ∃ f x hd, e.row = .app f x hd) := by
  have hr := (h.row n e hn).row
  cases he : e.row with
  | app f x hd => rw [he] at hr; exact ⟨4, hr.1, by simp⟩
  | lit k x =>
    rw [he] at hr
    refine ⟨_, hr.1, ⟨fun q => ?_, by simp⟩⟩
    have := congrArg BitVec.toNat q
    rw [nw_toNat (by have := hr.2.2.1; omega), show (4 : W).toNat = 4 from rfl] at this
    have := hr.2.1; omega
  | _ => rw [he] at hr; exact ⟨_, hr.1, by simp⟩

/-- **The counting loop**: from `y` to the head of its spine. -/
theorem wp_cnt {s : St σ} (h : NodeRep C s.mem I nn nodes) {y hd : Nat} {xs : List Nat} (hs : Spine nodes y hd xs) (rest : List W)
    {Q : SR → St σ → Prop} (hQ : ∀ s' : St σ, s'.clock ≤ s.clock → s'.mem = s.mem → s'.ffi = s.ffi → Q (.norm (I.N hd :: nw (xs.length + 1) :: rest)) s') :
    wp (PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 0 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then (1 : W) else 0))
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat))) fun v =>
        PM.pure (SR.norm ((x.set 1 (x.getD 1 0 + 1)).set 0 v))) (I.N y :: 1 :: rest)) Q X s := by
  refine wp_while (fun vs s' => ∃ z ys c, vs = I.N z :: nw c :: rest ∧ Spine nodes z hd ys ∧ c + ys.length = xs.length + 1 ∧
    s'.clock ≤ s.clock ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨y, xs, 1, rfl, hs, by omega, Nat.le_refl _, rfl, rfl⟩
  rintro vs ⟨m', c', f'⟩ ⟨z, ys, c, rfl, hz, hc, hcl, rfl, rfl⟩
  cases hz with
  | @head _ e h1 h2 =>
    obtain ⟨t, t1, t2⟩ := h.tag4 h1
    have hne : t ≠ 4 := fun q => by obtain ⟨f, x, hh, q⟩ := t2.mp q; exact h2 f x hh q
    refine ⟨0, ?_, fun _ => ?_, fun q => absurd rfl q⟩
    · simp only [List.getD_cons_zero, t1, Option.bind_some, hne, ↓reduceIte]
    · have : c = xs.length + 1 := by simpa using hc
      subst this; exact hQ _ hcl rfl rfl
  | @app _ e f x hh _ ys h1 h2 h3 =>
    obtain ⟨t, t1, t2⟩ := h.tag4 h1
    have ht : t = 4 := t2.mpr ⟨f, x, hh, h2⟩
    have hr := (h.row _ e h1).row
    rw [h2] at hr
    refine ⟨1, ?_, fun q => absurd q (by decide), fun _ => ?_⟩
    · simp only [List.getD_cons_zero, t1, Option.bind_some, ht, ↓reduceIte]
    · refine wp_ev (a := I.N f) (by exact hr.2.1) (wp_pure ⟨f, ys, c + 1, ?_, h3, ?_, ?_, rfl, rfl⟩)
      · show I.N f :: (nw c + 1) :: rest = _
        have : nw c + 1 = nw (c + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
        rw [this]
      · simp only [List.length_append, List.length_cons, List.length_nil] at hc; omega
      · exact Nat.le_trans (Nat.sub_le _ _) hcl

/-! ### The scratch stack -/

/-- Writes to the scratch stack at `b + 4` and above. -/
structure Scr (C : Ctx) (b : W) (m m' : W → W) : Prop where
  out : ∀ a, ¬ AreaT a → m' a = m a
  keep : Keep C b m m'

theorem Scr.refl (C : Ctx) (b : W) (m : W → W) : Scr C b m m := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- One more 32-bit store. -/
theorem Scr.st32 {b a w : W} {m m1 : W → W} (h : Scr C b m m1) (hd : ∀ a : W, a.toNat % 8 = 0 → AreaT a → C.dom a = true)
    (hb : TopOK b) (h4 : a.toNat % 4 = 0) (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < 148176371712) (hw : w.toNat < 2 ^ 32) :
    ∃ m2, st32 C m1 a w = some m2 ∧ ld32 C m2 a = some w ∧ (∀ c : W, c.toNat % 4 = 0 → c ≠ a → ld32 C m2 c = ld32 C m1 c) ∧
      (∀ c, c ≠ align8 a → m2 c = m1 c) ∧ Scr C b m m2 := by
  have q := align8_toNat a
  have hlo := hb.lo
  have hT : AreaT (align8 a) := by unfold AreaT; unfold SSBn at hlo ⊢; omega
  obtain ⟨m2, g1, g2, g3, g4⟩ := st32_frame (C := C) (m := m1) (a := a) w h4 (hd _ (by omega) hT)
  rw [lo32_small hw] at g2
  exact ⟨m2, g1, g2, g3, g4, fun c hc => (g4 c fun e => hc (e ▸ hT)).trans (h.out c hc),
    fun c c1 c2 c3 => (g3 c c2 (ne_of_toNat (by omega))).trans (h.keep c c1 c2 c3)⟩

theorem sub4 {p : W} {j : Nat} (hf : p.toNat + 4 * (j + 1) < 2 ^ 64) : slot4 p (j + 1) - 4 = slot4 p j := by
  have q1 := slot4_toNat (b := p) (j := j + 1) (n := j + 1) hf (Nat.le_refl _)
  have q2 := slot4_toNat (b := p) (j := j) (n := j + 1) hf (Nat.le_succ _)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, q1, q2, show (4 : W).toNat = 4 from rfl]; omega

/-- **The loop that writes the arguments**, last first, from the node `n` with arguments `xs`; `p` is the block. -/
theorem wp_args {s : St σ} (h : NodeRep C s.mem I nn nodes) (hN : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32)
    (hd : ∀ a : W, a.toNat % 8 = 0 → AreaT a → C.dom a = true) {b : W} (hb : TopOK b)
    {n hd' : Nat} {xs : List Nat} (hs : Spine nodes n hd' xs) (h0 : xs ≠ []) (hf : b.toNat + 8 + 4 * xs.length ≤ SSE)
    {rest : List W} (hr : rest.getD 3 0 = b) {Q : SR → St σ → Prop}
    (hQ : ∀ (s' : St σ) x p, s'.clock ≤ s.clock → s'.ffi = s.ffi → Scr C b s.mem s'.mem →
      (∀ j x, xs[j]? = some x → ld32 C s'.mem (slot4 (b + 8) j) = some (I.N x)) → Q (.norm (x :: p :: rest)) s') :
    wp (PM.while (fun _x1 _x2 => some 1)
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 + 4)) fun v =>
        PM.upd (fun x_1 => st32 C x_1 ((x.set 1 (x.getD 1 0 - 4)).getD 1 0) v)
          ((if (x.set 1 (x.getD 1 0 - 4)).getD 1 0 = x.getD 5 0 + 8 then PM.pure (SR.brk (x.set 1 (x.getD 1 0 - 4)))
            else PM.pure (SR.norm (x.set 1 (x.getD 1 0 - 4)))).seqS fun x =>
              PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun y => PM.pure (SR.norm (x.set 0 (y <<< (4 : Nat))))))
      (I.N n <<< (4 : Nat) :: slot4 (b + 8) xs.length :: rest)) Q X s := by
  have b8 : (b + 8).toNat = b.toNat + 8 := addK _ 8 (by have := hb.hi; unfold SSE at this; omega)
  have hlo := hb.lo; have hal := hb.al
  unfold SSE at hf
  have eT : ∀ a, AreaN a → ¬ AreaT a := fun a ha q => q.not (by simp [ha])
  refine wp_while (fun vs s' => ∃ y ys zs, vs = I.N y <<< (4 : Nat) :: slot4 (b + 8) ys.length :: rest ∧ Spine nodes y hd' ys ∧
    ys ≠ [] ∧ xs = ys ++ zs ∧ s'.clock ≤ s.clock ∧ s'.ffi = s.ffi ∧ Scr C b s.mem s'.mem ∧
    ∀ j x, zs[j]? = some x → ld32 C s'.mem (slot4 (b + 8) (ys.length + j)) = some (I.N x)) ?_
    ⟨n, xs, [], rfl, hs, h0, by simp, Nat.le_refl _, rfl, Scr.refl _ _ _, fun j x q => by simp at q⟩
  rintro vs ⟨m', c', f'⟩ ⟨y, ys, zs, rfl, hy, hy0, rfl, hcl, hfe, hscr, hz⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  cases hy with
  | head _ _ => exact absurd rfl hy0
  | @app _ e f x hh _ ys h1 h2 h3 =>
    have hrep : NodeRep C m' I nn nodes := h.frame hN rfl fun a ha => hscr.out a (eT a ha)
    have hrow := (hrep.row _ e h1).row
    rw [h2] at hrow
    obtain ⟨-, r1, r2, -, f1, f2, -⟩ := hrow
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hf hz ⊢
    have hsub := sub4 (p := b + 8) (j := ys.length) (by omega)
    have qj : ∀ j, j ≤ ys.length + 1 + zs.length → (slot4 (b + 8) j).toNat = b.toNat + 8 + 4 * j := fun j hj => by
      rw [slot4_toNat (n := ys.length + 1 + zs.length) (by omega) hj, b8]
    have q0 := qj ys.length (by omega)
    refine wp_ev (a := I.N x) (by exact r2) ?_
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero, hsub]
    obtain ⟨m2, g1, g2, g3, g4, g5⟩ := hscr.st32 hd hb (a := slot4 (b + 8) ys.length) (w := I.N x) (by omega) (by omega) (by omega) (hN x f2)
    refine wp_upd (m := m2) (by exact g1) ?_
    have hz' : ∀ j w, (x :: zs)[j]? = some w → ld32 C m2 (slot4 (b + 8) (ys.length + j)) = some (I.N w) := by
      intro j w hw
      cases j with
      | zero => obtain rfl : x = w := by simpa using hw
                exact g2
      | succ j =>
        have hw : zs[j]? = some w := by simpa using hw
        have hjl := (List.getElem?_eq_some_iff.mp hw).1
        have e1 : ys.length + (j + 1) = ys.length + 1 + j := by omega
        have q1 := qj (ys.length + 1 + j) (by omega)
        rw [e1, g3 _ (by omega) (ne_of_toNat (by omega))]; exact hz j w hw
    have hr5 : rest.getD 3 0 = b := hr
    have hcl2 : (St.dec (⟨m', c', f'⟩ : St σ)).clock ≤ s.clock := Nat.le_trans (Nat.sub_le _ _) hcl
    refine wp_seqI (fun vs s' => s'.mem = m2 ∧ s'.ffi = f' ∧ s'.clock ≤ s.clock ∧ ys ≠ [] ∧ vs = I.N y <<< (4 : Nat) :: slot4 (b + 8) ys.length :: rest) ?_ ?_
    · refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨rfl, rfl, hcl2, fun q2 => q ?_, rfl⟩
      · -- the block is full
        rw [hr5] at q
        have := congrArg BitVec.toNat q
        rw [q0, b8] at this
        have hy1 : ys = [] := List.length_eq_zero_iff.mp (by omega)
        subst hy1
        refine hQ _ _ _ hcl2 hfe g5 fun j w hw => ?_
        have := hz' j w (by simpa using hw)
        simpa using this
      · rw [hr5, q2]; exact slot4_zero _
    · rintro vs ⟨m3, c3, f3⟩ ⟨rfl, rfl, hc3, hne, rfl⟩
      have hrep2 : NodeRep C m3 I nn nodes := h.frame hN rfl fun a ha => g5.out a (eT a ha)
      have hrow := (hrep2.row _ e h1).row
      rw [h2] at hrow
      refine wp_ev (a := I.N f) (by exact hrow.2.1) (wp_pure ⟨f, ys, x :: zs, rfl, h3, hne, by simp, hc3, hfe, g5, hz'⟩)

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.evalSp_of
#print axioms ConPanqueque.Lift.Stores.wp_cnt
#print axioms ConPanqueque.Lift.Stores.wp_args
