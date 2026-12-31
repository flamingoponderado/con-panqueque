import ConPanqueque.Lift.Checker.CkH
import ConPanqueque.Lift.Checker.GtRow

/-!
# the driver's state and the block checker's

**`Iv3.kx`**: at the driver's invariant the checker of blocks can start, when the arena is empty.  **`Kx.Of`**: what the driver knows of its tables stays true in the block checker's states.  **`Kx.Of.iv3`**: when a block is installed the driver's invariant holds at the new environment.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN QP2)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The driver's tables, for the block checker. -/
def Tb3.gx (R : Tb3 σ C X) (env : Env) : Gx σ C X := ⟨R.hctx, R.hA, R.hE, R.cmp, R.nnm, env⟩

theorem Tb3.gy (R : Tb3 σ C X) (env : Env) : Gy (R.gx env) := ⟨R.hcmp, R.hz, R.hPr⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {R : Tb3 σ C X} {env : Env} {g0 g : State} {s s' : St σ}

/-- **What the driver knows of its tables**, in a state of the block checker. -/
structure Kx.Of (x : Kx V (R.gx env) g0 s) : Prop where
  nn : R.nn ≤ x.Q.nn
  id : ∀ n, n < R.nn → x.Q.I.N n = R.N n
  nam : x.Q.fs.atoms.name = R.f
  ab : ∀ n, n < R.nn → absN x.Q.fs.atoms x.Q.fs.nodes n = R.ab n
  pin : PinC C s.mem x.Q.fs.atoms x.Q.fs.nodes x.Q.I x.Q.nn R.nnm x.Q.S.nm

/-- **It stays.** -/
theorem Kx.Of.move {x : Kx V (R.gx env) g0 s} {y : Kx V (R.gx env) g0 s'} (h : x.Of) {k : Nat} {Z : W → Prop} (l : x.Le k Z y) : y.Of := by
  have hm : ∀ q, PinB q → s'.mem q = s.mem q := fun q hp => l.q.mem q (fun q1 => by
    unfold QuW at q1; have hp := hp.1; unfold PinA at hp
    rcases q1 with q1 | q1 | q1 | q1 | q1
    · have q1 := q1.1; unfold NW at q1; omega
    · have := q1.num'; omega
    · omega
    · omega
    · omega) (pinA_vol hp) hp.1.g.1
  exact ⟨Nat.le_trans h.nn l.q.le, fun n hn => (l.q.id n (Nat.lt_of_lt_of_le hn h.nn)).trans (h.id n hn), l.q.name.trans h.nam, fun n hn => (l.q.ab n (Nat.lt_of_lt_of_le hn h.nn)).trans (h.ab n hn),
    h.pin.growB hm l.q.name l.q.le l.q.ab l.q.id l.q.nml⟩

/-- The driver's nodes. -/
theorem Kx.Of.den {x : Kx V (R.gx env) g0 s} (h : x.Of) {n : Nat} (hn : n < R.nn) : x.D (R.N n) (R.ab n) := by
  have := x.Q.inv.denN n (Nat.lt_of_lt_of_le hn h.nn)
  rw [h.id n hn, h.ab n hn] at this; exact this

theorem Kx.Of.wc {x : Kx V (R.gx env) g0 s} (h : x.Of) : x.Wc := h.pin.cell

/-- **The checker of blocks starts** at the driver's invariant, with an empty arena. -/
theorem Iv3.kx (h : Iv3 R env g s) (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, q ≠ 68719478272 → s'.mem q = s.mem q) (ht : s'.mem 68719478272 = 283467841536) :
    ∃ x : Kx V (R.gx env) g s', x.Of ∧ x.top = 283467841536 ∧ Ev3 C env s'.mem ∧ Ex3 C env R.f R.nnm s'.mem ∧ (∃ F, x.Im F) ∧ x.Nt ∧ AlsR C s'.mem x.Q.fs.atoms.name env := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5, io, ix, i6⟩ := h
  let Q : Bst (R.gx env) g s := ⟨slot, B, S, Lp, Rl, nn, ty, b, I, fs, l, c, i6⟩
  obtain ⟨Q', q1, q2, q3⟩ := Q.cel (Z := fun q => q = 68719478272) (s' := s') hφ hm (fun q e => by subst e; unfold Cel BvW; decide)
  have io' : Ev3 C env s'.mem := io.keep R.hA io.of fun q hq => hm q fun e => by subst e; revert hq; decide
  have ix' : Ex3 C env R.f R.nnm s'.mem := ix.keep R.hA fun q hq => hm q fun e => by subst e; revert hq; unfold ExW; decide
  have hn : Q'.fs.atoms.name = R.f := by rw [q2]; exact i3
  let x : Kx V (R.gx env) g s' := ⟨g, [], fun _ => True, Q', 283467841536, .nil fun _ => trivial, fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact io'.xo
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ix'.ix
      · obtain rfl := List.mem_singleton.1 ht; exact ix'.ix2, ht, by decide, by decide, by decide, (⟨2 ^ 32, fun _ => .none, fun _ => []⟩, fun _ => default), .none⟩
  refine ⟨x, ⟨Nat.le_trans i1 q1.le, fun n hn => (q1.id n (Nat.lt_of_lt_of_le hn i1)).trans (i2 n hn), hn, fun n hn => (q1.ab n (Nat.lt_of_lt_of_le hn i1)).trans (i4 n hn),
    i5.grow (fun q hq => hm q fun e => by subst e; revert hq; unfold PinA; decide) q1.name q1.le q1.ab q1.id q1.nml⟩, rfl, io', ix', ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := ix'.im
    classical
    refine ⟨fun n t => if h : ∃ k, k < 2 ^ 27 ∧ R.f k = n then f (imK h.choose t) else 0, f, hf, fun k tag hk _ => ?_⟩
    have hx : ∃ k', k' < 2 ^ 27 ∧ R.f k' = x.Q.fs.atoms.name k := ⟨k, hk, (congrFun hn k).symm⟩
    dsimp only
    rw [dite_eq_left hx, ix'.inj _ _ (hx.choose_spec.2.trans (congrFun hn k))]
  · obtain ⟨K, A, e, h1, h2⟩ := ix'.nt
    exact ⟨K, A, e, h1, by rw [hn]; exact h2⟩
  · rw [hn]; exact ix'.al

/-- **The block is installed**, and the driver's invariant holds. -/
theorem Kx.Of.iv3 {y : Kx V (R.gx env) g0 s} (h : y.Of) (him : ∃ F, y.Im F) (hnt : y.Nt) (hinj : ∀ i j, R.f i = R.f j → i = j) {env' : Env} (hof : OfI env') (hd : y.Dn env' s') : Iv3 R env' y.g s' := by
  obtain ⟨-, d2, d3, S, Lp, Rl, fs', e0, e1, e2, hv⟩ := hd
  have hn : fs'.atoms.name = R.f := e1.trans h.nam
  have num : ∀ q, InA q → q.toNat = 68719476848 ∨ q.toNat = 68719477984 ∨ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476832) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 105226698752) ∨
      (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ (68719482688 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (227769581568 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624 ∨ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864) := fun q hq => by
    rcases hq with c | c | c
    · unfold InsV at c; omega
    · have := llnm c; omega
    · rcases c with c | rfl | c
      · have := ownIa c; omega
      · decide
      · omega
  have pin : ∀ q, PinA q → s'.mem q = s.mem q := fun q hq => d2 q fun c => by have := num q c; unfold PinA at hq; omega
  have tb : ∀ t ∈ mTabs, ∃ f, T64.Map64 C s'.mem t.d t.p t.cap f := fun t ht => (y.tab t ht).imp fun _ q => q.frame (mLay R.hA t ht) fun a ha => d2 a fun c => by have := num a c; have := mOwn ht ha; omega
  refine ⟨y.Q.slot, y.Q.B, Rl, y.Q.nn, S, Lp, y.Q.ty, y.Q.b, y.Q.I, fs', y.Q.l, y.Q.c, h.nn, h.id, hn, fun n hx => (e2 n (Nat.lt_of_lt_of_le hx h.nn)).trans (h.ab n hx),
    h.pin.grow pin e1 (Nat.le_refl _) e2 (fun _ _ => rfl) e0, ⟨hof, tb _ (List.mem_cons_self ..)⟩, ?_, hv⟩
  refine ⟨tb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), tb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_, by rw [← h.nam]; exact d3, ?_, hinj⟩
  · obtain ⟨F, f, h1, -⟩ := him
    exact ⟨f, h1.frame (imLay R.hA) fun a ha => d2 a fun c => by have := num a c; have := ownIm ha; omega⟩
  · obtain ⟨K, A, e, h1, h2⟩ := hnt
    exact ⟨K, A, e, h1.frame fun q q1 q2 => d2 q fun c => by have := num q c; omega, by rw [← h.nam]; exact h2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Of.move
#print axioms ConPanqueque.Lift.Front.Iv3.kx
#print axioms ConPanqueque.Lift.Front.Kx.Of.iv3
