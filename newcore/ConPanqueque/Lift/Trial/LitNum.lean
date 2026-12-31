import ConPanqueque.Lift.Trial.BigOp
import ConPanqueque.Lift.Trial.CtTab

/-!
# Trial: numbers as literals

What an operation on numbers does to the literals (`Grew.lit`), as a step of the engine (`EPre.num`); **`mk_num_eng`**, **`mk_small_eng`**: the literal of
a number; `nat_num_eng`: the number of a literal.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps VRec VOK internV rowD mkNatM rawNat2)

variable {σ : Type}

/-! ### Reading -/

section
variable {C : Ctx} {m : W → W} {a : Atoms} {N keep nb e : Nat} {off : Nat → Nat} {L : Nat → List Nat} {P : Nat → Nat} {F : Nat → Bool} {B : Nat → List Nat}

theorem map_toNat_inj : ∀ {l l' : List Char}, l.map Char.toNat = l'.map Char.toNat → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, y :: l', h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [Char.toNat_inj.mp h1, map_toNat_inj h2]

theorem map_byte_inj : ∀ {l l' : List UInt8}, l.map UInt8.toNat = l'.map UInt8.toNat → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, y :: l', h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [UInt8.toNat_inj.mp h1, map_byte_inj h2]

/-- Two ids are two literals. -/
theorem LitA.inj (h : LitA a N L nb F B) (hB : BigC C m N off L keep) (hL : BlobC C m nb P F B e) {k x k' x' : Nat} (h1 : a.litR k x) (h2 : a.litR k' x')
    (q : a.lit k x = a.lit k' x') : k = k' ∧ x = x' := by
  have big : ∀ x, 1 ≤ x ∧ x < N → 2 ^ 32 ≤ val (L x) := fun x hx => hB.val_ge hx.1 hx.2
  rcases h.oth _ _ h1 with rfl | rfl | rfl | rfl <;> rcases h.oth _ _ h2 with rfl | rfl | rfl | rfl
  · have a1 := (h.nat _).mp h1; have a2 := (h.nat _).mp h2
    rw [h.natV _ a1, h.natV _ a2] at q; exact ⟨rfl, Literal.natVal.inj q⟩
  · have a1 := (h.nat _).mp h1; have a2 := (h.big _).mp h2
    rw [h.natV _ a1, h.bigV _ a2.1 a2.2] at q; have := Literal.natVal.inj q; have := big _ a2; omega
  · have a1 := (h.nat _).mp h1; obtain ⟨a2, a3⟩ := (h.str _).mp h2
    obtain ⟨s, s1, -⟩ := h.strV _ a2.1 a2.2 a3
    rw [h.natV _ a1, s1] at q; exact nomatch q
  · have a1 := (h.nat _).mp h1; obtain ⟨a2, a3⟩ := (h.byt _).mp h2
    obtain ⟨s, s1, -⟩ := h.bytV _ a2.1 a2.2 a3
    rw [h.natV _ a1, s1] at q; exact nomatch q
  · have a1 := (h.big _).mp h1; have a2 := (h.nat _).mp h2
    rw [h.natV _ a2, h.bigV _ a1.1 a1.2] at q; have := Literal.natVal.inj q; have := big _ a1; omega
  · have a1 := (h.big _).mp h1; have a2 := (h.big _).mp h2
    rw [h.bigV _ a1.1 a1.2, h.bigV _ a2.1 a2.2] at q
    exact ⟨rfl, hB.val_inj a1.1 a1.2 a2.1 a2.2 (Literal.natVal.inj q)⟩
  · have a1 := (h.big _).mp h1; obtain ⟨a2, a3⟩ := (h.str _).mp h2
    obtain ⟨s, s1, -⟩ := h.strV _ a2.1 a2.2 a3
    rw [h.bigV _ a1.1 a1.2, s1] at q; exact nomatch q
  · have a1 := (h.big _).mp h1; obtain ⟨a2, a3⟩ := (h.byt _).mp h2
    obtain ⟨s, s1, -⟩ := h.bytV _ a2.1 a2.2 a3
    rw [h.bigV _ a1.1 a1.2, s1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.str _).mp h1; have a2 := (h.nat _).mp h2
    obtain ⟨s, s1, -⟩ := h.strV _ a1.1 a1.2 a3
    rw [h.natV _ a2, s1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.str _).mp h1; have a2 := (h.big _).mp h2
    obtain ⟨s, s1, -⟩ := h.strV _ a1.1 a1.2 a3
    rw [h.bigV _ a2.1 a2.2, s1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.str _).mp h1; obtain ⟨b1, b3⟩ := (h.str _).mp h2
    obtain ⟨s, s1, s2⟩ := h.strV _ a1.1 a1.2 a3
    obtain ⟨t, t1, t2⟩ := h.strV _ b1.1 b1.2 b3
    rw [s1, t1] at q
    obtain rfl := Literal.strVal.inj q
    exact ⟨rfl, hL.dis _ _ a1.1 a1.2 b1.1 b1.2 (a3.trans b3.symm) (s2.trans t2.symm)⟩
  · obtain ⟨a1, a3⟩ := (h.str _).mp h1; obtain ⟨b1, b3⟩ := (h.byt _).mp h2
    obtain ⟨s, s1, s2⟩ := h.strV _ a1.1 a1.2 a3
    obtain ⟨t, t1, t2⟩ := h.bytV _ b1.1 b1.2 b3
    rw [s1, t1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.byt _).mp h1; have a2 := (h.nat _).mp h2
    obtain ⟨s, s1, -⟩ := h.bytV _ a1.1 a1.2 a3
    rw [h.natV _ a2, s1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.byt _).mp h1; have a2 := (h.big _).mp h2
    obtain ⟨s, s1, -⟩ := h.bytV _ a1.1 a1.2 a3
    rw [h.bigV _ a2.1 a2.2, s1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.byt _).mp h1; obtain ⟨b1, b3⟩ := (h.str _).mp h2
    obtain ⟨s, s1, s2⟩ := h.bytV _ a1.1 a1.2 a3
    obtain ⟨t, t1, t2⟩ := h.strV _ b1.1 b1.2 b3
    rw [s1, t1] at q; exact nomatch q
  · obtain ⟨a1, a3⟩ := (h.byt _).mp h1; obtain ⟨b1, b3⟩ := (h.byt _).mp h2
    obtain ⟨s, s1, s2⟩ := h.bytV _ a1.1 a1.2 a3
    obtain ⟨t, t1, t2⟩ := h.bytV _ b1.1 b1.2 b3
    rw [s1, t1] at q
    obtain rfl := Literal.byteArrayVal.inj q
    exact ⟨rfl, hL.dis _ _ a1.1 a1.2 b1.1 b1.2 (a3.trans b3.symm) (s2.trans t2.symm)⟩

/-- The word `w` is the literal `(k, x)`. -/
def NumW (w : W) (k x : Nat) : Prop := (k = 2 ∧ w = nw x ∧ x < 2 ^ 32) ∨ (k = 3 ∧ w = 4294967296 ||| nw x ∧ x < 2 ^ 24)

theorem putLit_old' {k k' x : Nat} {U : Nat → Prop} {v : Literal} (hI : ∀ k x k' x', a.litR k x → a.litR k' x' → a.lit k x = a.lit k' x' → k = k' ∧ x = x')
    (h1 : a.litR k' x) (h2 : a.lit k' x = v) : putLit a k U v = .ok ((k', x), a) := by
  unfold putLit
  have q : ∃ p : Nat × Nat, a.litR p.1 p.2 ∧ a.lit p.1 p.2 = v := ⟨(k', x), h1, h2⟩
  rw [dite_eq_left_of_eq_true (eq_true q)]
  obtain ⟨g1, g2⟩ := Classical.choose_spec q
  obtain ⟨e1, e2⟩ := hI _ _ _ _ g1 h1 (g2.trans h2.symm)
  exact congrArg (fun p => Except.ok (p, a)) (Prod.ext e1 e2)

/-- The number a literal's word has. -/
theorem LitA.num (h : LitA a N L nb F B) (hN : N ≤ 2 ^ 24) {k x n : Nat} (h1 : a.litR k x) (h2 : a.lit k x = .natVal n) :
    (k = 2 ∧ n = x ∧ x < 2 ^ 32 ∧ NRep N L (nw x) n) ∨ (k = 3 ∧ x < 2 ^ 24 ∧ NRep N L (4294967296 ||| nw x) n) := by
  rcases h.oth _ _ h1 with rfl | rfl | rfl | rfl
  · have a1 := (h.nat _).mp h1
    rw [h.natV _ a1] at h2
    obtain rfl := Literal.natVal.inj h2
    exact .inl ⟨rfl, rfl, a1, .inl ⟨a1, rfl⟩⟩
  · have a1 := (h.big _).mp h1
    rw [h.bigV _ a1.1 a1.2] at h2
    exact .inr ⟨rfl, by omega, .inr ⟨x, a1.1, a1.2, rfl, Literal.natVal.inj h2⟩⟩
  · obtain ⟨a1, a3⟩ := (h.str _).mp h1
    obtain ⟨s, s1, -⟩ := h.strV _ a1.1 a1.2 a3
    rw [s1] at h2; exact nomatch h2
  · obtain ⟨a1, a3⟩ := (h.byt _).mp h1
    obtain ⟨s, s1, -⟩ := h.bytV _ a1.1 a1.2 a3
    rw [s1] at h2; exact nomatch h2

/-- **The answer of an operation is what `mkNat` gives.** -/
theorem Grew.lit (h : LitA a N L nb F B) (hB : BigC C m N off L keep) (hL : BlobC C m nb P F B e) {n N' : Nat} {off' : Nat → Nat} {L' : Nat → List Nat}
    (hg : Grew N off L n N' off' L') {m' : W → W} (hB' : BigC C m' N' off' L' keep) {w : W} (hw : NRep N' L' w n) :
    ∃ k x a', litOps.mkNat a n = .ok ((k, x), a') ∧ NumW w k x ∧ LitA a' N' L' nb F B ∧ (a' = a ∨ ∃ v, a' = pushLit a 3 N v) := by
  have hN := hB'.rep.n1
  have hI := fun k x k' x' (h1 : a.litR k x) (h2 : a.litR k' x') q => h.inj hB hL h1 h2 q
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, g3, g4, g5, g6⟩
  · rcases hw with ⟨h1, rfl⟩ | ⟨i, i0, i1, rfl, h2⟩
    · exact ⟨2, n, a, putLit_old' hI ((h.nat _).mpr h1) (h.natV _ h1), .inl ⟨rfl, rfl, h1⟩, h, .inl rfl⟩
    · exact ⟨3, i, a, putLit_old' hI ((h.big _).mpr ⟨i0, i1⟩) (by rw [h.bigV _ i0 i1, h2]), .inr ⟨rfl, rfl, by omega⟩, h, .inl rfl⟩
  · have hN0 := hB.rep.n0
    have hU : Least (a.litR 3) N := ⟨hN0, fun c => by have := (h.big _).mp c; omega, fun y y0 y1 => (h.big _).mpr ⟨y0, y1⟩⟩
    have hno : ∀ k' x', a.litR k' x' → a.lit k' x' ≠ .natVal n := fun k' x' c1 c2 => by
      rcases h.num hB.rep.n1 c1 c2 with ⟨rfl, rfl, c3, -⟩ | ⟨rfl, -, c4⟩
      · omega
      · rcases c4 with ⟨c, -⟩ | ⟨i, i0, i1, -, c⟩
        · omega
        · exact g6 i i0 i1 c
    refine ⟨3, N, _, putLit_new hno hU, .inr ⟨rfl, ?_, by omega⟩, ?_, .inr ⟨_, rfl⟩⟩
    · rcases hw with ⟨c, -⟩ | ⟨i, i0, i1, hw, c⟩
      · omega
      · by_cases q : i = N
        · rw [hw, q]
        · rw [g3 i q] at c; exact absurd c (g6 i i0 (by omega))
    · have old : ∀ k' x', ¬ (k' = 3 ∧ x' = N) → (pushLit a 3 N (.natVal n)).lit k' x' = a.lit k' x' ∧ ((pushLit a 3 N (.natVal n)).litR k' x' ↔ a.litR k' x') := fun k' x' q =>
        ⟨ite_eq_right q, ⟨fun c => c.resolve_left q, .inr⟩⟩
      have new : (pushLit a 3 N (.natVal n)).lit 3 N = .natVal n := ite_eq_left ⟨rfl, rfl⟩
      constructor
      · exact fun x => (old 2 x (by omega)).2.trans (h.nat x)
      · exact fun x hx => (old 2 x (by omega)).1.trans (h.natV x hx)
      · intro x
        by_cases c : x = N
        · subst c; exact ⟨fun _ => by omega, fun _ => .inl ⟨rfl, rfl⟩⟩
        · rw [(old 3 x (by omega)).2, h.big]; omega
      · intro x x0 x1
        by_cases c : x = N
        · subst c; rw [new, g4]
        · rw [(old 3 x (by omega)).1, g3 x c]; exact h.bigV x x0 (by omega)
      · exact fun x => (old 4 x (by omega)).2.trans (h.str x)
      · exact fun x h1 h2 h3 => by rw [(old 4 x (by omega)).1]; exact h.strV x h1 h2 h3
      · exact fun x => (old 5 x (by omega)).2.trans (h.byt x)
      · exact fun x h1 h2 h3 => by rw [(old 5 x (by omega)).1]; exact h.bytV x h1 h2 h3
      · intro k' x' c
        rcases c with ⟨rfl, -⟩ | c
        · exact .inr (.inl rfl)
        · exact h.oth k' x' c

/-- The level store does not see a new literal. -/
theorem Reps.push (h : Reps C m a) (k x : Nat) (v : Literal) : Reps C m (pushLit a k x v) := by
  obtain ⟨h1, ⟨r, P, p1, p2, h2, h3⟩, h4, h5, h6⟩ := h
  obtain ⟨r', f, r0, q1, q2⟩ := h1.ex
  exact ⟨⟨h1.cnt, h1.pos, h1.cap, h1.zero, h1.name, r', f, r0, fun j hj => ⟨(q1 j hj).w0, (q1 j hj).w4, (q1 j hj).w8, (q1 j hj).f4, (q1 j hj).fp, (q1 j hj).fz⟩, q2⟩,
    ⟨r, P, p1, p2, ⟨h2.cnt, h2.fil, h2.pos, h2.cap, h2.r0, fun j hj => ⟨(h2.rows j hj).1, (h2.rows j hj).2, (h2.rows j hj).3, (h2.rows j hj).4⟩, h2.den, h2.room, h2.ne, h2.dis, h2.inj, h2.tab⟩,
      ⟨h3.cnt, h3.pos, h3.cap, h3.id, h3.rows⟩⟩, h4, h5, h6⟩
end

/-! ### In the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem push_ext {a : Atoms} {k x : Nat} (v : Literal) (hu : ¬ a.litR k x) : a.Ext (pushLit a k x v) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, rfl, fun k' x' h => ⟨.inr h, ite_eq_right fun e => hu (by rw [← e.1, ← e.2]; exact h)⟩⟩

/-- **An operation on numbers is a step of the engine**: its answer is the literal `mkNat` gives. -/
theorem EPre.num (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    ∃ N off L keep, BigC C s.mem N off L keep ∧
      (∀ k x n, fs.atoms.litR k x → fs.atoms.lit k x = .natVal n → (k = 2 ∧ n = x ∧ x < 2 ^ 32 ∧ NRep N L (nw x) n) ∨ (k = 3 ∧ x < 2 ^ 24 ∧ NRep N L (4294967296 ||| nw x) n)) ∧
      ∀ n w s', NPost C N off L keep n s w s' → ∃ k x a' ty', litOps.mkNat fs.atoms n = .ok ((k, x), a') ∧ NumW w k x ∧
        EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' } := by
  have hr := h.rep
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := hr.2.2
  refine ⟨N, off, L, _, h1, fun k x n q1 q2 => h3.num h1.rep.n1 q1 q2, fun n w s' ⟨p1, p2, N', off', L', p3, p4, p5⟩ => ?_⟩
  obtain ⟨k, x, a', g1, g2, g3, g4⟩ := Grew.lit h3 h1 h2 p3 p4 p5
  have hx : fs.atoms.Ext a' := (litOps_ok.mkNat _ _ _ _ _ g1).1
  have o1 : ∀ q, LvA q → s'.mem q = s.mem q := fun q c => p2 q (fun d => LvA.nlt c (.inl (d.imp id .inr))) fun d => LvA.nlt c (.inr (.inl d))
  have o2 : ∀ q, BlOwn q → s'.mem q = s.mem q := fun q c => by
    have c : q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352) ∨ (68719483008 ≤ q.toNat ∧ q.toNat < 68719483072) ∨
        (176901062656 ≤ q.toNat ∧ q.toNat < 179048546304) := by
      rcases c with c | c | c | c
      · exact .inl c
      · exact .inr (.inl c)
      · have := ownL c; omega
      · omega
    exact p2 q (fun d => by have := bigOwn_range (d.imp id .inr); omega) fun d => by unfold SOwn at d; omega
  have hR' : Reps C s'.mem a' := by
    rcases g4 with rfl | ⟨v, rfl⟩
    · exact hr.1.frame hD o1
    · exact Reps.push (hr.1.frame hD o1) _ _ _
  obtain ⟨ty', q⟩ := h.atoms' hV p1 hx (a' := a') (hr.next hR' hx (fun q c => o1 q (.inr (.inl c.ls))) ⟨N', off', L', nb, P, F, B, e, p4, h2.frame hD.reg o2, g3⟩)
    fun q c => p2 q (fun d => c (.inr (.inl (d.imp id .inr)))) fun d => c (.inr (.inr (.inl d)))
  exact ⟨k, x, a', ty', g1, g2, q⟩
end
end ConPanqueque.Lift.Lit
