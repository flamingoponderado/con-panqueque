import ConPanqueque.Lift.Loop
import ConPanqueque.Lift.OA

/-!
# Lift kit: the probe loop of an open-addressing table

Every table function of the program (`tab_get`, `tab_put`, `intern`, …) is `while 1 { … }` over
the probe path of a key.  `probe_loop` runs that loop once and for all: from the home slot the
loop comes to the slot where `OA.probe` stops, and its outcome is the outcome of the body there.
The caller shows what the body does at an occupied slot with another key (`next`), and that the
body leaves the loop at the stop slot (`Exits`).
-/

namespace ConPanqueque.Lift
open ConPanqueque.Lift.Model

variable {σ : Type}

/-- The outcome ends a loop and the statement after it is not reached. -/
def Exits : Out σ SR → Prop
  | .ret (.retv _) _ => True
  | .ret _ _ => False
  | _ => True

theorem popS_exits {f : List W → List W} {m : PM σ SR} {s : St σ} (h : Exits (m s)) :
    PM.popS f m s = m s := by
  unfold PM.popS
  generalize m s = o at h
  rcases o with ⟨(_ | _ | _ | _), _⟩ | _ | _ | _ | _
  all_goals first | rfl | exact h.elim

theorem seqS_exits {k : List W → PM σ SR} {m : PM σ SR} {s : St σ} (h : Exits (m s)) :
    PM.seqS m k s = m s := by
  unfold PM.seqS
  generalize m s = o at h
  rcases o with ⟨(_ | _ | _ | _), _⟩ | _ | _ | _ | _
  all_goals first | rfl | exact h.elim

/-- A statement that exits, inside a scope and before another statement. -/
theorem popS_seqS_exits {f : List W → List W} {k : List W → PM σ SR} {m : PM σ SR} {s : St σ}
    {o : Out σ SR} (h : m s = o) (hx : Exits o) : PM.popS f (PM.seqS m k) s = o := by
  subst h
  rw [popS_exits (by rw [seqS_exits hx]; exact hx), seqS_exits hx]

/-- A tail call leaves every loop around it. -/
theorem exits_tail (m : PM σ W) (s : St σ) :
    Exits (PM.call m (fun w => PM.pure (.retv w)) PM.throw s) := by
  unfold PM.call
  split
  · trivial
  · cases m s.dec <;> trivial

theorem retS_congr {m m' : PM σ SR} {s s' : St σ} (h : m s = m' s') :
    PM.retS m s = PM.retS m' s' := by unfold PM.retS; rw [h]

/-- The body's result where it ends in a tail call. -/
theorem retS_tail {b : PM σ SR} {m : PM σ W} {s s' : St σ}
    (h : b s = PM.call m (fun w => PM.pure (.retv w)) PM.throw s') :
    PM.retS b s = PM.call m PM.pure PM.throw s' := by
  unfold PM.retS
  rw [h]
  unfold PM.call
  by_cases hc : s'.clock = 0
  · simp only [hc, ite_true]
  · simp only [hc, ite_false]
    cases m s'.dec <;> rfl

theorem mod_succ (n m : Nat) (hn : 0 < n) :
    (m + 1) % n = if m % n + 1 = n then 0 else m % n + 1 := by
  have h1 : (m + 1) % n = (m % n + 1) % n := by
    rw [Nat.add_mod m 1 n]
    by_cases h1 : n = 1
    · subst h1; simp [Nat.mod_one]
    · rw [Nat.mod_eq_of_lt (a := 1) (by omega)]
  rw [h1]
  have := Nat.mod_lt m hn
  split
  · rename_i h2; rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem at_succ (n h e : Nat) (hn : 0 < n) :
    OA.at_ n h (e + 1) = if OA.at_ n h e + 1 = n then 0 else OA.at_ n h e + 1 :=
  mod_succ n (h + e) hn

/-- The probe from the home slot always ends. -/
theorem probe_ends {ι κ : Type} [DecidableEq κ] {key : ι → κ} {home : κ → Nat}
    {slots : List (Option ι)} (hI : OA.Inv key home slots) (k : κ) :
    ∃ j r, OA.probe key slots (home k) k slots.length 0 = some (j, r) := by
  by_cases h : ∃ (j : Nat) (x : ι), slots[j]? = some (some x) ∧ key x = k
  · obtain ⟨j, x, hx, rfl⟩ := h; exact ⟨j, some x, OA.probe_hit hI hx⟩
  · obtain ⟨e, -, hp, -, -⟩ := OA.probe_miss hI (k := k) (fun j x hx hk => h ⟨j, x, hx, hk⟩)
    exact ⟨_, none, hp⟩

theorem loopStep_of_exits {I : List W → St σ → Prop} {Q : Out σ SR → Prop} {c : Nat}
    {o : Out σ SR} (h : Exits o) (hq : Q o) : LoopStep I Q c o := by
  rcases o with ⟨(_ | _ | _ | _), _⟩ | _ | _ | _ | _
  all_goals first | exact hq | exact h.elim

/-- **The probe loop.**  `loc i` are the locals with the cursor at slot `i`. -/
theorem probe_loop {ι κ : Type} [DecidableEq κ] {key : ι → κ} {home : κ → Nat}
    {slots : List (Option ι)} (hI : OA.Inv key home slots) (k : κ) {body : List W → PM σ SR}
    (loc : Nat → List W) (s : St σ) (hc : slots.length ≤ s.clock)
    (next : ∀ (i : Nat) (x : ι) (c : Nat), slots[i]? = some (some x) → key x ≠ k →
      body (loc i) { s with clock := c } =
        .ret (.norm (loc (if i + 1 = slots.length then 0 else i + 1))) { s with clock := c })
    (stop : ∀ (i : Nat) (r : Option ι) (c : Nat), slots[i]? = some r →
      (∀ x, r = some x → key x = k) → Exits (body (loc i) { s with clock := c })) :
    ∃ c j r, 0 < c ∧ c ≤ slots.length ∧
      OA.probe key slots (home k) k slots.length 0 = some (j, r) ∧
      slots[j]? = some r ∧ (∀ x, r = some x → key x = k) ∧
      PM.while (fun _ _ => some 1) body (loc (home k)) s =
        body (loc j) { s with clock := s.clock - c } := by
  have hpos := hI.pos
  obtain ⟨j, r, hp⟩ := probe_ends hI k
  obtain ⟨hj, hr⟩ := OA.probe_sound _ _ hp
  suffices H : ∃ c, 0 < c ∧ c ≤ slots.length ∧
      PM.while (fun _ _ => some 1) body (loc (home k)) s =
        body (loc j) { s with clock := s.clock - c } by
    obtain ⟨c, h1, h2, h3⟩ := H; exact ⟨c, j, r, h1, h2, hp, hj, hr, h3⟩
  refine while_rule
    (fun vs s' => ∃ e, vs = loc (OA.at_ slots.length (home k) e) ∧
      s' = { s with clock := s.clock - e } ∧
      OA.probe key slots (home k) k (slots.length - e) e = some (j, r))
    (fun o => ∃ c, 0 < c ∧ c ≤ slots.length ∧ o = body (loc j) { s with clock := s.clock - c })
    ?_ _ _ ?_
  · rintro vs s' ⟨e, rfl, rfl, hpe⟩
    refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
    obtain ⟨f, hf⟩ : ∃ f, slots.length - e = f + 1 := by
      cases h : slots.length - e with
      | zero => rw [h, OA.probe] at hpe; cases hpe
      | succ f => exact ⟨f, rfl⟩
    rw [hf, OA.probe] at hpe
    refine ⟨by show s.clock - e ≠ 0; omega, ?_⟩
    obtain ⟨o, ho⟩ := OA.get_in (OA.at_lt (n := slots.length) (home k) e hpos)
    rw [ho] at hpe
    have hs : St.dec { s with clock := s.clock - e } = { s with clock := s.clock - (e + 1) } := rfl
    rw [hs]
    have hstop : OA.at_ slots.length (home k) e = j →
        Exits (body (loc (OA.at_ slots.length (home k) e)) { s with clock := s.clock - (e + 1) }) :=
      fun h => stop _ r _ (h ▸ hj) hr
    cases o with
    | none =>
      have h := (Prod.mk.inj (Option.some.inj hpe)).1
      exact loopStep_of_exits (hstop h) ⟨e + 1, by omega, by omega, by rw [h]⟩
    | some x =>
      by_cases hk : key x = k
      · simp only [hk, ite_true] at hpe
        have h := (Prod.mk.inj (Option.some.inj hpe)).1
        exact loopStep_of_exits (hstop h) ⟨e + 1, by omega, by omega, by rw [h]⟩
      · simp only [hk, ite_false] at hpe
        rw [next _ x _ ho hk]
        refine ⟨by show s.clock - (e + 1) < s.clock - e; omega, e + 1, ?_, rfl, ?_⟩
        · rw [at_succ _ _ _ hpos]
        · rw [show slots.length - (e + 1) = f by omega]; exact hpe
  · refine ⟨0, ?_, rfl, hp⟩
    rw [OA.at_, Nat.add_zero, Nat.mod_eq_of_lt (hI.home_lt k)]

end ConPanqueque.Lift
