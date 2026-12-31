import ConPanqueque.NM.EvalTotal

/-!
# NM/EvalVd: the depth of an evaluated node is at most the depth of its frame

`eval` builds its value from the slots of the frame (trimmed, which only removes slots), so
`(eval e fr).vd ≤ vds fr.slots` (`eval_vd`).  The flat layer needs it where the prototype's
`fresh(vd(f), d)` takes the level `max(vd(f), vd(d))` and L1's `fresh (vds slots) dom` the
frame's depth: the two agree because the domain is evaluated under the frame.
-/

namespace NM
open ConLeche

theorem vds_le {d : Nat} : ∀ {l : List Val}, (∀ x ∈ l, x.vd ≤ d) → vds l ≤ d
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    rw [vds]
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self, vds_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem vd_mem_le : ∀ {l : List Val} {x : Val}, x ∈ l → x.vd ≤ vds l
  | _ :: _, _, h => by
    rw [vds]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (vd_mem_le h) (Nat.le_max_right _ _)

theorem vds_trimGo_le (m : Mask) (k : Nat) (env : List Val) : vds (trimGo m k env) ≤ vds env :=
  vds_le fun x hx => by
    rcases trimGo_mem hx with h | rfl
    · exact vd_mem_le h
    · simp [Val.vd]

theorem vds_trimFor_le (e : Expr) (fr : Frame) : vds (trimFor e fr).slots ≤ vds fr.slots :=
  vds_trimGo_le _ _ _

theorem vds_append_le {d : Nat} {a b : List Val} (ha : vds a ≤ d) (hb : vds b ≤ d) :
    vds (a ++ b) ≤ d :=
  vds_le fun _x hx => (List.mem_append.mp hx).elim (fun h => Nat.le_trans (vd_mem_le h) ha)
    fun h => Nat.le_trans (vd_mem_le h) hb

theorem vd_mkApp_le {d : Nat} {f : Val} {more : List Val} (hf : f.vd ≤ d) (hm : vds more ≤ d) :
    (mkApp f more).vd ≤ d := by
  unfold mkApp
  cases more with
  | nil => exact hf
  | cons x xs =>
    cases f with
    | app h args =>
      rw [Val.vd] at hf
      dsimp only
      rw [Val.vd]
      exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) hf,
        vds_append_le (Nat.le_trans (Nat.le_max_right _ _) hf) hm⟩
    | _ => dsimp only; rw [Val.vd]; exact Nat.max_le.mpr ⟨hf, hm⟩

/-- **The value of a node is no deeper than the frame** (`eval`, and the head and arguments of
`evalSp`). -/
theorem eval_evalSp_vd : ∀ (e : Expr) (fr : Frame),
    (∀ v, eval e fr = some v → v.vd ≤ vds fr.slots) ∧
      (∀ h args, evalSp e fr = some (h, args) → h.vd ≤ vds fr.slots ∧ vds args ≤ vds fr.slots) := by
  intro e
  induction e with
  | bvar i =>
    intro fr
    have hl : ∀ v, fr.lookup i = some v → v.vd ≤ vds fr.slots := fun v hv =>
      vd_mem_le (List.mem_of_getElem? (Frame.lookup_some hv).1)
    refine ⟨fun v h => hl v (by rw [eval] at h; exact h), fun h args hs => ?_⟩
    rw [evalSp] at hs
    cases hv : fr.lookup i with
    | none => rw [hv] at hs; exact nomatch hs
    | some v =>
      rw [hv] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨hl v hv, Nat.zero_le _⟩
  | fvar _ _ =>
    intro fr
    exact ⟨fun v h => (by rw [eval] at h; exact nomatch h), fun h args hs => (by
      rw [evalSp] at hs; exact nomatch hs)⟩
  | sort u =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h; obtain rfl := Option.some.inj h; simp [Val.vd]
  | const c us =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; simp [Val.vd]
    · rw [evalSp] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨by simp [Val.vd], Nat.zero_le _⟩
  | lit l =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h; obtain rfl := Option.some.inj h; simp [Val.vd]
  | lam ty b _ _ =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h; obtain rfl := Option.some.inj h; rw [Val.vd]; exact vds_trimFor_le _ _
  | forallE ty b _ _ =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h; obtain rfl := Option.some.inj h; rw [Val.vd]; exact vds_trimFor_le _ _
  | letE ty v b _ _ _ =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h; obtain rfl := Option.some.inj h; rw [Val.vd]; exact vds_trimFor_le _ _
  | proj s i e ih =>
    intro fr
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval] at h
      cases hw : eval e fr with
      | none => rw [hw] at h; exact nomatch h
      | some w =>
        rw [hw] at h; obtain rfl := Option.some.inj h; rw [Val.vd]; exact (ih fr).1 w hw
    · rw [evalSp] at hs
      cases hw : eval e fr with
      | none => rw [hw] at hs; exact nomatch hs
      | some w =>
        rw [hw] at hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        exact ⟨by rw [Val.vd]; exact (ih fr).1 w hw, Nat.zero_le _⟩
  | app f a ihf iha =>
    intro fr
    have sp : ∀ (fr : Frame) h args, evalSp (.app f a) fr = some (h, args) →
        h.vd ≤ vds fr.slots ∧ vds args ≤ vds fr.slots := by
      intro fr h args hs
      rw [evalSp] at hs
      cases hp : evalSp f fr with
      | none => rw [hp] at hs; exact nomatch hs
      | some p =>
        obtain ⟨h0, as⟩ := p
        cases hv : eval a fr with
        | none => rw [hp, hv] at hs; exact nomatch hs
        | some v =>
          rw [hp, hv] at hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          obtain ⟨h1, h2⟩ := (ihf fr).2 h0 as hp
          exact ⟨h1, vds_append_le h2 (by
            rw [vds, vds]; exact Nat.max_le.mpr ⟨(iha fr).1 v hv, Nat.zero_le _⟩)⟩
    refine ⟨fun v h => ?_, sp fr⟩
    rw [eval] at h
    dsimp only at h
    have hle := vds_trimFor_le (.app f a) fr
    split at h
    · cases hp : evalSp f (trimFor (.app f a) fr) with
      | none => rw [hp] at h; exact nomatch h
      | some p =>
        obtain ⟨h0, as⟩ := p
        cases hv : eval a (trimFor (.app f a) fr) with
        | none => rw [hp, hv] at h; exact nomatch h
        | some w =>
          rw [hp, hv] at h
          obtain rfl := Option.some.inj h
          obtain ⟨h1, h2⟩ := (ihf _).2 h0 as hp
          exact Nat.le_trans (vd_mkApp_le h1 (vds_append_le h2 (by
            rw [vds, vds]; exact Nat.max_le.mpr ⟨(iha _).1 w hv, Nat.zero_le _⟩))) hle
    · obtain rfl := Option.some.inj h; rw [Val.vd]; exact hle

theorem eval_vd {e : Expr} {fr : Frame} {v : Val} (h : eval e fr = some v) :
    v.vd ≤ vds fr.slots := (eval_evalSp_vd e fr).1 v h

end NM

#print axioms NM.eval_vd
