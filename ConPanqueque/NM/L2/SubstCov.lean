import ConPanqueque.NM.L2.Cov

/-!
# NM/L2/SubstCov: `substm` keeps coverage

`substm` re-interns the frame of a closure or thunk row with its slots substituted.  Coverage
of a node by a frame depends only on which slots hold a value, and a substituted value is a
value (`substVs_nd`), so the new row is covered (`Covers.substVss`): `substm_rcov`.
-/

namespace NM.L2
open ConLeche

/-- Substitution of values for variables maps a value to a value (never to `dummy`). -/
theorem substVs_nd {σ : List (Nat × Val)} (hσ : ∀ p ∈ σ, p.2.isDummy = false) :
    ∀ v : Val, v.WF → v.isDummy = false → (substVs σ v).isDummy = false
  | .dummy, _, h => nomatch h
  | .sort _, _, _ => by rw [substVs]; rfl
  | .lit _, _, _ => by rw [substVs]; rfl
  | .const _ _, _, _ => by rw [substVs]; rfl
  | .var l ty, _, _ => by
    rw [substVs]
    cases h : look σ l with
    | none => rfl
    | some a => exact hσ _ (look_mem h)
  | .lam .., _, _ => by rw [substVs]; rfl
  | .pi .., _, _ => by rw [substVs]; rfl
  | .app h args, hw, _ => by
    rw [Val.WF] at hw
    rw [substVs]
    exact isDummy_mkApp (substVs_nd hσ h hw.1.1 hw.2.1)
  | .proj .., _, _ => by rw [substVs]; rfl
  | .thunk .., _, _ => by rw [substVs]; rfl

theorem absσ_nd {s : State} (hwf : s.WF) {σ : List (Nat × Nat)} (hσ : SigOK s σ) :
    ∀ p ∈ absσ s σ, p.2.isDummy = false := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hwf.absV_ne_dummy (hσ q hq).1 (hσ q hq).2

theorem mkApp2_atoms {s s' : State} {f v : Nat} {more : List Nat}
    (h : mkApp2 f more s = .ok (v, s')) : s'.atoms = s.atoms := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · split at h
      · exact internV_atoms h
      · exact nomatch h
    · split at h
      · exact internV_atoms h
      · exact nomatch h
    · exact nomatch h

/-- The claims of the two functions at one fuel. -/
def GoCov (σ : List (Nat × Nat)) (lmin k : Nat) : Prop :=
  ∀ (v : Nat) (mm mm' : Memo) (s s' : State) (r : Nat), s.WF → SigOK s σ →
    (0 < v ∧ v < s.vals.size) → MemoOK s σ mm → RCov s →
    substGo σ lmin k v mm s = .ok ((r, mm'), s') → RCov s' ∧ s'.atoms = s.atoms

def GosCov (σ : List (Nat × Nat)) (lmin k : Nat) : Prop :=
  ∀ (xs rs : List Nat) (mm mm' : Memo) (s s' : State), s.WF → SigOK s σ →
    (∀ x ∈ xs, x < s.vals.size) → MemoOK s σ mm → RCov s →
    substGos σ lmin k xs mm s = .ok ((rs, mm'), s') → RCov s' ∧ s'.atoms = s.atoms

theorem gos_cov_step {σ : List (Nat × Nat)} {lmin k : Nat} (ihG : GoSim σ lmin k)
    (cG : GoCov σ lmin k) (cS : GosCov σ lmin k) : GosCov σ lmin (k + 1) := by
  intro xs rs mm mm' s s' hwf hσ hxs hmm hcov h
  cases xs with
  | nil =>
    rw [substGos] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov, rfl⟩
  | cons x xs =>
    rw [substGos] at h
    have hxs' : ∀ y ∈ xs, y < s.vals.size := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    split at h
    · obtain ⟨⟨⟨ys, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact cS xs ys mm m1 s s1 hwf hσ hxs' hmm hcov h1
    · rename_i hx0
      obtain ⟨⟨⟨y, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨⟨⟨ys, m2⟩, s2⟩, h2, h⟩ := ebind_ok.mp h
      have hx : 0 < x ∧ x < s.vals.size := ⟨Nat.pos_of_ne_zero hx0, hxs x List.mem_cons_self⟩
      obtain ⟨hle1, hwf1, -, -, hm1, -⟩ := ihG x mm m1 s s1 y hwf hσ hx hmm h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨hc1, ha1⟩ := cG x mm m1 s s1 y hwf hσ hx hmm hcov h1
      obtain ⟨hc2, ha2⟩ := cS xs ys m1 m2 s1 s2 hwf1 (hσ.mono hle1)
        (fun z hz => hle1.vlt (hxs' z hz)) hm1 hc1 h2
      exact ⟨hc2, ha2.trans ha1⟩

/-- The re-interned frame of a substituted closure covers the closure's node. -/
theorem clo_cov {σ : List (Nat × Nat)} {lmin k : Nat} (ihS : GosSim σ lmin k)
    (cS : GosCov σ lmin k) {s s1 s2 : State} {v n f f2 : Nat} {fr : FRec} {xs : List Nat}
    {mm m1 : Memo} (hwf : s.WF) (hσ : SigOK s σ) (hv : v < s.vals.size) (hn : n < s.nodes.size)
    (hfr : s.frames[f]? = some fr) (hx : ∀ x ∈ fr.slots, x < v) (hmm : MemoOK s σ mm)
    (hcov : RCov s) (hcf : CovF s n f)
    (h1 : substGos σ lmin k fr.slots mm s = .ok ((xs, m1), s1))
    (h2 : internF ⟨fr.inst, xs⟩ s1 = .ok (f2, s2)) :
    s2.WF ∧ RCov s2 ∧ s2.atoms = s.atoms ∧ ∀ s3, s2.Le s3 → CovF s3 n f2 := by
  have hxs : ∀ x ∈ fr.slots, x < s.vals.size := fun x hm => Nat.lt_trans (hx x hm) hv
  obtain ⟨hle1, hwf1, -, hlt, hpos, -, -⟩ := ihS fr.slots xs mm m1 s s1 hwf hσ hxs hmm h1
  obtain ⟨hcov1, hat1⟩ := cS fr.slots xs mm m1 s s1 hwf hσ hxs hmm hcov h1
  obtain ⟨hle2, hwf2, hf2, -, -, hvals⟩ := internF_spec hwf1 (fr := ⟨fr.inst, xs⟩)
    (Nat.lt_of_lt_of_le (hwf.frames f fr hfr).1 hle1.atoms.nin) hlt
    (hpos.2.2 (hwf.fcanon f fr hfr)) h2
  obtain ⟨-, -, -, -, -, -, hsl⟩ := clo_frame ihS hwf hσ hv hfr hx hmm h1 h2
  refine ⟨hwf2, hcov1.plain hwf1 hle2 (Plain.of_vals hvals), (internF_atoms h2).trans hat1,
    fun s3 hle3 => ?_⟩
  refine CovF.mono hwf2 hle3 ((hle1.trans hle2).nlt hn) hf2 ?_
  show Covers (absN s2.atoms s2.nodes n) (absF s2 f2).slots
  rw [absN_le hwf (hle1.trans hle2) hn]
  have hsl' : (absF s2 f2).slots = substVss (absσ s σ) (fr.slots.map (absV s)) := hsl
  rw [hsl']
  have hcf' : Covers (absN s.atoms s.nodes n) (fr.slots.map (absV s)) := by
    have h0 : Covers _ (absF s f).slots := hcf
    rw [absF_of hfr] at h0
    exact h0
  refine hcf'.substVss fun x hx' hd => substVs_nd (absσ_nd hwf hσ) x ?_ hd
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx'
  exact hcov.wf hwf y

theorem go_cov_step {σ : List (Nat × Nat)} {lmin k : Nat} (ihG : GoSim σ lmin k)
    (ihS : GosSim σ lmin k) (cG : GoCov σ lmin k) (cS : GosCov σ lmin k) :
    GoCov σ lmin (k + 1) := by
  intro v mm mm' s s' r hwf hσ hv hmm hcov h
  rw [substGo] at h
  dsimp only at h
  have same : ∀ {x : Nat} {mm' : Memo} {s' : State} {r : Nat},
      (Except.ok ((x, mm), s) : Except Err ((Nat × Memo) × State)) = .ok ((r, mm'), s') →
      RCov s' ∧ s'.atoms = s.atoms := by
    intro x mm' s' r h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov, rfl⟩
  split at h
  · exact same h
  obtain ⟨r0, hr⟩ := get_of_lt hv.2
  have hok := hwf.rows v r0 hr
  have hrc := hcov v r0 hr
  cases r0 with
  | none => simp only [hr] at h; exact same h
  | sort l => simp only [hr] at h; exact same h
  | lit kd x => simp only [hr] at h; exact same h
  | const c ls => simp only [hr] at h; exact same h
  | var l ty => simp only [hr] at h; exact same h
  | app hd args =>
    simp only [hr] at h
    split at h
    · exact same h
    obtain ⟨⟨⟨⟨-, hlt⟩, hargs⟩, -, -⟩, hh0⟩ := And.intro hok hok.1.1.1
    obtain ⟨⟨⟨f, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨⟨xs, m2⟩, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    have hhd : 0 < hd ∧ hd < s.vals.size := ⟨hh0, Nat.lt_trans hlt hv.2⟩
    obtain ⟨hle1, hwf1, -, hf, hm1, -⟩ := ihG hd mm m1 s s1 f hwf hσ hhd hmm h1
    have hxs : ∀ x ∈ args, x < s1.vals.size := fun x hx =>
      hle1.vlt (Nat.lt_trans (hargs x hx).2 hv.2)
    obtain ⟨hle2, hwf2, -, hxlt, hpos, -, -⟩ := ihS args xs m1 m2 s1 s2 hwf1 (hσ.mono hle1) hxs
      hm1 h2
    obtain ⟨hcov1, hat1⟩ := cG hd mm m1 s s1 f hwf hσ hhd hmm hcov h1
    obtain ⟨hcov2, hat2⟩ := cS args xs m1 m2 s1 s2 hwf1 (hσ.mono hle1) hxs hm1 hcov1 h2
    obtain ⟨hle3, -⟩ := mkApp2_spec hwf2 ⟨hf.1, hle2.vlt hf.2⟩
      (fun x hx => ⟨hpos.1 (fun y hy => (hargs y hy).1) x hx, hxlt x hx⟩) h3
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov2.plain hwf2 hle3 (mkApp2_plain h3), (mkApp2_atoms h3).trans (hat2.trans hat1)⟩
  | proj sn i x =>
    simp only [hr] at h
    split at h
    · exact same h
    obtain ⟨⟨⟨y, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s2⟩, h2, h⟩ := ebind_ok.mp h
    have hx : 0 < x ∧ x < s.vals.size := ⟨hok.1, Nat.lt_trans hok.2 hv.2⟩
    obtain ⟨-, hwf1, -⟩ := ihG x mm m1 s s1 y hwf hσ hx hmm h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hcov1, hat1⟩ := cG x mm m1 s s1 y hwf hσ hx hmm hcov h1
    exact ⟨hcov1.plain hwf1 (internV_le h2) (internV_plain rfl h2), (internV_atoms h2).trans hat1⟩
  | lam n f =>
    obtain ⟨e0, ty, b, fr, he0, hfr, hx, -, -⟩ := absRow_lam hwf hok (absV s)
    simp only [hr, hfr] at h
    split at h
    · exact same h
    obtain ⟨⟨⟨xs, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨f2, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hwf2, hcov2, hat2, hcf⟩ := clo_cov ihS cS hwf hσ hv.2 (lt_of_get he0) hfr hx hmm hcov hrc
      h1 h2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov2.internV (r := .lam n f2) hwf2 (hcf _ (internV_le h3)) h3,
      (internV_atoms h3).trans hat2⟩
  | pi n f =>
    obtain ⟨e0, ty, b, fr, he0, hfr, hx, -, -⟩ := absRow_pi hwf hok (absV s)
    simp only [hr, hfr] at h
    split at h
    · exact same h
    obtain ⟨⟨⟨xs, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨f2, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hwf2, hcov2, hat2, hcf⟩ := clo_cov ihS cS hwf hσ hv.2 (lt_of_get he0) hfr hx hmm hcov hrc
      h1 h2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov2.internV (r := .pi n f2) hwf2 (hcf _ (internV_le h3)) h3,
      (internV_atoms h3).trans hat2⟩
  | thunk n f =>
    obtain ⟨e0, fr, he0, hfr, hx, -⟩ := absRow_thunk hok (absV s)
    simp only [hr, hfr] at h
    split at h
    · exact same h
    obtain ⟨⟨⟨xs, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨f2, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hwf2, hcov2, hat2, hcf⟩ := clo_cov ihS cS hwf hσ hv.2 (lt_of_get he0) hfr hx hmm hcov hrc
      h1 h2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov2.internV (r := .thunk n f2) hwf2 (hcf _ (internV_le h3)) h3,
      (internV_atoms h3).trans hat2⟩

theorem go_gos_cov {σ : List (Nat × Nat)} {lmin : Nat} (hlmin : ∀ p ∈ σ, lmin ≤ p.1) :
    ∀ k, GoCov σ lmin k ∧ GosCov σ lmin k
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [substGo] at h,
      fun xs rs mm mm' s s' _ _ _ _ hcov h => by
        cases xs with
        | nil =>
          rw [substGos] at h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact ⟨hcov, rfl⟩
        | cons x xs => simp [substGos] at h⟩
  | k + 1 =>
    have ih := go_gos_cov hlmin k
    have sim := go_gos_sim hlmin k
    ⟨go_cov_step sim.1 sim.2 ih.1 ih.2, gos_cov_step sim.1 ih.1 ih.2⟩

/-- **`substm` keeps coverage** and the atom stores. -/
theorem substm_rcov {σ : List (Nat × Nat)} {k v r : Nat} {s s' : State} (hwf : s.WF)
    (hσ : SigOK s σ) (hv : 0 < v ∧ v < s.vals.size) (hcov : RCov s)
    (h : substm σ k v s = .ok (r, s')) : RCov s' ∧ s'.atoms = s.atoms := by
  unfold substm at h
  have hlmin := (foldl_min_le σ (2 ^ 32 - 1)).2
  dsimp only at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hcov, rfl⟩
  · split at h
    · rename_i r0 mm' s0 hgo
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact (go_gos_cov hlmin k).1 v [] mm' s _ r0 hwf hσ hv (fun _ hp => nomatch hp) hcov hgo
    · exact nomatch h

/-! ## Substitution in a frame (the frame of a λ-type) -/

/-- **`substm` at a λ-type** (a `V_LAMTY` row `(n, f)`: `substm_go` re-interns the frame with
its slots substituted and keeps the node): the frame. -/
def substFr (σ : List (Nat × Nat)) (k f : Nat) : M Nat := fun s =>
  match s.frames[f]? with
  | none => .error .internal
  | some fr =>
    match substGos σ (σ.foldl (fun m p => min m p.1) (2 ^ 32 - 1)) k fr.slots [] s with
    | .ok ((xs, _), s1) => internF ⟨fr.inst, xs⟩ s1
    | .error e => .error e

/-- The substituted frame denotes `substVss` of the slots under the same instance, and covers
every node the frame covered. -/
theorem substFr_spec {σ : List (Nat × Nat)} {k f f2 : Nat} {s s2 : State} (hwf : s.WF)
    (hσ : SigOK s σ) (hcov : RCov s) (hf : f < s.frames.size)
    (h : substFr σ k f s = .ok (f2, s2)) :
    s.Le s2 ∧ s2.WF ∧ s2.c = s.c ∧ s2.atoms = s.atoms ∧ RCov s2 ∧ f2 < s2.frames.size ∧
      absF s2 f2 = ⟨(absF s f).inst, substVss (absσ s σ) (absF s f).slots⟩ ∧
      ∀ n, n < s.nodes.size → CovF s n f → CovF s2 n f2 := by
  obtain ⟨fr, hfr⟩ := get_of_lt hf
  unfold substFr at h
  rw [hfr] at h
  dsimp only at h
  have hlmin := (foldl_min_le σ (2 ^ 32 - 1)).2
  split at h
  case h_2 => exact nomatch h
  rename_i xs m1 s1 h1
  have hxs : ∀ x ∈ fr.slots, x < s.vals.size := (hwf.frames f fr hfr).2
  obtain ⟨hle1, hwf1, hc1, hlt, hpos, -, habs⟩ := (go_gos_sim hlmin k).2 fr.slots xs [] m1 s s1 hwf
    hσ hxs (fun _ hp => nomatch hp) h1
  obtain ⟨hcov1, hat1⟩ := (go_gos_cov hlmin k).2 fr.slots xs [] m1 s s1 hwf hσ hxs
    (fun _ hp => nomatch hp) hcov h1
  obtain ⟨hle2, hwf2, hf2, hat, -, hvals⟩ := internF_spec hwf1 (fr := ⟨fr.inst, xs⟩)
    (Nat.lt_of_lt_of_le (hwf.frames f fr hfr).1 hle1.atoms.nin) hlt
    (hpos.2.2 (hwf.fcanon f fr hfr)) h
  have hF : absF s2 f2 = ⟨(absF s f).inst, substVss (absσ s σ) (absF s f).slots⟩ := by
    rw [absF_of hf2, absF_of hfr, substVss_eq_map, ← habs, hat]
    show Frame.mk _ _ = Frame.mk _ _
    rw [hle1.atoms.inst _ (hwf.frames f fr hfr).1,
      List.map_congr_left fun x hm => absV_le' hwf1 hle2 (hlt x hm)]
  refine ⟨hle1.trans hle2, hwf2, by rw [internF_c h, hc1], hat.trans hat1,
    hcov1.plain hwf1 hle2 (Plain.of_vals hvals), lt_of_get hf2, hF, fun n hn hcf => ?_⟩
  show Covers (absN s2.atoms s2.nodes n) (absF s2 f2).slots
  rw [absN_le hwf (hle1.trans hle2) hn, hF]
  refine Covers.substVss hcf fun x hx' hd => substVs_nd (absσ_nd hwf hσ) x ?_ hd
  exact WFs_iff.mp (hcov.slots hwf f) x hx'

end NM.L2

#print axioms NM.L2.substm_rcov
#print axioms NM.L2.substFr_spec
