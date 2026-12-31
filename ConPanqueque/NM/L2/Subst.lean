import ConPanqueque.NM.L2.Inj
import ConPanqueque.NM.L2.Eval
import ConPanqueque.NM.SubstVs

/-!
# NM/L2/Subst: `vd` on ids, and simultaneous substitution on the flat stores

* `vdOf s v`: the depth of a value id, defined as L1's `Val.vd` of the abstraction.  The Pancake
  row holds it in a column computed at interning from the columns of the children; `vdOf_row`
  is that recurrence (the packing layer proves "column = `vdOf`" from it).
* `subst_fix`: **a value below every level of the substitution is unchanged** (the `vd`
  shortcut of `substm`; PROOF-ARCH §17.1 names this fact, L1 does not state it).  It needs the
  spines to be canonical, which is a property of the store (`RowOK`), not of L1 values.
* `substGo`, `substGos`, `substm`: `substm_go`/`substm` of `13_tc.pk`, with the per-call memo
  (`T_SUB` under a fresh generation) as an explicit association list.
* `substm_sim`: the result denotes L1's `substVs` of the abstractions; the stores grow, the
  tables of `eval` are untouched.
-/

namespace NM.L2
open ConLeche

/-! ## `vd` -/

/-- **The depth of a value id.** -/
def vdOf (s : State) (v : Nat) : Nat := (absV s v).vd

/-- The depth of a frame id: the depth of its slots. -/
def fvdOf (s : State) (f : Nat) : Nat := vds (absF s f).slots

theorem vd_le_vds : ∀ {l : List Val} {x : Val}, x ∈ l → x.vd ≤ vds l
  | _ :: _, _, h => by
    rw [vds]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (vd_le_vds h) (Nat.le_max_right _ _)

theorem vds_map_le {g : Nat → Val} {d : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, (g x).vd ≤ d) →
    vds (l.map g) ≤ d
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    rw [List.map_cons, vds]
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self,
      vds_map_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **The recurrence of the `vd` column**: the depth of a row from the depths of what it
refers to. -/
theorem vdOf_row {s : State} (hwf : s.WF) {v : Nat} {r : VRec} (h : s.vals[v]? = some r) :
    vdOf s v =
      match r with
      | .var l _ => l + 1
      | .lam _ f => fvdOf s f
      | .pi _ f => fvdOf s f
      | .thunk _ f => fvdOf s f
      | .app hd args => max (vdOf s hd) (vds (args.map (absV s)))
      | .proj _ _ x => vdOf s x
      | _ => 0 := by
  have hok := hwf.rows v r h
  unfold vdOf
  rw [hwf.absV_eq h]
  cases r with
  | lam n f =>
    obtain ⟨_, _, _, fr, -, hf, -, -, hA⟩ := absRow_lam hwf hok (absV s)
    rw [hA, Val.vd]; simp only [fvdOf, absF_of hf]
  | pi n f =>
    obtain ⟨_, _, _, fr, -, hf, -, -, hA⟩ := absRow_pi hwf hok (absV s)
    rw [hA, Val.vd]; simp only [fvdOf, absF_of hf]
  | thunk n f =>
    obtain ⟨_, fr, -, hf, -, hA⟩ := absRow_thunk hok (absV s)
    rw [hA, Val.vd]; simp only [fvdOf, absF_of hf]
  | _ => simp only [absRow, Val.vd]

/-! ## The `vd` shortcut -/

theorem look_none_of_lt {α : Type} {l : Nat} : ∀ {σ : List (Nat × α)}, (∀ p ∈ σ, l < p.1) →
    look σ l = none
  | [], _ => rfl
  | (k, a) :: r, h => by
    have := h (k, a) List.mem_cons_self
    have hne : ¬ l = k := by show ¬ l = k; omega
    simp only [look, hne, ↓reduceIte]
    exact look_none_of_lt fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- **A value whose depth is at most every level of `τ` is not changed by `substVs τ`.** -/
theorem subst_fix {s : State} (hwf : s.WF) {τ : List (Nat × Val)} {lmin : Nat}
    (hτ : ∀ p ∈ τ, lmin ≤ p.1) :
    ∀ v, v < s.vals.size → (absV s v).vd ≤ lmin → substVs τ (absV s v) = absV s v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro hv hvd
    obtain ⟨r, hr⟩ := get_of_lt hv
    have hok := hwf.rows v r hr
    rw [hwf.absV_eq hr] at hvd ⊢
    have slots : ∀ (xs : List Nat), (∀ x ∈ xs, x < v) → vds (xs.map (absV s)) ≤ lmin →
        substVss τ (xs.map (absV s)) = xs.map (absV s) := by
      intro xs hx hd
      rw [substVss_eq_map, List.map_map]
      refine List.map_congr_left fun x hm => ?_
      exact ih x (hx x hm) (Nat.lt_trans (hx x hm) hv)
        (Nat.le_trans (vd_le_vds (List.mem_map_of_mem hm)) hd)
    cases r with
    | var l ty =>
      simp only [absRow, Val.vd] at hvd ⊢
      rw [substVs, look_none_of_lt fun p hp => by have := hτ p hp; omega]
      rfl
    | lam n f =>
      obtain ⟨_, _, _, fr, -, hf, hx, -, hA⟩ := absRow_lam hwf hok (absV s)
      rw [hA] at hvd ⊢
      rw [Val.vd] at hvd
      rw [substVs, slots fr.slots hx hvd]
    | pi n f =>
      obtain ⟨_, _, _, fr, -, hf, hx, -, hA⟩ := absRow_pi hwf hok (absV s)
      rw [hA] at hvd ⊢
      rw [Val.vd] at hvd
      rw [substVs, slots fr.slots hx hvd]
    | thunk n f =>
      obtain ⟨_, fr, -, hf, hx, hA⟩ := absRow_thunk hok (absV s)
      rw [hA] at hvd ⊢
      rw [Val.vd] at hvd
      rw [substVs, slots fr.slots hx hvd]
    | app hd args =>
      obtain ⟨⟨⟨-, hlt⟩, hargs⟩, hne, rh, hrh, hna⟩ := hok
      simp only [absRow, Val.vd] at hvd ⊢
      rw [substVs, ih hd hlt (Nat.lt_trans hlt hv) (Nat.le_trans (Nat.le_max_left _ _) hvd),
        slots args (fun x hx => (hargs x hx).2) (Nat.le_trans (Nat.le_max_right _ _) hvd)]
      have hnapp : ∀ H A, absV s hd ≠ .app H A := by
        rw [hwf.absV_eq hrh]
        exact absRow_not_app fun h' a' hh => by rw [hh] at hna; exact nomatch hna
      cases args with
      | nil => exact absurd rfl hne
      | cons a as => exact mkApp_of_not_app hnapp _ _
    | proj sn i x =>
      simp only [absRow, Val.vd] at hvd ⊢
      rw [substVs, ih x hok.2 (Nat.lt_trans hok.2 hv) hvd]
    | _ => simp only [absRow, substVs]

/-! ## `substm` -/

/-- The per-call memo (`T_SUB` at the current generation): value ↦ substituted value. -/
abbrev Memo := List (Nat × Nat)

mutual
/-- **`substm_go`**: the pairs `σ` (level, value id), `lmin` at most every level of `σ`. -/
def substGo (σ : List (Nat × Nat)) (lmin : Nat) : Nat → Nat → Memo → M (Nat × Memo)
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, v, mm => fun s =>
    if vdOf s v ≤ lmin then .ok ((v, mm), s)
    else
      match s.vals[v]? with
      | none => .error .internal
      | some (.var l _) => .ok (((look σ l).getD v, mm), s)
      | some (.app h args) =>
        match assoc v mm with
        | some m => .ok ((m, mm), s)
        | none => do
          let ((f, m1), s1) ← substGo σ lmin k h mm s
          let ((xs, m2), s2) ← substGos σ lmin k args m1 s1
          let (r, s3) ← mkApp2 f xs s2
          pure ((r, (v, r) :: m2), s3)
      | some (.proj sn i x) =>
        match assoc v mm with
        | some m => .ok ((m, mm), s)
        | none => do
          let ((y, m1), s1) ← substGo σ lmin k x mm s
          let (r, s2) ← internV (.proj sn i y) s1
          pure ((r, (v, r) :: m1), s2)
      | some (.lam n f) =>
        match assoc v mm with
        | some m => .ok ((m, mm), s)
        | none =>
          match s.frames[f]? with
          | none => .error .internal
          | some fr => do
            let ((xs, m1), s1) ← substGos σ lmin k fr.slots mm s
            let (f2, s2) ← internF ⟨fr.inst, xs⟩ s1
            let (r, s3) ← internV (.lam n f2) s2
            pure ((r, (v, r) :: m1), s3)
      | some (.pi n f) =>
        match assoc v mm with
        | some m => .ok ((m, mm), s)
        | none =>
          match s.frames[f]? with
          | none => .error .internal
          | some fr => do
            let ((xs, m1), s1) ← substGos σ lmin k fr.slots mm s
            let (f2, s2) ← internF ⟨fr.inst, xs⟩ s1
            let (r, s3) ← internV (.pi n f2) s2
            pure ((r, (v, r) :: m1), s3)
      | some (.thunk n f) =>
        match assoc v mm with
        | some m => .ok ((m, mm), s)
        | none =>
          match s.frames[f]? with
          | none => .error .internal
          | some fr => do
            let ((xs, m1), s1) ← substGos σ lmin k fr.slots mm s
            let (f2, s2) ← internF ⟨fr.inst, xs⟩ s1
            let (r, s3) ← internV (.thunk n f2) s2
            pure ((r, (v, r) :: m1), s3)
      | some _ => .ok ((v, mm), s)
/-- `substm_go` along the arguments of a spine or the slots of a frame (`0` = no binding). -/
def substGos (σ : List (Nat × Nat)) (lmin : Nat) : Nat → List Nat → Memo → M (List Nat × Memo)
  | _, [], mm => fun s => .ok (([], mm), s)
  | 0, _ :: _, _ => fun _ => .error .fuel
  | k + 1, x :: xs, mm => fun s =>
    if x = 0 then do
      let ((ys, m1), s1) ← substGos σ lmin k xs mm s
      pure ((0 :: ys, m1), s1)
    else do
      let ((y, m1), s1) ← substGo σ lmin k x mm s
      let ((ys, m2), s2) ← substGos σ lmin k xs m1 s1
      pure ((y :: ys, m2), s2)
end

/-- **`substm`**: `lmin` is the least level of `σ`; a value below it is returned as it is;
otherwise the walk runs with an empty memo. -/
def substm (σ : List (Nat × Nat)) (k v : Nat) : M Nat := fun s =>
  let lmin := σ.foldl (fun m p => min m p.1) (2 ^ 32 - 1)
  if vdOf s v ≤ lmin then .ok (v, s)
  else
    match substGo σ lmin k v [] s with
    | .ok ((r, _), s') => .ok (r, s')
    | .error e => .error e

/-! ## The simulation -/

/-- The substitution a list of pairs denotes. -/
def absσ (s : State) (σ : List (Nat × Nat)) : List (Nat × Val) :=
  σ.map fun p => (p.1, absV s p.2)

def SigOK (s : State) (σ : List (Nat × Nat)) : Prop := ∀ p ∈ σ, 0 < p.2 ∧ p.2 < s.vals.size

/-- The memo holds substituted values. -/
def MemoOK (s : State) (σ : List (Nat × Nat)) (mm : Memo) : Prop :=
  ∀ p ∈ mm, (0 < p.2 ∧ p.2 < s.vals.size) ∧ p.1 < s.vals.size ∧
    absV s p.2 = substVs (absσ s σ) (absV s p.1)

theorem absσ_le {s s' : State} {σ : List (Nat × Nat)} (hwf : s.WF) (hle : s.Le s')
    (hσ : SigOK s σ) : absσ s' σ = absσ s σ :=
  List.map_congr_left fun p hp => by rw [absV_le' hwf hle (hσ p hp).2]

theorem SigOK.mono {s s' : State} {σ : List (Nat × Nat)} (hle : s.Le s') (h : SigOK s σ) :
    SigOK s' σ := fun p hp => ⟨(h p hp).1, hle.vlt (h p hp).2⟩

theorem MemoOK.mono {s s' : State} {σ : List (Nat × Nat)} {mm : Memo} (hwf : s.WF)
    (hle : s.Le s') (hσ : SigOK s σ) (h : MemoOK s σ mm) : MemoOK s' σ mm := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := h p hp
  exact ⟨⟨h1.1, hle.vlt h1.2⟩, hle.vlt h2, by
    rw [absσ_le hwf hle hσ, absV_le' hwf hle h1.2, absV_le' hwf hle h2]; exact h3⟩

theorem MemoOK.add {s s' : State} {σ : List (Nat × Nat)} {mm : Memo} {v r : Nat} (hwf : s.WF)
    (hle : s.Le s') (hσ : SigOK s σ) (hv : v < s.vals.size) (hr : 0 < r ∧ r < s'.vals.size)
    (h : MemoOK s' σ mm) (habs : absV s' r = substVs (absσ s σ) (absV s v)) :
    MemoOK s' σ ((v, r) :: mm) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨hr, hle.vlt hv, by rw [absσ_le hwf hle hσ, absV_le' hwf hle hv]; exact habs⟩
  · exact h p hp

theorem look_absσ (s : State) (σ : List (Nat × Nat)) (l : Nat) :
    look (absσ s σ) l = (look σ l).map (absV s) := look_map (absV s) σ l

/-- The claims of the two functions at one fuel. -/
def GoSim (σ : List (Nat × Nat)) (lmin k : Nat) : Prop :=
  ∀ (v : Nat) (mm mm' : Memo) (s s' : State) (r : Nat), s.WF → SigOK s σ →
    (0 < v ∧ v < s.vals.size) → MemoOK s σ mm → substGo σ lmin k v mm s = .ok ((r, mm'), s') →
    s.Le s' ∧ s'.WF ∧ s'.c = s.c ∧ (0 < r ∧ r < s'.vals.size) ∧ MemoOK s' σ mm' ∧
      absV s' r = substVs (absσ s σ) (absV s v)

def GosSim (σ : List (Nat × Nat)) (lmin k : Nat) : Prop :=
  ∀ (xs rs : List Nat) (mm mm' : Memo) (s s' : State), s.WF → SigOK s σ →
    (∀ x ∈ xs, x < s.vals.size) → MemoOK s σ mm →
    substGos σ lmin k xs mm s = .ok ((rs, mm'), s') →
    s.Le s' ∧ s'.WF ∧ s'.c = s.c ∧ (∀ y ∈ rs, y < s'.vals.size) ∧
      (((∀ x ∈ xs, 0 < x) → ∀ y ∈ rs, 0 < y) ∧ (rs = [] → xs = []) ∧
        (NoTrail xs → NoTrail rs)) ∧ MemoOK s' σ mm' ∧
      rs.map (absV s') = (xs.map (absV s)).map (substVs (absσ s σ))

theorem gos_step {σ : List (Nat × Nat)} {lmin k : Nat} (ihG : GoSim σ lmin k)
    (ihS : GosSim σ lmin k) : GosSim σ lmin (k + 1) := by
  intro xs rs mm mm' s s' hwf hσ hxs hmm h
  cases xs with
  | nil =>
    rw [substGos] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨.refl _, hwf, rfl, fun _ hy => (nomatch hy),
      ⟨fun _ _ hy => (nomatch hy), fun _ => rfl, fun h => h⟩, hmm, rfl⟩
  | cons x xs =>
    rw [substGos] at h
    have hxs' : ∀ y ∈ xs, y < s.vals.size := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    split at h
    · rename_i hx0
      subst hx0
      obtain ⟨⟨⟨ys, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle, hwf', hc, hlt, hpos, hm', habs⟩ := ihS xs ys mm m1 s s1 hwf hσ hxs' hmm h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨hle, hwf', hc, fun y hy => ?_,
        ⟨fun hp => absurd (hp 0 List.mem_cons_self) (by omega), fun h => (nomatch h),
          fun hnt => (hpos.2.2 hnt.tail).cons fun hys => by
            rw [hpos.2.1 hys] at hnt; exact absurd rfl hnt⟩,
        hm', ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact lt_of_get hwf'.v0
        · exact hlt y hy
      · simp only [List.map_cons, habs, hwf'.absV_zero, hwf.absV_zero, substVs]
    · rename_i hx0
      obtain ⟨⟨⟨y, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨⟨⟨ys, m2⟩, s2⟩, h2, h⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, hc1, hy, hm1, ha1⟩ := ihG x mm m1 s s1 y hwf hσ
        ⟨Nat.pos_of_ne_zero hx0, hxs x List.mem_cons_self⟩ hmm h1
      obtain ⟨hle2, hwf2, hc2, hlt, hpos, hm2, ha2⟩ := ihS xs ys m1 m2 s1 s2 hwf1 (hσ.mono hle1)
        (fun z hz => hle1.vlt (hxs' z hz)) hm1 h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨hle1.trans hle2, hwf2, by rw [hc2, hc1], fun z hz => ?_,
        ⟨fun hp z hz => ?_, fun h => (nomatch h),
          fun hnt => (hpos.2.2 hnt.tail).cons fun _ => Nat.pos_iff_ne_zero.mp hy.1⟩, hm2, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hle2.vlt hy.2
        · exact hlt z hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hy.1
        · exact hpos.1 (fun w hw => hp w (List.mem_cons_of_mem _ hw)) z hz
      · simp only [List.map_cons, ha2, absV_le' hwf1 hle2 hy.2, ha1, absσ_le hwf hle1 hσ]
        rw [List.map_congr_left fun z hz => absV_le' hwf hle1 (hxs' z hz)]

/-- The frame of a substituted closure. -/
theorem clo_frame {σ : List (Nat × Nat)} {lmin k : Nat} (ihS : GosSim σ lmin k)
    {s s1 s2 : State} {v f f2 : Nat} {fr : FRec} {xs : List Nat} {mm m1 : Memo} (hwf : s.WF)
    (hσ : SigOK s σ) (hv : v < s.vals.size) (hfr : s.frames[f]? = some fr)
    (hx : ∀ x ∈ fr.slots, x < v) (hmm : MemoOK s σ mm)
    (h1 : substGos σ lmin k fr.slots mm s = .ok ((xs, m1), s1))
    (h2 : internF ⟨fr.inst, xs⟩ s1 = .ok (f2, s2)) :
    s.Le s2 ∧ s2.WF ∧ s2.c = s.c ∧ MemoOK s2 σ m1 ∧ FrOK s2 s2.vals.size f2 ∧
      (absEnv s2.atoms s2.frames (absV s2) f2).1 = s.atoms.inst fr.inst ∧
      (absEnv s2.atoms s2.frames (absV s2) f2).2 =
        substVss (absσ s σ) (fr.slots.map (absV s)) := by
  obtain ⟨hle1, hwf1, hc1, hlt, hpos, hm1, habs⟩ := ihS fr.slots xs mm m1 s s1 hwf hσ
    (fun x hm => Nat.lt_trans (hx x hm) hv) hmm h1
  have hin := (hwf.frames f fr hfr).1
  obtain ⟨hle2, hwf2, hf2, hat, -, hvals⟩ := internF_spec hwf1 (fr := ⟨fr.inst, xs⟩)
    (Nat.lt_of_lt_of_le hin hle1.atoms.nin) hlt (hpos.2.2 (hwf.fcanon f fr hfr)) h2
  refine ⟨hle1.trans hle2, hwf2, by rw [internF_c h2, hc1], hm1.mono hwf1 hle2 (hσ.mono hle1),
    ⟨_, hf2, fun x hm => by rw [hvals]; exact hlt x hm⟩, ?_, ?_⟩
  · rw [absEnv_of hf2, hat]; exact hle1.atoms.inst _ hin
  · rw [absEnv_of hf2, substVss_eq_map, ← habs]
    exact List.map_congr_left fun x hm => absV_le' hwf1 hle2 (hlt x hm)

theorem go_step {σ : List (Nat × Nat)} {lmin k : Nat} (hlmin : ∀ p ∈ σ, lmin ≤ p.1)
    (ihG : GoSim σ lmin k) (ihS : GosSim σ lmin k) : GoSim σ lmin (k + 1) := by
  intro v mm mm' s s' r hwf hσ hv hmm h
  rw [substGo] at h
  dsimp only at h
  have hτ : ∀ p ∈ absσ s σ, lmin ≤ p.1 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hlmin q hq
  have same : ∀ {mm' : Memo} {s' : State} {r : Nat},
      (Except.ok ((v, mm), s) : Except Err ((Nat × Memo) × State)) = .ok ((r, mm'), s') →
      substVs (absσ s σ) (absV s v) = absV s v →
      s.Le s' ∧ s'.WF ∧ s'.c = s.c ∧ (0 < r ∧ r < s'.vals.size) ∧ MemoOK s' σ mm' ∧
        absV s' r = substVs (absσ s σ) (absV s v) := by
    intro mm' s' r h hfix
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨.refl _, hwf, rfl, hv, hmm, hfix.symm⟩
  have hit : ∀ {m : Nat} {mm' : Memo} {s' : State} {r : Nat}, assoc v mm = some m →
      (Except.ok ((m, mm), s) : Except Err ((Nat × Memo) × State)) = .ok ((r, mm'), s') →
      s.Le s' ∧ s'.WF ∧ s'.c = s.c ∧ (0 < r ∧ r < s'.vals.size) ∧ MemoOK s' σ mm' ∧
        absV s' r = substVs (absσ s σ) (absV s v) := by
    intro m mm' s' r ha h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨h1, -, h3⟩ := hmm _ (assoc_mem ha)
    exact ⟨.refl _, hwf, rfl, h1, hmm, h3⟩
  split at h
  · rename_i hvd
    exact same h (subst_fix hwf hτ v hv.2 hvd)
  obtain ⟨r0, hr⟩ := get_of_lt hv.2
  have hok := hwf.rows v r0 hr
  have hV := hwf.absV_eq hr
  cases r0 with
  | none => simp only [hr] at h; exact same h (by rw [hV]; rfl)
  | sort l => simp only [hr] at h; exact same h (by rw [hV]; rfl)
  | lit kd x => simp only [hr] at h; exact same h (by rw [hV]; rfl)
  | const c ls => simp only [hr] at h; exact same h (by rw [hV]; rfl)
  | var l ty =>
    simp only [hr] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have hL : substVs (absσ s σ) (absV s v) = ((look σ l).map (absV s)).getD (absV s v) := by
      rw [hV]; simp only [absRow, substVs, look_absσ]
    cases hl : look σ l with
    | none =>
      rw [hl] at hL
      exact ⟨.refl _, hwf, rfl, hv, hmm, hL.symm⟩
    | some a =>
      rw [hl] at hL
      exact ⟨.refl _, hwf, rfl, hσ _ (look_mem hl), hmm, hL.symm⟩
  | app hd args =>
    simp only [hr] at h
    split at h
    · rename_i m ha; exact hit ha h
    obtain ⟨⟨⟨⟨-, hlt⟩, hargs⟩, -, -⟩, hh0⟩ := And.intro hok hok.1.1.1
    obtain ⟨⟨⟨f, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨⟨xs, m2⟩, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hle1, hwf1, hc1, hf, hm1, ha1⟩ := ihG hd mm m1 s s1 f hwf hσ
      ⟨hh0, Nat.lt_trans hlt hv.2⟩ hmm h1
    obtain ⟨hle2, hwf2, hc2, hxlt, hpos, hm2, ha2⟩ := ihS args xs m1 m2 s1 s2 hwf1
      (hσ.mono hle1) (fun x hx => hle1.vlt (Nat.lt_trans (hargs x hx).2 hv.2)) hm1 h2
    obtain ⟨hle3, hwf3, hr0, hrlt, habs⟩ := mkApp2_spec hwf2 ⟨hf.1, hle2.vlt hf.2⟩
      (fun x hx => ⟨hpos.1 (fun y hy => (hargs y hy).1) x hx, hxlt x hx⟩) h3
    have hle := (hle1.trans hle2).trans hle3
    have hfin : absV s3 r' = substVs (absσ s σ) (absV s v) := by
      rw [habs, hV]
      simp only [absRow, substVs, substVss_eq_map]
      rw [absV_le' hwf1 hle2 hf.2, ha1, ha2, absσ_le hwf hle1 hσ,
        List.map_congr_left fun x hx => absV_le' hwf hle1 (Nat.lt_trans (hargs x hx).2 hv.2)]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, hwf3, by rw [mkApp2_c h3, hc2, hc1], ⟨hr0, hrlt⟩,
      MemoOK.add hwf hle hσ hv.2 ⟨hr0, hrlt⟩
        (hm2.mono hwf2 hle3 ((hσ.mono hle1).mono hle2)) hfin, hfin⟩
  | proj sn i x =>
    simp only [hr] at h
    split at h
    · rename_i m ha; exact hit ha h
    obtain ⟨⟨⟨y, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨hle1, hwf1, hc1, hy, hm1, ha1⟩ := ihG x mm m1 s s1 y hwf hσ
      ⟨hok.1, Nat.lt_trans hok.2 hv.2⟩ hmm h1
    obtain ⟨hle2, hwf2, hr0, hrlt, habs⟩ := internV_abs hwf1 (r := .proj sn i y) hy
      (fun hh => nomatch hh) h2
    have hle := hle1.trans hle2
    have hfin : absV s2 r' = substVs (absσ s σ) (absV s v) := by
      rw [habs, hV]
      simp only [absRow, substVs, ha1, hle1.atoms.name]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, hwf2, by rw [internV_c h2, hc1], ⟨hr0, hrlt⟩,
      MemoOK.add hwf hle hσ hv.2 ⟨hr0, hrlt⟩ (hm1.mono hwf1 hle2 (hσ.mono hle1)) hfin, hfin⟩
  | lam n f =>
    obtain ⟨e0, ty, b, fr, he0, hfr, hx, hN, hA⟩ := absRow_lam hwf hok (absV s)
    simp only [hr, hfr] at h
    split at h
    · rename_i m ha; exact hit ha h
    obtain ⟨⟨⟨xs, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨f2, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hle2, hwf2, hc2, hm2, hfok, hi, hsl⟩ := clo_frame ihS hwf hσ hv.2 hfr hx hmm h1 h2
    obtain ⟨⟨e1, ty1, b1, he1, hrow1⟩, -⟩ := hok
    obtain ⟨hle3, hwf3, hr0, hrlt, habs⟩ := internV_abs hwf2 (r := .lam n f2)
      ⟨⟨e1, ty1, b1, hle2.nodes n e1 he1, hrow1⟩, hfok⟩ (fun hh => nomatch hh) h3
    have hle := hle2.trans hle3
    have hfin : absV s3 r' = substVs (absσ s σ) (absV s v) := by
      rw [habs, hV, hA]
      simp only [absRow, absN_le hwf hle2 (lt_of_get he0), hN, hi, hsl, substVs]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, hwf3, by rw [internV_c h3, hc2], ⟨hr0, hrlt⟩,
      MemoOK.add hwf hle hσ hv.2 ⟨hr0, hrlt⟩ (hm2.mono hwf2 hle3 (hσ.mono hle2)) hfin, hfin⟩
  | pi n f =>
    obtain ⟨e0, ty, b, fr, he0, hfr, hx, hN, hA⟩ := absRow_pi hwf hok (absV s)
    simp only [hr, hfr] at h
    split at h
    · rename_i m ha; exact hit ha h
    obtain ⟨⟨⟨xs, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨f2, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hle2, hwf2, hc2, hm2, hfok, hi, hsl⟩ := clo_frame ihS hwf hσ hv.2 hfr hx hmm h1 h2
    obtain ⟨⟨e1, ty1, b1, he1, hrow1⟩, -⟩ := hok
    obtain ⟨hle3, hwf3, hr0, hrlt, habs⟩ := internV_abs hwf2 (r := .pi n f2)
      ⟨⟨e1, ty1, b1, hle2.nodes n e1 he1, hrow1⟩, hfok⟩ (fun hh => nomatch hh) h3
    have hle := hle2.trans hle3
    have hfin : absV s3 r' = substVs (absσ s σ) (absV s v) := by
      rw [habs, hV, hA]
      simp only [absRow, absN_le hwf hle2 (lt_of_get he0), hN, hi, hsl, substVs]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, hwf3, by rw [internV_c h3, hc2], ⟨hr0, hrlt⟩,
      MemoOK.add hwf hle hσ hv.2 ⟨hr0, hrlt⟩ (hm2.mono hwf2 hle3 (hσ.mono hle2)) hfin, hfin⟩
  | thunk n f =>
    obtain ⟨e0, fr, he0, hfr, hx, hA⟩ := absRow_thunk hok (absV s)
    simp only [hr, hfr] at h
    split at h
    · rename_i m ha; exact hit ha h
    obtain ⟨⟨⟨xs, m1⟩, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨f2, s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨⟨r', s3⟩, h3, h⟩ := ebind_ok.mp h
    obtain ⟨hle2, hwf2, hc2, hm2, hfok, hi, hsl⟩ := clo_frame ihS hwf hσ hv.2 hfr hx hmm h1 h2
    obtain ⟨hle3, hwf3, hr0, hrlt, habs⟩ := internV_abs hwf2 (r := .thunk n f2)
      ⟨⟨e0, hle2.nodes n e0 he0, by
        obtain ⟨⟨e', he', hal⟩, -⟩ := hok
        obtain rfl := Option.some.inj (he0.symm.trans he')
        exact hal⟩, hfok⟩ (fun hh => nomatch hh) h3
    have hle := hle2.trans hle3
    have hfin : absV s3 r' = substVs (absσ s σ) (absV s v) := by
      rw [habs, hV, hA]
      simp only [absRow, absN_le hwf hle2 (lt_of_get he0), hi, hsl, substVs]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, hwf3, by rw [internV_c h3, hc2], ⟨hr0, hrlt⟩,
      MemoOK.add hwf hle hσ hv.2 ⟨hr0, hrlt⟩ (hm2.mono hwf2 hle3 (hσ.mono hle2)) hfin, hfin⟩

theorem go_gos_sim {σ : List (Nat × Nat)} {lmin : Nat} (hlmin : ∀ p ∈ σ, lmin ≤ p.1) :
    ∀ k, GoSim σ lmin k ∧ GosSim σ lmin k
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [substGo] at h,
      fun xs rs mm mm' s s' hwf _ _ hmm h => by
        cases xs with
        | nil =>
          rw [substGos] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact ⟨.refl _, hwf, rfl, fun _ hy => (nomatch hy),
            ⟨fun _ _ hy => (nomatch hy), fun _ => rfl, fun h => h⟩, hmm, rfl⟩
        | cons x xs => simp [substGos] at h⟩
  | k + 1 =>
    have ih := go_gos_sim hlmin k
    ⟨go_step hlmin ih.1 ih.2, gos_step ih.1 ih.2⟩

theorem foldl_min_le (σ : List (Nat × Nat)) : ∀ (m : Nat),
    σ.foldl (fun m p => min m p.1) m ≤ m ∧ ∀ p ∈ σ, σ.foldl (fun m p => min m p.1) m ≤ p.1 := by
  induction σ with
  | nil => exact fun m => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons q σ ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (min m q.1)
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_trans h1 (Nat.min_le_right _ _)
    · exact h2 p hp

/-- **`substm` refines L1's `substVs`.**  From a well-formed store, with the pairs' values in
the store: the result is a value id of a grown, well-formed store whose `eval` tables are the
same, and it denotes `substVs` of the denoted substitution on the denoted value. -/
theorem substm_sim {σ : List (Nat × Nat)} {k v r : Nat} {s s' : State} (hwf : s.WF)
    (hσ : SigOK s σ) (hv : 0 < v ∧ v < s.vals.size) (h : substm σ k v s = .ok (r, s')) :
    s.Le s' ∧ s'.WF ∧ s'.c = s.c ∧ (0 < r ∧ r < s'.vals.size) ∧
      absV s' r = substVs (absσ s σ) (absV s v) := by
  unfold substm at h
  have hlmin := (foldl_min_le σ (2 ^ 32 - 1)).2
  dsimp only at h
  split at h
  · rename_i hvd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨.refl _, hwf, rfl, hv, (subst_fix hwf (fun p hp => ?_) v hv.2 hvd).symm⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hlmin q hq
  · split at h
    · rename_i r0 mm' s0 hgo
      obtain ⟨h1, h2, h3, h4, -, h6⟩ :=
        (go_gos_sim hlmin k).1 v [] mm' s s0 r0 hwf hσ hv (fun _ hp => nomatch hp) hgo
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨h1, h2, h3, h4, h6⟩
    · exact nomatch h

/-! ## `fresh` -/

/-- **`fresh(vd, ty)`** (`10_store.pk`): the variable of level `max(vd, vd(ty))` with type
`ty`, interned.  L1's `fresh l dom` takes the level from its caller; the two agree where the
caller's level is at least the depth of the domain (`fresh2_eq`), which holds at every call of
L1 because the domain is in scope at the level (`Val.Below.vd_le`). -/
def fresh2 (l ty : Nat) : M Nat := fun s => internV (.var (max l (vdOf s ty)) ty) s

theorem fresh2_spec {l ty v : Nat} {s s' : State} (hwf : s.WF) (hty : 0 < ty ∧ ty < s.vals.size)
    (h : fresh2 l ty s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ s'.c = s.c ∧ s'.atoms = s.atoms ∧ (0 < v ∧ v < s'.vals.size) ∧
      absV s' v = fresh (max l (absV s ty).vd) (absV s ty) := by
  unfold fresh2 at h
  obtain ⟨hle, hwf', hv0, hv, habs⟩ := internV_abs hwf (r := .var (max l (vdOf s ty)) ty) hty
    (fun hh => nomatch hh) h
  exact ⟨hle, hwf', internV_c h, internV_atoms h, ⟨hv0, hv⟩, by rw [habs]; rfl⟩

/-- Where the level is at least the domain's depth, `fresh2` is L1's `fresh` at that level. -/
theorem fresh2_eq {l ty v : Nat} {s s' : State} (hwf : s.WF) (hty : 0 < ty ∧ ty < s.vals.size)
    (hl : (absV s ty).vd ≤ l) (h : fresh2 l ty s = .ok (v, s')) :
    absV s' v = fresh l (absV s ty) := by
  rw [(fresh2_spec hwf hty h).2.2.2.2.2, Nat.max_eq_left hl]

end NM.L2

#print axioms NM.L2.subst_fix
#print axioms NM.L2.fresh2_spec
#print axioms NM.L2.substm_sim
