import ConPanqueque.NM.Mach
import ConPanqueque.NM.Iota

/-!
# NM/MachStep: what the head machine's references denote, and its steps on them

A cell of the machine is a node under an environment.  It denotes the CANONICAL closure
`clo e i s`: the node under the instance (if it mentions level parameters) and the entries that it
really uses, the others replaced by `dummy`.  So it depends on nothing else
(`clo_congr`), it is good exactly if the node resolves and its entries are good (`clo_good`),
and the value that `eval` makes of the node means the same (`eval_eqv`, `eval_eqv'`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.Model

/-- `y` may stand for `x` everywhere: a good `x` reads back as `y` does, and `y` is good; and `y` is well formed if `x` is. -/
def Eqv (env : Env) (x y : Val) : Prop := (∀ d, x.GoodAt env d → x.rb = y.rb ∧ y.GoodAt env d) ∧ (x.Ok → y.Ok)

theorem Eqv.refl {env : Env} (x : Val) : Eqv env x x := ⟨fun _ h => ⟨rfl, h⟩, id⟩
theorem Eqv.trans {env : Env} {x y z : Val} (h1 : Eqv env x y) (h2 : Eqv env y z) : Eqv env x z := ⟨fun d h =>
  ⟨(h1.1 d h).1.trans (h2.1 d (h1.1 d h).2).1, (h2.1 d (h1.1 d h).2).2⟩, fun h => h2.2 (h1.2 h)⟩
theorem Eqv.red {env : Env} {H : Val → Val → Prop} {x y : Val} (h : Eqv env x y) : MRed env H x y := .eqv h.1 h.2

/-- Two lists, entry by entry. -/
inductive Eqvs (env : Env) : List Val → List Val → Prop
  | nil : Eqvs env [] []
  | cons {x y : Val} {xs ys : List Val} : Eqv env x y → Eqvs env xs ys → Eqvs env (x :: xs) (y :: ys)

theorem Eqvs.refl {env : Env} : ∀ xs : List Val, Eqvs env xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (.refl xs)

theorem Eqvs.good {env : Env} {d : Nat} {xs ys : List Val} (h : Eqvs env xs ys) (hx : Goods env d xs) :
    rbs xs = rbs ys ∧ Goods env d ys := by
  induction h with
  | nil => exact ⟨rfl, hx⟩
  | cons h1 _ ih =>
    obtain ⟨a, b⟩ := h1.1 d (hx _ List.mem_cons_self)
    obtain ⟨c, e⟩ := ih fun z hz => hx z (List.mem_cons_of_mem _ hz)
    exact ⟨by rw [rbs, rbs, a, c], Goods.cons b e⟩

theorem Eqvs.ok {env : Env} {xs ys : List Val} (h : Eqvs env xs ys) (hx : ∀ x ∈ xs, x.Ok) : ∀ y ∈ ys, y.Ok := by
  induction h with
  | nil => exact hx
  | cons h1 _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h1.2 (hx _ List.mem_cons_self)
    · exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) z hz

theorem Eqvs.append {env : Env} {xs ys xs' ys' : List Val} (h : Eqvs env xs ys) (h' : Eqvs env xs' ys') :
    Eqvs env (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem Eqv.app {env : Env} {h h' : Val} {as bs : List Val} (hh : Eqv env h h') (ha : Eqvs env as bs) :
    Eqv env (.app h as) (.app h' bs) := ⟨fun d hg => by
  obtain ⟨g1, g2⟩ := app_good_inv hg
  obtain ⟨a, b⟩ := hh.1 d g1
  obtain ⟨c, e⟩ := ha.good g2
  exact ⟨by rw [Val.rb, Val.rb, a, c], app_good b e⟩, fun q => (hh.2 q.app_inv.1).app (ha.ok q.app_inv.2)⟩

theorem Eqv.proj {env : Env} {s : Name} {i : Nat} {x y : Val} (h : Eqv env x y) :
    Eqv env (.proj s i x) (.proj s i y) := ⟨fun d hg => by
  obtain ⟨a, b⟩ := h.1 d (proj_good_inv hg)
  have hr := hg.res
  rw [Val.Res] at hr
  exact ⟨by rw [Val.rb, Val.rb, a], proj_good hr.1 b⟩, fun q => Val.ok_proj.mpr (h.2 (Val.ok_proj.mp q))⟩

theorem eqv_app_nil {env : Env} (h : Val) : Eqv env (.app h []) h := ⟨fun _ hg =>
  ⟨by rw [Val.rb]; rfl, (app_good_inv hg).1⟩, fun q => q.app_inv.1⟩
theorem eqv_nil_app {env : Env} (h : Val) : Eqv env h (.app h []) := ⟨fun _ hg =>
  ⟨by rw [Val.rb]; rfl, app_good hg Goods.nil⟩, fun q => q.app fun _ h => nomatch h⟩

theorem eqv_app_app {env : Env} (h : Val) (as bs : List Val) :
    Eqv env (.app (.app h as) bs) (.app h (as ++ bs)) := ⟨fun _ hg => by
  obtain ⟨g1, g2⟩ := app_good_inv hg
  obtain ⟨g3, g4⟩ := app_good_inv g1
  exact ⟨by rw [Val.rb, Val.rb, Val.rb, rbs_append, mkAppN_append], app_good g3 (g4.append g2)⟩,
  fun q => q.app_inv.1.app_inv.1.app fun x hx => (List.mem_append.mp hx).elim (q.app_inv.1.app_inv.2 x) (q.app_inv.2 x)⟩
theorem eqv_app_app' {env : Env} (h : Val) (as bs : List Val) :
    Eqv env (.app h (as ++ bs)) (.app (.app h as) bs) := ⟨fun _ hg => by
  obtain ⟨g1, g2⟩ := app_good_inv hg
  exact ⟨by rw [Val.rb, Val.rb, Val.rb, rbs_append, mkAppN_append],
    app_good (app_good g1 fun x hx => g2 x (List.mem_append_left _ hx)) fun x hx => g2 x (List.mem_append_right _ hx)⟩,
  fun q => (q.app_inv.1.app fun x hx => q.app_inv.2 x (List.mem_append_left _ hx)).app fun x hx => q.app_inv.2 x (List.mem_append_right _ hx)⟩

theorem eqv_mkApp {env : Env} (h : Val) (as : List Val) : Eqv env (.app h as) (mkApp h as) := by
  cases as with
  | nil => exact eqv_app_nil h
  | cons x xs =>
    cases h with
    | app h bs => exact eqv_app_app h bs _
    | _ => exact Eqv.refl _
theorem eqv_mkApp' {env : Env} (h : Val) (as : List Val) : Eqv env (mkApp h as) (.app h as) := by
  cases as with
  | nil => exact eqv_nil_app h
  | cons x xs =>
    cases h with
    | app h bs => exact eqv_app_app' h bs _
    | _ => exact Eqv.refl _

/-! ## Canonical closures -/

/-- The entry `i`, `dummy` where there is none. -/
def slot (s : List Val) (i : Nat) : Val := (s[i]?).getD .dummy

@[simp] theorem slot_nil (i : Nat) : slot [] i = .dummy := rfl
@[simp] theorem slot_zero (x : Val) (s : List Val) : slot (x :: s) 0 = x := rfl
@[simp] theorem slot_succ (x : Val) (s : List Val) (i : Nat) : slot (x :: s) (i + 1) = slot s i := by simp [slot]

theorem slot_get {s : List Val} {i : Nat} {v : Val} (h : s[i]? = some v) : slot s i = v := by simp [slot, h]
theorem get_slot {s : List Val} {i : Nat} (h : (slot s i).isDummy = false) : s[i]? = some (slot s i) := by
  cases hs : s[i]? with
  | none => simp [slot, hs, Val.isDummy] at h
  | some v => simp [slot, hs]

/-- The entries that `p` keeps, the others `dummy`, none at the end. -/
def pick (p : Nat → Bool) : Nat → List Val → List Val
  | _, [] => []
  | k, v :: vs =>
    let r := pick p (k + 1) vs
    let x := if p k then v else Val.dummy
    if r.isEmpty && x.isDummy then [] else x :: r

theorem trimGo_eq (m : Mask) : ∀ (s : List Val) (k : Nat), trimGo m k s = pick m.keep k s
  | [], _ => rfl
  | v :: vs, k => by rw [trimGo, pick, trimGo_eq m vs (k + 1)]

theorem slot_cut (x : Val) (r : List Val) (i : Nat) :
    slot (if (r.isEmpty && x.isDummy) = true then [] else x :: r) i = slot (x :: r) i := by
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, h2⟩ := h
    cases i with
    | zero => cases x <;> first | rfl | exact nomatch h2
    | succ i => simp
  · rfl

theorem slot_pick {p : Nat → Bool} : ∀ (s : List Val) (k i : Nat),
    slot (pick p k s) i = if p (k + i) then slot s i else .dummy
  | [], k, i => by simp [pick]
  | v :: vs, k, i => by
    rw [pick]
    dsimp only
    rw [slot_cut]
    cases i with
    | zero => simp
    | succ i => rw [slot_succ, slot_succ, slot_pick vs (k + 1) i, show k + (i + 1) = k + 1 + i by omega]

theorem pick_nil {p : Nat → Bool} : ∀ (s : List Val) (k : Nat),
    (∀ i, p (k + i) = true → slot s i = .dummy) → pick p k s = []
  | [], _, _ => rfl
  | v :: vs, k, h => by
    have h1 := pick_nil vs (k + 1) fun i hi => by
      have := h (i + 1) (by rw [← hi]; congr 1; omega)
      rwa [slot_succ] at this
    have h2 := h 0
    simp only [Nat.add_zero, slot_zero] at h2
    simp only [pick, h1]
    cases hp : p k
    · rfl
    · rw [h2 hp]; rfl

/-- What is kept depends on the kept entries alone. -/
theorem pick_congr {p : Nat → Bool} : ∀ (s t : List Val) (k : Nat),
    (∀ i, p (k + i) = true → slot s i = slot t i) → pick p k s = pick p k t
  | [], t, k, h => (pick_nil t k fun i hi => (h i hi).symm).symm
  | v :: vs, [], k, h => pick_nil _ k h
  | v :: vs, w :: ws, k, h => by
    have h1 := pick_congr vs ws (k + 1) fun i hi => by
      have := h (i + 1) (by rw [← hi]; congr 1; omega)
      rwa [slot_succ, slot_succ] at this
    have h2 := h 0
    simp only [Nat.add_zero, slot_zero] at h2
    simp only [pick, h1]
    cases hp : p k
    · rfl
    · rw [h2 hp]

/-- The instance as far as the node mentions level parameters. -/
def instFor (e : Expr) (i : Inst) : Inst := if e.hasLevelParam then i else Inst.id

/-- **The entries that a closure of the node has**: those that its mask keeps, below its range, and from 63 on not below the bound `nfar`. -/
def uses (e : Expr) (k : Nat) : Bool := (nmask e).keep k && (decide (k < 63) || decide (nfar e ≤ k)) && (decide (k < rng e) || decide (65535 ≤ rng e))

theorem uses_iff' {e : Expr} {k : Nat} : uses e k = true ↔ ((nmask e).keep k = true ∧ (k < 63 ∨ nfar e ≤ k)) ∧ (k < rng e ∨ 65535 ≤ rng e) := by
  simp [uses]

theorem maskS_iff {p : Mask × Nat} {k : Nat} : MaskS p k ↔ p.1.keep k = true ∧ (k < 63 ∨ p.2 ≤ k) :=
  and_congr_right fun _ => ⟨fun h => (Nat.lt_or_ge k 63).imp_right h, fun h x => h.resolve_left (by omega)⟩

theorem uses_iff {e : Expr} {k : Nat} : uses e k = true ↔ MaskS (nmaskF e) k ∧ (k < rng e ∨ 65535 ≤ rng e) := by
  rw [uses_iff', maskS_iff]; rfl

theorem uses_loose {e : Expr} {k : Nat} (h : e.hasLooseBVar k = true) : uses e k = true :=
  uses_iff.mpr ⟨nmaskF_sound e k h, lt_rng e k h⟩

theorem Mask.keep_of_clip {m : Mask} {r k : Nat} (h : (m.clip r).keep k = true) (hr : r ≤ 63) : k < r := by
  unfold Mask.clip at h
  rw [ite_eq_left hr] at h
  unfold Mask.keep at h
  split at h
  · simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    exact h.2
  · exact nomatch h

/-- A mask of a range that fits it keeps nothing beyond the range. -/
theorem keep_rng {e : Expr} {k : Nat} (h : (nmask e).keep k = true) (hr : rng e ≤ 63) : k < rng e := by
  cases e with
  | bvar i =>
    simp only [rng] at hr ⊢
    simp only [nmask_bvar, Mask.bvar] at h
    rw [ite_eq_left (show i < 63 by omega)] at h
    simp only [Mask.keep] at h
    split at h
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      have : i = k := by simpa using h
      omega
    · exact nomatch h
  | app _ _ => exact Mask.keep_of_clip h hr
  | lam _ _ => exact Mask.keep_of_clip h hr
  | forallE _ _ => exact Mask.keep_of_clip h hr
  | letE _ _ _ => exact Mask.keep_of_clip h hr
  | proj _ _ _ => exact Mask.keep_of_clip h hr
  | _ => simp [nmask, nmaskF, Mask.empty, Mask.keep] at h

theorem uses_cut {e : Expr} {m : Mask} {fr k : Nat} (he : nmaskF e = Mask.cut (rng e) m fr) (h : MaskS (m, fr) k)
    (hr : k < rng e ∨ 65535 ≤ rng e) : uses e k = true :=
  uses_iff.mpr ⟨by rw [he]; exact h.cut hr, hr⟩

theorem uses_app {f a : Expr} {k : Nat} : (uses f k = true → uses (.app f a) k = true) ∧
    (uses a k = true → uses (.app f a) k = true) := by
  have hf := rng_le f; have ha := rng_le a
  constructor <;> intro h <;> obtain ⟨h1, h2⟩ := uses_iff.mp h
  · exact uses_cut rfl (h1.left (q := nmaskF a)) (by simp only [rng]; omega)
  · exact uses_cut rfl (h1.right (p := nmaskF f)) (by simp only [rng]; omega)

theorem uses_lam {ty b : Expr} {k : Nat} (h : uses b (k + 1) = true) : uses (.lam ty b) k = true := by
  have hb := rng_le b
  obtain ⟨h1, h2⟩ := uses_iff.mp h
  exact uses_cut rfl ((h1.down (nfar_ge b).1).right (p := nmaskF ty)) (by simp only [rng]; omega)

theorem uses_let {ty v b : Expr} {k : Nat} : (uses v k = true → uses (.letE ty v b) k = true) ∧
    (uses b (k + 1) = true → uses (.letE ty v b) k = true) := by
  have hb := rng_le b; have hv := rng_le v
  constructor <;> intro h <;> obtain ⟨h1, h2⟩ := uses_iff.mp h
  · exact uses_cut rfl ((h1.right (p := nmaskF ty)).left (q := ((nmaskF b).1.down (nmaskF b).2, (nmaskF b).1.fdown (nmaskF b).2))) (by simp only [rng]; omega)
  · exact uses_cut rfl ((h1.down (nfar_ge b).1).right (p := ((nmaskF ty).1.or (nmaskF v).1, min (nmaskF ty).2 (nmaskF v).2))) (by simp only [rng]; omega)

theorem uses_proj {s : Name} {i : Nat} {e : Expr} {k : Nat} (h : uses e k = true) : uses (.proj s i e) k = true := by
  obtain ⟨h1, h2⟩ := uses_iff.mp h
  exact uses_cut rfl h1 h2

/-- **The closure that a cell denotes.** -/
def clo (e : Expr) (i : Inst) (s : List Val) : Val := .thunk e (instFor e i) (pick (uses e) 0 s)

theorem clo_congr {e : Expr} {i j : Inst} {s t : List Val} (hi : e.hasLevelParam = true → i = j)
    (hs : ∀ k, uses e k = true → slot s k = slot t k) : clo e i s = clo e j t := by
  unfold clo instFor
  rw [pick_congr s t 0 fun k hk => hs k (by simpa using hk)]
  cases h : e.hasLevelParam with
  | true => rw [hi h]
  | false => rfl

/-- A node with nothing free denotes the same everywhere. -/
theorem clo_closed {e : Expr} (hl : e.hasLevelParam = false) (hc : ∀ k, uses e k = false)
    (i j : Inst) (s t : List Val) : clo e i s = clo e j t :=
  clo_congr (fun h => by rw [hl] at h; exact nomatch h) fun k hk => by rw [hc k] at hk; exact nomatch hk

/-- What makes a closure good. -/
structure CloOK (env : Env) (d : Nat) (e : Expr) (s : List Val) : Prop where
  nf : e.hasFvar = false
  res : Verify.Res env e
  cov : ∀ k, e.hasLooseBVar k = true → (slot s k).isDummy = false
  ent : ∀ k, uses e k = true → slot s k = .dummy ∨ (slot s k).GoodAt env d

theorem CloOK.good {env : Env} {d : Nat} {e : Expr} {s : List Val} (h : CloOK env d e s) {k : Nat}
    (hk : e.hasLooseBVar k = true) : (slot s k).GoodAt env d := by
  rcases h.ent k (uses_loose hk) with h1 | h1
  · have := h.cov k hk; rw [h1] at this; exact nomatch this
  · exact h1

theorem mem_slot {s : List Val} {v : Val} (h : v ∈ s) : ∃ k, slot s k = v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, slot_get (List.getElem?_eq_getElem hk)⟩

/-- A list whose entries are good or `dummy` covers what it covers. -/
theorem slotsAt_of {env : Env} {d : Nat} {e : Expr} {s : List Val} (hF : e.hasFvar = false)
    (hr : Verify.Res env e) (hc : ∀ k, e.hasLooseBVar k = true → (slot s k).isDummy = false)
    (hs : ∀ k, slot s k = .dummy ∨ (slot s k).GoodAt env d) : SlotsAt env d e s := by
  have key : ∀ v ∈ s, v = .dummy ∨ v.GoodAt env d := fun v hv => by
    obtain ⟨k, rfl⟩ := mem_slot hv; exact hs k
  refine ⟨fun k hk => ⟨_, get_slot (hc k hk), hc k hk⟩, WFs_iff.mpr fun v hv => ?_, hr,
    Ress_iff.mpr fun v hv => ?_, hF, Belows_iff.mpr fun v hv => ?_⟩
  · rcases key v hv with rfl | hg
    · trivial
    · exact hg.wf
  · rcases key v hv with rfl | hg
    · trivial
    · exact hg.res
  · rcases key v hv with rfl | hg
    · trivial
    · exact hg.below

theorem slot_uses {e : Expr} {s : List Val} {k : Nat} (hk : uses e k = true) :
    slot (pick (uses e) 0 s) k = slot s k := by rw [slot_pick, Nat.zero_add, hk]; rfl

theorem CloOK.slots {env : Env} {d : Nat} {e : Expr} {s : List Val} (h : CloOK env d e s) :
    SlotsAt env d e (pick (uses e) 0 s) := by
  refine slotsAt_of h.nf h.res (fun k hk => by rw [slot_uses (uses_loose hk)]; exact h.cov k hk) fun k => ?_
  rw [slot_pick, Nat.zero_add]
  cases hk : uses e k with
  | false => exact Or.inl rfl
  | true => exact h.ent k hk

/-- The entries of a good closure. -/
theorem SlotsAt.ok {env : Env} {d : Nat} {e : Expr} {s : List Val} (h : SlotsAt env d e s) : CloOK env d e s := by
  refine ⟨h.nf, h.res, fun k hk => ?_, fun k _ => ?_⟩
  · obtain ⟨v, hv, hn⟩ := h.cov k hk
    rw [slot_get hv]; exact hn
  · cases hn : (slot s k).isDummy with
    | true => left; cases hv : slot s k <;> simp_all [Val.isDummy]
    | false => exact Or.inr (h.good (List.mem_of_getElem? (get_slot hn)) hn)

/-- **A closure is good exactly if its node resolves and the entries it uses are good.** -/
theorem clo_good {env : Env} {d : Nat} {e : Expr} {i : Inst} {s : List Val} :
    (clo e i s).GoodAt env d ↔ CloOK env d e s := by
  refine ⟨fun h => ?_, fun h => h.slots.thunk⟩
  have h' := (SlotsAt.of_thunk h).ok
  refine ⟨h'.nf, h'.res, fun k hk => ?_, fun k hk => ?_⟩
  · have := h'.cov k hk
    rwa [slot_uses (uses_loose hk)] at this
  · have := h'.ent k hk
    rwa [slot_uses hk] at this

/-- What makes a closure well formed. -/
structure CloW (e : Expr) (s : List Val) : Prop where
  cov : ∀ k, e.hasLooseBVar k = true → (slot s k).isDummy = false
  ent : ∀ k, uses e k = true → slot s k = .dummy ∨ (slot s k).Ok

theorem CloW.good {e : Expr} {s : List Val} (h : CloW e s) {k : Nat} (hk : e.hasLooseBVar k = true) : (slot s k).Ok := by
  rcases h.ent k (uses_loose hk) with h1 | h1
  · have := h.cov k hk; rw [h1] at this; exact nomatch this
  · exact h1

theorem covers_iff {e : Expr} {s : List Val} : Covers e s ↔ ∀ k, e.hasLooseBVar k = true → (slot s k).isDummy = false := by
  refine ⟨fun h k hk => ?_, fun h k hk => ⟨_, get_slot (h k hk), h k hk⟩⟩
  obtain ⟨v, hv, hn⟩ := h k hk
  rw [slot_get hv]; exact hn

theorem dummy_or_ok {v : Val} (h : v.WF) : v = .dummy ∨ v.Ok := by
  cases v <;> first | exact .inl rfl | exact .inr ⟨h, rfl⟩

theorem wfs_slot {s : List Val} : WFs s ↔ ∀ k, slot s k = .dummy ∨ (slot s k).Ok := by
  rw [WFs_iff]
  refine ⟨fun h k => ?_, fun h v hv => ?_⟩
  · unfold slot
    cases hs : s[k]? with
    | none => exact .inl rfl
    | some v => exact dummy_or_ok (h v (List.mem_of_getElem? hs))
  · obtain ⟨k, rfl⟩ := mem_slot hv
    rcases h k with h | h
    · rw [h]; trivial
    · exact h.1

/-- **A closure is well formed exactly if the entries that it uses are**, and none that it needs is missing. -/
theorem clo_ok {e : Expr} {i : Inst} {s : List Val} : (clo e i s).Ok ↔ CloW e s := by
  unfold clo
  rw [Val.ok_thunk, covers_iff, wfs_slot]
  refine ⟨fun h => ⟨fun k hk => ?_, fun k hk => ?_⟩, fun h => ⟨fun k hk => ?_, fun k => ?_⟩⟩
  · have := h.1 k hk; rwa [slot_uses (uses_loose hk)] at this
  · have := h.2 k; rwa [slot_uses hk] at this
  · rw [slot_uses (uses_loose hk)]; exact h.cov k hk
  · rw [slot_pick, Nat.zero_add]
    cases hk : uses e k with
    | false => exact .inl rfl
    | true => exact h.ent k hk

theorem thunk_ok {e : Expr} {i : Inst} {s : List Val} (h : (Val.thunk e i s).Ok) : CloW e s := by
  rw [Val.ok_thunk, covers_iff, wfs_slot] at h
  exact ⟨h.1, fun k _ => h.2 k⟩

theorem instLevels_for (e : Expr) (i : Inst) :
    e.instantiateLevelParams (instFor e i).ps (instFor e i).us = e.instantiateLevelParams i.ps i.us :=
  instLevels_trim e i

/-- Two environments that read back alike at the entries used. -/
theorem clos_slots {e : Expr} {i j : Inst} {s t : List Val} (hi : instFor e i = instFor e j)
    (h : ∀ k, e.hasLooseBVar k = true → ∃ v w, s[k]? = some v ∧ t[k]? = some w ∧ v.rb = w.rb ∧ v.WF) :
    clos e i (rbs s) = clos e j (rbs t) := by
  unfold clos
  rw [← instLevels_for e i, ← instLevels_for e j, hi]
  refine instantiateList_congr _ 0 _ _ fun k hk => ?_
  rw [Nat.zero_add, Expr.hasLooseBVar_instantiateLevelParams] at hk
  obtain ⟨v, w, hv, hw, he, hwf⟩ := h k hk
  exact ⟨v.rb, by rw [rbs_getElem?, hv]; rfl, by rw [rbs_getElem?, hw, he]; rfl, Val.rb_closed v hwf⟩

theorem instFor_instFor (e : Expr) (i : Inst) : instFor e (instFor e i) = instFor e i := by
  unfold instFor; split <;> rfl

/-- The closure reads back as the node under the environment does. -/
theorem CloOK.rb {env : Env} {d : Nat} {e : Expr} {i : Inst} {s : List Val} (h : CloOK env d e s) :
    (clo e i s).rb = clos e i (rbs s) := by
  rw [clo, Val.rb]
  refine clos_slots (instFor_instFor e i) fun k hk => ?_
  have hg := h.good hk
  have e1 := slot_uses (s := s) (uses_loose hk)
  exact ⟨_, _, get_slot (by rw [e1]; exact hg.nd), get_slot hg.nd, by rw [e1], by rw [e1]; exact hg.wf⟩

/-- An entry may be replaced by one that means the same, `dummy` by `dummy`. -/
def EqvD (env : Env) (x y : Val) : Prop := (x = .dummy → y = .dummy) ∧ Eqv env x y

theorem EqvD.refl {env : Env} (x : Val) : EqvD env x x := ⟨id, .refl x⟩

/-- The entries may be replaced by ones that mean the same. -/
theorem clo_eqv {env : Env} {e : Expr} {i : Inst} {s t : List Val}
    (h : ∀ k, uses e k = true → EqvD env (slot s k) (slot t k)) : Eqv env (clo e i s) (clo e i t) := by
  refine ⟨?_, fun hg => ?_⟩
  rotate_left
  · have h1 := clo_ok.mp hg
    exact clo_ok.mpr ⟨fun k hk => ((h k (uses_loose hk)).2.2 (h1.good hk)).2, fun k hk => (h1.ent k hk).imp (h k hk).1 (h k hk).2.2⟩
  intro d hg
  have h1 := clo_good.mp hg
  have hl : ∀ k, e.hasLooseBVar k = true → (slot s k).rb = (slot t k).rb ∧ (slot t k).GoodAt env d := fun k hk => by
    have hg := h1.good hk
    exact (h k (uses_loose hk)).2.1 d hg
  have h2 : CloOK env d e t := ⟨h1.nf, h1.res, fun k hk => (hl k hk).2.nd, fun k hk => by
    exact (h1.ent k hk).imp (h k hk).1 fun c => ((h k hk).2.1 d c).2⟩
  refine ⟨?_, clo_good.mpr h2⟩
  rw [h1.rb, h2.rb]
  exact clos_slots rfl fun k hk => ⟨_, _, get_slot (h1.good hk).nd, get_slot (hl k hk).2.nd,
    (hl k hk).1, (h1.good hk).wf⟩

/-- A closure with other entries, or with an instance, that it does not use. -/
theorem thunk_clo {env : Env} (e : Expr) (i : Inst) (s : List Val) : Eqv env (.thunk e i s) (clo e i s) := by
  refine ⟨?_, fun hg => clo_ok.mpr (thunk_ok hg)⟩
  intro d hg
  have h := (SlotsAt.of_thunk hg).ok
  exact ⟨by rw [h.rb, Val.rb], clo_good.mpr h⟩

/-! ## The machine's steps on closures -/

section Steps
variable {env : Env} {H : Val → Val → Prop}

theorem CloOK.sub {d : Nat} {e e' : Expr} {s : List Val} (h : CloOK env d e s) (hF : e'.hasFvar = false)
    (hr : Verify.Res env e') (hl : ∀ k, e'.hasLooseBVar k = true → e.hasLooseBVar k = true)
    (hu : ∀ k, uses e' k = true → uses e k = true) : CloOK env d e' s :=
  ⟨hF, hr, fun k hk => h.cov k (hl k hk), fun k hk => h.ent k (hu k hk)⟩

theorem CloOK.app {d : Nat} {f a : Expr} {s : List Val} (h : CloOK env d (.app f a) s) :
    CloOK env d f s ∧ CloOK env d a s := by
  have hF := h.nf; have hr := h.res
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  exact ⟨h.sub hF.1 hr.1 (fun k hk => by simp [Expr.hasLooseBVar, hk]) fun k => uses_app.1,
    h.sub hF.2 hr.2 (fun k hk => by simp [Expr.hasLooseBVar, hk]) fun k => uses_app.2⟩

theorem CloW.sub {e e' : Expr} {s : List Val} (h : CloW e s) (hl : ∀ k, e'.hasLooseBVar k = true → e.hasLooseBVar k = true)
    (hu : ∀ k, uses e' k = true → uses e k = true) : CloW e' s := ⟨fun k hk => h.cov k (hl k hk), fun k hk => h.ent k (hu k hk)⟩

theorem CloW.app {f a : Expr} {s : List Val} (h : CloW (.app f a) s) : CloW f s ∧ CloW a s :=
  ⟨h.sub (fun k hk => by simp [Expr.hasLooseBVar, hk]) fun k => uses_app.1, h.sub (fun k hk => by simp [Expr.hasLooseBVar, hk]) fun k => uses_app.2⟩

theorem clo_app (f a : Expr) (i : Inst) (s : List Val) :
    Eqv env (clo (.app f a) i s) (.app (clo f i s) [clo a i s]) := ⟨fun d hg => by
  have h := clo_good.mp hg
  obtain ⟨h1, h2⟩ := h.app
  refine ⟨?_, app_good (clo_good.mpr h1) (Goods.cons (clo_good.mpr h2) Goods.nil)⟩
  rw [Val.rb, rbs, rbs, h.rb, h1.rb, h2.rb, clos_app]; rfl,
  fun q => (clo_ok.mpr (clo_ok.mp q).app.1).app fun x hx => by rw [List.mem_singleton.mp hx]; exact clo_ok.mpr (clo_ok.mp q).app.2⟩

/-- An application node: its argument, as any value that means the same, goes on the stack. -/
theorem step_app {f a : Expr} {i : Inst} {s : List Val} {x : Val} (hx : Eqv env (clo a i s) x) (as : List Val) :
    MRed env H (.app (clo (.app f a) i s) as) (.app (clo f i s) (x :: as)) :=
  (((clo_app f a i s).app (.refl as)).trans ((eqv_app_app _ _ as).trans ((Eqv.refl _).app (.cons hx (.refl as))))).red

theorem clo_bvar (k : Nat) (i : Inst) (s : List Val) : Eqv env (clo (.bvar k) i s) (slot s k) := by
  refine ⟨?_, fun q => (clo_ok.mp q).good (by simp [Expr.hasLooseBVar])⟩
  intro d hg
  have h := clo_good.mp hg
  have hk := h.good (k := k) (by simp [Expr.hasLooseBVar])
  refine ⟨?_, hk⟩
  rw [h.rb]
  have hs : (rbs s)[k - 0]? = some (slot s k).rb := by rw [Nat.sub_zero, rbs_getElem?, get_slot hk.nd]; rfl
  exact instantiateList_bvar_of_get (Nat.zero_le k) hs (Val.rb_closed _ hk.wf)

theorem clo_const (c : Name) (us : List Level) (i : Inst) (s : List Val) :
    Eqv env (clo (.const c us) i s) (.const c (us.map (Level.subst i.ps i.us))) := by
  refine ⟨?_, fun _ => Val.ok_const _ _⟩
  intro d hg
  have h := clo_good.mp hg
  have hr := h.res
  refine ⟨?_, ⟨⟨trivial, rfl, by rw [Val.Res]; simpa only [Verify.Res, Expr.constsResolve] using hr⟩, trivial⟩⟩
  rw [h.rb]; simp [Val.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem clo_lit (l : Literal) (i : Inst) (s : List Val) : Eqv env (clo (.lit l) i s) (.lit l) := by
  refine ⟨?_, fun _ => Val.ok_lit _⟩
  intro d hg
  have h := clo_good.mp hg
  refine ⟨?_, ⟨⟨trivial, rfl, by rw [Val.Res]; exact h.res⟩, trivial⟩⟩
  rw [h.rb]; simp [Val.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem clo_sort (u : Level) (i : Inst) (s : List Val) :
    Eqv env (clo (.sort u) i s) (.sort (u.subst i.ps i.us)) := by
  refine ⟨?_, fun _ => ⟨trivial, rfl⟩⟩
  intro d hg
  have h := clo_good.mp hg
  refine ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  rw [h.rb]; simp [Val.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem clo_proj (n : Name) (j : Nat) (e : Expr) (i : Inst) (s : List Val) :
    Eqv env (clo (.proj n j e) i s) (.proj n j (clo e i s)) := by
  refine ⟨?_, fun q => Val.ok_proj.mpr (clo_ok.mpr ((clo_ok.mp q).sub (fun k hk => by simpa [Expr.hasLooseBVar] using hk) fun k => uses_proj))⟩
  intro d hg
  have h := clo_good.mp hg
  have hF := h.nf; have hr := h.res
  simp only [Expr.hasFvar] at hF
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have h1 : CloOK env d e s := h.sub hF hr.2 (fun k hk => by simpa [Expr.hasLooseBVar] using hk) fun k => uses_proj
  exact ⟨by rw [Val.rb, h.rb, h1.rb, clos_proj], proj_good hr.1 (clo_good.mpr h1)⟩

/-- The value of a lambda node under any environment that agrees with `s`. -/
theorem clo_lam (ty b : Expr) (i : Inst) (s : List Val) :
    Eqv env (clo (.lam ty b) i s) (.lam ty b (instFor (.lam ty b) i) (pick (uses (.lam ty b)) 0 s)) := by
  refine ⟨?_, fun q => Val.ok_lam.mpr (Val.ok_thunk.mp q)⟩
  intro d hg
  have h := SlotsAt.of_thunk hg
  refine ⟨by rw [clo, Val.rb, Val.rb], ⟨⟨?_, rfl, ?_⟩, ?_⟩⟩
  · rw [Val.WF]; exact ⟨h.cov, h.wfs⟩
  · rw [Val.Res]; exact ⟨h.res, h.ress⟩
  · rw [Val.Below]; exact ⟨h.nf, h.bel⟩

theorem lam_clo (ty b : Expr) (i : Inst) (s : List Val) :
    Eqv env (.lam ty b i s) (clo (.lam ty b) i s) := by
  refine ⟨?_, fun q => clo_ok.mpr (thunk_ok (i := i) (Val.ok_thunk.mpr (Val.ok_lam.mp q)))⟩
  intro d hg
  have h := (SlotsAt.of_lam hg).ok
  exact ⟨by rw [h.rb, Val.rb], clo_good.mpr h⟩

theorem pi_clo (ty b : Expr) (i : Inst) (s : List Val) :
    Eqv env (.pi ty b i s) (clo (.forallE ty b) i s) := by
  refine ⟨?_, fun q => clo_ok.mpr (thunk_ok (i := i) (Val.ok_thunk.mpr (by have q := q.1; rwa [Val.WF] at q)))⟩
  intro d hg
  have hw := hg.wf; have hr := hg.res; have hb := hg.below
  rw [Val.WF] at hw; rw [Val.Res] at hr; rw [Val.Below] at hb
  have h := (SlotsAt.mk hw.1 hw.2 hr.1 hr.2 hb.1 hb.2).ok
  exact ⟨by rw [h.rb, Val.rb], clo_good.mpr h⟩

/-- A body whose environment starts with `x`, over the trimmed or the whole of the rest. -/
theorem body_eqv {e b : Expr} {i : Inst} {s : List Val} {x : Val}
    (hl : ∀ k, uses b (k + 1) = true → uses e k = true)
    (hp : b.hasLevelParam = true → e.hasLevelParam = true) :
    Eqv env (.thunk b (instFor e i) (x :: pick (uses e) 0 s)) (clo b i (x :: s)) := by
  refine (thunk_clo _ _ _).trans ?_
  rw [clo_congr (j := i) (t := x :: s)]
  · exact .refl _
  · intro h; unfold instFor; rw [hp h]; rfl
  · intro k hk
    cases k with
    | zero => rfl
    | succ k => rw [slot_succ, slot_succ, slot_uses (hl k hk)]

/-- **β**: the first argument enters the environment. -/
theorem step_beta (ty b : Expr) (i : Inst) (s : List Val) (x : Val) (as : List Val) :
    MRed env H (.app (clo (.lam ty b) i s) (x :: as)) (.app (clo b i (x :: s)) as) :=
  ((clo_lam ty b i s).app (.refl _)).red.trans ((MRed.beta _ _ _ _ _ _).trans
    ((body_eqv (fun _ => uses_lam) fun h => by simp [Expr.hasLevelParam, h]).app (.refl _)).red)

/-- **ζ**: the value of the `let`, as any value that means the same, enters the environment. -/
theorem step_zeta {ty v b : Expr} {i : Inst} {s : List Val} {x : Val} (hx : Eqv env (clo v i s) x) (as : List Val) :
    MRed env H (.app (clo (.letE ty v b) i s) as) (.app (clo b i (x :: s)) as) := by
  refine .head as ((MRed.zeta _ _ _ _ _).trans (Eqv.red ?_))
  refine (body_eqv (fun _ => uses_let.2) fun h => by simp [Expr.hasLevelParam, h]).trans ?_
  refine clo_eqv fun k _ => ?_
  cases k with
  | zero =>
    refine ⟨(fun h => nomatch h), (thunk_clo _ _ _).trans ?_⟩
    rw [clo_congr (j := i) (t := s)]
    · exact hx
    · intro h; unfold instFor; simp [Expr.hasLevelParam, h]
    · intro k hk; exact slot_uses (uses_let.1 hk)
  | succ k => exact EqvD.refl _

theorem step_bvar (k : Nat) (i : Inst) (s as : List Val) :
    MRed env H (.app (clo (.bvar k) i s) as) (.app (slot s k) as) := ((clo_bvar k i s).app (.refl _)).red

theorem step_const (c : Name) (us : List Level) (i : Inst) (s as : List Val) :
    MRed env H (.app (clo (.const c us) i s) as) (.app (.const c (us.map (Level.subst i.ps i.us))) as) :=
  ((clo_const c us i s).app (.refl _)).red

/-- **δ** -/
theorem step_delta {c : Name} {us : List Level} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hf : env.find? c = some (.defnInfo cv value hint)) (hl : us.length = cv.levelParams.length) (as : List Val) :
    MRed env H (.app (.const c us) as) (.app (clo value (Inst.mk' cv.levelParams us) []) as) :=
  .head as ((MRed.delta hf hl).trans (thunk_clo _ _ _).red)

/-- A head that is itself applied: its arguments go before those on the stack. -/
theorem step_push (h : Val) (as bs : List Val) : MRed env H (.app (.app h as) bs) (.app h (as ++ bs)) :=
  (eqv_app_app h as bs).red

/-- The head's own reduct takes its place. -/
theorem step_head {x y : Val} (h : MRed env H x y) (as : List Val) : MRed env H (.app x as) (.app y as) := .head as h

/-- **ι**: the rule's body under the parameters, motives, minors and the constructor's fields. -/
theorem step_iota {c : Name} {us : List Level} {all : List Val} {m₀ m : Val} {cj : Name} {usj : List Level}
    {margs : List Val} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {cvj : ConstantVal} {cnP cnF : Nat} {cT : Name} {rl : RecRule}
    (h1 : env.find? c = some (.recInfo cv mI rP isK rules)) (h2 : us.length = cv.levelParams.length)
    (h3 : (Expr.peelPis (mI + 1) cv.type).isSome = true) (h4 : all[mI]? = some m₀) (h5 : MRed env H m₀ m)
    (h6 : m.headArgs = (.const cj usj, margs)) (h7 : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (h8 : rules.find? (fun r' => r'.ctor == cj) = some rl) (h9 : margs.length = cnP + rl.nfields)
    (h10 : case3Static env isK cT (fireLevels rl cv.levelParams us cvj.levelParams) = false) :
    MRed env H (.app (.const c us) all) (.app (clo (rl.rhs.lamBody (rP + rl.nfields)) (Inst.mk' cv.levelParams us)
      (all.take rP ++ margs.drop cnP).reverse) (all.drop (mI + 1))) :=
  (MRed.iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans ((thunk_clo _ _ _).app (.refl _)).red

end Steps

/-! ## `eval` and closures -/

theorem instFor_const {c : Name} {us : List Level} {i j : Inst} (h : instFor (.const c us) i = instFor (.const c us) j) :
    us.map (Level.subst i.ps i.us) = us.map (Level.subst j.ps j.us) := by
  have h1 := instLevels_for (.const c us) i
  have h2 := instLevels_for (.const c us) j
  rw [h] at h1
  have := h1.symm.trans h2
  simpa [Expr.instantiateLevelParams] using this

theorem instFor_sort {u : Level} {i j : Inst} (h : instFor (.sort u) i = instFor (.sort u) j) :
    u.subst i.ps i.us = u.subst j.ps j.us := by
  have h1 := instLevels_for (.sort u) i
  have h2 := instLevels_for (.sort u) j
  rw [h] at h1
  have := h1.symm.trans h2
  simpa [Expr.instantiateLevelParams] using this

theorem trimFor_congr {e : Expr} {f g : Frame} (hi : instFor e f.inst = instFor e g.inst)
    (hs : ∀ k, (nmask e).keep k = true → slot f.slots k = slot g.slots k) : trimFor e f = trimFor e g := by
  unfold trimFor
  rw [trimGo_eq, trimGo_eq, pick_congr f.slots g.slots 0 fun k hk => hs k (by simpa using hk)]
  exact congrArg (Frame.mk · _) hi

/-- **`eval` looks at what the mask keeps only.** -/
theorem eval_congr : ∀ (e : Expr) (f g : Frame), instFor e f.inst = instFor e g.inst →
    (∀ k, (nmask e).keep k = true → slot f.slots k = slot g.slots k) → eval e f = eval e g := by
  intro e
  induction e with
  | bvar k =>
    intro f g _ hs
    have h := hs k (Mask.keep_bvar k)
    have key : ∀ f : Frame, f.lookup k = if (slot f.slots k).isDummy then none else some (slot f.slots k) := fun f => by
      unfold Frame.lookup slot
      cases f.slots[k]? <;> rfl
    rw [eval, eval, key, key, h]
  | fvar _ _ => intro f g _ _; rw [eval, eval]
  | sort u => intro f g hi _; rw [eval, eval, instFor_sort hi]
  | const c us => intro f g hi _; rw [eval, eval, instFor_const hi]
  | lit l => intro f g _ _; rw [eval, eval]
  | lam ty b _ _ => intro f g hi hs; rw [eval, eval, trimFor_congr hi hs]
  | forallE ty b _ _ => intro f g hi hs; rw [eval, eval, trimFor_congr hi hs]
  | letE ty v b _ _ _ => intro f g hi hs; rw [eval, eval, trimFor_congr hi hs]
  | app h a _ _ => intro f g hi hs; rw [eval, eval, trimFor_congr hi hs]
  | proj s i e ih =>
    intro f g hi hs
    rw [eval, eval, ih f g hi fun k hk => hs k ?_]
    show ((nmask e).clip (rng e)).keep k = true
    by_cases hr : rng e ≤ 63
    · exact Mask.keep_clip (keep_rng hk hr) hk
    · unfold Mask.clip; rw [ite_eq_right hr]; exact hk

/-- **What `eval` makes of a node stands for its closure**, if the frame has, where the mask keeps
an entry, the closure's one, or one that means the same, or none beyond the node's range. -/
theorem eval_eqv {env : Env} {e : Expr} {i : Inst} {s : List Val} {fr : Frame} {v : Val}
    (h : eval e fr = some v) (hi : instFor e i = instFor e fr.inst)
    (hs : ∀ k, uses e k = true → EqvD env (slot s k) (slot fr.slots k))
    (ho : ∀ k, (nmask e).keep k = true → uses e k = false → slot fr.slots k = .dummy) : Eqv env (clo e i s) v := by
  have e1 : clo e i s = clo e fr.inst s := by unfold clo; rw [hi]
  rw [e1]
  rw [eval_congr e fr ⟨fr.inst, pick (uses e) 0 fr.slots⟩ rfl fun k hk => ?_] at h
  · refine (clo_eqv hs).trans ⟨fun d hg => ?_, fun hg => ?_⟩
    · have hsl := (clo_good.mp hg).slots
      obtain ⟨h1, h2⟩ := eval_good (d := d) ⟨hsl.wfs, hsl.cov⟩ hsl.res hsl.nf hsl.ress hsl.bel h
      refine ⟨?_, h2⟩
      rw [h1, clo, Val.rb]
      unfold Frame.rb clos
      rw [instLevels_for]
    · obtain ⟨h1, h2⟩ := Val.ok_thunk.mp hg
      exact (eval_rb ⟨h2, h1⟩ h).2
  · show _ = slot (pick (uses e) 0 fr.slots) k
    rw [slot_pick, Nat.zero_add]
    cases hu : uses e k with
    | true => rfl
    | false => exact ho k hk hu

end NM

#print axioms NM.eval_eqv
#print axioms NM.step_iota
#print axioms NM.step_zeta
