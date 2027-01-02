import ConPanqueque.Lift.Checker.Stores
import ConPanqueque.NM.L2.Subst

/-!
# the depth words

Every row of a value (`+12`), of a frame (`+4`) and every far cell (`+16`) holds a depth.  `DepV`, `FarD`: these words
are depths `dv`, `df` that satisfy the equations of the model's `Val.vd`; `DepV.eq`: so they are the model's depths.
A value's depth is at most its id, so no depth word overflows.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ne_of_toNat align8_toNat ld32_congr addK lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FW FCell FRep FarOK farL fPack vdOf fvdOf absV absF internV mkApp2)

variable {σ : Type}

/-- The far cells: `2^25` rows of 32 B. -/
def FCB : W := 142807662592
def rowC (c : Nat) : W := FCB + nw c <<< (5 : Nat)

/-- The words of the far cells. -/
def AreaFC (a : W) : Prop := 142807662592 ≤ a.toNat ∧ a.toNat < 142807662592 + 2 ^ 30

theorem rowC_toNat {c : Nat} (h : c < 2 ^ 25) : (rowC c).toNat = 142807662592 + 32 * c := by
  have e : FCB.toNat = 142807662592 := rfl
  have h1 : (nw c).toNat = c := nw_toNat (by omega)
  simp only [rowC, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1, e]; omega

/-! ### Depths of ids -/

/-- The depth of a list of values. -/
def depL (dv : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => max (dv x) (depL dv xs)

theorem depL_le {dv : Nat → Nat} {n : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, dv x ≤ n) → depL dv l ≤ n
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.max_le.mpr ⟨h _ List.mem_cons_self, depL_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem depL_append {dv : Nat → Nat} : ∀ (l l' : List Nat), depL dv (l ++ l') = max (depL dv l) (depL dv l')
  | [], l' => (Nat.max_eq_right (Nat.zero_le _)).symm
  | x :: l, l' => by simp only [List.cons_append, depL, depL_append l l', Nat.max_assoc]

theorem depL_congr {dv dv' : Nat → Nat} : ∀ {l : List Nat}, (∀ x ∈ l, dv' x = dv x) → depL dv' l = depL dv l
  | [], _ => rfl
  | x :: l, h => by simp only [depL, h x List.mem_cons_self, depL_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem depL_filter {dv : Nat → Nat} (z : dv 0 = 0) : ∀ l : List Nat, depL dv (l.filter (· ≠ 0)) = depL dv l
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    by_cases h : x = 0
    · subst h; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, depL, z, depL_filter z l]; omega
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, depL, depL_filter z l]

/-- The depth of a row, from the depths of what it names. -/
def rowDep (dv df : Nat → Nat) : VRec → Nat
  | .var l _ => l + 1
  | .lam _ f | .pi _ f | .thunk _ f => df f
  | .app h as => max (dv h) (depL dv as)
  | .proj _ _ v => dv v
  | _ => 0

theorem mstep_nw {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) {g : W → W} {x : W} (h : g x = nw b) : mstep g (nw a) x = nw (max a b) := by
  unfold mstep
  rw [h]
  by_cases q : a < b
  · rw [ite_eq_left (by rw [BitVec.lt_def, nw_toNat ha, nw_toNat hb]; exact q), Nat.max_eq_right (by omega)]
  · rw [ite_eq_right (by rw [BitVec.lt_def, nw_toNat ha, nw_toNat hb]; exact q), Nat.max_eq_left (by omega)]

/-- The loop over the words of a list gives the depth of the list. -/
theorem mstep_fold {dv : Nat → Nat} {V : Nat → W} {g' : W → W} : ∀ {l : List Nat} {a : Nat}, a < 2 ^ 32 → (∀ x ∈ l, dv x < 2 ^ 32) →
    (∀ x ∈ l, g' (V x) = nw (dv x)) → (l.map V).foldl (mstep g') (nw a) = nw (max a (depL dv l))
  | [], a, _, _, _ => by simp [depL]
  | x :: l, a, ha, h, hg => by
    have hx := h x List.mem_cons_self
    rw [List.map_cons, List.foldl_cons, mstep_nw ha hx (hg x List.mem_cons_self),
      mstep_fold (dv := dv) (by omega) (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => hg y (List.mem_cons_of_mem _ hy)), depL, Nat.max_assoc]

/-- **The depth words of the rows.** -/
structure DepV (C : Ctx) (m : W → W) (I : IdMap) (fs : NM.L2.State) (dv df : Nat → Nat) : Prop where
  z : dv 0 = 0
  vw : ∀ v, 0 < v → v < fs.vals.size → ld32 C m (rowV (I.V v) + 12) = some (nw (dv v))
  fw : ∀ f, f < fs.frames.size → ld32 C m (rowF (I.F f) + 4) = some (nw (df f))
  le : ∀ v, v < fs.vals.size → dv v ≤ v
  row : ∀ v r, 0 < v → fs.vals[v]? = some r → dv v = rowDep dv df r
  fr : ∀ f r, fs.frames[f]? = some r → df f = depL dv r.slots
  tw : ∀ n f, I.T n f ≠ 0 → ld32 C m (rowV (I.T n f) + 12) = some (nw (df f))

/-- **The depth words of the far cells.** -/
structure FarD (C : Ctx) (m : W → W) (cells : Array FCell) (nv : Nat) (dv : Nat → Nat) : Prop where
  sz : cells.size ≤ 2 ^ 25
  lt : ∀ c, c < cells.size → ∀ x ∈ farL cells c, x < nv
  rd : ∀ c, 0 < c → c < cells.size → ld32 C m (rowC c + 16) = some (nw (depL dv (farL cells c)))

/-- Where the depth words of the rows of `fs` are. -/
def DepR (I : IdMap) (fs : NM.L2.State) (a : W) : Prop :=
  (2 ^ 33 ≤ a.toNat ∧ a.toNat < 12884901888 ∧ a.toNat % 32 = 8) ∨ ∃ f, f < fs.frames.size ∧ a = rowF (I.F f)

/-- Where the depth words of `fs` are. -/
def DepA (I : IdMap) (fs : NM.L2.State) (a : W) : Prop :=
  (2 ^ 33 ≤ a.toNat ∧ a.toNat < 12884901888 ∧ a.toNat % 32 = 8) ∨ (∃ f, f < fs.frames.size ∧ a = rowF (I.F f)) ∨ AreaFC a

section
variable {C : Ctx} {m m' : W → W} {I I' : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs fs' : NM.L2.State}
  {dv df : Nat → Nat}

theorem Stores.vw_al (hs : Stores C m I S F cells nn fs) {v : Nat} (h0 : 0 < v) (h1 : v < fs.vals.size) :
    (rowV (I.V v) + 12).toNat = 32 * (I.V v).toNat + 12 ∧ 2 ^ 33 ≤ 32 * (I.V v).toNat ∧ 32 * (I.V v).toNat + 32 ≤ 12884901888 := by
  have h2 := hs.vf.ids.V_lo v h0 h1
  have h3 := hs.vf.ids.V_hi v h0 h1
  have r0 := rowV_toNat (i := I.V v) h3
  exact ⟨by rw [← r0]; exact addK _ 12 (by omega), by omega, by omega⟩

theorem Stores.tw_al (hs : Stores C m I S F cells nn fs) {n f : Nat} (h0 : I.T n f ≠ 0) :
    (rowV (I.T n f) + 12).toNat = 32 * (I.T n f).toNat + 12 ∧ 2 ^ 33 ≤ 32 * (I.T n f).toNat ∧ 32 * (I.T n f).toNat + 32 ≤ 12884901888 := by
  obtain ⟨h2, h3, h4, -⟩ := hs.taux h0
  have r0 := rowV_toNat (i := I.T n f) (by omega)
  exact ⟨by rw [← r0]; exact addK _ 12 (by omega), by omega, by omega⟩

theorem Stores.fw_al (hs : Stores C m I S F cells nn fs) {f : Nat} (hf : f < fs.frames.size) :
    (rowF (I.F f)).toNat = 8 * (I.F f).toNat ∧ (rowF (I.F f) + 4).toNat = 8 * (I.F f).toNat + 4 ∧
      align8 (rowF (I.F f) + 4) = rowF (I.F f) := by
  obtain ⟨i, -, e, hi⟩ := hs.ff.get hs.fra hf
  have q := (chain_mem hs.fra.chain hi).2
  have := hs.fra.n1
  have r0 := rowF_toNat (i := I.F f) (by omega)
  have r4 : (rowF (I.F f) + 4).toNat = 8 * (I.F f).toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
  exact ⟨r0, r4, BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)⟩

theorem FarD.frame (h : FarD C m cells fs.vals.size dv) (hm : ∀ a, AreaFC a → m' a = m a) : FarD C m' cells fs.vals.size dv :=
  ⟨h.sz, h.lt, fun c h0 h1 => by
    have := h.sz
    have r0 := rowC_toNat (c := c) (by omega)
    have r16 : (rowC c + 16).toNat = 142807662592 + 32 * c + 16 := by rw [← r0]; exact addK _ 16 (by omega)
    have q := align8_toNat (rowC c + 16)
    exact (ld32_congr (by omega) (hm _ ⟨by omega, by omega⟩)).trans (h.rd c h0 h1)⟩

/-- The depth words stay when no word of theirs is written. -/
theorem DepV.frame (h : DepV C m I fs dv df) (hs : Stores C m I S F cells nn fs) (hx : IdExt I I' fs) (hv : fs'.vals = fs.vals)
    (hf : fs'.frames = fs.frames) (hm : ∀ a, DepR I fs a → m' a = m a) (hT : I'.T = I.T := by rfl) : DepV C m' I' fs' dv df where
  z := h.z
  vw := fun v h0 h1 => by
    rw [hv] at h1
    obtain ⟨r12, a1, a2⟩ := hs.vw_al h0 h1
    have q := align8_toNat (rowV (I.V v) + 12)
    rw [hx.V v h1]
    exact (ld32_congr (by omega) (hm _ (.inl ⟨by omega, by omega, by omega⟩))).trans (h.vw v h0 h1)
  fw := fun f h1 => by
    rw [hf] at h1
    obtain ⟨-, r4, al⟩ := hs.fw_al h1
    rw [hx.F f h1]
    exact (ld32_congr (by omega) (hm _ (.inr ⟨f, h1, al⟩))).trans (h.fw f h1)
  le := fun v h1 => h.le v (by rwa [hv] at h1)
  row := fun v r h0 h1 => h.row v r h0 (by rwa [hv] at h1)
  fr := fun f r h1 => h.fr f r (by rwa [hf] at h1)
  tw := fun n f h0 => by
    rw [hT] at h0 ⊢
    obtain ⟨r12, a1, a2⟩ := hs.tw_al h0
    have q := align8_toNat (rowV (I.T n f) + 12)
    exact (ld32_congr (by omega) (hm _ (.inl ⟨by omega, by omega, by omega⟩))).trans (h.tw n f h0)

theorem DepV.lt (h : DepV C m I fs dv df) (hs : Stores C m I S F cells nn fs) {v : Nat} (h1 : v < fs.vals.size) : dv v < 2 ^ 32 := by
  have := h.le v h1
  rcases Nat.eq_zero_or_pos v with rfl | h0
  · omega
  · have := hs.vf.ids.V_lo v h0 h1; have := hs.vf.ids.V_hi v h0 h1; omega

theorem DepV.fle (h : DepV C m I fs dv df) (hs : Stores C m I S F cells nn fs) {f : Nat} (h1 : f < fs.frames.size) : df f < fs.vals.size := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt h1
  have h0 := (Array.getElem?_eq_some_iff.mp hs.vf.v0).1
  rw [h.fr f r hr]
  have := depL_le (dv := dv) (n := fs.vals.size - 1) (l := r.slots) fun x hx => by
    have := (hs.ff.ok f r hr).slots x hx; have := h.le x this; omega
  omega

theorem DepV.rle (h : DepV C m I fs dv df) (hs : Stores C m I S F cells nn fs) {r : VRec} (hr : Rng fs.vals.size fs.frames.size nn r)
    (hl : ∀ l ty, r = .var l ty → l < fs.vals.size) : rowDep dv df r ≤ fs.vals.size := by
  have k : ∀ v, v < fs.vals.size → dv v ≤ fs.vals.size := fun v hv => Nat.le_trans (h.le v hv) (Nat.le_of_lt hv)
  cases r <;> simp only [rowDep, Rng] at hr ⊢ <;> try exact Nat.zero_le _
  case var l ty => exact hl l ty rfl
  case app hd as => exact Nat.max_le.mpr ⟨k _ hr.1.2, depL_le fun x hx => k x (hr.2 x hx).2⟩
  case proj => exact k _ hr.2.2.2
  all_goals exact Nat.le_of_lt (h.fle hs hr.2)

/-- **A new value.** -/
theorem DepV.push {r : VRec} (h : DepV C m I fs dv df) (hs : Stores C m I S F cells nn fs) (hx : IdExt I I' fs)
    (hr : Rng fs.vals.size fs.frames.size nn r) (hl : ∀ l ty, r = .var l ty → l < fs.vals.size)
    (hv : fs'.vals = fs.vals.push r) (hf : fs'.frames = fs.frames)
    (hw : ld32 C m' (rowV (I'.V fs.vals.size) + 12) = some (nw (rowDep dv df r)))
    (ho : ∀ i : W, 2 ^ 28 < i.toNat → i.toNat < S.n → ld32 C m' (rowV i + 12) = ld32 C m (rowV i + 12))
    (hF : ∀ f, f < fs.frames.size → m' (rowF (I.F f)) = m (rowF (I.F f))) (hT : I'.T = I.T := by rfl) :
    ∃ dv', (∀ v, v < fs.vals.size → dv' v = dv v) ∧ DepV C m' I' fs' dv' df := by
  let dv' : Nat → Nat := fun v => if v = fs.vals.size then rowDep dv df r else dv v
  have old : ∀ v, v < fs.vals.size → dv' v = dv v := fun v hv => ite_eq_right (by omega)
  have new : dv' fs.vals.size = rowDep dv df r := ite_eq_left rfl
  have h0 := (Array.getElem?_eq_some_iff.mp hs.vf.v0).1
  have rc : ∀ r', Rng fs.vals.size fs.frames.size nn r' → rowDep dv' df r' = rowDep dv df r' := fun r' q => by
    cases r' <;> simp only [rowDep, Rng] at q ⊢
    case app hd as => rw [old _ q.1.2, depL_congr fun x hx => old x (q.2 x hx).2]
    case proj => exact old _ q.2.2.2
  refine ⟨dv', old, (old 0 h0).trans h.z, fun v v0 v1 => ?_, fun f h1 => ?_, fun v v1 => ?_, fun v r' v0 h1 => ?_, fun f r' h1 => ?_, fun n f h0 => ?_⟩
  · rw [hv, Array.size_push] at v1
    by_cases e : v = fs.vals.size
    · subst e; rw [new]; exact hw
    · have q1 := hs.vf.ids.V_lo v v0 (by omega)
      rw [old v (by omega), hx.V v (by omega), ho _ (by omega) (hs.vf.lt v v0 (by omega))]; exact h.vw v v0 (by omega)
  · rw [hf] at h1
    obtain ⟨-, r4, al⟩ := hs.fw_al h1
    rw [hx.F f h1]
    exact (ld32_congr (by omega) (by rw [al]; exact hF f h1)).trans (h.fw f h1)
  · rw [hv, Array.size_push] at v1
    by_cases e : v = fs.vals.size
    · subst e; rw [new]; exact h.rle hs hr hl
    · rw [old v (by omega)]; exact h.le v (by omega)
  · rw [hv] at h1
    rcases NM.L2.get_push_cases h1 with h1 | ⟨rfl, rfl⟩
    · rw [rc r' (hs.vf.rng v r' v0 h1), old v (Array.getElem?_eq_some_iff.mp h1).1]; exact h.row v r' v0 h1
    · rw [rc r' hr, new]
  · rw [hf] at h1
    rw [depL_congr fun x hx => old x ((hs.ff.ok f r' h1).slots x hx)]; exact h.fr f r' h1
  · rw [hT] at h0 ⊢
    obtain ⟨t1, t2, -⟩ := hs.taux h0
    rw [ho _ t1 t2]; exact h.tw n f h0

theorem FarD.push {dv' : Nat → Nat} {nv' : Nat} (h : FarD C m cells fs.vals.size dv) (hm : ∀ a, AreaFC a → m' a = m a)
    (hv : fs.vals.size ≤ nv') (hd : ∀ v, v < fs.vals.size → dv' v = dv v) : FarD C m' cells nv' dv' := by
  have h := h.frame hm
  exact ⟨h.sz, fun c hc x hx => Nat.lt_of_lt_of_le (h.lt c hc x hx) hv, fun c h0 h1 => by
    rw [depL_congr fun x hx => hd x (h.lt c h1 x hx)]; exact h.rd c h0 h1⟩

/-- **A new frame.** -/
theorem DepV.pushF {r : FRec} (h : DepV C m I fs dv df) (hs : Stores C m I S F cells nn fs) (hx : IdExt I I' fs) (hV : I'.V = I.V)
    (hfs : fs' = { fs with frames := fs.frames.push r }) (hw : ld32 C m' (rowF (I'.F fs.frames.size) + 4) = some (nw (depL dv r.slots)))
    (hm : ∀ a, DepA I fs a → m' a = m a) (hT : I'.T = I.T := by rfl) : ∃ df', DepV C m' I' fs' dv df' := by
  let df' : Nat → Nat := fun f => if f = fs.frames.size then depL dv r.slots else df f
  have old : ∀ f, f < fs.frames.size → df' f = df f := fun f hf => ite_eq_right (by omega)
  have new : df' fs.frames.size = depL dv r.slots := ite_eq_left rfl
  have key : DepV C m' I' fs dv df := h.frame hs hx rfl rfl (fun a ha => hm a (ha.imp id .inl)) hT
  subst hfs
  refine ⟨df', h.z, key.vw, fun f h1 => ?_, h.le, fun v r' v0 h1 => ?_, fun f r' h1 => ?_, fun n f h0 => ?_⟩
  · have h1 : f < (fs.frames.push r).size := h1
    rw [Array.size_push] at h1
    by_cases e : f = fs.frames.size
    · subst e; rw [new]; exact hw
    · rw [old f (by omega)]; exact key.fw f (by omega)
  · have hr := hs.vf.rng v r' v0 h1
    rw [h.row v r' v0 h1]
    cases r' <;> simp only [rowDep, Rng] at hr ⊢ <;> exact (old _ hr.2).symm
  · rcases NM.L2.get_push_cases h1 with h1 | ⟨rfl, rfl⟩
    · rw [old f (Array.getElem?_eq_some_iff.mp h1).1]; exact h.fr f r' h1
    · exact new
  · rw [old f (hs.taux (n := n) (f := f) (by rw [← hT]; exact h0)).2.2.2]; exact key.tw n f h0

/-- **The depths are the model's.** -/
theorem DepV.eq (h : DepV C m I fs dv df) (hwf : fs.WF) :
    (∀ v, v < fs.vals.size → dv v = vdOf fs v) ∧ ∀ f, f < fs.frames.size → df f = fvdOf fs f := by
  have lst : ∀ l : List Nat, (∀ x ∈ l, dv x = vdOf fs x) → depL dv l = NM.vds (l.map (absV fs)) := by
    intro l
    induction l with
    | nil => intro _; rw [List.map_nil, NM.vds]; rfl
    | cons x l ih =>
      intro q
      rw [List.map_cons, NM.vds, depL, q x List.mem_cons_self, ih fun y hy => q y (List.mem_cons_of_mem _ hy)]; rfl
  have hv : ∀ v, v < fs.vals.size → dv v = vdOf fs v := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
      intro hl
      rcases Nat.eq_zero_or_pos v with rfl | h0
      · rw [h.z, vdOf, NM.L2.absV_eq (r := .none) (fun x hx => by simp [NM.L2.VRec.kids] at hx) hwf.v0]; simp [NM.L2.absRow, NM.Val.vd]
      obtain ⟨r, hr⟩ := NM.L2.get_of_lt hl
      have hrow := hwf.rows v r hr
      have hk := hrow.kids
      have fk : ∀ f, NM.L2.FrOK fs v f → f < fs.frames.size := fun f ⟨_, q, _⟩ => (Array.getElem?_eq_some_iff.mp q).1
      have env : ∀ f, (∀ x ∈ NM.L2.kidsF fs.frames f, x < v) → f < fs.frames.size → df f = NM.vds (NM.L2.absEnv fs.atoms fs.frames (absV fs) f).2 := by
        intro f q hf
        obtain ⟨fr, hfr⟩ := NM.L2.get_of_lt hf
        rw [NM.L2.kidsF_of hfr] at q
        rw [NM.L2.absEnv_of hfr, h.fr f fr hfr]
        exact lst _ fun x hx => ih x (q x hx) (by have := q x hx; omega)
      rw [h.row v r h0 hr, vdOf, NM.L2.absV_eq hk hr]
      cases r with
      | none => rfl
      | sort | lit | const | var => simp only [rowDep, NM.L2.absRow, NM.Val.vd]
      | app hd as =>
        simp only [rowDep, NM.L2.absRow, NM.Val.vd]
        rw [ih hd hrow.1.1.2 (by have := hrow.1.1.2; omega), lst as fun x hx => ih x (hrow.1.2 x hx).2 (by have := (hrow.1.2 x hx).2; omega)]; rfl
      | proj s i u =>
        simp only [rowDep, NM.L2.absRow, NM.Val.vd]
        exact ih u hrow.2 (by have := hrow.2; omega)
      | thunk n f => simp only [rowDep, NM.L2.absRow, NM.Val.vd]; exact env f hk (fk f hrow.2)
      | lam n f =>
        obtain ⟨⟨e, a, b, he, hro⟩, hf⟩ := hrow
        have hn : NM.L2.absN fs.atoms fs.nodes n = _ := NM.L2.absN_eq (hwf.nodes.kids n e he) he
        rw [hro] at hn
        simp only [rowDep, NM.L2.absRow, hn, NM.L2.absNRow, NM.Val.vd]; exact env f hk (fk f hf)
      | pi n f =>
        obtain ⟨⟨e, a, b, he, hro⟩, hf⟩ := hrow
        have hn : NM.L2.absN fs.atoms fs.nodes n = _ := NM.L2.absN_eq (hwf.nodes.kids n e he) he
        rw [hro] at hn
        simp only [rowDep, NM.L2.absRow, hn, NM.L2.absNRow, NM.Val.vd]; exact env f hk (fk f hf)
  refine ⟨hv, fun f hf => ?_⟩
  obtain ⟨fr, hfr⟩ := NM.L2.get_of_lt hf
  rw [h.fr f fr hfr, fvdOf, NM.L2.absF_of hfr]
  exact lst _ fun x hx => hv x ((hwf.frames f fr hfr).2 x hx)

end

/-- The high half of a row's second word. -/
theorem ld32_hiW {C : Ctx} {m : W → W} {a k vd : W} (ha : a.toNat % 8 = 0) (hd : C.dom a = true) (h1 : a.toNat < 2 ^ 63)
    (e : m a = k ||| vd <<< (32 : Nat)) (hk : k.toNat < 2 ^ 32) (hv : vd.toNat < 2 ^ 32) : ld32 C m (a + 4) = some vd := by
  have a4 : (a + 4).toNat = a.toNat + 4 := addK _ 4 (by omega)
  have al : align8 (a + 4) = a := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  rw [ld32_eq C _ (by omega), al, ite_eq_left hd, ite_eq_right (by omega), e]
  refine congrArg some (BitVec.eq_of_toNat_eq ?_)
  have h2 : (vd <<< (32 : Nat)).toNat = 2 ^ 32 * vd.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h3 := Nat.two_pow_add_eq_or_of_lt hk vd.toNat
  simp only [hi32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_or, h2]
  rw [Nat.or_comm, ← h3, BitVec.toNat_ofNat]; omega

/-- The depth that `intern` is given is the row's. -/
theorem DepV.vd_row {C : Ctx} {m : W → W} {I : IdMap} {nn : Nat} {fs : NM.L2.State}
    {dv df : Nat → Nat} (h : DepV C m I fs dv df) {r : VRec} {tag a b k vd : W} (hr : Rng fs.vals.size fs.frames.size nn r)
    (hk : toKey I r = .row tag a b k) (hvd : VdIs C m tag a b vd) : vd = nw (rowDep dv df r) := by
  obtain ⟨v1, v2, v3, v4⟩ := hvd
  cases r <;> simp only [toKey, VKey.row.injEq, reduceCtorEq] at hk <;> simp only [Rng] at hr
  case sort => obtain ⟨rfl, -⟩ := hk; exact v4 (by decide) (by decide)
  case const => obtain ⟨rfl, -⟩ := hk; exact v4 (by decide) (by decide)
  case lit k x =>
    obtain ⟨rfl, -⟩ := hk
    refine v4 (fun q => ?_) fun q => ?_
    · have := congrArg BitVec.toNat q
      rw [nw_toNat (by omega), show (7 : W).toNat = 7 from rfl] at this; omega
    · rw [BitVec.le_def, nw_toNat (by omega), show (8 : W).toNat = 8 from rfl] at q; omega
  case var l ty =>
    obtain ⟨rfl, rfl, -⟩ := hk
    rw [v1 rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [rowDep, nw, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
  case proj s i v =>
    obtain ⟨rfl, -, rfl, -⟩ := hk
    exact Option.some.inj ((v2 rfl).symm.trans (h.vw v hr.2.2.1 hr.2.2.2))
  all_goals
    obtain ⟨rfl, -, rfl, -⟩ := hk
    exact Option.some.inj ((v3 (by decide) (by decide)).symm.trans (h.fw _ hr.2))

/-! ### Both together, and the steps -/

/-- **The depth words of the machine.** -/
def Deps (C : Ctx) (m : W → W) (I : IdMap) (cells : Array FCell) (fs : NM.L2.State) : Prop :=
  ∃ dv df, DepV C m I fs dv df ∧ FarD C m cells fs.vals.size dv

section
variable {C : Ctx} {m m' : W → W} {I I' : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs fs' : NM.L2.State}

theorem Deps.frame (h : Deps C m I cells fs) (hs : Stores C m I S F cells nn fs) (hx : IdExt I I' fs) (hv : fs'.vals = fs.vals)
    (hf : fs'.frames = fs.frames) (hm : ∀ a, DepA I fs a → m' a = m a) (hT : I'.T = I.T := by rfl) : Deps C m' I' cells fs' := by
  obtain ⟨dv, df, h1, h2⟩ := h
  exact ⟨dv, df, h1.frame hs hx hv hf (fun a ha => hm a (ha.imp id .inl)) hT, by rw [hv]; exact h2.frame fun a ha => hm a (.inr (.inr ha))⟩

theorem internV_push {r : VRec} {v : Nat} (h : internV r fs = .ok (v, fs')) : fs' = fs ∨ (fs'.vals = fs.vals.push r ∧ fs'.frames = fs.frames) := by
  unfold internV at h
  split at h
  · exact .inl (Prod.mk.inj (Except.ok.inj h)).2.symm
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .inr ⟨rfl, rfl⟩
    · exact nomatch h

/-- The row that `mkApp2` makes, and its depth. -/
theorem mkApp2_push {f : Nat} {more : List Nat} {v : Nat} (h : mkApp2 f more fs = .ok (v, fs')) (hs : Stores C m I S F cells nn fs)
    (f0 : 0 < f) (f1 : f < fs.vals.size) (hm : ∀ x ∈ more, 0 < x ∧ x < fs.vals.size) :
    fs' = fs ∨ ∃ hd as, fs'.vals = fs.vals.push (.app hd as) ∧ fs'.frames = fs.frames ∧ Rng fs.vals.size fs.frames.size nn (.app hd as) ∧
      ∀ {dv df}, DepV C m I fs dv df → rowDep dv df (.app hd as) = max (dv f) (depL dv more) := by
  unfold mkApp2 at h
  split at h
  · exact .inl (Prod.mk.inj (Except.ok.inj h)).2.symm
  · split at h
    · rename_i hd as hf
      split at h
      · refine (internV_push h).imp id fun ⟨h1, h2⟩ => ⟨_, _, h1, h2, ?_, fun hd => ?_⟩
        · have q := hs.vf.rng f _ f0 hf
          exact ⟨q.1, fun x hx => (List.mem_append.mp hx).elim (q.2 x) (hm x)⟩
        · rw [hd.row f _ f0 hf]; simp only [rowDep, depL_append, Nat.max_assoc]
      · exact nomatch h
    · split at h
      · exact (internV_push h).imp id fun ⟨h1, h2⟩ => ⟨_, _, h1, h2, ⟨⟨f0, f1⟩, hm⟩, fun _ => rfl⟩
      · exact nomatch h
    · exact nomatch h

/-- **A new λ-type row** has the depth of its frame. -/
theorem Deps.pushT (h : Deps C m I cells fs) (hs : Stores C m I S F cells nn fs) {n f : Nat} (hf : f < fs.frames.size) {w vd : W}
    (hvd : ld32 C m (rowF (I.F f) + 4) = some vd) (hw : ld32 C m' (rowV w + 12) = some vd)
    (ho : ∀ i : W, 2 ^ 28 < i.toNat → i.toNat < S.n → ld32 C m' (rowV i + 12) = ld32 C m (rowV i + 12))
    (hm : ∀ a, (∃ f, f < fs.frames.size ∧ a = rowF (I.F f)) ∨ AreaFC a → m' a = m a) : Deps C m' (I.addT n f w) cells fs := by
  obtain ⟨dv, df, h1, h2⟩ := h
  refine ⟨dv, df, ⟨h1.z, fun v v0 v1 => ?_, fun g hg => ?_, h1.le, h1.row, h1.fr, fun n' f' h0 => ?_⟩, h2.frame fun a ha => hm a (.inr ha)⟩
  · have q1 := hs.vf.ids.V_lo v v0 v1
    exact (ho _ (by omega) (hs.vf.lt v v0 v1)).trans (h1.vw v v0 v1)
  · obtain ⟨-, r4, al⟩ := hs.fw_al hg
    have q : ld32 C m' (rowF (I.F g) + 4) = ld32 C m (rowF (I.F g) + 4) := ld32_congr (by omega) (by rw [al]; exact hm _ (.inl ⟨g, hg, rfl⟩))
    exact q.trans (h1.fw g hg)
  · by_cases c : n' = n ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := c
      simp only [IdMap.addT, and_self, ite_true]
      rw [hw, ← hvd]; exact h1.fw _ hf
    · simp only [IdMap.addT, c, ite_false] at h0 ⊢
      obtain ⟨t1, t2, -⟩ := hs.taux h0
      rw [ho _ t1 t2]; exact h1.tw n' f' h0

/-- **The depth of a new frame**, as `fr_commit` computes it. -/
theorem Deps.frame_vd (h : Deps C m I cells fs) (hs : Stores C m I S F cells nn fs) {w : FW} {fr : FRec} {fd : W} {g : W → W}
    (hw : FRep cells w fr) (hfr : FrOK fs.vals.size fr) (hfd : nw w.far ≠ 0 → ld32 C m (142807662592 + nw w.far <<< (5 : Nat) + 16) = some fd)
    (hg : ∀ x ∈ w.ents, ld32 C m (rowV (I.V x) + 12) = some (g (I.V x))) :
    ∃ dv df, DepV C m I fs dv df ∧ FarD C m cells fs.vals.size dv ∧ depL dv fr.slots < 2 ^ 32 ∧
      (fkey I w).ents.foldl (mstep g) (if nw w.far = 0 then 0 else fd) = nw (depL dv fr.slots) := by
  obtain ⟨dv, df, h1, h2⟩ := h
  obtain ⟨-, -, w3, w4, w5⟩ := hw
  have hc := h2.sz
  have h0 := (Array.getElem?_eq_some_iff.mp hs.vf.v0).1
  have hsz : fs.vals.size ≤ 2 ^ 27 := by
    by_cases e : fs.vals.size = 1
    · omega
    · have := hs.vf.ids.V_lo (fs.vals.size - 1) (by omega) (by omega); have := hs.vf.ids.V_hi (fs.vals.size - 1) (by omega) (by omega); omega
  have bd : ∀ l : List Nat, (∀ x ∈ l, x < fs.vals.size) → depL dv l < 2 ^ 32 := fun l q =>
    Nat.lt_of_le_of_lt (depL_le (n := 2 ^ 28) fun x hx => by have := q x hx; have := h1.le x this; omega) (by decide)
  have w3 : w.ents = (fr.slots.take 63).filter (· ≠ 0) := w3
  have w5 : farL cells w.far = fr.slots.drop 63 := w5
  have ein : ∀ x ∈ w.ents, 0 < x ∧ x < fs.vals.size := fun x hx => by
    rw [w3] at hx
    obtain ⟨a, b⟩ := List.mem_filter.mp hx
    exact ⟨Nat.pos_of_ne_zero (by simpa using b), hfr.slots x (List.mem_of_mem_take a)⟩
  have dr : ∀ x ∈ fr.slots.drop 63, x < fs.vals.size := fun x hx => hfr.slots x (List.mem_of_mem_drop hx)
  have start : (if nw w.far = 0 then 0 else fd) = nw (depL dv (fr.slots.drop 63)) := by
    split
    · rename_i q
      have : w.far = 0 := nw_inj (by omega) (by decide) q
      rw [← w5, this]; rfl
    · rename_i q
      have hne : 0 < w.far := Nat.pos_of_ne_zero fun e => q (by rw [e]; rfl)
      rw [← w5]
      exact Option.some.inj ((hfd q).symm.trans (h2.rd w.far hne w4))
  refine ⟨dv, df, h1, h2, bd _ hfr.slots, ?_⟩
  rw [start]
  show (w.ents.map I.V).foldl (mstep g) _ = _
  rw [mstep_fold (dv := dv) (bd _ dr) (fun x hx => h1.lt hs (ein x hx).2)
    (fun x hx => Option.some.inj ((hg x hx).symm.trans (h1.vw x (ein x hx).1 (ein x hx).2))), w3, depL_filter h1.z]
  conv => rhs; rw [← List.take_append_drop 63 fr.slots, depL_append, Nat.max_comm]

end

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.DepV.eq
#print axioms ConPanqueque.Lift.Stores.Deps.frame_vd
#print axioms ConPanqueque.Lift.Stores.mkApp2_push
#print axioms ConPanqueque.Lift.Stores.DepV.push
#print axioms ConPanqueque.Lift.Stores.DepV.pushF
#print axioms ConPanqueque.Lift.Stores.DepV.vd_row
