import ConPanqueque.Lift.Checker.ValsGrow
import ConPanqueque.NM.L2.Store

/-!
# the value rows in memory against the value store of the flat machine

`VFlat I S vals`: the rows of the store `S` are the rows `vals` of the flat machine, under the
translation `I` of its ids into words, together with the λ-type rows (tag 10), which the flat machine
does not have.  New rows go to the end on both sides, so the translation increases.
`intern_flat`: `intern` does what `NM.L2.internV` does.
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat)
open NM.L2 (VRec internV findIx findIx_some findIx_none vCap)

variable {σ : Type}

/-- The words of the flat machine's ids. -/
structure IdMap where
  V : Nat → W
  F : Nat → W
  N : Nat → W
  /-- the λ-type row of a node and a frame (0: not there) -/
  T : Nat → Nat → W

def nw (n : Nat) : W := BitVec.ofNat 64 n

theorem nw_toNat {n : Nat} (h : n < 2 ^ 32) : (nw n).toNat = n := by
  rw [nw, BitVec.toNat_ofNat]; omega
theorem nw_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : nw a = nw b) : a = b := by
  rw [← nw_toNat ha, h, nw_toNat hb]

/-- What a row of the flat machine is interned on. -/
def toKey (I : IdMap) : VRec → VKey
  | .none => .row 0 0 0 0
  | .sort l => .row 1 (nw l) 0 0
  | .lit k x => .row (nw k) (nw x) 0 0
  | .const c ls => .row 6 (nw c) (nw ls) 0
  | .var l ty => .row 7 (nw l) (I.V ty) 0
  | .lam n f => .row 8 (I.N n) (I.F f) 0
  | .pi n f => .row 9 (I.N n) (I.F f) 0
  | .app h as => .app (I.V h) (as.map I.V)
  | .proj s i v => .row 12 (nw s) (I.V v) (nw i)
  | .thunk n f => .row 13 (I.N n) (I.F f) 0

/-- The ids a row names are in use (`nv`, `nf`, `nn`: the sizes of the stores). -/
def Rng (nv nf nn : Nat) : VRec → Prop
  | .none => False
  | .sort l => l < 2 ^ 32
  | .lit k x => 2 ≤ k ∧ k ≤ 5 ∧ x < 2 ^ 32
  | .const c ls => c < 2 ^ 27 ∧ ls < 2 ^ 32
  | .var l ty => l < 2 ^ 32 ∧ 0 < ty ∧ ty < nv
  | .lam n f => n < nn ∧ f < nf
  | .pi n f => n < nn ∧ f < nf
  | .app h as => (0 < h ∧ h < nv) ∧ ∀ x ∈ as, 0 < x ∧ x < nv
  | .proj s i v => s < 2 ^ 27 ∧ i < 2 ^ 32 ∧ 0 < v ∧ v < nv
  | .thunk n f => n < nn ∧ f < nf

theorem Rng.mono {nv nv' nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (hv : nv ≤ nv') :
    Rng nv' nf nn r := by
  cases r <;> simp only [Rng] at h ⊢
  case app hd as => exact ⟨⟨h.1.1, by omega⟩, fun x hx => ⟨(h.2 x hx).1, by have := (h.2 x hx).2; omega⟩⟩
  all_goals first | exact h | omega

/-- The translation is faithful on the ids in use. -/
structure IdOK (I : IdMap) (nv nf nn : Nat) : Prop where
  V_lo : ∀ v, 0 < v → v < nv → 2 ^ 28 + v ≤ (I.V v).toNat
  V_hi : ∀ v, 0 < v → v < nv → (I.V v).toNat < 402653184
  V_mono : ∀ v v', 0 < v → v < v' → v' < nv → (I.V v).toNat < (I.V v').toNat
  F_lt : ∀ f, f < nf → (I.F f).toNat < 2 ^ 32
  F_inj : ∀ f f', f < nf → f' < nf → I.F f = I.F f' → f = f'
  N_lt : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32
  N_inj : ∀ n n', n < nn → n' < nn → I.N n = I.N n' → n = n'

theorem IdOK.V_inj {I : IdMap} {nv nf nn : Nat} (h : IdOK I nv nf nn) {v v' : Nat} (h0 : 0 < v)
    (h1 : v < nv) (h0' : 0 < v') (h1' : v' < nv) (e : I.V v = I.V v') : v = v' := by
  rcases Nat.lt_trichotomy v v' with hl | hl | hl
  · have := h.V_mono v v' h0 hl h1'; rw [e] at this; omega
  · exact hl
  · have := h.V_mono v' v h0' hl h1; rw [e] at this; omega

theorem map_inj_on {f : Nat → W} : ∀ {l l' : List Nat}, (∀ x ∈ l, ∀ y ∈ l', f x = f y → x = y) →
    l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | x :: l, y :: l', hi, h => by
    injection h with h1 h2
    rw [hi x (List.mem_cons_self ..) y (List.mem_cons_self ..) h1, map_inj_on (fun a ha b hb =>
      hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) h2]

/-- The tag word of a plain row. -/
def ktag : VKey → W
  | .row t _ _ _ => t
  | .app _ _ => 11

theorem ktag_lit {k : Nat} (h2 : 2 ≤ k) (h5 : k ≤ 5) :
    nw k = 2 ∨ nw k = 3 ∨ nw k = 4 ∨ nw k = 5 := by
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [nw]

theorem tag_ne {k x : Nat} (h : 2 ≤ k ∧ k ≤ 5 ∧ x < 2 ^ 32) {t : W}
    (ht : t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5) : nw k ≠ t := fun e => by
  obtain ⟨t2, t3, t4, t5⟩ := ht
  rcases ktag_lit h.1 h.2.1 with q | q | q | q <;> rw [e] at q
  all_goals first | exact t2 q | exact t3 q | exact t4 q | exact t5 q

/-- **Rows with the same words are the same row.** -/
theorem toKey_inj {I : IdMap} {nv nf nn : Nat} (hI : IdOK I nv nf nn) {r r' : VRec}
    (h : Rng nv nf nn r) (h' : Rng nv nf nn r') (e : toKey I r = toKey I r') : r = r' := by
  have et := congrArg ktag e
  cases r <;> cases r' <;> simp only [Rng, toKey, ktag] at h h' e et <;>
    first
    | exact h.elim
    | exact h'.elim
    | exact absurd et (by decide)
    | exact absurd et (tag_ne h (by decide))
    | exact absurd et.symm (tag_ne h' (by decide))
    | skip
  case sort.sort => injection e with _ e1; rw [nw_inj h h' e1]
  case lit.lit =>
    injection e with e0 e1; rw [nw_inj (by omega) (by omega) e0, nw_inj h.2.2 h'.2.2 e1]
  case const.const => injection e with _ e1 e2; rw [nw_inj (by omega) (by omega) e1, nw_inj h.2 h'.2 e2]
  case var.var =>
    injection e with _ e1 e2; rw [nw_inj h.1 h'.1 e1, hI.V_inj h.2.1 h.2.2 h'.2.1 h'.2.2 e2]
  case lam.lam => injection e with _ e1 e2; rw [hI.N_inj _ _ h.1 h'.1 e1, hI.F_inj _ _ h.2 h'.2 e2]
  case pi.pi => injection e with _ e1 e2; rw [hI.N_inj _ _ h.1 h'.1 e1, hI.F_inj _ _ h.2 h'.2 e2]
  case thunk.thunk => injection e with _ e1 e2; rw [hI.N_inj _ _ h.1 h'.1 e1, hI.F_inj _ _ h.2 h'.2 e2]
  case app.app =>
    injection e with e1 e2
    rw [hI.V_inj h.1.1 h.1.2 h'.1.1 h'.1.2 e1, map_inj_on (fun x hx y hy exy =>
      hI.V_inj (h.2 x hx).1 (h.2 x hx).2 (h'.2 y hy).1 (h'.2 y hy).2 exy) e2]
  case proj.proj =>
    injection e with _ e1 e2 e3
    rw [nw_inj (by omega) (by omega) e1, nw_inj h.2.1 h'.2.1 e3, hI.V_inj h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2 e2]

/-- The words of a row depend on the ids it names. -/
theorem toKey_congr {I I' : IdMap} {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r)
    (hV : ∀ v, v < nv → I'.V v = I.V v) (hF : I'.F = I.F) (hN : I'.N = I.N) :
    toKey I' r = toKey I r := by
  cases r <;> simp only [Rng, toKey, hF, hN] at h ⊢
  case var l ty => rw [hV _ h.2.2]
  case app hd as =>
    rw [hV _ h.1.2, List.map_congr_left fun x hx => hV x (h.2 x hx).2]
  case proj s i v => rw [hV _ h.2.2.2]

/-- No row of the flat machine is a λ-type row, nor the empty row. -/
theorem toKey_tag {I : IdMap} {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) :
    ktag (toKey I r) ≠ 10 := by
  cases r <;> simp only [Rng, toKey, ktag] at h ⊢
  case lit k x => rcases ktag_lit h.1 h.2.1 with q | q | q | q <;> rw [q] <;> decide
  all_goals decide

/-- The words of a plain row fit. -/
theorem plain_of {I : IdMap} {nv nf nn : Nat} (hI : IdOK I nv nf nn) {r : VRec}
    (h : Rng nv nf nn r) {tag a b k : W} (e : toKey I r = .row tag a b k) : Plain tag a b k := by
  have z : (0 : W).toNat < 2 ^ 32 := by decide
  cases r <;> simp only [Rng, toKey] at h e
  case app => injection e
  all_goals
    injection e with e0 e1 e2 e3
    subst e0 e1 e2 e3
  case sort l => exact ⟨by decide, by decide, by rw [nw_toNat h]; exact h, z, z, fun _ => rfl⟩
  case lit k x =>
    refine ⟨by rw [nw_toNat (by omega)]; omega, fun q => ?_, by rw [nw_toNat h.2.2]; exact h.2.2, z,
      z, fun _ => rfl⟩
    rcases ktag_lit h.1 h.2.1 with p | p | p | p <;> rw [p] at q <;> exact absurd q (by decide)
  case const c ls =>
    exact ⟨by decide, by decide, by rw [nw_toNat (by omega)]; omega, by rw [nw_toNat h.2]; exact h.2, z,
      fun _ => rfl⟩
  case var l ty =>
    have := hI.V_hi ty h.2.1 h.2.2
    exact ⟨by decide, by decide, by rw [nw_toNat h.1]; exact h.1, by omega, z, fun _ => rfl⟩
  case proj s i v =>
    have := hI.V_hi v h.2.2.1 h.2.2.2
    exact ⟨by decide, by decide, by rw [nw_toNat (by omega)]; omega, by omega,
      by rw [nw_toNat h.2.1]; exact h.2.1, fun q => absurd rfl q⟩
  all_goals exact ⟨by decide, by decide, hI.N_lt _ h.1, hI.F_lt _ h.2, z, fun _ => rfl⟩

/-! ### The relation -/

structure VFlat (I : IdMap) (S : ValSt) (nf nn : Nat) (vals : Array VRec) : Prop where
  v0 : vals[0]? = some .none
  ids : IdOK I vals.size nf nn
  lt : ∀ v, 0 < v → v < vals.size → (I.V v).toNat < S.n
  rng : ∀ v r, 0 < v → vals[v]? = some r → Rng vals.size nf nn r
  row : ∀ v r, 0 < v → vals[v]? = some r → S.key (I.V v) = toKey I r
  all : ∀ i : W, 2 ^ 28 < i.toNat → i.toNat < S.n →
    (∃ v, 0 < v ∧ v < vals.size ∧ I.V v = i) ∨ ∃ n f, I.T n f = i
  tys : ∀ n f, I.T n f ≠ 0 → (2 ^ 28 < (I.T n f).toNat ∧ (I.T n f).toNat < S.n) ∧ (n < nn ∧ f < nf) ∧ S.key (I.T n f) = .row 10 (I.N n) (I.F f) 0

/-- Two ids of the store have different keys. -/
theorem ValRep.key_inj {C : Ctx} {m : W → W} {S : ValSt} (h : ValRep C m S) {i j : W}
    (i1 : 2 ^ 28 < i.toNat) (i2 : i.toNat < S.n) (j1 : 2 ^ 28 < j.toNat) (j2 : j.toNat < S.n)
    (e : S.key i = S.key j) : i = j := by
  obtain ⟨p, hp⟩ := (h.ids i).mpr ⟨i1, i2⟩
  obtain ⟨q, hq⟩ := (h.ids j).mpr ⟨j1, j2⟩
  obtain rfl := h.inv.uniq p q i j hp hq e
  rw [hp] at hq; exact Option.some.inj (Option.some.inj hq)

/-- A key the memory has is the key of the row the flat machine has. -/
theorem VFlat.hit {I : IdMap} {S : ValSt} {nf nn : Nat} {vals : Array VRec}
    (h : VFlat I S nf nn vals) {C : Ctx} {m : W → W} (hR : ValRep C m S) {r : VRec} {w : W}
    (hr : Rng vals.size nf nn r) (w1 : 2 ^ 28 < w.toNat) (w2 : w.toNat < S.n)
    (hk : S.key w = toKey I r) : ∃ v, I.V v = w ∧ findIx r vals.toList 0 = some v := by
  have key : ∀ v, vals[v]? = some r → I.V v = w := fun v hv => by
    have v0 : 0 < v := Nat.pos_of_ne_zero fun e => by
      subst e; rw [h.v0] at hv; obtain rfl := Option.some.inj hv; exact hr
    have hl : v < vals.size := (Array.getElem?_eq_some_iff.mp hv).1
    have q := h.ids.V_lo v v0 hl
    exact hR.key_inj (by omega) (h.lt v v0 hl) w1 w2 ((h.row v r v0 hv).trans hk.symm)
  rcases h.all w w1 w2 with ⟨v, v0, v1, rfl⟩ | ⟨n, f, rfl⟩
  · obtain ⟨r', hr'⟩ : ∃ r', vals[v]? = some r' := ⟨_, Array.getElem?_eq_getElem v1⟩
    have e : r' = r := toKey_inj h.ids (h.rng v r' v0 hr') hr ((h.row v r' v0 hr').symm.trans hk)
    subst e
    cases hf : findIx r' vals.toList 0 with
    | none =>
      exact absurd (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hr')) (findIx_none hf)
    | some v' =>
      obtain ⟨j, hj, hg⟩ := findIx_some hf
      rw [Array.getElem?_toList] at hg
      obtain rfl : v' = j := by omega
      exact ⟨v', key v' hg, rfl⟩
  · have ht := congrArg ktag (h.tys n f fun e => by rw [e] at w1; exact absurd w1 (by decide)).2.2
    rw [hk] at ht; exact absurd ht (toKey_tag hr)

theorem VFlat.miss {I : IdMap} {S : ValSt} {nf nn : Nat} {vals : Array VRec}
    (h : VFlat I S nf nn vals) {r : VRec} (hr : Rng vals.size nf nn r)
    (hk : ∀ i : W, 2 ^ 28 < i.toNat → i.toNat < S.n → S.key i ≠ toKey I r) :
    findIx r vals.toList 0 = none := by
  cases hf : findIx r vals.toList 0 with
  | none => rfl
  | some v =>
    obtain ⟨j, hj, hg⟩ := findIx_some hf
    rw [Array.getElem?_toList] at hg
    obtain rfl : v = j := by omega
    have v0 : 0 < v := Nat.pos_of_ne_zero fun e => by
      subst e; rw [h.v0] at hg; obtain rfl := Option.some.inj hg; exact hr
    have hl : v < vals.size := (Array.getElem?_eq_some_iff.mp hg).1
    have q := h.ids.V_lo v v0 hl
    exact absurd (h.row v r v0 hg) (hk _ (by omega) (h.lt v v0 hl))

/-- The translation with one more value id. -/
def IdMap.addV (I : IdMap) (v : Nat) (w : W) : IdMap :=
  { I with V := fun u => if u = v then w else I.V u }

/-- **A new row on both sides.** -/
theorem VFlat.push {I : IdMap} {S S' : ValSt} {nf nn : Nat} {vals : Array VRec}
    (h : VFlat I S nf nn vals) (n0 : 2 ^ 28 < S.n) (n1 : S.n + 1 < 402653184) {r : VRec}
    (hr : Rng vals.size nf nn r) (hn : S'.n = S.n + 1)
    (hkey : S'.key = updK S.key (BitVec.ofNat 64 S.n) (toKey I r)) :
    vals.size < vCap ∧
      VFlat (I.addV vals.size (BitVec.ofNat 64 S.n)) S' nf nn (vals.push r) := by
  have hs0 : 0 < vals.size := (Array.getElem?_eq_some_iff.mp h.v0).1
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have hsz : 2 ^ 28 + vals.size ≤ S.n := by
    by_cases h1 : vals.size = 1
    · omega
    · have q1 := h.ids.V_lo (vals.size - 1) (by omega) (by omega)
      have q2 := h.lt (vals.size - 1) (by omega) (by omega)
      omega
  have old : ∀ v, v < vals.size → (I.addV vals.size (BitVec.ofNat 64 S.n)).V v = I.V v :=
    fun v hv => by simp only [IdMap.addV]; exact ite_eq_right (by omega)
  have new : (I.addV vals.size (BitVec.ofNat 64 S.n)).V vals.size = BitVec.ofNat 64 S.n := by
    simp only [IdMap.addV, ite_true]
  have hkc : ∀ r', Rng vals.size nf nn r' →
      toKey (I.addV vals.size (BitVec.ofNat 64 S.n)) r' = toKey I r' :=
    fun r' hr' => toKey_congr hr' old rfl rfl
  have hget : ∀ v r', (vals.push r)[v]? = some r' →
      (v < vals.size ∧ vals[v]? = some r') ∨ (v = vals.size ∧ r' = r) := fun v r' hv => by
    rw [Array.getElem?_push] at hv
    split at hv
    · rename_i e; exact .inr ⟨e, (Option.some.inj hv).symm⟩
    · exact .inl ⟨(Array.getElem?_eq_some_iff.mp hv).1, hv⟩
  refine ⟨by unfold vCap; omega, ?_⟩
  have hsize : (vals.push r).size = vals.size + 1 := Array.size_push ..
  constructor
  · rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h.v0
  · rw [hsize]
    refine { h.ids with
      V_lo := fun v v0 v1 => ?_
      V_hi := fun v v0 v1 => ?_
      V_mono := fun v v' v0 v1 v2 => ?_ }
    · by_cases e : v = vals.size
      · rw [e, new, hin]; exact hsz
      · rw [old v (by omega)]; exact h.ids.V_lo v v0 (by omega)
    · by_cases e : v = vals.size
      · rw [e, new, hin]; omega
      · rw [old v (by omega)]; exact h.ids.V_hi v v0 (by omega)
    · rw [old v (by omega)]
      by_cases e : v' = vals.size
      · rw [e, new, hin]; exact h.lt v v0 (by omega)
      · rw [old v' (by omega)]; exact h.ids.V_mono v v' v0 v1 (by omega)
  · intro v v0 v1
    rw [hsize] at v1; rw [hn]
    by_cases e : v = vals.size
    · rw [e, new, hin]; omega
    · rw [old v (by omega)]; have := h.lt v v0 (by omega); omega
  · intro v r' v0 hv
    rw [hsize]
    rcases hget v r' hv with ⟨-, hv⟩ | ⟨-, rfl⟩
    · exact (h.rng v r' v0 hv).mono (Nat.le_succ _)
    · exact hr.mono (Nat.le_succ _)
  · intro v r' v0 hv
    rw [hkey]
    rcases hget v r' hv with ⟨hl, hv⟩ | ⟨rfl, rfl⟩
    · have q := h.lt v v0 hl
      rw [old v hl, hkc r' (h.rng v r' v0 hv), ← h.row v r' v0 hv]
      simp only [updK]; exact ite_eq_right (ne_of_toNat (by omega))
    · rw [new, hkc r' hr]; simp only [updK, ite_true]
  · intro i i1 i2
    rw [hn] at i2; rw [hsize]
    by_cases e : i.toNat = S.n
    · exact .inl ⟨vals.size, hs0, Nat.lt_succ_self _,
        by rw [new]; exact BitVec.eq_of_toNat_eq (by omega)⟩
    · rcases h.all i i1 (by omega) with ⟨v, v0, v1, hv⟩ | ht
      · exact .inl ⟨v, v0, by omega, by rw [old v v1, hv]⟩
      · exact .inr ht
  · intro n f h0
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := h.tys n f h0
    refine ⟨⟨t1, by rw [hn]; exact Nat.lt_succ_of_lt t2⟩, t3, ?_⟩
    rw [hkey]; simp only [updK]
    rw [ite_eq_right (ne_of_toNat (by show (I.T n f).toNat ≠ _; omega))]; exact t4

/-- **`intern` is `internV`.** -/
theorem intern_flat {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {I : IdMap} {nf nn : Nat}
    {fs : NM.L2.State} {r : VRec} {tag a b k vd : W}
    (h : ValRep C s.mem S) (hs : SlackV S) (hF : VFlat I S nf nn fs.vals)
    (hr : Rng fs.vals.size nf nn r) (hk : toKey I r = .row tag a b k)
    (hvd : VdIs C s.mem tag a b vd) (hf : HintOk s.ffi relName) :
    wp (l_intern C tag a b k) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ v fs' I' S',
      internV r fs = .ok (v, fs') ∧ w = I'.V v ∧ I'.F = I.F ∧ I'.N = I.N ∧ I'.T = I.T ∧
      (∀ u, u < fs.vals.size → I'.V u = I.V u) ∧
      ValRep C s'.mem S' ∧ SlackV S' ∧ VFlat I' S' nf nn fs'.vals ∧
      ((s'.mem = s.mem ∧ fs' = fs) ∨ Fresh C s.mem s'.mem S (.row tag a b k)
        (k ||| vd <<< (32 : Nat)) (tag <<< (32 : Nat)))) X s := by
  refine (intern_spec hX h hs (plain_of hF.ids hr hk) hvd hf).imp ?_ fun _ _ _ hx => hx
  rintro w s' ⟨hff, ⟨hm, w1, w2, hw⟩ | ⟨hno, rfl, hfresh⟩⟩
  · obtain ⟨v, hv, hfi⟩ := hF.hit h hr w1 w2 (hw.trans hk.symm)
    exact ⟨hff, v, fs, I, S, by simp only [internV, hfi], hv.symm, rfl, rfl, rfl, fun _ _ => rfl,
      by rw [hm]; exact h, hs, hF, .inl ⟨hm, rfl⟩⟩
  · have hfi := hF.miss hr (fun i i1 i2 => by rw [hk]; exact hno i i1 i2)
    obtain ⟨⟨S', hR', hS', hn', -, -, hkey', -⟩, -⟩ := id hfresh
    have n1 := hR'.n1
    obtain ⟨hcap, hF'⟩ := hF.push h.n0 (by omega) hr hn' (by rw [hkey', hk])
    refine ⟨hff, fs.vals.size, { fs with vals := fs.vals.push r },
      I.addV fs.vals.size (BitVec.ofNat 64 S.n), S', by simp only [internV, hfi, hcap, ite_true],
      by simp only [IdMap.addV, ite_true], rfl, rfl, rfl,
      fun u hu => by simp only [IdMap.addV]; exact ite_eq_right (by omega), hR', hS', hF', .inr hfresh⟩

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.intern_flat
