import ConPanqueque.NM.L2.Pack

/-!
# NM/L2/PTab: the open-addressing tables of L2b, one statement for all (U8)

Every hash table of the program (`01_tab.pk`: `tab_get`, `tab_put`, `tab_grow`; the probes of
`intern`, `mk_app`, `fr_commit`, `far_cons` in `10_store.pk`) is an array of slots with linear
probing from a home slot, no deletion inside a region, growth by rehashing into a larger area
while the load is at most one half.  This file is the model of that array, once:

* `OA.probe`: the loop (`while 1 { kk = ld64 p; if kk == k …; if kk == 0 …; p = p + 16; wrap }`)
  from the home slot; it returns the slot where it stops and the payload found there.
* `OA.Inv key home slots`: every payload is reachable from the home slot of its key without
  crossing an empty slot, keys are distinct, and a slot is empty.
* **`OA.get_some_iff`, `OA.get_none_iff`**: the loop finds exactly the payload with the key.
* **`OA.put_inv`**: writing at the slot where the loop stopped (an insertion at an empty slot,
  or an overwrite of the payload with the same key) keeps the invariant, and says which
  payloads the array then holds.
* `OA.get_congr`: two arrays with the invariant and the same payloads answer alike (so a
  rehash into another area, with another home function, changes no answer);
  **`OA.rehash_inv`**, `TabRep.rehash`: `tab_grow`'s loop (every payload of the old area put into an empty new
  one) yields such an array.
* `TabRep`, **`tabGet_assoc`, `tabPut_cons`, `TabRep.regrow`**: for a key ↦ value table
  (`Tab64`), the array against the association list L2a holds: `tab_get` is `assoc`, `tab_put`
  is the cons (of an absent or of a present key: `assoc` reads the newest entry).
* `Inv.congr`: for the id tables (`ITab`: `T_VT`, `T_FT`), where the key of a payload (an id)
  is the row it names: the invariant survives a growth of the row store.

* `tabGetP`, `tabPutP`, `TabOK`, **`tabGetP_eq`, `tabPutP_ok`, `tabPutP_err`**: `tab_get` and
  `tab_put` with the growth test, on a table at a load below one half: the read is `assoc`, the
  write is the cons and fails at the capacity only; `TabOK.empty`: the reset.

The hash function is a parameter (`home`); nothing depends on which one it is.
-/

namespace NM.L2
namespace OA

set_option linter.unusedSectionVars false

variable {ι κ : Type} [DecidableEq κ]

/-- Slot `(h + d) % n`: the `d`-th slot of the probe path from `h`. -/
def at_ (n h d : Nat) : Nat := (h + d) % n

theorem at_lt {n : Nat} (h d : Nat) (hn : 0 < n) : at_ n h d < n := Nat.mod_lt _ hn

theorem at_inj {n h a b : Nat} (ha : a < n) (hb : b < n) (e : at_ n h a = at_ n h b) : a = b := by
  unfold at_ at e
  rcases Nat.lt_or_ge a b with hab | hab
  · have h1 : n ∣ (h + b) - (h + a) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
    have h2 : (h + b) - (h + a) = b - a := by omega
    rw [h2] at h1
    have := Nat.le_of_dvd (by omega) h1; omega
  · rcases Nat.eq_or_lt_of_le hab with e2 | hab
    · exact e2.symm
    · have h1 : n ∣ (h + a) - (h + b) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
      have h2 : (h + a) - (h + b) = a - b := by omega
      rw [h2] at h1
      have := Nat.le_of_dvd (by omega) h1; omega

/-- The path from any home slot passes every slot. -/
theorem at_surj {n h j : Nat} (hj : j < n) : ∃ d, d < n ∧ at_ n h d = j := by
  have hn : 0 < n := by omega
  refine ⟨(j + n - h % n) % n, Nat.mod_lt _ hn, ?_⟩
  unfold at_
  have hh := Nat.mod_lt h hn
  rw [Nat.add_mod_mod]
  obtain ⟨q, hq⟩ : ∃ q, h = n * q + h % n := ⟨h / n, (Nat.div_add_mod h n).symm⟩
  generalize hm : n * q = m at hq
  have : h + (j + n - h % n) = j + n + m := by omega
  rw [this, ← hm, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ## Slots -/

/-- The number of occupied slots. -/
def load : List (Option ι) → Nat
  | [] => 0
  | none :: l => load l
  | some _ :: l => load l + 1

theorem load_le : ∀ l : List (Option ι), load l ≤ l.length
  | [] => Nat.le_refl 0
  | none :: l => by have := load_le l; simp only [load, List.length_cons]; omega
  | some _ :: l => by have := load_le l; simp only [load, List.length_cons]; omega

theorem exists_free : ∀ l : List (Option ι), load l < l.length → ∃ j : Nat, l[j]? = some none
  | [], h => by simp [load] at h
  | none :: l, _ => ⟨0, rfl⟩
  | some _ :: l, h => by
    obtain ⟨j, hj⟩ := exists_free l (by simp only [load, List.length_cons] at h; omega)
    exact ⟨j + 1, by simpa using hj⟩

theorem load_set_none {x : ι} : ∀ (l : List (Option ι)) (j : Nat), l[j]? = some none →
    load (l.set j (some x)) = load l + 1
  | [], j, h => by simp at h
  | o :: l, 0, h => by
    obtain rfl : o = none := by simpa using h
    simp [load]
  | none :: l, j + 1, h => by
    simp only [List.set_cons_succ, load]
    exact load_set_none l j (by simpa using h)
  | some _ :: l, j + 1, h => by
    simp only [List.set_cons_succ, load]
    rw [load_set_none l j (by simpa using h)]

theorem load_set_some {x y : ι} : ∀ (l : List (Option ι)) (j : Nat), l[j]? = some (some y) →
    load (l.set j (some x)) = load l
  | [], j, h => by simp at h
  | o :: l, 0, h => by
    obtain rfl : o = some y := by simpa using h
    simp [load]
  | none :: l, j + 1, h => by
    simp only [List.set_cons_succ, load]
    exact load_set_some l j (by simpa using h)
  | some _ :: l, j + 1, h => by
    simp only [List.set_cons_succ, load]
    rw [load_set_some l j (by simpa using h)]

theorem get_set_self {l : List (Option ι)} {j : Nat} {o : Option ι} (h : j < l.length) :
    (l.set j o)[j]? = some o := by
  simp [h]

theorem get_set_ne {l : List (Option ι)} {j j' : Nat} {o : Option ι} (h : j ≠ j') :
    (l.set j o)[j']? = l[j']? := by
  simp [h]

/-- A write of a payload makes no slot empty. -/
theorem set_ne_none {l : List (Option ι)} {j i : Nat} {x : ι} (h : l[i]? ≠ some none) :
    (l.set j (some x))[i]? ≠ some none := by
  by_cases hji : j = i
  · subst hji
    by_cases hl : j < l.length
    · rw [get_set_self hl]; simp
    · have : (l.set j (some x))[j]? = none := by simp; omega
      rw [this]; simp
  · rw [get_set_ne hji]; exact h

/-! ## The probe loop -/

/-- **The probe loop**, from the `d`-th slot of the path of `h`, at most `fuel` steps: the slot
where it stops, with the payload found there (`none`: the slot is empty). -/
def probe (key : ι → κ) (slots : List (Option ι)) (h : Nat) (k : κ) :
    Nat → Nat → Option (Nat × Option ι)
  | 0, _ => none
  | fuel + 1, d =>
    match slots[at_ slots.length h d]? with
    | none => none
    | some none => some (at_ slots.length h d, none)
    | some (some x) =>
      if key x = k then some (at_ slots.length h d, some x) else probe key slots h k fuel (d + 1)

/-- What the loop returns is in the array, with the key asked for. -/
theorem probe_sound {key : ι → κ} {slots : List (Option ι)} {h : Nat} {k : κ} :
    ∀ (f d : Nat) {j : Nat} {r : Option ι}, probe key slots h k f d = some (j, r) →
      slots[j]? = some r ∧ ∀ x, r = some x → key x = k
  | 0, _, _, _, hp => nomatch hp
  | f + 1, d, j, r, hp => by
    rw [probe] at hp
    split at hp
    · exact nomatch hp
    · rename_i hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      exact ⟨hs, fun x hx => nomatch hx⟩
    · rename_i x hs
      split at hp
      · rename_i hk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        exact ⟨hs, fun y hy => by obtain rfl := Option.some.inj hy; exact hk⟩
      · exact probe_sound f (d + 1) hp

/-- The loop stops at the first slot of the path that is empty or holds the key. -/
theorem probe_stop {key : ι → κ} {slots : List (Option ι)} {h : Nat} {k : κ} :
    ∀ (f d e : Nat) (r : Option ι), d ≤ e → e < d + f →
      (∀ d', d ≤ d' → d' < e → ∃ y, slots[at_ slots.length h d']? = some (some y) ∧ key y ≠ k) →
      slots[at_ slots.length h e]? = some r → (∀ x, r = some x → key x = k) →
      probe key slots h k f d = some (at_ slots.length h e, r)
  | 0, d, e, r, h1, h2, _, _, _ => by omega
  | f + 1, d, e, r, h1, h2, hmid, he, hr => by
    rw [probe]
    by_cases hde : d = e
    · subst hde
      rw [he]
      cases r with
      | none => rfl
      | some x => simp only [hr x rfl, ↓reduceIte]
    · obtain ⟨y, hy, hky⟩ := hmid d (Nat.le_refl d) (by omega)
      rw [hy]
      simp only [hky, ↓reduceIte]
      exact probe_stop f (d + 1) e r (by omega) (by omega)
        (fun d' h3 h4 => hmid d' (by omega) h4) he hr

/-- **The invariant of an open-addressing array**: every payload is reachable from the home
slot of its key without crossing an empty slot; keys are distinct; a slot is empty. -/
structure Inv (key : ι → κ) (home : κ → Nat) (slots : List (Option ι)) : Prop where
  home_lt : ∀ k, home k < slots.length
  reach : ∀ (j : Nat) x, slots[j]? = some (some x) → ∃ d, d < slots.length ∧
    at_ slots.length (home (key x)) d = j ∧
    ∀ d', d' < d → slots[at_ slots.length (home (key x)) d']? ≠ some none
  uniq : ∀ (j j' : Nat) x x', slots[j]? = some (some x) → slots[j']? = some (some x') →
    key x = key x' → j = j'
  free : load slots < slots.length

theorem Inv.pos {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (h : Inv key home slots) : 0 < slots.length := by have := h.free; omega

theorem get_in {slots : List (Option ι)} {j : Nat} (h : j < slots.length) :
    ∃ o, slots[j]? = some o := ⟨slots[j], List.getElem?_eq_getElem h⟩

/-- The least index with a property, below a witness. -/
theorem least (P : Nat → Prop) : ∀ e0, P e0 → ∃ e, e ≤ e0 ∧ P e ∧ ∀ d, d < e → ¬ P d := by
  intro e0
  induction e0 using Nat.strongRecOn with
  | _ e0 ih =>
    intro h0
    by_cases hx : ∃ d, d < e0 ∧ P d
    · obtain ⟨d, hd, hP⟩ := hx
      obtain ⟨e, he, hPe, hl⟩ := ih d hd hP
      exact ⟨e, by omega, hPe, hl⟩
    · exact ⟨e0, Nat.le_refl _, h0, fun d hd hP => hx ⟨d, hd, hP⟩⟩

/-- **A hit**: the loop from the home slot finds the payload with the key. -/
theorem probe_hit {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) {j : Nat} {x : ι} (hx : slots[j]? = some (some x)) :
    probe key slots (home (key x)) (key x) slots.length 0 = some (j, some x) := by
  obtain ⟨d, hd, hat, hne⟩ := hI.reach j x hx
  rw [← hat]
  refine probe_stop slots.length 0 d (some x) (Nat.zero_le d) (by omega) (fun d' _ hd' => ?_)
    (by rw [hat]; exact hx) (fun y hy => by obtain rfl := Option.some.inj hy; rfl)
  obtain ⟨o, ho⟩ := get_in (at_lt (home (key x)) d' hI.pos)
  cases o with
  | none => exact absurd ho (hne d' hd')
  | some y =>
    refine ⟨y, ho, fun hk => ?_⟩
    have := hI.uniq _ _ y x ho hx hk
    rw [← hat] at this
    have := at_inj (by omega) hd this
    omega

/-- **A miss**: where no payload has the key, the loop stops at an empty slot of the path,
with no empty slot before it. -/
theorem probe_miss {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) {k : κ} (hk : ∀ (j : Nat) x, slots[j]? = some (some x) → key x ≠ k) :
    ∃ e, e < slots.length ∧
      probe key slots (home k) k slots.length 0 = some (at_ slots.length (home k) e, none) ∧
      slots[at_ slots.length (home k) e]? = some none ∧
      ∀ d', d' < e → slots[at_ slots.length (home k) d']? ≠ some none := by
  obtain ⟨j0, hj0⟩ := exists_free slots hI.free
  have hj0l : j0 < slots.length := (List.getElem?_eq_some_iff.mp hj0).1
  obtain ⟨e0, he0, hat0⟩ := at_surj (h := home k) hj0l
  obtain ⟨e, hee, hPe, hl⟩ := least (fun d => slots[at_ slots.length (home k) d]? = some none) e0
    (by rw [hat0]; exact hj0)
  refine ⟨e, by omega, ?_, hPe, hl⟩
  refine probe_stop slots.length 0 e none (Nat.zero_le e) (by omega) (fun d' _ hd' => ?_) hPe
    (fun x hx => nomatch hx)
  obtain ⟨o, ho⟩ := get_in (at_lt (home k) d' hI.pos)
  cases o with
  | none => exact absurd ho (hl d' hd')
  | some y => exact ⟨y, ho, hk _ y ho⟩

/-- **`tab_get`'s loop**: the payload with the key, if the array holds one. -/
def get (key : ι → κ) (home : κ → Nat) (slots : List (Option ι)) (k : κ) : Option ι :=
  match probe key slots (home k) k slots.length 0 with
  | some (_, r) => r
  | none => none

theorem get_some_iff {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) {k : κ} {x : ι} :
    get key home slots k = some x ↔ (∃ j : Nat, slots[j]? = some (some x)) ∧ key x = k := by
  constructor
  · intro h
    unfold get at h
    split at h
    · rename_i j r hp
      subst h
      obtain ⟨h1, h2⟩ := probe_sound _ _ hp
      exact ⟨⟨j, h1⟩, h2 x rfl⟩
    · exact nomatch h
  · rintro ⟨⟨j, hj⟩, rfl⟩
    unfold get
    rw [probe_hit hI hj]

theorem get_none_iff {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) {k : κ} :
    get key home slots k = none ↔ ∀ (j : Nat) x, slots[j]? = some (some x) → key x ≠ k := by
  constructor
  · intro h j x hx hk
    have := (get_some_iff hI (k := k) (x := x)).mpr ⟨⟨j, hx⟩, hk⟩
    rw [h] at this
    exact nomatch this
  · intro h
    obtain ⟨e, -, hp, -, -⟩ := probe_miss hI h
    unfold get
    rw [hp]

/-- **Two arrays with the same payloads answer alike** (whatever their sizes and home
functions): a rehash changes no answer. -/
theorem get_congr {key : ι → κ} {home home' : κ → Nat} {slots slots' : List (Option ι)}
    (hI : Inv key home slots) (hI' : Inv key home' slots')
    (hsame : ∀ y, (∃ j : Nat, slots'[j]? = some (some y)) ↔ ∃ j : Nat, slots[j]? = some (some y)) (k : κ) :
    get key home' slots' k = get key home slots k := by
  cases hg : get key home slots k with
  | none =>
    rw [get_none_iff hI] at hg
    rw [get_none_iff hI']
    intro j x hx
    obtain ⟨j', hj'⟩ := (hsame x).mp ⟨j, hx⟩
    exact hg j' x hj'
  | some x =>
    rw [get_some_iff hI] at hg
    rw [get_some_iff hI']
    exact ⟨(hsame x).mpr hg.1, hg.2⟩

/-! ## Writing -/

/-- A payload written at a slot of its key's path that no empty slot precedes, where no other
slot holds its key, keeps the invariant. -/
theorem set_inv {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) {j : Nat} {x : ι}
    (hpath : ∃ d, d < slots.length ∧ at_ slots.length (home (key x)) d = j ∧
      ∀ d', d' < d → slots[at_ slots.length (home (key x)) d']? ≠ some none)
    (hoth : ∀ (j' : Nat) z, j' ≠ j → slots[j']? = some (some z) → key z ≠ key x)
    (hload : load (slots.set j (some x)) < slots.length) :
    Inv key home (slots.set j (some x)) := by
  have hjl : j < slots.length := by
    obtain ⟨d, _, hat, _⟩ := hpath
    rw [← hat]; exact at_lt _ _ hI.pos
  have hlen : (slots.set j (some x)).length = slots.length := List.length_set
  have hold : ∀ (j' : Nat) z, (slots.set j (some x))[j']? = some (some z) →
      (j' = j ∧ z = x) ∨ (j' ≠ j ∧ slots[j']? = some (some z)) := by
    intro j' z hz
    by_cases hjj : j = j'
    · subst hjj
      rw [get_set_self hjl] at hz
      exact Or.inl ⟨rfl, (Option.some.inj (Option.some.inj hz)).symm⟩
    · rw [get_set_ne hjj] at hz
      exact Or.inr ⟨fun h => hjj h.symm, hz⟩
  refine ⟨fun k => by rw [hlen]; exact hI.home_lt k, fun j' z hz => ?_, fun j1 j2 z1 z2 h1 h2 hk => ?_,
    by rw [hlen]; exact hload⟩
  · rw [hlen]
    rcases hold j' z hz with ⟨rfl, rfl⟩ | ⟨_, hz'⟩
    · obtain ⟨d, hd, hat, hne⟩ := hpath
      exact ⟨d, hd, hat, fun d' hd' => set_ne_none (hne d' hd')⟩
    · obtain ⟨d, hd, hat, hne⟩ := hI.reach j' z hz'
      exact ⟨d, hd, hat, fun d' hd' => set_ne_none (hne d' hd')⟩
  · rcases hold j1 z1 h1 with ⟨rfl, rfl⟩ | ⟨hn1, h1'⟩ <;>
      rcases hold j2 z2 h2 with ⟨rfl, rfl⟩ | ⟨hn2, h2'⟩
    · rfl
    · exact absurd hk.symm (hoth j2 z2 hn2 h2')
    · exact absurd hk (hoth j1 z1 hn1 h1')
    · exact hI.uniq j1 j2 z1 z2 h1' h2' hk

/-- **`tab_put`'s write**: at the slot where the loop for the payload's key stopped. -/
def put (key : ι → κ) (home : κ → Nat) (slots : List (Option ι)) (x : ι) : List (Option ι) :=
  match probe key slots (home (key x)) (key x) slots.length 0 with
  | some (j, _) => slots.set j (some x)
  | none => slots

theorem put_length {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)} {x : ι} :
    (put key home slots x).length = slots.length := by
  unfold put
  split
  · exact List.length_set
  · rfl

/-- **A write keeps the invariant** while a slot stays empty, and the array then holds the
payload written and the earlier payloads with other keys. -/
theorem put_inv {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) (x : ι) (hroom : load slots + 1 < slots.length) :
    Inv key home (put key home slots x) ∧
      load (put key home slots x) ≤ load slots + 1 ∧
      ∀ y, (∃ j : Nat, (put key home slots x)[j]? = some (some y)) ↔
        (y = x ∨ (key y ≠ key x ∧ ∃ j : Nat, slots[j]? = some (some y))) := by
  by_cases hpres : ∃ (j : Nat) (y : ι), slots[j]? = some (some y) ∧ key y = key x
  · obtain ⟨j, y, hy, hky⟩ := hpres
    have hp := probe_hit hI hy
    rw [hky] at hp
    have hput : put key home slots x = slots.set j (some x) := by unfold put; rw [hp]
    have hjl : j < slots.length := (List.getElem?_eq_some_iff.mp hy).1
    have hoth : ∀ (j' : Nat) z, j' ≠ j → slots[j']? = some (some z) → key z ≠ key x := fun j' z hj' hz hk =>
      hj' (hI.uniq j' j z y hz hy (by rw [hk, hky]))
    rw [hput]
    refine ⟨set_inv hI ?_ hoth (by rw [load_set_some slots j hy]; omega),
      by rw [load_set_some slots j hy]; omega, fun z => ⟨?_, ?_⟩⟩
    · obtain ⟨d, hd, hat, hne⟩ := hI.reach j y hy
      rw [hky] at hat hne
      exact ⟨d, hd, hat, hne⟩
    · rintro ⟨j', hz⟩
      by_cases hjj : j = j'
      · subst hjj
        rw [get_set_self hjl] at hz
        exact Or.inl (Option.some.inj (Option.some.inj hz)).symm
      · rw [get_set_ne hjj] at hz
        exact Or.inr ⟨hoth j' z (fun h => hjj h.symm) hz, j', hz⟩
    · rintro (rfl | ⟨hk, j', hz⟩)
      · exact ⟨j, get_set_self hjl⟩
      · have hjj : j ≠ j' := by
          rintro rfl
          rw [hy] at hz
          obtain rfl := Option.some.inj (Option.some.inj hz)
          exact hk hky
        exact ⟨j', by rw [get_set_ne hjj]; exact hz⟩
  · have habs : ∀ (j : Nat) y, slots[j]? = some (some y) → key y ≠ key x := fun j y hy hk =>
      hpres ⟨j, y, hy, hk⟩
    obtain ⟨e, he, hp, hemp, hne⟩ := probe_miss hI habs
    have hput : put key home slots x = slots.set (at_ slots.length (home (key x)) e) (some x) := by
      unfold put; rw [hp]
    have hjl : at_ slots.length (home (key x)) e < slots.length := at_lt _ _ hI.pos
    rw [hput]
    refine ⟨set_inv hI ⟨e, he, rfl, hne⟩ (fun j' z _ hz => habs j' z hz)
      (by rw [load_set_none slots _ hemp]; exact hroom),
      by rw [load_set_none slots _ hemp]; omega, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨j', hz⟩
      by_cases hjj : at_ slots.length (home (key x)) e = j'
      · subst hjj
        rw [get_set_self hjl] at hz
        exact Or.inl (Option.some.inj (Option.some.inj hz)).symm
      · rw [get_set_ne hjj] at hz
        exact Or.inr ⟨habs j' z hz, j', hz⟩
    · rintro (rfl | ⟨-, j', hz⟩)
      · exact ⟨_, get_set_self hjl⟩
      · have hjj : at_ slots.length (home (key x)) e ≠ j' := by
          intro h
          rw [h] at hemp
          rw [hemp] at hz
          exact nomatch hz
        exact ⟨j', by rw [get_set_ne hjj]; exact hz⟩

/-! ## Growth: the rehash of `tab_grow` -/

/-- The payloads of an array, in slot order. -/
def payloads (slots : List (Option ι)) : List ι := slots.filterMap id

theorem mem_payloads {slots : List (Option ι)} {y : ι} :
    y ∈ payloads slots ↔ ∃ j : Nat, slots[j]? = some (some y) := by
  unfold payloads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, rfl : o = some y⟩
    exact List.mem_iff_getElem?.mp ho
  · rintro ⟨j, hj⟩
    exact ⟨some y, List.mem_of_getElem? hj, rfl⟩

theorem load_eq_payloads : ∀ l : List (Option ι), load l = (payloads l).length
  | [] => rfl
  | none :: l => by simpa [load, payloads] using load_eq_payloads l
  | some _ :: l => by simpa [load, payloads] using load_eq_payloads l

theorem payloads_pairwise {key : ι → κ} : ∀ (l : List (Option ι)),
    (∀ (j j' : Nat) x x', l[j]? = some (some x) → l[j']? = some (some x') → key x = key x' →
      j = j') → (payloads l).Pairwise (fun a b => key a ≠ key b)
  | [], _ => by simp [payloads]
  | none :: l, h => by
    have := payloads_pairwise l fun j j' x x' hx hx' hk => by
      have := h (j + 1) (j' + 1) x x' (by simpa using hx) (by simpa using hx') hk
      omega
    simpa [payloads] using this
  | some x :: l, h => by
    have ih := payloads_pairwise l fun j j' x x' hx hx' hk => by
      have := h (j + 1) (j' + 1) x x' (by simpa using hx) (by simpa using hx') hk
      omega
    have hx : payloads (some x :: l) = x :: payloads l := by simp [payloads]
    rw [hx, List.pairwise_cons]
    refine ⟨fun b hb hk => ?_, ih⟩
    obtain ⟨j, hj⟩ := mem_payloads.mp hb
    have := h 0 (j + 1) x b rfl (by simpa using hj) hk
    omega

theorem load_replicate : ∀ m : Nat, load (List.replicate m (none : Option ι)) = 0
  | 0 => rfl
  | m + 1 => by simpa [List.replicate_succ, load] using load_replicate m

theorem replicate_get {n j : Nat} {x : ι} :
    (List.replicate n (none : Option ι))[j]? ≠ some (some x) := by
  intro h
  have := List.mem_of_getElem? h
  simp at this

/-- The empty array. -/
theorem Inv.empty {key : ι → κ} {home : κ → Nat} {n : Nat} (hn : 0 < n)
    (hh : ∀ k, home k < n) : Inv key home (List.replicate n none) :=
  ⟨fun k => by simpa using hh k, fun _ _ hx => absurd hx replicate_get,
    fun _ _ _ _ hx => absurd hx replicate_get, by rw [load_replicate]; simpa using hn⟩

/-- A run of writes. -/
def putAll (key : ι → κ) (home : κ → Nat) : List ι → List (Option ι) → List (Option ι)
  | [], s => s
  | x :: xs, s => putAll key home xs (put key home s x)

theorem putAll_inv {key : ι → κ} {home : κ → Nat} : ∀ (xs : List ι) (s : List (Option ι)),
    Inv key home s → load s + xs.length < s.length → xs.Pairwise (fun a b => key a ≠ key b) →
    Inv key home (putAll key home xs s) ∧ (putAll key home xs s).length = s.length ∧
      load (putAll key home xs s) ≤ load s + xs.length ∧
      ∀ y, (∃ j : Nat, (putAll key home xs s)[j]? = some (some y)) ↔
        (y ∈ xs ∨ ((∀ x ∈ xs, key x ≠ key y) ∧ ∃ j : Nat, s[j]? = some (some y)))
  | [], s, hI, _, _ => ⟨hI, rfl, Nat.le_refl _, fun y => by simp [putAll]⟩
  | x :: xs, s, hI, hroom, hpw => by
    rw [List.length_cons] at hroom
    obtain ⟨hI1, hl1, hm1⟩ := put_inv hI x (by omega)
    obtain ⟨hx, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hI2, hlen2, hl2, hm2⟩ := putAll_inv xs (put key home s x) hI1
      (by rw [put_length]; omega) hpw'
    rw [putAll]
    refine ⟨hI2, by rw [hlen2, put_length], by rw [List.length_cons]; omega, fun y => ?_⟩
    rw [hm2 y, hm1 y]
    constructor
    · rintro (h | ⟨h1, rfl | ⟨h2, h3⟩⟩)
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inl List.mem_cons_self
      · refine Or.inr ⟨fun z hz => ?_, h3⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact fun h => h2 h.symm
        · exact h1 z hz
    · rintro (h | ⟨h1, h3⟩)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨fun z hz h => hx z hz h.symm, Or.inl rfl⟩
        · exact Or.inl h
      · exact Or.inr ⟨fun z hz => h1 z (List.mem_cons_of_mem _ hz),
          Or.inr ⟨fun h => h1 x List.mem_cons_self h.symm, h3⟩⟩

/-- **`tab_grow`'s loop** (`01_tab.pk:59-69`): every payload of the old area is put into an
empty area of `n'` slots, with the home function of the new size. -/
def rehash (key : ι → κ) (home' : κ → Nat) (n' : Nat) (slots : List (Option ι)) :
    List (Option ι) :=
  putAll key home' (payloads slots) (List.replicate n' none)

/-- **The rehashed array has the invariant and the same payloads** (so, by `get_congr`, the
same answers). -/
theorem rehash_inv {key : ι → κ} {home home' : κ → Nat} {slots : List (Option ι)} {n' : Nat}
    (hI : Inv key home slots) (hh : ∀ k, home' k < n') (hroom : load slots < n') :
    Inv key home' (rehash key home' n' slots) ∧ (rehash key home' n' slots).length = n' ∧
      load (rehash key home' n' slots) ≤ load slots ∧
      ∀ y, (∃ j : Nat, (rehash key home' n' slots)[j]? = some (some y)) ↔
        ∃ j : Nat, slots[j]? = some (some y) := by
  obtain ⟨h1, h2, h3, h4⟩ := putAll_inv (key := key) (home := home') (payloads slots)
    (List.replicate n' none) (Inv.empty (by omega) hh)
    (by rw [load_replicate, ← load_eq_payloads]; simpa using hroom)
    (payloads_pairwise slots hI.uniq)
  refine ⟨h1, by rw [rehash, h2]; simp, by
    rw [load_replicate, ← load_eq_payloads] at h3; simpa [rehash] using h3, fun y => ?_⟩
  rw [rehash, h4 y, mem_payloads]
  constructor
  · rintro (h | ⟨-, j, hj⟩)
    · exact h
    · exact absurd hj replicate_get
  · exact Or.inl

/-- For a table whose keys are read through a store (`ITab`: the key of an id is its row): the
invariant survives a change of the key function that keeps the keys of the payloads held. -/
theorem Inv.congr {key key' : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (hI : Inv key home slots) (h : ∀ (j : Nat) x, slots[j]? = some (some x) → key' x = key x) :
    Inv key' home slots where
  home_lt := hI.home_lt
  reach j x hx := by rw [h j x hx]; exact hI.reach j x hx
  uniq j j' x x' hx hx' hk := hI.uniq j j' x x' hx hx' (by rw [← h j x hx, ← h j' x' hx', hk])
  free := hI.free

end OA

/-! ## A key ↦ value table against its association list -/

/-- **The slots hold the table `l`**: the array has the invariant, and the loop finds under a
key the first value `l` has for it. -/
def TabRep {κ ν : Type} [DecidableEq κ] (home : κ → Nat) (slots : List (Option (κ × ν)))
    (l : List (κ × ν)) : Prop :=
  OA.Inv Prod.fst home slots ∧ ∀ k, (OA.get Prod.fst home slots k).map Prod.snd = assoc k l

/-- **`tab_get` is `assoc`.** -/
theorem tabGet_assoc {κ ν : Type} [DecidableEq κ] {home : κ → Nat}
    {slots : List (Option (κ × ν))} {l : List (κ × ν)} (h : TabRep home slots l) (k : κ) :
    (OA.get Prod.fst home slots k).map Prod.snd = assoc k l := h.2 k

/-- **`tab_put` is the cons**, of an absent key (an insertion) or of a present one (the value
is overwritten; `assoc` reads the newest entry). -/
theorem tabPut_cons {κ ν : Type} [DecidableEq κ] {home : κ → Nat}
    {slots : List (Option (κ × ν))} {l : List (κ × ν)} (h : TabRep home slots l) (k : κ) (v : ν)
    (hroom : OA.load slots + 1 < slots.length) :
    TabRep home (OA.put Prod.fst home slots (k, v)) ((k, v) :: l) := by
  obtain ⟨hI', -, hmem⟩ := OA.put_inv h.1 (k, v) hroom
  refine ⟨hI', fun k' => ?_⟩
  rw [assoc]
  by_cases hk : k = k'
  · subst hk
    have : OA.get Prod.fst home (OA.put Prod.fst home slots (k, v)) k = some (k, v) :=
      (OA.get_some_iff hI').mpr ⟨(hmem (k, v)).mpr (Or.inl rfl), rfl⟩
    rw [this]; simp
  · rw [ite_eq_right hk, ← h.2 k']
    congr 1
    cases hg : OA.get Prod.fst home slots k' with
    | none =>
      rw [OA.get_none_iff h.1] at hg
      rw [OA.get_none_iff hI']
      intro j y hy
      rcases (hmem y).mp ⟨j, hy⟩ with rfl | ⟨-, j', hj'⟩
      · exact hk
      · exact hg j' y hj'
    | some y =>
      rw [OA.get_some_iff h.1] at hg
      rw [OA.get_some_iff hI']
      refine ⟨(hmem y).mpr (Or.inr ⟨fun hy => hk (by rw [← hg.2, hy]), hg.1⟩), hg.2⟩

/-- **Growth keeps the table**: another array (another size, another home function) with the
invariant and the same payloads holds the same list. -/
theorem TabRep.regrow {κ ν : Type} [DecidableEq κ] {home home' : κ → Nat}
    {slots slots' : List (Option (κ × ν))} {l : List (κ × ν)} (h : TabRep home slots l)
    (hI' : OA.Inv Prod.fst home' slots')
    (hsame : ∀ y, (∃ j : Nat, slots'[j]? = some (some y)) ↔ ∃ j : Nat, slots[j]? = some (some y)) :
    TabRep home' slots' l :=
  ⟨hI', fun k => by rw [OA.get_congr h.1 hI' hsame k]; exact h.2 k⟩

/-- The empty table. -/
theorem TabRep.empty {κ ν : Type} [DecidableEq κ] {home : κ → Nat} {n : Nat} (hn : 0 < n)
    (hh : ∀ k, home k < n) : TabRep home (List.replicate n (none : Option (κ × ν))) [] :=
  ⟨OA.Inv.empty hn hh, fun k => by
    rw [(OA.get_none_iff (OA.Inv.empty hn hh)).mpr fun _ _ hx => absurd hx OA.replicate_get]; rfl⟩

/-- **`tab_grow` keeps the table.** -/
theorem TabRep.rehash {κ ν : Type} [DecidableEq κ] {home home' : κ → Nat}
    {slots : List (Option (κ × ν))} {l : List (κ × ν)} {n' : Nat} (h : TabRep home slots l)
    (hh : ∀ k, home' k < n') (hroom : OA.load slots < n') :
    TabRep home' (OA.rehash Prod.fst home' n' slots) l :=
  h.regrow (OA.rehash_inv h.1 hh hroom).1 (OA.rehash_inv h.1 hh hroom).2.2.2


/-! ## A key ↦ value table with its growth: `tab_get`, `tab_put` as the program has them -/

section Tab
variable {κ ν : Type} [DecidableEq κ]

/-- **`tab_get`** (`01_tab.pk:36-49` at nm-pancake 552abcc): the value under the key, `none`
where the program returns 0.  `home n` is the home slot in an area of `n` slots. -/
def tabGetP (home : Nat → κ → Nat) (slots : List (Option (κ × ν))) (k : κ) : Option ν :=
  (OA.get Prod.fst (home slots.length) slots k).map Prod.snd

/-- **`tab_put`** (`01_tab.pk:97-115`, with `tab_grow` `:51-72`): the write at the slot where
the probe stops; then, where the load has reached one half, the rehash into an area of twice
the size, a capacity failure beyond `maxn` slots.  (An overwrite leaves the load as it was, so
the test is the program's, which makes it after an insertion only.) -/
def tabPutP (home : Nat → κ → Nat) (maxn : Nat) (slots : List (Option (κ × ν))) (k : κ) (v : ν) :
    Except Err (List (Option (κ × ν))) :=
  if 2 * OA.load (OA.put Prod.fst (home slots.length) slots (k, v)) < slots.length then
    .ok (OA.put Prod.fst (home slots.length) slots (k, v))
  else if 2 * slots.length ≤ maxn then
    .ok (OA.rehash Prod.fst (home (2 * slots.length)) (2 * slots.length)
      (OA.put Prod.fst (home slots.length) slots (k, v)))
  else .error .cap

/-- **The table holds the list `l`, with room for a write**: the array of `TabRep` at the home
function of its own size, at a load below one half. -/
structure TabOK (home : Nat → κ → Nat) (slots : List (Option (κ × ν))) (l : List (κ × ν)) :
    Prop where
  rep : TabRep (home slots.length) slots l
  room : 2 * OA.load slots < slots.length
  two : 2 ≤ slots.length

/-- **`tab_get` is `assoc`.** -/
theorem tabGetP_eq {home : Nat → κ → Nat} {slots : List (Option (κ × ν))} {l : List (κ × ν)}
    (h : TabOK home slots l) (k : κ) : tabGetP home slots k = assoc k l := h.rep.2 k

/-- **`tab_put` is the cons**, growth included. -/
theorem tabPutP_ok {home : Nat → κ → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    {slots slots' : List (Option (κ × ν))} {l : List (κ × ν)} (h : TabOK home slots l) {k : κ}
    {v : ν} (hp : tabPutP home maxn slots k v = .ok slots') : TabOK home slots' ((k, v) :: l) := by
  have hroom : OA.load slots + 1 < slots.length := by have := h.room; have := h.two; omega
  have h1 := tabPut_cons h.rep k v hroom
  have hl1 : (OA.put Prod.fst (home slots.length) slots (k, v)).length = slots.length :=
    OA.put_length
  have hld := (OA.put_inv h.rep.1 (k, v) hroom).2.1
  unfold tabPutP at hp
  split at hp
  · rename_i hlt
    obtain rfl := Except.ok.inj hp
    exact ⟨by rw [hl1]; exact h1, by rw [hl1]; exact hlt, by rw [hl1]; exact h.two⟩
  · split at hp
    case isFalse => exact nomatch hp
    obtain rfl := Except.ok.inj hp
    have hr := OA.rehash_inv (home' := home (2 * slots.length)) (n' := 2 * slots.length) h1.1
      (fun k' => hh _ k' (by have := h.two; omega)) (by omega)
    have h2 := h1.rehash (home' := home (2 * slots.length)) (n' := 2 * slots.length)
      (fun k' => hh _ k' (by have := h.two; omega)) (by omega)
    refine ⟨by rw [hr.2.1]; exact h2, ?_, ?_⟩
    · rw [hr.2.1]; have := hr.2.2.1; omega
    · rw [hr.2.1]; have := h.two; omega

/-- **`tab_put` fails at the capacity only.** -/
theorem tabPutP_err {home : Nat → κ → Nat} {maxn : Nat} {slots : List (Option (κ × ν))} {k : κ}
    {v : ν} {e : Err} (hp : tabPutP home maxn slots k v = .error e) : e = .cap := by
  unfold tabPutP at hp
  split at hp
  · exact nomatch hp
  · split at hp
    · exact nomatch hp
    · exact (Except.error.inj hp).symm

/-- The empty table (`tab_new`, `tab_reset`: every key cleared). -/
theorem TabOK.empty {home : Nat → κ → Nat} (hh : ∀ n k, 0 < n → home n k < n) {n : Nat}
    (hn : 2 ≤ n) : TabOK home (List.replicate n (none : Option (κ × ν))) [] :=
  ⟨by rw [List.length_replicate]; exact TabRep.empty (by omega) fun k => hh n k (by omega),
    by rw [OA.load_replicate, List.length_replicate]; omega, by rw [List.length_replicate]; exact hn⟩

end Tab

end NM.L2

#print axioms NM.L2.OA.get_some_iff
#print axioms NM.L2.OA.get_none_iff
#print axioms NM.L2.OA.put_inv
#print axioms NM.L2.tabPut_cons
#print axioms NM.L2.TabRep.regrow
#print axioms NM.L2.OA.rehash_inv
#print axioms NM.L2.TabRep.rehash
#print axioms NM.L2.tabPutP_ok
