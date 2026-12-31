import ConPanqueque.Lift.Trial.VdBase

/-!
# Trial: the checks of a block, their invariants

`Vs s0 x`: only the words of the checks have changed.  **`VI`**: which constructor records have been taken, in what order, and the rows written for them.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop} {D : RdB} {s0 x y : St σ}

theorem bW_0 {b : Bool} (h : bW b = 0) : b = false := by cases b with | false => rfl | true => exact absurd h (by decide)

/-- The words that the checks write. -/
def VdW (q : W) : Prop := q = 292057776168 ∨ q = 292057776240 ∨ (292061970432 ≤ q.toNat ∧ q.toNat < 292070359040) ∨ (294205259776 ≤ q.toNat ∧ q.toNat < 294742130688)

theorem VdW.id {q : W} (h : VdW q) : IdW q := by
  unfold IdW
  rcases h with h | h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · omega
  · omega

/-- Only the checks' words have changed. -/
structure Vs (s0 x : St σ) : Prop where
  ffi : x.ffi = s0.ffi
  out : ∀ q, ¬ VdW q → x.mem q = s0.mem q

theorem Vs.rfl' (s : St σ) : Vs s s := ⟨rfl, fun _ _ => rfl⟩
theorem Vs.sm (h : Vs s0 x) (h' : Sme x y) : Vs s0 y := ⟨h'.2.trans h.ffi, fun q hq => by rw [h'.1]; exact h.out q hq⟩
theorem Vs.tr (h : Vs s0 x) (hf : y.ffi = x.ffi) (o : ∀ q, ¬ VdW q → y.mem q = x.mem q) : Vs s0 y := ⟨hf.trans h.ffi, fun q hq => (o q hq).trans (h.out q hq)⟩

/-- Only the two cells of the checks have changed. -/
structure Vt (s0 x : St σ) : Prop extends Vs s0 x where
  ic : ∀ q, q ≠ 292057776168 → q ≠ 292057776240 → x.mem q = s0.mem q

theorem Vt.rfl' (s : St σ) : Vt s s := ⟨.rfl' s, fun _ _ _ => rfl⟩
theorem Vt.sm (h : Vt s0 x) (h' : Sme x y) : Vt s0 y := ⟨h.toVs.sm h', fun q a b => by rw [h'.1]; exact h.ic q a b⟩
theorem Vt.dec (h : Vt s0 x) : Vt s0 x.dec := h.sm (y := x.dec) ⟨rfl, rfl⟩
theorem Vt.tr (h : Vt s0 x) (hf : y.ffi = x.ffi) (o : ∀ q, q ≠ 292057776168 → q ≠ 292057776240 → y.mem q = x.mem q) : Vt s0 y :=
  ⟨h.toVs.tr hf fun q hq => o q (fun c => hq (.inl c)) fun c => hq (.inr (.inl c)), fun q a b => (o q a b).trans (h.ic q a b)⟩

theorem mkA_nat {v : W} (h : v.toNat < 134217728) : (294205259776 + v <<< (2 : Nat) : W).toNat = 294205259776 + 4 * v.toNat := by
  have e : v = nw v.toNat := by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, BitVec.toNat_add, shl_nat, nw64 (by omega), show (294205259776 : W).toNat = 294205259776 from rfl]; omega

theorem Vs.fix {q : W} (h : IbR D.tys.length 0 D.rcs.length D.nrl D.pl q) (l1 : D.tys.length ≤ 16384) (l2 : D.rcs.length ≤ 16384) (l3 : D.nrl ≤ 1048576) (l4 : D.pl ≤ 134217728) : ¬ VdW q := fun c => by
  have k1 : (292057776168 : W).toNat = 292057776168 := rfl
  have k2 : (292057776240 : W).toNat = 292057776240 := rfl
  unfold IbR at h
  rcases c with c | c | c | c
  · rw [c] at h; omega
  · rw [c] at h; omega
  · omega
  · omega

theorem Vs.ty (h : IbI C F s Ex J D s0) (v : Vs s0 x) {i : Nat} (hi : i < D.tys.length) : TyRow C s.mem Ex x.mem D.pl i D.tys[i] :=
  have l := Nat.le_trans h.pll h.pcl
  (h.ty i hi).keep (nc := 0) (nr := D.rcs.length) (nrl := D.nrl) hi h.ntl (Nat.le_refl _) l fun q hq => v.out q (Vs.fix hq h.ntl h.nrl h.rll l)

theorem Vs.rc (h : IbI C F s Ex J D s0) (v : Vs s0 x) {i : Nat} (hi : i < D.rcs.length) : RcRow C s.mem Ex x.mem D.nrl D.pl i D.rcs[i] :=
  have l := Nat.le_trans h.pll h.pcl
  (h.rc i hi).keep (nc := 0) (nt := D.tys.length) (nrl := D.nrl) hi h.nrl (Nat.le_refl _) h.rll (Nat.le_refl _) l fun q hq => v.out q (Vs.fix hq h.ntl h.nrl h.rll l)

theorem Vs.ls (h : IbI C F s Ex J D s0) (v : Vs s0 x) {o : Nat} {us : List Nat} (hl : LsR C s.mem s0.mem D.pl o us) : LsR C s.mem x.mem D.pl o us :=
  have l := Nat.le_trans h.pll h.pcl
  hl.keep (Nat.le_refl _) l fun q h1 h2 => v.out q fun c => by
    rcases c with c | c | c | c
    · rw [c] at h1; exact absurd h1 (by decide)
    · rw [c] at h1; exact absurd h1 (by decide)
    · omega
    · omega

theorem Vs.ff (K : IbK C X F p n z s Ex J Pw) (h : IbI C F s Ex J D s0) (v : Vs s0 x) : FF F s x :=
  ⟨v.ffi.trans h.ff.ffi, fun q hq => (v.out q fun c => hq (K.hI q c.id)).trans (h.ff.same q hq)⟩

/-- **The functions that the checks call**, and what they compute: the length of a telescope, that of a telescope before a sort, and the name before `rec`. -/
structure VdK (C : Ctx) (X : MlS → W → St σ → Prop) (F : W → Prop) (s : St σ) (Ex : Nat → W → Prop) (pi : Nat → Nat) (so : Nat → Option Nat) (rn : Nat → Option W) : Prop where
  bad : ∀ s, X (nm [69, 114, 114]) 14 s
  pi : ∀ i w (x : St σ) (Q : W → St σ → Prop), Ex i w → FF F s x → pi i < 2 ^ 32 ∧ ((∀ y, Sme x y → Q (nw (pi i)) y) → wp (Nm.l_ix_pi_count C w) Q X x)
  so : ∀ i w (x : St σ) (Q : W → St σ → Prop), Ex i w → FF F s x → (∀ y r, Sme x y → (∀ n, so i = some n → n < 2 ^ 32 ∧ r = nw (n + 1)) → Q r y) → wp (Nm.l_ix_pi_sort_len C w) Q X x
  isr : ∀ u w (x : St σ) (Q : W → St σ → Prop), NidR C s.mem u w → w ≠ 0 → FF F s x → (∀ y r, Sme x y → (r = 0 → rn u = none) → Q r y) → wp (Nm.l_ix_name_is C w 3 6514034) Q X x
  pre : ∀ u w (x : St σ) (Q : W → St σ → Prop), NidR C s.mem u w → FF F s x → (∀ y r, Sme x y → (∀ v, rn u = some v → r = v) → Q r y) → wp (Nm.l_ix_name_prefix C w) Q X x

/-- An `all` list names the block's types. -/
def AllOk (C : Ctx) (m0 : W → W) (tys : List IndTypeRec) (us : List Nat) : Prop := us.length = tys.length ∧ ∀ j (h : j < us.length) (h' : j < tys.length), SameN C m0 us[j] tys[j].cv.name

/-- **The record `k` is the constructor `j` of the type `t`**; `mk` are the marks. -/
structure PosOk (C : Ctx) (m0 mk : W → W) (pi : Nat → Nat) (npd : Nat) (cts : List IndCtorRec) (t : IndTypeRec) (j k : Nat) : Prop where
  ex : ∃ (hj : j < t.ctors.length) (hk : k < cts.length), SameN C m0 t.ctors[j] cts[k].cv.name ∧ (∀ ci, cts[k].cidx = some ci → ci = j) ∧ (∀ iw, cts[k].induct = some iw → SameN C m0 iw t.cv.name) ∧ npd + cts[k].numFields = pi cts[k].cv.type ∧
    ∃ w, NidR C m0 t.ctors[j] w ∧ ld32 C mk (294205259776 + w <<< (2 : Nat)) = some (nw k)

/-- The records in the block's order, each with its type. -/
def ordK (kss : List (List Nat)) : List (Nat × Nat) := kss.zipIdx.flatMap fun x => x.1.map (·, x.2)

theorem ordK_snoc (kss : List (List Nat)) (ks : List Nat) : ordK (kss ++ [ks]) = ordK kss ++ ks.map (·, kss.length) := by
  unfold ordK; rw [List.zipIdx_append, List.flatMap_append]; simp

theorem ordK_fst : ∀ kss : List (List Nat), (ordK kss).map (·.1) = kss.flatten := by
  intro kss
  have : ∀ (l : List (List Nat)) (n : Nat), ((l.zipIdx n).flatMap fun x => x.1.map (·, x.2)).map (·.1) = l.flatten := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih => intro n; rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih, List.flatten_cons]; simp [Function.comp_def]
  exact this kss 0

/-- The row of an ordered constructor: the record's, and its type. -/
def OcRow (C : Ctx) (m0 ml : W → W) (Ex : Nat → W → Prop) (m : W → W) (pl o : Nat) (c : IndCtorRec) (t : IndTypeRec) (i : Nat) : Prop :=
  ∃ f l tn, RowK C m (rwA 292066164736 o) (setF (setF f 8 tn) 9 (nw i)) ∧ CtF C m0 Ex c l f ∧ LsR C m0 ml pl l c.cv.levelParams ∧ NidR C m0 t.cv.name tn

/-- **The taking of the records.**  `kss` are the types done, `ks` the type at hand. -/
structure VI (C : Ctx) (s : St σ) (Ex : Nat → W → Prop) (D : RdB) (pi : Nat → Nat) (npd : Nat) (s0 s1 : St σ) (kss : List (List Nat)) (ks : List Nat) (x : St σ) : Prop where
  vs : Vs s0 x
  mks : ∀ q : W, 294205259776 ≤ q.toNat → q.toNat < 294742130688 → x.mem q = s1.mem q
  cl : x.mem 292057776168 = s1.mem 292057776168 ∧ x.mem 292057776240 = s1.mem 292057776240
  le : kss.length ≤ D.tys.length
  dn : ∀ i (h : i < kss.length) (h' : i < D.tys.length), kss[i].length = D.tys[i].ctors.length ∧ ∀ j (hj : j < kss[i].length), PosOk C s.mem s1.mem pi npd D.cts D.tys[i] j kss[i][j]
  cr : ∀ (h' : kss.length < D.tys.length) j (hj : j < ks.length), PosOk C s.mem s1.mem pi npd D.cts D.tys[kss.length] j ks[j]
  nd : (kss.flatten ++ ks).Nodup
  bd : ∀ k ∈ kss.flatten ++ ks, k < D.cts.length
  ro : ∀ k (h : k < D.cts.length), ∃ f o, RowK C x.mem (rwA 292061970432 k) (setF f 9 (if k ∈ kss.flatten ++ ks then 1 else 0)) ∧ CtF C s.mem Ex D.cts[k] o f ∧ LsR C s.mem s0.mem D.pl o D.cts[k].cv.levelParams
  oc : ∀ o (h : o < (ordK kss ++ ks.map (·, kss.length)).length) k i, (ordK kss ++ ks.map (·, kss.length))[o] = (k, i) → ∃ (hk : k < D.cts.length) (hi : i < D.tys.length), OcRow C s.mem s0.mem Ex x.mem D.pl o D.cts[k] D.tys[i] i

theorem VI.sm {pi : Nat → Nat} {npd : Nat} {s1 : St σ} {kss : List (List Nat)} {ks : List Nat} (h : VI C s Ex D pi npd s0 s1 kss ks x) (e : Sme x y) : VI C s Ex D pi npd s0 s1 kss ks y where
  vs := h.vs.sm e
  mks := by rw [e.1]; exact h.mks
  cl := by rw [e.1]; exact h.cl
  le := h.le
  dn := h.dn
  cr := h.cr
  nd := h.nd
  bd := h.bd
  ro := by rw [e.1]; exact h.ro
  oc := by rw [e.1]; exact h.oc

/-- A type is done. -/
theorem VI.next {pi : Nat → Nat} {npd : Nat} {s1 : St σ} {kss : List (List Nat)} {ks : List Nat} (h : VI C s Ex D pi npd s0 s1 kss ks x) (hi : kss.length < D.tys.length) (hl : ks.length = D.tys[kss.length].ctors.length) : VI C s Ex D pi npd s0 s1 (kss ++ [ks]) [] x := by
  have e : (kss ++ [ks]).flatten ++ [] = kss.flatten ++ ks := by simp
  have e2 : ordK (kss ++ [ks]) ++ ([] : List Nat).map (·, (kss ++ [ks]).length) = ordK kss ++ ks.map (·, kss.length) := by rw [ordK_snoc]; simp
  refine ⟨h.vs, h.mks, h.cl, by rw [List.length_append]; exact hi, fun i h1 h2 => ?_, fun _ j hj => absurd hj (Nat.not_lt_zero _), by rw [e]; exact h.nd, by rw [e]; exact h.bd, by rw [e]; exact h.ro, by rw [e2]; exact h.oc⟩
  by_cases c : i < kss.length
  · simp only [List.getElem_append_left c]; exact h.dn i c h2
  · obtain rfl : i = kss.length := by rw [List.length_append, List.length_singleton] at h1; omega
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨hl, h.cr h2⟩

/-- **One record is taken**: its mark is set, and its row is copied. -/
theorem VI.take {pi : Nat → Nat} {npd : Nat} {s1 y : St σ} {kss : List (List Nat)} {ks : List Nat} (h : VI C s Ex D pi npd s0 s1 kss ks x) (hc : D.cts.length ≤ 65536) (hi : kss.length < D.tys.length) {k : Nat} (hk : k < D.cts.length) (hn : k ∉ kss.flatten ++ ks)
    (hp : PosOk C s.mem s1.mem pi npd D.cts D.tys[kss.length] ks.length k) (hO : (ordK kss ++ ks.map (·, kss.length)).length < 65536) (hf : y.ffi = x.ffi)
    (out : ∀ q : W, ¬ (292061970432 + 64 * k ≤ q.toNat ∧ q.toNat < 292061970432 + 64 * k + 64) → ¬ (292066164736 + 64 * (ordK kss ++ ks.map (·, kss.length)).length ≤ q.toNat ∧ q.toNat < 292066164736 + 64 * (ordK kss ++ ks.map (·, kss.length)).length + 64) → y.mem q = x.mem q)
    {f : Nat → W} {l : Nat} (r1 : RowK C y.mem (rwA 292061970432 k) (setF f 9 1)) (cf : CtF C s.mem Ex D.cts[k] l f) (ls : LsR C s.mem s0.mem D.pl l D.cts[k].cv.levelParams) {tn : W} (ht : NidR C s.mem D.tys[kss.length].cv.name tn)
    (r2 : RowK C y.mem (rwA 292066164736 (ordK kss ++ ks.map (·, kss.length)).length) (setF (setF (setF f 9 1) 8 tn) 9 (nw kss.length))) : VI C s Ex D pi npd s0 s1 kss (ks ++ [k]) y := by
  have k1 : (292061970432 : W).toNat = 292061970432 := rfl
  have k2 : (292066164736 : W).toNat = 292066164736 := rfl
  have k3 : (292057776168 : W).toNat = 292057776168 := rfl
  have k4 : (292057776240 : W).toNat = 292057776240 := rfl
  have e : kss.flatten ++ (ks ++ [k]) = kss.flatten ++ ks ++ [k] := (List.append_assoc ..).symm
  have e2 : ordK kss ++ (ks ++ [k]).map (·, kss.length) = ordK kss ++ ks.map (·, kss.length) ++ [(k, kss.length)] := by simp
  have v : Vs s0 y := h.vs.tr hf fun q hq => out q (fun c => hq (.inr (.inr (.inl (by omega))))) fun c => hq (.inr (.inr (.inl (by omega))))
  refine ⟨v, fun q h1 h2 => (out q (by omega) (by omega)).trans (h.mks q h1 h2), ⟨(out _ (by omega) (by omega)).trans h.cl.1, (out _ (by omega) (by omega)).trans h.cl.2⟩, h.le, h.dn, fun h' j hj => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases c : j < ks.length
    · simp only [List.getElem_append_left c]; exact h.cr h' j c
    · obtain rfl : j = ks.length := by rw [List.length_append, List.length_singleton] at hj; omega
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      exact hp
  · rw [e, List.nodup_append]
    exact ⟨h.nd, by simp, fun a ha b hb c => hn (by rw [List.mem_singleton] at hb; rw [← hb, ← c]; exact ha)⟩
  · rw [e]; intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.bd a ha
    · rw [List.mem_singleton.mp ha]; exact hk
  · rw [e]; intro a ha
    by_cases c : a = k
    · subst c
      exact ⟨f, l, by rw [ite_eq_left (List.mem_append_right _ (List.mem_singleton.mpr rfl))]; exact r1, cf, ls⟩
    · obtain ⟨f', o', a1, a2, a3⟩ := h.ro a ha
      have ea := rwA_nat (T := 292061970432) (k := a) (by omega) (by decide)
      refine ⟨f', o', ?_, a2, a3⟩
      have e3 : (if a ∈ kss.flatten ++ ks ++ [k] then (1 : W) else 0) = if a ∈ kss.flatten ++ ks then 1 else 0 := by simp [c]
      rw [e3]
      exact a1.congr (by omega) (by omega) fun q q1 q2 => out q (by omega) (by omega)
  · rw [e2]; intro o ho k' i' he
    by_cases c : o < (ordK kss ++ ks.map (·, kss.length)).length
    · rw [List.getElem_append_left c] at he
      obtain ⟨hk', hi', f', l', tn', a1, a2, a3, a4⟩ := h.oc o c k' i' he
      have ea := rwA_nat (T := 292066164736) (k := o) (by omega) (by decide)
      exact ⟨hk', hi', f', l', tn', a1.congr (by omega) (by omega) fun q q1 q2 => out q (by omega) (by omega), a2, a3, a4⟩
    · obtain rfl : o = (ordK kss ++ ks.map (·, kss.length)).length := by rw [List.length_append, List.length_singleton] at ho; omega
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨hk, hi, f, l, tn, ?_, cf, ls, ht⟩
      have : setF (setF (setF f 9 1) 8 tn) 9 (nw kss.length) = setF (setF f 8 tn) 9 (nw kss.length) := funext fun j => by
        unfold setF
        by_cases c : j = 9
        · rw [ite_eq_left c, ite_eq_left c]
        · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c]
      rwa [← this]

/-- The records before any is taken. -/
theorem VI.start {F : W → Prop} {J : List Nat → St σ → Prop} {pi : Nat → Nat} {npd : Nat} (h : IbI C F s Ex J D s0) (v : Vs s0 x) (o : ∀ q : W, 292061970432 ≤ q.toNat → q.toNat < 292066164736 → x.mem q = s0.mem q) : VI C s Ex D pi npd s0 x [] [] x := by
  refine ⟨v, fun _ _ _ => rfl, ⟨rfl, rfl⟩, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ j hj => absurd hj (Nat.not_lt_zero _), List.nodup_nil, fun k hk => absurd hk List.not_mem_nil, fun k hk => ?_, fun o ho => absurd ho (Nat.not_lt_zero _)⟩
  obtain ⟨f, l, a1, a2, a3⟩ := h.ct k hk
  have := h.ncl
  have k1 : (292061970432 : W).toNat = 292061970432 := rfl
  have ea := rwA_nat (T := 292061970432) (k := k) (by omega) (by decide)
  refine ⟨f, l, ?_, a2, a3⟩
  rw [ite_eq_right (by simp), setF_id a2.z9]
  exact a1.congr (by omega) (by omega) fun q q1 q2 => o q (by omega) (by omega)

/-- Different numbers below `n` are at most `n`. -/
theorem nodup_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ k ∈ l, k < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l => exact absurd (h a (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, l, hn, h => by
    have := nodup_le n (l.erase n) (hn.erase n) fun k hk => by
      have a := (hn.mem_erase_iff).mp hk
      have := h k a.2; omega
    rw [List.length_erase] at this
    split at this <;> omega

theorem VI.lt {pi : Nat → Nat} {npd : Nat} {s1 : St σ} {kss : List (List Nat)} {ks : List Nat} (h : VI C s Ex D pi npd s0 s1 kss ks x) {k : Nat} (hk : k < D.cts.length) (hn : k ∉ kss.flatten ++ ks) : (ordK kss ++ ks.map (·, kss.length)).length < D.cts.length := by
  have e : (ordK kss ++ ks.map (·, kss.length)).length = (kss.flatten ++ ks).length := by rw [← ordK_fst, List.length_append, List.length_append, List.length_map, List.length_map]
  have := nodup_le D.cts.length (kss.flatten ++ ks ++ [k]) (by
    rw [List.nodup_append]; exact ⟨h.nd, by simp, fun a ha b hb c => hn (by rw [List.mem_singleton] at hb; rw [← hb, ← c]; exact ha)⟩) fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact h.bd a ha
    · rw [List.mem_singleton.mp ha]; exact hk
  rw [List.length_append, List.length_singleton] at this
  omega

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.VI.lt
#print axioms ConPanqueque.Lift.Txt.VI.start
#print axioms ConPanqueque.Lift.Txt.VI.take
#print axioms ConPanqueque.Lift.Txt.VI.next
#print axioms ConPanqueque.Lift.Txt.Vs.rc
