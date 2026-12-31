import ConPanqueque.Lift.Trial.Rk3Rec

/-!
# Trial: the memory of the ordering

What `rk_order` computes is not specified.  `OrW` are the words it may write: its tables, the memo `T_XO`, the flags of the rows and four cells.  `OrI`: every other word is as it was.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type}

/-- The words of the ordering but for the memo. -/
def OrV (q : W) : Prop := (311385128960 ≤ q.toNat ∧ q.toNat < 312995741696) ∨ q.toNat = 68719478304 ∨ q.toNat = 68719478424 ∨ q.toNat = 68719478456 ∨ q.toNat = 68719478464 ∨
  (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136 ∧ q.toNat % 32 = 24)

/-- The words that the ordering may write. -/
def OrW (q : W) : Prop := OrV q ∨ T64.Own 68719482176 224145702912 24 q

theorem OrW.num {q : W} (h : OrW q) : (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∨ (311385128960 ≤ q.toNat ∧ q.toNat < 312995741696) ∨ q.toNat = 68719478304 ∨ q.toNat = 68719478424 ∨
    q.toNat = 68719478456 ∨ q.toNat = 68719478464 ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136 ∧ q.toNat % 32 = 24) := by
  rcases h with h | h
  · unfold OrV at h; omega
  · have := ownXO h; omega

/-- An address made of a base and an index. -/
theorem adr2 {b v : W} (hb : b.toNat < 2 ^ 40) (hv : v.toNat < 2 ^ 40) : (b + v <<< (2 : Nat)).toNat = b.toNat + 4 * v.toNat := by
  rw [BitVec.toNat_add, shl_nat]; omega

/-- **What the ordering keeps**, from `s0` on.  `M` is the length of the order, `K` a bound of the work stack. -/
structure OrI (C : Ctx) (M : W) (K : Nat) (s0 s : St σ) : Prop where
  ffi : SameF s0.ffi s.ffi
  same : ∀ q, ¬ OrW q → s.mem q = s0.mem q
  tab : ∃ f, T64.Map64 C s.mem 68719482176 224145702912 24 f
  len : s.mem 68719478424 = M
  stk : (s.mem 68719478304).toNat ≤ K

section
variable {C : Ctx} {M : W} {K : Nat} {s0 s s1 s' : St σ}

theorem OrI.dec (h : OrI C M K s0 s) : OrI C M K s0 s.dec := ⟨h.ffi, h.same, h.tab, h.len, h.stk⟩
theorem OrI.undec (h : OrI C M K s0 s.dec) : OrI C M K s0 s := ⟨h.ffi, h.same, h.tab, h.len, h.stk⟩
theorem OrI.wk {K' : Nat} (h : OrI C M K s0 s) (hk : K ≤ K') : OrI C M K' s0 s := ⟨h.ffi, h.same, h.tab, h.len, Nat.le_trans h.stk hk⟩

theorem OrI.put {M' : W} {K' : Nat} (hA : DomAll C) (h : OrI C M K s0 s) {m' : W → W} (o : ∀ q, ¬ OrV q → m' q = s.mem q) (e1 : m' 68719478424 = M') (e2 : (m' 68719478304).toNat ≤ K') : OrI C M' K' s0 ⟨m', s.clock, s.ffi⟩ :=
  ⟨h.ffi, fun q hq => (o q fun x => hq (.inl x)).trans (h.same q hq), h.tab.imp fun _ t => T64.Map64.frame (layXO hA) t fun q hq => o q fun x => by have := ownXO hq; unfold OrV at x; omega, e1, e2⟩

/-- A word that the ordering does not write is what it was. -/
theorem OrI.rd (h : OrI C M K s0 s) {a : W} (h4 : a.toNat % 4 = 0) (hq : ¬ OrW (align8 a)) : ld32 C s.mem a = ld32 C s0.mem a := ld32_congr h4 (h.same _ hq)

variable {X : MlS → W → St σ → Prop}

theorem wp_o32 {α : Type} (hA : DomAll C) (h : OrI C M K s0 s) {a v : W} {k : PM σ α} {Q : α → St σ → Prop} (h4 : a.toNat % 4 = 0) (h1 : 309237645312 ≤ a.toNat) (h2 : a.toNat < 335007449088) (hO : OrV (align8 a))
    (hk : ∀ s1, OrI C M K s0 s1 → wp k Q X s1) : wp (PM.upd (fun m => st32 C m a v) k) Q X s := by
  have a8 := align8_toNat a
  obtain ⟨m', e1, -, -, e2⟩ := st32_frame (C := C) (m := s.mem) v h4 (hA _ (by omega) (by omega) (by omega))
  have low : ∀ q : W, q.toNat < 309237645312 → m' q = s.mem q := fun q hq => e2 q (ne_of_toNat (by omega))
  exact wp_upd (m := m') e1 (hk ⟨m', s.clock, s.ffi⟩ (h.put hA (fun q hq => e2 q fun e => hq (e ▸ hO)) ((low _ (by decide)).trans h.len) (by rw [low _ (by decide)]; exact h.stk)))

theorem wp_o64 {α : Type} {M' : W} {K' : Nat} (hA : DomAll C) (h : OrI C M K s0 s) {a v : W} {k : PM σ α} {Q : α → St σ → Prop} (h4 : a.toNat % 8 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088) (hO : OrV a)
    (e1 : upd1 s.mem a v 68719478424 = M') (e2 : (upd1 s.mem a v 68719478304).toNat ≤ K') (hk : ∀ s1, OrI C M' K' s0 s1 → s1.mem = upd1 s.mem a v → wp k Q X s1) : wp (PM.upd (fun m => st64 C m a v) k) Q X s :=
  wp_st64 (hA _ h4 (by omega) h2) (hk ⟨upd1 s.mem a v, s.clock, s.ffi⟩ (h.put hA (fun _ hq => upd1_ne _ _ fun e => hq (e ▸ hO)) e1 e2) rfl)

/-- The top of the work stack. -/
theorem wp_stk {α : Type} {K' : Nat} (hA : DomAll C) (h : OrI C M K s0 s) {v : W} {k : PM σ α} {Q : α → St σ → Prop} (hv : v.toNat ≤ K') (hk : ∀ s1, OrI C M K' s0 s1 → s1.mem 68719478304 = v → wp k Q X s1) :
    wp (PM.upd (fun m => st64 C m 68719478304 v) k) Q X s :=
  wp_o64 (M' := M) (K' := K') hA h (by decide) (by decide) (by decide) (.inr (.inl rfl)) ((upd1_ne _ _ (by decide)).trans h.len) (by rw [upd1_self]; exact hv) fun s1 h1 e => hk s1 h1 (by rw [e]; exact upd1_self _ _ _)

/-- The length of the order. -/
theorem wp_len {α : Type} (hA : DomAll C) (h : OrI C M K s0 s) {v : W} {k : PM σ α} {Q : α → St σ → Prop} (hk : ∀ s1, OrI C v K s0 s1 → wp k Q X s1) :
    wp (PM.upd (fun m => st64 C m 68719478424 v) k) Q X s :=
  wp_o64 (M' := v) (K' := K) hA h (by decide) (by decide) (by decide) (.inr (.inr (.inl rfl))) (upd1_self _ _ _) (by rw [upd1_ne _ _ (by decide)]; exact h.stk) fun s1 h1 _ => hk s1 h1

/-- The two counters. -/
theorem wp_cnt {α : Type} (hA : DomAll C) (h : OrI C M K s0 s) {a v : W} (ha : a = 68719478456 ∨ a = 68719478464) {k : PM σ α} {Q : α → St σ → Prop} (hk : ∀ s1, OrI C M K s0 s1 → wp k Q X s1) :
    wp (PM.upd (fun m => st64 C m a v) k) Q X s := by
  rcases ha with rfl | rfl
  · exact wp_o64 (M' := M) (K' := K) hA h (by decide) (by decide) (by decide) (.inr (.inr (.inr (.inl rfl)))) ((upd1_ne _ _ (by decide)).trans h.len) (by rw [upd1_ne _ _ (by decide)]; exact h.stk) fun s1 h1 _ => hk s1 h1
  · exact wp_o64 (M' := M) (K' := K) hA h (by decide) (by decide) (by decide) (.inr (.inr (.inr (.inr (.inl rfl))))) ((upd1_ne _ _ (by decide)).trans h.len) (by rw [upd1_ne _ _ (by decide)]; exact h.stk) fun s1 h1 _ => hk s1 h1

theorem wp_r32 {α : Type} (hA : DomAll C) {a : W} {k : W → PM σ α} {Q : α → St σ → Prop} (h4 : a.toNat % 4 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088)
    (hk : ∀ v, v.toNat < 2 ^ 32 → ld32 C s.mem a = some v → wp (k v) Q X s) : wp (PM.ev (fun s => ld32 C s.mem a) k) Q X s := by
  obtain ⟨v, e, l⟩ := rd32 hA s.mem h4 h1 h2
  exact wp_ev (a := v) e (hk v l e)

theorem wp_r64 {α : Type} (hA : DomAll C) {a : W} {k : W → PM σ α} {Q : α → St σ → Prop} (h4 : a.toNat % 8 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088)
    (hk : wp (k (s.mem a)) Q X s) : wp (PM.ev (fun s => ld64 C s.mem a) k) Q X s := wp_ev (ld64_dom (hA _ h4 (by omega) h2)) hk
end

/-! ### The memo -/

section
variable {C : Ctx} {M : W} {K : Nat} {X : MlS → W → St σ → Prop} {s0 s : St σ}

theorem ownXO_cell {q : W} (h : T64.Own 68719482176 224145702912 24 q) : q ≠ 68719478424 ∧ q ≠ 68719478304 := by
  have := ownXO h
  have a1 : (68719478424 : W).toNat = 68719478424 := rfl
  have a2 : (68719478304 : W).toNat = 68719478304 := rfl
  exact ⟨ne_of_toNat (by omega), ne_of_toNat (by omega)⟩

theorem OrI.memo {s' : St σ} (h : OrI C M K s0 s) (hφ : SameF s.ffi s'.ffi) (ht : ∃ f, T64.Map64 C s'.mem 68719482176 224145702912 24 f) (o : ∀ a, ¬ T64.Own 68719482176 224145702912 24 a → s'.mem a = s.mem a) : OrI C M K s0 s' :=
  ⟨h.ffi.trans hφ, fun q hq => (o q fun x => hq (.inr x)).trans (h.same q hq), ht, (o _ fun x => (ownXO_cell x).1 rfl).trans h.len, by rw [o _ fun x => (ownXO_cell x).2 rfl]; exact h.stk⟩

theorem xo_get (hD : DomAll C) (h : OrI C M K s0 s) {k : W} (hk : k ≠ 0) : wp (Nm.l_tab_get C 68719482176 k) (fun _ s' => OrI C M K s0 s') X s := by
  obtain ⟨f, hf⟩ := h.tab
  exact (T64.tab_get_wp (layXO hD) hf hk).imp (fun _ s' ⟨_, e1, e2⟩ => ⟨by rw [e2]; exact h.ffi, by rw [e1]; exact h.same, by rw [e1]; exact h.tab, by rw [e1]; exact h.len, by rw [e1]; exact h.stk⟩) fun _ _ _ x => x

theorem xo_put (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hd : DropOk s0.ffi relName) (h : OrI C M K s0 s) {k v : W} (hk : k ≠ 0) : wp (Nm.l_tab_put C 68719482176 k v) (fun _ s' => OrI C M K s0 s') X s := by
  obtain ⟨f, hf⟩ := h.tab
  exact (T64.tab_put_wp hX (layXO hD) hf hk (hd.same h.ffi)).imp (fun _ s' ⟨e1, e2, e3⟩ => h.memo e1 ⟨_, e2⟩ e3) fun _ _ _ x => x

theorem xo_clear (hD : DomAll C) (hd : DropOk s0.ffi relName) (h : OrI C M K s0 s) : wp (Nm.l_tab_clear C 68719482176 8 4) (fun _ s' => OrI C M K s0 s') X s := by
  obtain ⟨f, hf⟩ := h.tab
  exact (T64.tab_clear_wp (layXO hD) hf (hd.same h.ffi)).imp (fun _ s' ⟨e1, e2, e3⟩ => h.memo e1 ⟨_, e2⟩ e3) fun _ _ _ x => x
end
end ConPanqueque.Lift.Front
