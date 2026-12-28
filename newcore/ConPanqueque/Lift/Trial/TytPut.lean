import ConPanqueque.Lift.Trial.CodWalk

/-!
# Trial: the full grade's type memo of the nodes is written

The type of (frame, node) stands in the frame's own cell or in the memo table, next to the value.  **`putT_own`**, **`memo_putT_flat`**: the two ways to enter
a type; **`Mach.putT`**: the machine after it.
-/

namespace ConPanqueque.Lift.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open NM (assoc)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
variable {σ : Type}

/-- The types with a new entry. -/
def setTy (ty : Nat → Nat → W) (f n : Nat) (t : W) : Nat → Nat → W := fun f' n' => if f' = f ∧ n' = n then t else ty f' n'

/-- **The frame's own cell**, free or already this node's: node and type are stored in it. -/
theorem putT_own {C : Ctx} {A : W → Prop} {I : IdMap} {nf nn : Nat} {m : W → W} {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (hI : IdR I nf nn) (hC : Cells C A I nf)
    (h : MemoFlat C A I nf nn m ev ty) {f : Nat} (hf : f < nf) {n : Nat} {t : W} (hnn : n < nn) (hvl : t.toNat < 2 ^ 32)
    (hown : ∀ mn, ld32 C m (cellA I f 24) = some mn → mn = 0 ∨ mn = I.N n) :
    ∃ m1 m2, st32 C m (cellA I f 24) (I.N n) = some m1 ∧ st32 C m1 (cellA I f 32) t = some m2 ∧ MemoFlat C A I nf nn m2 ev (setTy ty f n t) ∧
      (∀ a, a.toNat % 4 = 0 → a ≠ cellA I f 24 → a ≠ cellA I f 32 → ld32 C m2 a = ld32 C m a) ∧ ∀ a, a ≠ align8 (cellA I f 24) → a ≠ align8 (cellA I f 32) → m2 a = m a := by
  obtain ⟨g, hg, hcov, hc⟩ := h
  obtain ⟨m1, e1, s1, w1, o1⟩ := st32_frame (C := C) (m := m) (I.N n) (hC.al f hf 24 (by simp)) (hC.dom f hf 24 (by simp))
  obtain ⟨m2, e2, s2, w2, o2⟩ := st32_frame (C := C) (m := m1) t (hC.al f hf 32 (by simp)) (hC.dom f hf 32 (by simp))
  rw [lo32_small (hI.N_lt n hnn)] at s1
  rw [lo32_small hvl] at s2
  have w : ∀ a, a.toNat % 4 = 0 → a ≠ cellA I f 24 → a ≠ cellA I f 32 → ld32 C m2 a = ld32 C m a := fun a a1 a2 a3 => (w2 a a1 a3).trans (w1 a a1 a2)
  have o : ∀ a, a ≠ align8 (cellA I f 24) → a ≠ align8 (cellA I f 32) → m2 a = m a := fun a a2 a3 => (o2 a a3).trans (o1 a a2)
  have d : ∀ o o', (o = 24 ∨ o = 28 ∨ o = 32) → (o' = 24 ∨ o' = 28 ∨ o' = 32) → o ≠ o' → cellA I f o ≠ cellA I f o' := fun o o' h1 h2 hn e => hn (hC.inj f hf f hf o h1 o' h2 e).2
  refine ⟨m1, m2, e1, e2, ⟨g, hg.frame fun a ha => o a (fun e => hC.out f hf 24 (by simp) (e ▸ ha)) (fun e => hC.out f hf 32 (by simp) (e ▸ ha)), hcov, fun f' hf' => ?_⟩, w, o⟩
  obtain ⟨mn, me, mt, c⟩ := hc f' hf'
  by_cases hff : f' = f
  · subst hff
    refine ⟨I.N n, me, t, ?_⟩
    have hz := hown mn c.r1
    have lk : ∀ (mv o : W) (n' : Nat), n' < nn → look g (I.N n) mv o (pair (I.F f') (I.N n')) = if n' = n then mv else g o (pair (I.F f') (I.N n')) := fun mv o n' hn' => by
      unfold look; rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), ite_eq_right (hI.N_ne n hnn) (c := I.N n = 0)]
      by_cases hn : n' = n
      · rw [ite_eq_left hn, ite_eq_left (by rw [hn])]
      · rw [ite_eq_right hn, ite_eq_right (fun e => hn (hI.N_inj _ _ hnn hn' e).symm)]
    have was : ∀ (mv o : W) (n' : Nat), n' < nn → Fld o → n' ≠ n → look g mn mv o (pair (I.F f') (I.N n')) = g o (pair (I.F f') (I.N n')) := by
      intro mv o n' hn' ho hn
      rcases hz with hz | hz
      · subst hz
        have := (c.emp rfl).2.2 o n' hn' ho
        unfold look; rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), this]
        rw [ite_eq_right (fun e => hI.N_ne n' hn' e.symm), ite_eq_left rfl]
      · subst hz; rw [lk _ _ _ hn', ite_eq_right hn]
    exact {
      r1 := (w2 _ (hC.al f' hf 24 (by simp)) (d 24 32 (by simp) (by simp) (by decide))).trans s1
      r2 := (w _ (hC.al f' hf 28 (by simp)) (d 28 24 (by simp) (by simp) (by decide)) (d 28 32 (by simp) (by simp) (by decide))).trans c.r2
      r3 := s2
      emp := fun e => absurd e (hI.N_ne n hnn)
      own := .inr ⟨n, hnn, rfl⟩
      hty := fun n' hn' => by
        rw [lk _ _ _ hn']
        by_cases hn : n' = n
        · subst hn; rw [ite_eq_left rfl, setTy, ite_eq_left ⟨rfl, rfl⟩]
        · rw [ite_eq_right hn, setTy, ite_eq_right (fun e => hn e.2), ← was mt 12 n' hn' (.inr rfl) hn]
          exact c.hty n' hn'
      hev := fun n' hn' => by
        rw [lk _ _ _ hn']
        by_cases hn : n' = n
        · subst hn; rw [ite_eq_left rfl, ← c.hev n' hn']
          rcases hz with hz | hz
          · subst hz; rw [(c.emp rfl).1]; unfold look
            rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), ite_eq_right (fun e => hI.N_ne n' hn' e.symm), ite_eq_left rfl]
          · subst hz; rw [lk _ _ _ hn', ite_eq_left rfl]
        · rw [ite_eq_right hn, ← was me 8 n' hn' (.inl rfl) hn]; exact c.hev n' hn' }
  · refine ⟨mn, me, mt, ?_⟩
    have q := c.other (m' := m2) (ev' := fun n => optW I.V (assoc (f', n) ev)) (fun o ho => w _ (hC.al f' hf' o ho)
      (fun e => hff (hC.inj f' hf' f hf o ho 24 (by simp) e).1) (fun e => hff (hC.inj f' hf' f hf o ho 32 (by simp) e).1)) fun _ => rfl
    exact { q with hty := fun n' hn' => (q.hty n' hn').trans (by unfold setTy; rw [ite_eq_right fun e => hff e.1]) }

/-- **The table**, when the cell belongs to another node: `memo_put` at field 12. -/
theorem memo_putT_flat {C : Ctx} {A : W → Prop} {I : IdMap} {nf nn : Nat} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hI : IdR I nf nn) (hC : Cells C A I nf) {s : St σ}
    {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (h : MemoFlat C A I nf nn s.mem ev ty) (hh : HintOk s.ffi relName) {f : Nat} (hf : f < nf) {n : Nat} {t : W} (hnn : n < nn)
    (hvl : t.toNat < 2 ^ 32) {mn : W} (hmn : ld32 C s.mem (cellA I f 24) = some mn) (h0 : mn ≠ 0) (hn : mn ≠ I.N n) :
    wp (l_memo_put C (pair (I.F f) (I.N n)) 12 t) (fun w s' => w = t ∧ SameF s.ffi s'.ffi ∧ MemoFlat C A I nf nn s'.mem ev (setTy ty f n t) ∧ ∀ a, ¬ A a → s'.mem a = s.mem a) X s := by
  obtain ⟨g, hg, hcov, hc⟩ := h
  refine (memo_put_wp hX hg (.inr rfl) (lo32_small hvl) hh).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨rfl, h2, h3, h4⟩
  refine ⟨rfl, h2, ⟨_, h3, fun o k ho hk => ?_, fun f' hf' => ?_⟩, h4⟩
  · unfold set2 at hk
    split at hk
    · rename_i e; exact ⟨f, n, hf, hnn, e.1⟩
    · exact hcov o k ho hk
  obtain ⟨mn', me, mt, c⟩ := hc f' hf'
  have rd : ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) → ld32 C s'.mem (cellA I f' o) = ld32 C s.mem (cellA I f' o) := fun o ho => ld32_congr (hC.al f' hf' o ho) (h4 _ (hC.out f' hf' o ho))
  have pe : ∀ n', n' < nn → pair (I.F f') (I.N n') = pair (I.F f) (I.N n) → f' = f ∧ n' = n := fun n' hn' e =>
    have := pair_inj (hI.F_lt f' hf') (hI.N_lt n' hn') (hI.F_lt f hf) (hI.N_lt n hnn) e
    ⟨hI.F_inj _ _ hf' hf this.1, hI.N_inj _ _ hn' hnn this.2⟩
  have g8 : ∀ k', set2 g 12 (pair (I.F f) (I.N n)) w 8 k' = g 8 k' := fun k' => by
    unfold set2; exact ite_eq_right (fun e => absurd e.2 (by decide))
  have gne : ∀ o n', n' < nn → ¬ (f' = f ∧ n' = n) → set2 g 12 (pair (I.F f) (I.N n)) w o (pair (I.F f') (I.N n')) = g o (pair (I.F f') (I.N n')) := fun o n' hn' hne => by
    unfold set2; exact ite_eq_right (fun e => hne (pe n' hn' e.1))
  refine ⟨mn', me, mt, { c with
    r1 := (rd 24 (by simp)).trans c.r1
    r2 := (rd 28 (by simp)).trans c.r2
    r3 := (rd 32 (by simp)).trans c.r3
    emp := fun e => ?_
    hty := fun n' hn' => ?_
    hev := fun n' hn' => by rw [← c.hev n' hn']; unfold look; rw [g8] }⟩
  · obtain ⟨e1, e2, e3⟩ := c.emp e
    refine ⟨e1, e2, fun o n' hn' ho => (gne o n' hn' fun ⟨hff, _⟩ => ?_).trans (e3 o n' hn' ho)⟩
    subst hff; exact h0 ((Option.some.inj (hmn.symm.trans c.r1)).trans e)
  · by_cases hk : f' = f ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := hk
      obtain rfl : mn = mn' := Option.some.inj (hmn.symm.trans c.r1)
      rw [setTy, ite_eq_left ⟨rfl, rfl⟩]
      unfold look
      rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), ite_eq_right hn, ite_eq_right h0, set2, ite_eq_left ⟨rfl, rfl⟩]
    · rw [setTy, ite_eq_right hk, ← c.hty n' hn']; unfold look; rw [gne 12 n' hn' hk]

end ConPanqueque.Lift.Memo

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (MemoFlat setTy cellA pair relName putT_own memo_putT_flat align8_toNat ne_of_toNat ld32_congr slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell)
variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- The stores do not read a frame's node, value and type. -/
theorem Stores.cellT {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {f : Nat} (hf : f < fs.frames.size)
    (hm : ∀ a, a.toNat ≠ 8 * (I.F f).toNat + 24 → a.toNat ≠ 8 * (I.F f).toNat + 32 → m' a = m a)
    (hw : ∀ a : W, a.toNat = 8 * (I.F f).toNat + 36 → ld32 C m' a = ld32 C m a) : Stores C m' I S F cells nn fs := by
  obtain ⟨f0, f1, f2, f3⟩ := h.fr_id hf
  have low : ∀ a, ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) → m' a = m a := fun a ha => hm a (by omega) (by omega)
  have hl1 := h.fra.lb.hi; have hl2 := h.fra.lnb.hi
  have eFWP : FWP.toNat = 68719477784 := rfl
  have eFT : FT.toNat = 68719481280 := rfl
  have hpc : 2 ^ F.bits ≤ 2 ^ F.cap := Nat.pow_le_pow_right (by decide) h.fra.two.le
  have hbf := h.fra.idx.fits; have hba := h.fra.idx.al
  refine { h with
    val := h.val.frame fun a ha => hm a (fun e => h.sep a ha (.inl (by omega))) fun e => h.sep a ha (.inl (by omega))
    fra := { h.fra with
      two := h.fra.two.frame (fun a a1 a2 _ => low a (by omega)) (fun a a1 a2 => low a (by omega))
        (fun a a1 a2 => low a (by omega))
      idx := h.fra.idx.frame (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) fun j hj => low _ ?_
      nxt := (low FWP (by decide)).trans h.fra.nxt
      cnt := (low _ (by decide)).trans h.fra.cnt
      rows := fun i hi => ?_ } }
  · have q1 := align8_toNat (slot4 F.b j)
    have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
    omega
  · obtain ⟨i1, i2, i3⟩ := h.fra.id_range hi
    have hgap : i.toNat + 5 ≤ (I.F f).toNat ∨ i.toNat = (I.F f).toNat ∨ (I.F f).toNat + 5 ≤ i.toNat := by
      rcases Nat.lt_trichotomy i.toNat (I.F f).toNat with hl | hl | hl
      · exact .inl (chain_gap h.fra.chain hi f0 hl)
      · exact .inr (.inl hl)
      · exact .inr (.inr (chain_gap h.fra.chain f0 hi hl))
    have hgap' : i.toNat < (I.F f).toNat → i.toNat + fsize (F.key i) ≤ (I.F f).toNat := fun hl =>
      by have := chain_gap' h.fra.chain hi f0 hl; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have hfd : 36 + 4 * (F.key i).ents.length ≤ 8 * fsize (F.key i) := by unfold fsize; omega
    refine (h.fra.rows i hi).frame i3 (fun a a1 a2 => hm a (by omega) (by omega)) fun a a1 a2 a3 => ?_
    by_cases q : a.toNat = 8 * (I.F f).toNat + 36
    · exact hw a q
    · have u := align8_toNat a
      exact ld32_congr a1 (hm _ (by omega) (by omega))

/-- The ghost types with a new entry. -/
def Gh.putT (ty : Gh) (f n : Nat) (t : W) : Gh := { ty with ty := setTy ty.ty f n t }

/-- **The machine after a type is entered**, from its two parts. -/
theorem Mach.putT {m m' : W → W} (h : Mach C m I S F cells nn fs ty) {f n : Nat} {t : W} (hf : f < fs.frames.size) (hs : Stores C m' I S F cells nn fs)
    (hm : MemoFlat C AreaM I fs.frames.size nn m' fs.c.ev (setTy ty.ty f n t))
    (ho : ∀ a : W, (2 ^ 30 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat < 312995741696 + 2 ^ 30) → m' a = m a)
    (ho' : ∀ a : W, (∃ f, f < fs.frames.size ∧ a = rowF (I.F f)) ∨ AreaFC a → m' a = m a) : Mach C m' I S F cells nn fs (ty.putT f n t) :=
  { h with
    st := hs
    memo := hm
    tyOK := fun f' n' hf' => by
      show setTy ty.ty f n t f' n' = 0
      unfold setTy; rw [ite_eq_right fun e => by omega]; exact h.tyOK f' n' hf'
    org := h.org.frame (.refl _ _) rfl (Nat.le_refl _) rfl fun v h0 h1 => by
      obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
      exact ho _ (.inl (by omega))
    col := by
      have q := h.col.frame (m' := m') h.st (fun _ _ => rfl) fun a ha => ho a (ha.imp (fun q => ⟨by omega, q.2.1⟩) id)
      exact { q with }
    pool := by
      have q := h.pool.frame (m' := m') h.st.val.sp1 fun a a1 a2 => ho a (.inl (by omega))
      exact { q with }
    dep := h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => ha.elim (fun q => ho a (.inl (by omega))) (ho' a) }

/-- **An entry in the frame's own cell**, free or this node's: node and type are stored. -/
theorem ownT_mach {m : W → W} (h : Mach C m I S F cells nn fs ty) {f n : Nat} {t mn : W} (hf : f < fs.frames.size) (hn : n < nn) (ht : t.toNat < 2 ^ 32)
    (hmn : ld32 C m (cellA I f 24) = some mn) (hw : mn = 0 ∨ mn = I.N n) :
    ∃ m1 m2, st32 C m (cellA I f 24) (I.N n) = some m1 ∧ st32 C m1 (cellA I f 32) t = some m2 ∧ Mach C m2 I S F cells nn fs (ty.putT f n t) ∧ ∀ a, ¬ AreaS a → m2 a = m a := by
  obtain ⟨m1, m2, e1, e2, e3, e5, e4⟩ := putT_own h.idr h.cells h.memo hf hn ht fun mn' e => by
    obtain rfl := Option.some.inj (hmn.symm.trans e); exact hw
  obtain ⟨q1, q2⟩ := h.st.cell_in hf (o := 24) (.inl rfl)
  obtain ⟨q3, q4⟩ := h.st.cell_in hf (o := 32) (.inr (.inr rfl))
  have o24 : (24 : W).toNat = 24 := rfl
  have o32 : (32 : W).toNat = 32 := rfl
  obtain ⟨-, g1, g2, g3⟩ := h.st.fr_id hf
  refine ⟨m1, m2, e1, e2, h.putT hf (h.st.cellT hf (fun a ha ha' => e4 a ?_ ?_) fun a ha => e5 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))) e3 (fun a a1 => e4 a ?_ ?_) ?_,
    fun a ha => e4 a (fun e => ha (.inr (.inl (h.inF a (e ▸ q2))))) (fun e => ha (.inr (.inl (h.inF a (e ▸ q4)))))⟩
  rotate_right
  · have u1 := align8_toNat (cellA I f 24)
    have u2 := align8_toNat (cellA I f 32)
    rintro a (⟨f', hf', rfl⟩ | ha)
    · obtain ⟨i0, -, -, -⟩ := h.st.fr_id hf
      obtain ⟨j0, -, -, -⟩ := h.st.fr_id hf'
      obtain ⟨r0, -, -⟩ := h.st.fw_al hf'
      have hgap : (I.F f').toNat + 5 ≤ (I.F f).toNat ∨ (I.F f').toNat = (I.F f).toNat ∨ (I.F f).toNat + 5 ≤ (I.F f').toNat := by
        rcases Nat.lt_trichotomy (I.F f').toNat (I.F f).toNat with hl | hl | hl
        · exact .inl (chain_gap h.st.fra.chain j0 i0 hl)
        · exact .inr (.inl hl)
        · exact .inr (.inr (chain_gap h.st.fra.chain i0 j0 hl))
      exact e4 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
    · unfold AreaFC at ha
      exact e4 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  all_goals
  · refine ne_of_toNat ?_
    rw [align8_toNat]; omega

/-- **The same when the cell is this node's already**: only the type is stored. -/
theorem sameT_mach {m : W → W} (h : Mach C m I S F cells nn fs ty) {f n : Nat} {t : W} (hf : f < fs.frames.size) (hn : n < nn) (ht : t.toNat < 2 ^ 32)
    (hmn : ld32 C m (cellA I f 24) = some (I.N n)) :
    ∃ m2, st32 C m (cellA I f 32) t = some m2 ∧ Mach C m2 I S F cells nn fs (ty.putT f n t) ∧ ∀ a, ¬ AreaS a → m2 a = m a := by
  obtain ⟨m1, m2, e1, e2, e3⟩ := ownT_mach h hf hn ht hmn (.inr rfl)
  obtain ⟨q1, -⟩ := h.st.cell_in hf (o := 24) (.inl rfl)
  have o24 : (24 : W).toNat = 24 := rfl
  have q8 : (cellA I f 24).toNat % 8 = 0 := by omega
  have hd := h.cells.dom f hf 24 (.inl rfl)
  rw [align8_of_aligned _ q8] at hd
  rw [ld32_lo C m _ q8, ite_eq_left hd] at hmn
  rw [st32_lo C m _ _ q8, ite_eq_left hd] at e1
  have : m1 = m := by
    rw [← Option.some.inj e1]
    funext a
    by_cases ha : a = cellA I f 24
    · subst ha
      rw [upd1_self, ← Option.some.inj hmn]
      apply BitVec.eq_of_toNat_eq
      have := (m (cellA I f 24)).isLt
      simp only [setLo, lo32, BitVec.toNat_ofNat]; omega
    · exact upd1_ne _ _ ha
  subst this
  exact ⟨m2, e2, e3⟩

/-- **An entry in the table**, when the cell is another node's. -/
theorem memo_putT_mach {s : St σ} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Mach C s.mem I S F cells nn fs ty) (hh : HintOk s.ffi relName) {f n : Nat} {t mn : W}
    (hf : f < fs.frames.size) (hn : n < nn) (ht : t.toNat < 2 ^ 32) (hmn : ld32 C s.mem (cellA I f 24) = some mn) (h1 : mn ≠ 0) (h2 : mn ≠ I.N n) :
    wp (Nm.l_memo_put C (pair (I.F f) (I.N n)) 12 t) (fun w s' => w = t ∧ SameF s.ffi s'.ffi ∧ Mach C s'.mem I S F cells nn fs (ty.putT f n t) ∧ ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  refine (show wp (Memo.l_memo_put C _ _ _) _ _ _ from (memo_putT_flat hX h.idr h.cells h.memo hh hf hn ht hmn h1 h2).imp ?_ fun _ _ _ x => x)
  rintro w s' ⟨e1, e2, e3, e4⟩
  refine ⟨e1, e2, ?_, fun a ha => e4 a fun q => ha (.inr (.inr q))⟩
  refine h.putT hf { h.st with
    val := h.st.val.frame fun a ha => e4 a fun q => h.sepV a q ha
    fra := h.st.fra.frame fun a ha => e4 a fun q => h.sepF a q ha } e3 (fun a a1 => e4 a fun q => by unfold AreaM at q; omega) fun a a1 => e4 a fun q => by
      rcases a1 with ⟨f', hf', rfl⟩ | a1
      · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf'
        obtain ⟨r0, -, -⟩ := h.st.fw_al hf'
        unfold AreaM at q; omega
      · unfold AreaFC at a1; unfold AreaM at q; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.ownT_mach
#print axioms ConPanqueque.Lift.Stores.sameT_mach
#print axioms ConPanqueque.Lift.Stores.memo_putT_mach
