import ConPanqueque.Lift.Trial.MemoPut
import ConPanqueque.Lift.Trial.ValsFlat
import ConPanqueque.NM.L2.Eval

/-!
# Trial: the memo table in memory against the caches of the flat machine

`MemoFlat`: the frames' own cells and the memo table together hold the flat machine's value memo
(`s.c.ev`, an association list on (frame, node)) and a type memo, 0 where there is none.
The lookups return what the lists hold; the three ways the program enters a value keep the relation.
-/

namespace ConPanqueque.Lift.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open NM (assoc)
open ConPanqueque.Lift.Vals (IdMap)

variable {σ : Type}

/-! ### A table does not see writes outside its words -/

theorem Memo.frame {C : Ctx} {A : W → Prop} {m m' : W → W} {f : W → W → W} (h : Memo C A m f)
    (hm : ∀ a, A a → m' a = m a) : Memo C A m' f := by
  obtain ⟨S, nb, cap, h, hs, h2, hA, rfl⟩ := h
  have hown : ∀ a, Own S.b S.rb S.bits a → A a := fun a ha => hA.own h2.le ha
  have hn := h.n_lt; have hrf := hA.rb_fits; have hra := hA.rb_al
  have hd : ∀ a : W, EVn ≤ a.toNat → a.toNat < EVn + 72 → m' a = m a :=
    fun a a1 a2 => hm a (hA.inA a (.inl ⟨a1, a2⟩))
  have hr : ∀ a : W, S.rb.toNat ≤ a.toNat → a.toNat < S.rb.toNat + 2 ^ 31 → m' a = m a :=
    fun a a1 a2 => hm a (hA.inA a (.inr (.inl ⟨a1, a2⟩)))
  have hd64 : ∀ a : W, EVn ≤ a.toNat → a.toNat < EVn + 72 → ld64 C m' a = ld64 C m a :=
    fun a a1 a2 => by simp only [ld64, hd a a1 a2]
  refine ⟨S, nb, cap, { h with
    idx := h.idx.frame (hd _ (by decide) (by decide)) (hd _ (by decide) (by decide))
      (hd _ (by decide) (by decide)) (fun j hj => hown _ (.inr (.inr ?_)) |> hm _)
    rows := (hd64 _ (by decide) (by decide)).trans h.rows
    cnt := (hd64 _ (by decide) (by decide)).trans h.cnt
    lim := (hd64 _ (by decide) (by decide)).trans h.lim
    rkey := fun i i1 i2 => by
      have := rowA_toNat hrf (i := i) (by omega)
      rw [hr _ (by omega) (by omega)]; exact h.rkey i i1 i2
    rfld := fun i i1 i2 o ho => by
      obtain ⟨q1, q2⟩ := rowF_toNat hrf (i := i) (by omega) ho
      have q3 := align8_toNat (rowA S.rb i + o)
      rw [ld32_congr (m := m) (by omega) (hr _ (by omega) (by omega))]
      exact h.rfld i i1 i2 o ho }, hs, ?_, hA, rfl⟩
  · have hf := h.idx.fits; have ha := h.idx.al
    have q := slot4_toNat hf (Nat.le_of_lt hj)
    have q2 := align8_toNat (slot4 S.b j)
    omega
  · have e0 : EV.toNat = EVn := rfl
    exact h2.frame (fun a a1 a2 _ => hd a (by omega) (by omega))
      (fun a a1 a2 => hm a (hA.inA a (.inr (.inr (.inl ⟨by omega, a2⟩)))))
      (fun a a1 a2 => hm a (hA.inA a (.inr (.inr (.inr ⟨a1, a2⟩)))))

/-! ### Keys -/

/-- The word of a pair (frame, node). -/
def pair (f n : W) : W := f <<< (32 : Nat) ||| n

theorem pair_toNat {f n : W} (hf : f.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32) :
    (pair f n).toNat = f.toNat * 2 ^ 32 + n.toNat := by
  rw [pair, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hn]

theorem pair_hi {f n : W} (hf : f.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32) :
    pair f n >>> (32 : Nat) = f := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, pair_toNat hf hn, Nat.shiftRight_eq_div_pow]; omega

theorem pair_lo {f n : W} (hf : f.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32) :
    pair f n &&& 4294967295 = n := by
  apply BitVec.eq_of_toNat_eq
  have h : (4294967295 : W).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod, pair_toNat hf hn]; omega

theorem pair_inj {f n f' n' : W} (hf : f.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32)
    (hf' : f'.toNat < 2 ^ 32) (hn' : n'.toNat < 2 ^ 32) (h : pair f n = pair f' n') :
    f = f' ∧ n = n' :=
  ⟨by rw [← pair_hi hf hn, h, pair_hi hf' hn'], by rw [← pair_lo hf hn, h, pair_lo hf' hn']⟩

/-! ### The relation -/

/-- The words of the flat machine's frames and nodes: `nf` frames and `nn` nodes are in use. -/
structure IdR (I : IdMap) (nf nn : Nat) : Prop where
  F_lt : ∀ f, f < nf → (I.F f).toNat < 2 ^ 32
  F_inj : ∀ f f', f < nf → f' < nf → I.F f = I.F f' → f = f'
  N_lt : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32
  N_inj : ∀ n n', n < nn → n' < nn → I.N n = I.N n' → n = n'
  N_ne : ∀ n, n < nn → I.N n ≠ 0

def optW (g : Nat → W) : Option Nat → W
  | none => 0
  | some x => g x

/-- The frame's own cell: node, value, type. -/
def cellA (I : IdMap) (f : Nat) (o : W) : W := I.F f <<< (3 : Nat) + o

structure Cells (C : Ctx) (A : W → Prop) (I : IdMap) (nf : Nat) : Prop where
  al : ∀ f, f < nf → ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) → (cellA I f o).toNat % 4 = 0
  dom : ∀ f, f < nf → ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) → C.dom (align8 (cellA I f o)) = true
  out : ∀ f, f < nf → ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) → ¬ A (align8 (cellA I f o))
  inj : ∀ f, f < nf → ∀ f', f' < nf → ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) →
    ∀ o', (o' = 24 ∨ o' = 28 ∨ o' = 32) → cellA I f o = cellA I f' o' → f = f' ∧ o = o'

structure Cell (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (g : W → W → W) (ev : Nat → W) (ty : Nat → W)
    (f : Nat) (mn me mt : W) : Prop where
  r1 : ld32 C m (cellA I f 24) = some mn
  r2 : ld32 C m (cellA I f 28) = some me
  r3 : ld32 C m (cellA I f 32) = some mt
  emp : mn = 0 → me = 0 ∧ mt = 0 ∧ ∀ o n, n < nn → Fld o → g o (pair (I.F f) (I.N n)) = 0
  hev : ∀ n, n < nn → look g mn me 8 (pair (I.F f) (I.N n)) = ev n
  hty : ∀ n, n < nn → look g mn mt 12 (pair (I.F f) (I.N n)) = ty n
  /-- the node of the cell is one of the nodes -/
  own : mn = 0 ∨ ∃ n, n < nn ∧ mn = I.N n

/-- The cells and the table hold `ev` and `ty`; `cov`: the table has entries of frames and nodes in use only. -/
def MemoFlat (C : Ctx) (A : W → Prop) (I : IdMap) (nf nn : Nat) (m : W → W)
    (ev : List ((Nat × Nat) × Nat)) (ty : Nat → Nat → W) : Prop :=
  ∃ g, Memo C A m g ∧ (∀ o k, Fld o → g o k ≠ 0 → ∃ f n, f < nf ∧ n < nn ∧ k = pair (I.F f) (I.N n)) ∧
    ∀ f, f < nf → ∃ mn me mt, Cell C m I nn g (fun n => optW I.V (assoc (f, n) ev)) (ty f) f mn me mt

/-- **`ev_get` returns what the flat machine's memo holds.** -/
theorem ev_get_flat {C : Ctx} {A : W → Prop} {I : IdMap} {nf nn : Nat} {s : St σ}
    {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (hI : IdR I nf nn)
    (h : MemoFlat C A I nf nn s.mem ev ty) {f : Nat} (hf : f < nf) {n : Nat} (hn : n < nn) :
    wp (l_ev_get C (pair (I.F f) (I.N n))) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      w = optW I.V (assoc (f, n) ev)) (fun _ _ _ => False) s := by
  obtain ⟨g, hg, -, hc⟩ := h
  obtain ⟨mn, me, mt, c⟩ := hc f hf
  have e := pair_hi (hI.F_lt f hf) (hI.N_lt n hn)
  refine (ev_get_val hg (by rw [e]; exact c.r1) (by rw [e]; exact c.r2)).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨h1, h2, rfl⟩; exact ⟨h1, h2, c.hev n hn⟩

theorem tyt_get_flat {C : Ctx} {A : W → Prop} {I : IdMap} {nf nn : Nat} {s : St σ}
    {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (hI : IdR I nf nn)
    (h : MemoFlat C A I nf nn s.mem ev ty) {f : Nat} (hf : f < nf) {n : Nat} (hn : n < nn) :
    wp (l_tyt_get C (pair (I.F f) (I.N n))) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      w = ty f n) (fun _ _ _ => False) s := by
  obtain ⟨g, hg, -, hc⟩ := h
  obtain ⟨mn, me, mt, c⟩ := hc f hf
  have e := pair_hi (hI.F_lt f hf) (hI.N_lt n hn)
  refine (tyt_get_val hg (by rw [e]; exact c.r1) (by rw [e]; exact c.r3)).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨h1, h2, rfl⟩; exact ⟨h1, h2, c.hty n hn⟩

/-! ### The three ways to enter a value (`eval_app2`, `11_eval.pkt`) -/

/-- The cells of other frames, and the table, after writes to words of one frame's cell. -/
theorem Cell.other {C : Ctx} {m m' : W → W} {I : IdMap} {nn : Nat} {g : W → W → W} {ev ev' ty : Nat → W}
    {f : Nat} {mn me mt : W} (h : Cell C m I nn g ev ty f mn me mt)
    (h1 : ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) → ld32 C m' (cellA I f o) = ld32 C m (cellA I f o))
    (he : ∀ n, ev' n = ev n) : Cell C m' I nn g ev' ty f mn me mt :=
  { h with
    r1 := (h1 24 (by simp)).trans h.r1
    r2 := (h1 28 (by simp)).trans h.r2
    r3 := (h1 32 (by simp)).trans h.r3
    hev := fun n hn => (h.hev n hn).trans (he n).symm }

theorem assoc_cons_ne {f f' : Nat} (h : f' ≠ f) (n n' v : Nat) (ev : List ((Nat × Nat) × Nat)) :
    assoc (f', n') (((f, n), v) :: ev) = assoc (f', n') ev := by
  rw [assoc, ite_eq_right (fun e => h (Prod.mk.inj e).1.symm)]

/-- **The frame's own cell**, free or already this node's: node and value are stored in it. -/
theorem put_own {C : Ctx} {A : W → Prop} {I : IdMap} {nf nn : Nat} {m : W → W}
    {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (hI : IdR I nf nn) (hC : Cells C A I nf)
    (h : MemoFlat C A I nf nn m ev ty) {f : Nat} (hf : f < nf) {n v : Nat} (hnn : n < nn) (hvl : (I.V v).toNat < 2 ^ 32)
    (hown : ∀ mn, ld32 C m (cellA I f 24) = some mn → mn = 0 ∨ mn = I.N n) :
    ∃ m1 m2, st32 C m (cellA I f 24) (I.N n) = some m1 ∧
      st32 C m1 (cellA I f 28) (I.V v) = some m2 ∧
      MemoFlat C A I nf nn m2 (((f, n), v) :: ev) ty ∧
      (∀ a, a.toNat % 4 = 0 → a ≠ cellA I f 24 → a ≠ cellA I f 28 → ld32 C m2 a = ld32 C m a) ∧
      (∀ a, a ≠ align8 (cellA I f 24) → a ≠ align8 (cellA I f 28) → m2 a = m a) := by
  obtain ⟨g, hg, hcov, hc⟩ := h
  obtain ⟨m1, e1, s1, w1, o1⟩ := st32_frame (C := C) (m := m) (I.N n) (hC.al f hf 24 (by simp))
    (hC.dom f hf 24 (by simp))
  obtain ⟨m2, e2, s2, w2, o2⟩ := st32_frame (C := C) (m := m1) (I.V v) (hC.al f hf 28 (by simp))
    (hC.dom f hf 28 (by simp))
  rw [lo32_small (hI.N_lt n hnn)] at s1
  rw [lo32_small hvl] at s2
  have w : ∀ a, a.toNat % 4 = 0 → a ≠ cellA I f 24 → a ≠ cellA I f 28 → ld32 C m2 a = ld32 C m a :=
    fun a a1 a2 a3 => (w2 a a1 a3).trans (w1 a a1 a2)
  have o : ∀ a, a ≠ align8 (cellA I f 24) → a ≠ align8 (cellA I f 28) → m2 a = m a :=
    fun a a2 a3 => (o2 a a3).trans (o1 a a2)
  have d : ∀ o o', (o = 24 ∨ o = 28 ∨ o = 32) → (o' = 24 ∨ o' = 28 ∨ o' = 32) → o ≠ o' →
      cellA I f o ≠ cellA I f o' := fun o o' h1 h2 hn e => hn (hC.inj f hf f hf o h1 o' h2 e).2
  refine ⟨m1, m2, e1, e2, ⟨g, hg.frame fun a ha => o a (fun e => hC.out f hf 24 (by simp) (e ▸ ha))
    (fun e => hC.out f hf 28 (by simp) (e ▸ ha)), hcov, fun f' hf' => ?_⟩, w, o⟩
  obtain ⟨mn, me, mt, c⟩ := hc f' hf'
  by_cases hff : f' = f
  · subst hff
    refine ⟨I.N n, I.V v, mt, ?_⟩
    have hz := hown mn c.r1
    have lk : ∀ (mv o : W) (n' : Nat), n' < nn → look g (I.N n) mv o (pair (I.F f') (I.N n')) =
        if n' = n then mv else g o (pair (I.F f') (I.N n')) := fun mv o n' hn' => by
      unfold look; rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), ite_eq_right (hI.N_ne n hnn) (c := I.N n = 0)]
      by_cases hn : n' = n
      · rw [ite_eq_left hn, ite_eq_left (by rw [hn])]
      · rw [ite_eq_right hn, ite_eq_right (fun e => hn (hI.N_inj _ _ hnn hn' e).symm)]
    -- what the cell and the table said before about the other nodes
    have was : ∀ (mv o : W) (n' : Nat), n' < nn → Fld o → n' ≠ n →
        look g mn mv o (pair (I.F f') (I.N n')) = g o (pair (I.F f') (I.N n')) := by
      intro mv o n' hn' ho hn
      rcases hz with hz | hz
      · subst hz
        have := (c.emp rfl).2.2 o n' hn' ho
        unfold look; rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), this]
        rw [ite_eq_right (fun e => hI.N_ne n' hn' e.symm), ite_eq_left rfl]
      · subst hz; rw [lk _ _ _ hn', ite_eq_right hn]
    exact {
      r1 := (w2 _ (hC.al f' hf 24 (by simp)) (d 24 28 (by simp) (by simp) (by decide))).trans s1
      r2 := s2
      r3 := (w _ (hC.al f' hf 32 (by simp)) (d 32 24 (by simp) (by simp) (by decide))
        (d 32 28 (by simp) (by simp) (by decide))).trans c.r3
      emp := fun e => absurd e (hI.N_ne n hnn)
      own := .inr ⟨n, hnn, rfl⟩
      hev := fun n' hn' => by
        rw [lk _ _ _ hn']
        by_cases hn : n' = n
        · subst hn; rw [ite_eq_left rfl, assoc, ite_eq_left rfl]; rfl
        · rw [ite_eq_right hn, assoc, ite_eq_right (fun e => hn (Prod.mk.inj e).2.symm),
            ← was me 8 n' hn' (.inl rfl) hn]
          exact c.hev n' hn'
      hty := fun n' hn' => by
        rw [lk _ _ _ hn']
        by_cases hn : n' = n
        · subst hn; rw [ite_eq_left rfl, ← c.hty n' hn']
          rcases hz with hz | hz
          · subst hz; rw [(c.emp rfl).2.1]; unfold look
            rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), ite_eq_right (fun e => hI.N_ne n' hn' e.symm),
              ite_eq_left rfl]
          · subst hz; rw [lk _ _ _ hn', ite_eq_left rfl]
        · rw [ite_eq_right hn, ← was mt 12 n' hn' (.inr rfl) hn]; exact c.hty n' hn' }
  · refine ⟨mn, me, mt, c.other (fun o ho => w _ (hC.al f' hf' o ho)
      (fun e => hff (hC.inj f' hf' f hf o ho 24 (by simp) e).1)
      (fun e => hff (hC.inj f' hf' f hf o ho 28 (by simp) e).1)) fun n' => ?_⟩
    simp only [assoc_cons_ne hff]

/-- **The table**, when the cell belongs to another node: `memo_put` at field 8. -/
theorem memo_put_flat {C : Ctx} {A : W → Prop} {I : IdMap} {nf nn : Nat} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hI : IdR I nf nn) (hC : Cells C A I nf) {s : St σ}
    {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (h : MemoFlat C A I nf nn s.mem ev ty)
    (hh : HintOk s.ffi relName) {f : Nat} (hf : f < nf) {n v : Nat} (hnn : n < nn)
    (hvl : (I.V v).toNat < 2 ^ 32) {mn : W}
    (hmn : ld32 C s.mem (cellA I f 24) = some mn) (h0 : mn ≠ 0) (hn : mn ≠ I.N n) :
    wp (l_memo_put C (pair (I.F f) (I.N n)) 8 (I.V v)) (fun w s' => w = I.V v ∧
      SameF s.ffi s'.ffi ∧ MemoFlat C A I nf nn s'.mem (((f, n), v) :: ev) ty ∧
      ∀ a, ¬ A a → s'.mem a = s.mem a) X s := by
  obtain ⟨g, hg, hcov, hc⟩ := h
  refine (memo_put_wp hX hg (.inl rfl) (lo32_small hvl) hh).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨rfl, h2, h3, h4⟩
  refine ⟨rfl, h2, ⟨_, h3, fun o k ho hk => ?_, fun f' hf' => ?_⟩, h4⟩
  · unfold set2 at hk
    split at hk
    · rename_i e; exact ⟨f, n, hf, hnn, e.1⟩
    · exact hcov o k ho hk
  obtain ⟨mn', me, mt, c⟩ := hc f' hf'
  have rd : ∀ o, (o = 24 ∨ o = 28 ∨ o = 32) →
      ld32 C s'.mem (cellA I f' o) = ld32 C s.mem (cellA I f' o) := fun o ho =>
    ld32_congr (hC.al f' hf' o ho) (h4 _ (hC.out f' hf' o ho))
  have pe : ∀ n', n' < nn → pair (I.F f') (I.N n') = pair (I.F f) (I.N n) → f' = f ∧ n' = n := fun n' hn' e =>
    have := pair_inj (hI.F_lt f' hf') (hI.N_lt n' hn') (hI.F_lt f hf) (hI.N_lt n hnn) e
    ⟨hI.F_inj _ _ hf' hf this.1, hI.N_inj _ _ hn' hnn this.2⟩
  -- the other field is as it was
  have g12 : ∀ k', set2 g 8 (pair (I.F f) (I.N n)) (I.V v) 12 k' = g 12 k' := fun k' => by
    unfold set2; exact ite_eq_right (fun e => absurd e.2 (by decide))
  have gne : ∀ o n', n' < nn → ¬ (f' = f ∧ n' = n) →
      set2 g 8 (pair (I.F f) (I.N n)) (I.V v) o (pair (I.F f') (I.N n')) =
        g o (pair (I.F f') (I.N n')) := fun o n' hn' hne => by
    unfold set2; exact ite_eq_right (fun e => hne (pe n' hn' e.1))
  refine ⟨mn', me, mt, { c with
    r1 := (rd 24 (by simp)).trans c.r1
    r2 := (rd 28 (by simp)).trans c.r2
    r3 := (rd 32 (by simp)).trans c.r3
    emp := fun e => ?_
    hev := fun n' hn' => ?_
    hty := fun n' hn' => by rw [← c.hty n' hn']; unfold look; rw [g12] }⟩
  · obtain ⟨e1, e2, e3⟩ := c.emp e
    refine ⟨e1, e2, fun o n' hn' ho => (gne o n' hn' fun ⟨hff, _⟩ => ?_).trans (e3 o n' hn' ho)⟩
    subst hff; exact h0 ((Option.some.inj (hmn.symm.trans c.r1)).trans e)
  · by_cases hk : f' = f ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := hk
      obtain rfl : mn = mn' := Option.some.inj (hmn.symm.trans c.r1)
      show _ = optW I.V (assoc (f', n') (((f', n'), v) :: ev))
      rw [assoc, ite_eq_left rfl]
      unfold look
      rw [pair_lo (hI.F_lt f' hf') (hI.N_lt n' hn'), ite_eq_right hn, ite_eq_right h0, set2,
        ite_eq_left ⟨rfl, rfl⟩]; rfl
    · show _ = optW I.V (assoc (f', n') (((f, n), v) :: ev))
      rw [assoc, ite_eq_right (fun e => hk ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩)]
      rw [← c.hev n' hn']; unfold look; rw [gne 8 n' hn' hk]

end ConPanqueque.Lift.Memo

#print axioms ConPanqueque.Lift.Memo.ev_get_flat
#print axioms ConPanqueque.Lift.Memo.tyt_get_flat
#print axioms ConPanqueque.Lift.Memo.put_own
#print axioms ConPanqueque.Lift.Memo.memo_put_flat
