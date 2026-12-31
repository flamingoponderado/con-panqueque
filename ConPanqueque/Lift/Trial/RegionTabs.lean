import ConPanqueque.Lift.Trial.Tab64Reset
import ConPanqueque.Lift.Trial.MemoPut

/-!
# Trial: emptying a group of tables

`Held C m L D`: every table of the list `L` is a finite map, and those of `D` are empty.
`Held.reset`, `Held.trim`: one more table is emptied; nothing changes outside the tables of `L`.
`Tab4`: a table with 4-byte slots and `n` entries, whatever its rows are.
-/

namespace ConPanqueque.Lift.T64
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo

variable {σ : Type}

/-! ### Tables with 16-byte slots -/

theorem Map64.frame {C : Ctx} {m m' : W → W} {d p : W} {cap : Nat} {f : W → W} (hL : Lay C d p cap)
    (h : Map64 C m d p cap f) (e : ∀ a, Own d p cap a → m' a = m a) : Map64 C m' d p cap f := by
  obtain ⟨ib, b, nb, bits, slots, h, hl, rfl⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  have hp := h.pows.1; have hdf := hL.d_fits
  have hD := h.desc.congr hdf fun a a1 a2 => e a (.inl ⟨a1, a2⟩)
  have sl : ∀ j, j < 2 ^ cap → m' (s16 b j) = m (s16 b j) ∧ m' (s16 b j + 8) = m (s16 b j + 8) := fun j hj => by
    obtain ⟨q1, q2, -⟩ := h.sides.slot hL hj
    exact ⟨e _ (.inr (by omega)), e _ (.inr (by omega))⟩
  refine ⟨ib, b, nb, bits, slots, { h with
    d0 := hD.d0, d1 := hD.d1, d2 := hD.d2, d3 := hD.d3, d4 := hD.d4, d5 := hD.d5, d6 := hD.d6, d7 := hD.d7
    key := fun j o hj => (sl j (Nat.lt_of_lt_of_le (lt_len h hj) hp)).1.trans (h.key j o hj)
    val := fun j x hj => by
      rw [(sl j (Nat.lt_of_lt_of_le (lt_len h hj) hp)).2]; exact h.val j x hj
    z1 := fun j h1 h2 => (sl j h2).1.trans (h.z1 j h1 h2)
    z2 := fun j hj => by
      obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
      rw [e _ (.inr (by omega))]; exact h.z2 j hj }, hl, rfl⟩

/-- A table: descriptor, first area, size limit. -/
structure Tb where
  d : W
  p : W
  cap : Nat
  deriving DecidableEq

def Tb.own (t : Tb) (a : W) : Prop := Own t.d t.p t.cap a

/-- The words of a list of tables. -/
def OwnL (L : List Tb) (a : W) : Prop := ∃ t ∈ L, t.own a

structure Group (C : Ctx) (L : List Tb) : Prop where
  lay : ∀ t ∈ L, Lay C t.d t.p t.cap
  sep : ∀ t ∈ L, ∀ u ∈ L, t = u ∨ ∀ a, t.own a → ¬ u.own a

def Held (C : Ctx) (m : W → W) (L D : List Tb) : Prop :=
  ∀ t ∈ L, (∃ f, Map64 C m t.d t.p t.cap f) ∧ (t ∈ D → Map64 C m t.d t.p t.cap fun _ => 0)

theorem Held.frame {C : Ctx} {m m' : W → W} {L D : List Tb} (hG : Group C L) (h : Held C m L D)
    (e : ∀ a, OwnL L a → m' a = m a) : Held C m' L D := fun t ht =>
  have e' : ∀ a, Own t.d t.p t.cap a → m' a = m a := fun a ha => e a ⟨t, ht, ha⟩
  ⟨(h t ht).1.imp fun _ hf => hf.frame (hG.lay t ht) e', fun hd => ((h t ht).2 hd).frame (hG.lay t ht) e'⟩

/-- One table emptied. -/
theorem Held.step {C : Ctx} {s s' : St σ} {L D : List Tb} {t : Tb} (hG : Group C L) (ht : t ∈ L)
    (h : Held C s.mem L D) (he : EmptyPost C t.d t.p t.cap s s') :
    Held C s'.mem L (t :: D) ∧ ∀ a, ¬ OwnL L a → s'.mem a = s.mem a := by
  obtain ⟨-, h1, h2⟩ := he
  refine ⟨fun u hu => ?_, fun a ha => h2 a fun hc => ha ⟨t, ht, hc⟩⟩
  rcases hG.sep t ht u hu with rfl | hs
  · exact ⟨⟨_, h1⟩, fun _ => h1⟩
  · have e : ∀ a, Own u.d u.p u.cap a → s'.mem a = s.mem a := fun a ha => h2 a fun hc => hs a hc ha
    refine ⟨(h u hu).1.imp fun _ hf => hf.frame (hG.lay u hu) e, fun hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · exact ((h u hu).2 hd).frame (hG.lay u hu) e

/-- Every table of `L` holds what it held, or nothing. -/
def Kept0 (C : Ctx) (L : List Tb) (m0 m : W → W) : Prop :=
  ∀ t ∈ L, ∀ f, Map64 C m0 t.d t.p t.cap f → Map64 C m t.d t.p t.cap f ∨ Map64 C m t.d t.p t.cap fun _ => 0

theorem Kept0.of_eq {C : Ctx} {L : List Tb} {m0 m : W → W} (hG : Group C L) (e : ∀ a, OwnL L a → m a = m0 a) : Kept0 C L m0 m :=
  fun t ht _ h => .inl (h.frame (hG.lay t ht) fun a ha => e a ⟨t, ht, ha⟩)

theorem Kept0.trans {C : Ctx} {L : List Tb} {m0 m1 m2 : W → W} (h : Kept0 C L m0 m1) (h' : Kept0 C L m1 m2) : Kept0 C L m0 m2 := fun t ht f hf => by
  rcases h t ht f hf with q | q
  · exact h' t ht f q
  · exact .inr ((h' t ht _ q).elim id id)

theorem Kept0.sub {C : Ctx} {L L' : List Tb} {m0 m : W → W} (h : Kept0 C L m0 m) (hs : ∀ t ∈ L', t ∈ L) : Kept0 C L' m0 m := fun t ht => h t (hs t ht)

theorem Kept0.step {C : Ctx} {s s' : St σ} {L : List Tb} {t : Tb} (hG : Group C L) (ht : t ∈ L) (he : EmptyPost C t.d t.p t.cap s s') : Kept0 C L s.mem s'.mem := by
  obtain ⟨-, h1, h2⟩ := he
  intro u hu f hf
  rcases hG.sep t ht u hu with rfl | hs
  · exact .inr h1
  · exact .inl (hf.frame (hG.lay u hu) fun a ha => h2 a fun hc => hs a hc ha)

/-- `f(..); k`, the answer dropped. -/
theorem seq_call {m : PM σ W} {k : List W → PM σ SR} {vs : List W} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (fun _ s' => wp (k vs) Q X s') X s.dec) :
    wp (PM.seqS (PM.call m (fun _ => PM.pure (SR.norm vs)) PM.throw) k) Q X s :=
  wp_seqS (wp_call (h.imp (fun _ _ x => wp_pure x) (fun _ _ _ x => wp_throw x)))

/-- What the emptying of the tables keeps: `m0`, `f0` are the memory and the runtime before it. -/
structure Emp (C : Ctx) (L D : List Tb) (m0 : W → W) (f0 : HolFfiState σ) (s : St σ) : Prop where
  held : Held C s.mem L D
  same : SameF f0 s.ffi
  out : ∀ a, ¬ OwnL L a → s.mem a = m0 a
  old : Kept0 C L m0 s.mem

section
variable {C : Ctx} {L D : List Tb} {m0 : W → W} {f0 : HolFfiState σ} {s : St σ} {k : List W → PM σ SR}
  {vs : List W} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}

theorem Emp.post {s' : St σ} (h : Emp C L D m0 f0 s) (hG : Group C L) {t : Tb} (ht : t ∈ L)
    (he : EmptyPost C t.d t.p t.cap s s') : Emp C L (t :: D) m0 f0 s' :=
  have := h.held.step hG ht he
  ⟨this.1, h.same.trans he.1, fun a ha => (this.2 a ha).trans (h.out a ha), h.old.trans (.step hG ht he)⟩

theorem Emp.reset (h : Emp C L D m0 f0 s) (hG : Group C L) (hf : DropOk f0 relName) (t : Tb) (ht : t ∈ L)
    (hk : ∀ s', Emp C L (t :: D) m0 f0 s' → wp (k vs) Q X s') :
    wp (PM.seqS (PM.call (Nm.l_tab_reset C t.d 4) (fun _ => PM.pure (SR.norm vs)) PM.throw) k) Q X s := by
  obtain ⟨f, hm⟩ := (h.held t ht).1
  exact seq_call ((tab_reset_wp (s := s.dec) (hG.lay t ht) hm (hf.same h.same)).imp
    (fun _ s' he => hk s' (h.post hG ht (s' := s') he)) fun _ _ _ x => x)

/-- A table that outlives a region is emptied when it has become large. -/
theorem Emp.trim (h : Emp C L D m0 f0 s) (hG : Group C L) (hf : DropOk f0 relName) (t : Tb) (ht : t ∈ L)
    {keep lim : W} (hk : ∀ s', Emp C L D m0 f0 s' → wp (k vs) Q X s') :
    wp (PM.ev (fun s => ld64 C (St.mem s) (t.d + 56)) fun v => PM.seqS (if lim < v then
      PM.call (Nm.l_tab_clear C t.d keep 4) (fun _ => PM.pure (SR.norm vs)) PM.throw
      else PM.pure (SR.norm vs)) k) Q X s := by
  obtain ⟨f, hm⟩ := (h.held t ht).1
  refine wp_ev ((hG.lay t ht).rd s.mem (k := 56) (by decide) (by decide)) (wp_seqS (wp_ite (fun _ => ?_) fun _ =>
    wp_pure (hk s h)))
  refine wp_call ((tab_clear_wp (s := s.dec) (hG.lay t ht) hm (hf.same h.same)).imp
    (fun _ s' he => wp_pure (hk s' ?_)) fun _ _ _ x => wp_throw x)
  have := h.post hG ht (s' := s') he
  exact ⟨fun u hu => ⟨(this.held u hu).1, fun hd => (this.held u hu).2 (List.mem_cons_of_mem _ hd)⟩, this.same, this.out, this.old⟩

end

/-! ### Tables with 4-byte slots -/

/-- The words of a table with 4-byte slots. -/
def Own4 (d p : W) (cap : Nat) (a : W) : Prop :=
  (d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + 64) ∨ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 * 2 ^ cap)

/-- A table with 4-byte slots at `d`, its areas from `p`, with `n` entries. -/
def Tab4 (C : Ctx) (m : W → W) (d p : W) (cap n : Nat) : Prop :=
  ∃ b nb bits, Two C m d b nb bits cap ∧ m (d + 24) = BitVec.ofNat 64 n ∧ n < 2 ^ (bits - 1) ∧
    (n = 0 → ZeroFrom m b 0 cap) ∧
    ((b.toNat = p.toNat ∧ nb.toNat = p.toNat + 4 * 2 ^ cap) ∨
      (nb.toNat = p.toNat ∧ b.toNat = p.toNat + 4 * 2 ^ cap))

theorem Tab4.frame {C : Ctx} {m m' : W → W} {d p : W} {cap n : Nat} (h : Tab4 C m d p cap n)
    (e : ∀ a, Own4 d p cap a → m' a = m a) : Tab4 C m' d p cap n := by
  obtain ⟨b, nb, bits, h, h1, h2, h3, h4⟩ := h
  have hdf := h.d_fits
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  refine ⟨b, nb, bits, h.frame (fun a a1 a2 _ => e a (.inl ⟨a1, a2⟩)) (fun a a1 a2 => e a (.inr ?_))
    (fun a a1 a2 => e a (.inr ?_)), (e _ (.inl (by omega))).trans h1, h2,
    fun hn a a1 a2 a3 => (e a (.inr ?_)).trans (h3 hn a a1 a2 a3), h4⟩ <;> omega

theorem Tab4.reset {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d p : W} {cap n : Nat}
    (h : Tab4 C s.mem d p cap n) (hf : HintOk s.ffi relName) :
    wp (Nm.l_tab_reset C d 2) (fun _ s' => SameF s.ffi s'.ffi ∧ Tab4 C s'.mem d p cap 0 ∧
      ∀ a, ¬ Own4 d p cap a → s'.mem a = s.mem a) X s := by
  obtain ⟨b, nb, bits, h, h1, h2, h3, h4⟩ := h
  refine (Memo.tab_reset_wp h h1 h2 h3 hf).imp (fun _ s' => ?_) fun _ _ _ x => x
  rintro ⟨g1, bits', g2, g3, g4, g5⟩
  exact ⟨g1, ⟨b, nb, bits', g2, g4, Nat.two_pow_pos _, fun _ => g3, h4⟩, fun a ha => by
    simp only [Own4, not_or] at ha
    exact g5 a (by omega) (by omega)⟩

/-- `tab_reset(d, 2); k`. -/
theorem Tab4.seq {C : Ctx} {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop} {s : St σ} {d p : W} {cap n : Nat}
    {k : List W → PM σ SR} {vs : List W} (h : Tab4 C s.mem d p cap n) (hf : HintOk s.ffi relName)
    (hk : ∀ s', SameF s.ffi s'.ffi → Tab4 C s'.mem d p cap 0 → (∀ a, ¬ Own4 d p cap a → s'.mem a = s.mem a) →
      wp (k vs) Q X s') :
    wp (PM.seqS (PM.call (Nm.l_tab_reset C d 2) (fun _ => PM.pure (SR.norm vs)) PM.throw) k) Q X s :=
  seq_call ((Tab4.reset (s := s.dec) h hf).imp (fun _ s' ⟨h1, h2, h3⟩ => hk s' h1 h2 h3) fun _ _ _ x => x)

end ConPanqueque.Lift.T64
