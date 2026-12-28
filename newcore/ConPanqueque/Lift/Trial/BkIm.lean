import ConPanqueque.Lift.Trial.BkSm

/-!
# Trial: the block's small map, and arrays of numbers

**`Kx.Im F`**: the map `T_IMEM` holds `F name tag` for every name and tag; **`Kx.tget`**, **`Kx.tput`**, **`Kx.tclr`**.  **`Kx.Wa`**: an array of half words in the arena, given by a function; `Kx.Wa.put`, `Kx.Wa.ld`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- One more entry. -/
def imSet (F : Name → Nat → W) (n : Name) (t : Nat) (v : W) : Name → Nat → W := fun n' t' => if n' = n ∧ t' = t then v else F n' t'

theorem imK_inj {k tag k' tag' : Nat} (h1 : k < 2 ^ 27) (h2 : tag < 2 ^ 24) (h3 : k' < 2 ^ 27) (h4 : tag' < 2 ^ 24) (e : imK k tag = imK k' tag') : k = k' ∧ tag = tag' := by
  have := congrArg BitVec.toNat e
  rw [imK_nat (by omega) h2, imK_nat (by omega) h4] at this
  omega

theorem imK_ne {k tag : Nat} (h1 : k < 2 ^ 27) (h2 : tag < 2 ^ 24) (h0 : 0 < tag) : imK k tag ≠ 0 := fun e => by
  have := congrArg BitVec.toNat e
  rw [imK_nat (by omega) h2, show (0 : W).toNat = 0 from rfl] at this; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The small map.** -/
def Kx.Im (x : Kx V G g0 s) (F : Name → Nat → W) : Prop :=
  ∃ f, T64.Map64 C s.mem imT.d imT.p imT.cap f ∧ ∀ k tag, k < 2 ^ 27 → tag < 2 ^ 24 → f (imK k tag) = F (x.Q.fs.atoms.name k) tag

theorem Kx.Le.im {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {F : Name → Nat → W} (hm : x.Im F) (hz : ∀ q, Z q → ¬ ImW q) : y.Im F := by
  obtain ⟨f, h1, h2⟩ := hm
  exact ⟨f, h1.frame (imLay G.hA) fun a ha => h.ps a (by have := ownIm ha; unfold Pst; omega) fun z => hz a z ha, fun k t hk ht => by rw [h.q.name]; exact h2 k t hk ht⟩

/-- The members' places are the entries with the tag 1. -/
theorem Kx.Im.mem {x : Kx V G g0 s} {F : Name → Nat → W} (h : x.Im F) {names : List Name} (hF : ∀ n, F n 1 = posW (names.findIdx? (· == n))) : x.Mem names := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1, fun k hk => (h2 k 1 hk (by decide)).trans (hF _)⟩

theorem Kx.imStep (x : Kx V G g0 s) {k : Nat} (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ ImW q → s'.mem q = s.mem q) : ∃ y : Kx V G g0 s', x.Le k ImW y ∧ y.top = x.top := by
  obtain ⟨y, h1, h2, -⟩ := x.pln (k := k) hφ hs (fun q hq => by have := ownIm hq; unfold Pln Cel BvW; omega) fun q hq ha => by have := ownIm hq; unfold Arn at ha; omega
  exact ⟨y, h1, h2⟩

/-- **`ind_tget`**. -/
theorem Kx.tget (x : Kx V G g0 s) {F : Name → Nat → W} (h : x.Im F) {a : W} {n : Name} (hn : x.Nm a n) {t : Nat} (ht : t < 2 ^ 24) (h0 : 0 < t) : wp (Nm.l_ind_tget C a (nw t)) (x.Rd fun w => w = F n t) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := hn
  obtain ⟨f, h1, h2⟩ := h
  dsimp only [Nm.l_ind_tget, Nm.s_ind_tget]
  rw [show (nw k ||| nw t <<< (40 : Nat) : W) = imK k t from rfl]
  exact wp_retS (wp_call ((T64.tab_get_wp (s := s.dec) (imLay G.hA) h1 (imK_ne hk ht h0)).imp (fun w s2 ⟨e1, e2, e3⟩ => wp_pure ⟨e1.trans (h2 k t hk ht), e2, e3⟩) fun _ _ _ x => wp_throw x))

/-- **`ind_tput`**. -/
theorem Kx.tput (x : Kx V G g0 s) {F : Name → Nat → W} (h : x.Im F) {a : W} {n : Name} (hn : x.Nm a n) {t : Nat} (ht : t < 2 ^ 24) (h0 : 0 < t) {v : W} (hv : v.toNat < 2 ^ 32) :
    wp (Nm.l_ind_tput C a (nw t) v) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k ImW y) ∧ y.top = x.top ∧ y.Im (imSet F n t v)) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := hn
  obtain ⟨f, h1, h2⟩ := h
  dsimp only [Nm.l_ind_tput, Nm.s_ind_tput]
  rw [show (nw k ||| nw t <<< (40 : Nat) : W) = imK k t from rfl]
  refine wp_retS (wp_call ((T64.tab_put_wp (s := s.dec) (v := v) (G.hE 11) (imLay G.hA) h1 (imK_ne hk ht h0) x.Q.inv.drop).imp (fun w s2 ⟨e1, e2, e3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  have hy := fun k => x.imStep (s' := s2) (k := k) e1 fun q hq => e3 q hq
  obtain ⟨y, y1, y2⟩ := hy x.top
  refine ⟨y, fun k => { y1 with ar := fun q q1 _ => e3 q fun z => by have := ownIm z; unfold Arn at q1; omega }, y2, _, e2, fun k' t' hk' ht' => ?_⟩
  rw [y1.q.name]
  unfold T64.fset imSet
  by_cases c : imK k' t' = imK k t
  · obtain ⟨rfl, rfl⟩ := imK_inj hk' ht' hk ht c
    rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]; exact lo32_of hv
  · rw [ite_eq_right c, ite_eq_right]
    · exact h2 k' t' hk' ht'
    · rintro ⟨e, rfl⟩
      exact c (by rw [x.Q.inv.inj.name _ _ e])

/-- **The small map is cleared.** -/
theorem Kx.tclr (x : Kx V G g0 s) {F : Name → Nat → W} (h : x.Im F) : wp (Nm.l_tab_clear C 68719482560 8 4) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k ImW y) ∧ y.top = x.top ∧ y.Im (fun _ _ => 0)) X s := by
  obtain ⟨f, h1, h2⟩ := h
  refine (T64.tab_clear_wp (imLay G.hA) h1 x.Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ h => h
  obtain ⟨y, y1, y2⟩ := x.imStep (s' := s2) (k := x.top) e1 fun q hq => e3 q hq
  exact ⟨y, fun k => { y1 with ar := fun q q1 _ => e3 q fun z => by have := ownIm z; unfold Arn at q1; omega }, y2, _, e2, fun _ _ _ _ => rfl⟩

/-! ### Arrays of numbers -/

/-- **An array of `n` half words at `p`.** -/
structure Kx.Wa (x : Kx V G g0 s) (p : W) (n : Nat) (f : Nat → W) : Prop where
  bf : x.Buf p n
  rd : ∀ j, j < n → ld32 C s.mem (ad4 p j) = some (f j)

theorem Kx.Le.wa {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {n : Nat} {f : Nat → W} (hw : x.Wa p n f) (hk : x.top ≤ k) : y.Wa p n f := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
  refine ⟨⟨h1, h2, Nat.le_trans h3 h.top⟩, fun j hj => ?_⟩
  obtain ⟨-, a2, a3, a4, -⟩ := ar_at h1 h2 h3 x.th x.t8 hj
  exact (ld32_congr a2 (h.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans (h4 j hj)

/-- One cell is written; every other half word stays. -/
theorem Kx.wst (x : Kx V G g0 s) {p : W} {n : Nat} (h : x.Buf p n) {j : Nat} (hj : j < n) {v : W} (hv : v.toNat < 2 ^ 32) : ∃ m', ConPanqueque.Lift.st32 C s.mem (ad4 p j) v = some m' ∧ ld32 C m' (ad4 p j) = some v ∧
    (∀ b : W, b.toNat % 4 = 0 → b ≠ ad4 p j → ld32 C m' b = ld32 C s.mem b) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ Z, x.Le (p.toNat / 8 * 8) Z y) ∧ y.top = x.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have hx := x.th
  have e : (ad4 p j).toNat = p.toNat + 4 * j := ad4_toNat (by omega)
  obtain ⟨m', e1, e2, e3, y, y1, y2, -⟩ := x.st32 (Z := NoW) (k := p.toNat / 8 * 8) (a := ad4 p j) v (by omega) (by omega) (by omega) (by omega)
  exact ⟨m', e1, e2.trans (congrArg some (lo32_of hv)), e3, y, fun Z => y1.no, y2⟩

theorem Kx.Wa.put {x : Kx V G g0 s} {p : W} {n : Nat} {f : Nat → W} (h : x.Wa p n f) {j : Nat} (hj : j < n) {v : W} (hv : v.toNat < 2 ^ 32) : ∃ m', ConPanqueque.Lift.st32 C s.mem (ad4 p j) v = some m' ∧
    (∀ b : W, b.toNat % 4 = 0 → b ≠ ad4 p j → ld32 C m' b = ld32 C s.mem b) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ Z, x.Le (p.toNat / 8 * 8) Z y) ∧ y.top = x.top ∧ y.Wa p n (fun i => if i = j then v else f i) := by
  obtain ⟨m', e1, e2, e3, y, y1, y2⟩ := x.wst h.bf hj hv
  have hx := x.th
  have at' : ∀ {i : Nat}, i < n → (ad4 p i).toNat = p.toNat + 4 * i := fun hi => ad4_toNat (by have := h.bf.2.2; omega)
  refine ⟨m', e1, e3, y, y1, y2, ⟨h.bf.1, h.bf.2.1, by rw [y2]; exact h.bf.2.2⟩, fun i hi => ?_⟩
  by_cases c : i = j
  · subst c; rw [ite_eq_left rfl]; exact e2
  · rw [ite_eq_right c]
    exact (e3 _ (by rw [at' hi]; have := h.bf.1; omega) fun q => c (by have := congrArg BitVec.toNat q; rw [at' hi, at' hj] at this; omega)).trans (h.rd i hi)

/-- An array of zeros is made: `while i < n` or `while i ≤ n` with `n + 1` cells; `rest` are the other locals. -/
theorem Kx.Wa.none {x : Kx V G g0 s} {p : W} {n : Nat} (h : x.Buf p n) : ∃ f, x.Wa p n f := by
  have : ∀ j : Fin n, ∃ v, ld32 C s.mem (ad4 p j) = some v := fun j => by
    obtain ⟨h1, h2, h3⟩ := h
    have hx := x.th
    have e : (ad4 p j).toNat = p.toNat + 4 * j := ad4_toNat (by have := j.2; omega)
    have a := align8_toNat (ad4 p j)
    have := j.2
    rw [ld32_eq C s.mem (by omega), ite_eq_left (G.hA _ (by omega) (by omega) (by omega))]
    exact ⟨_, rfl⟩
  refine ⟨fun j => if hj : j < n then Classical.choose (this ⟨j, hj⟩) else 0, h, fun j hj => ?_⟩
  rw [dite_eq_left hj]
  exact Classical.choose_spec (this ⟨j, hj⟩)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.tput
#print axioms ConPanqueque.Lift.Front.Kx.tclr
#print axioms ConPanqueque.Lift.Front.Kx.Wa.put
#print axioms ConPanqueque.Lift.Front.Kx.Wa.none
