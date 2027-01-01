import ConPanqueque.Lift.Checker.ShG15
import ConPanqueque.Lift.Checker.ShRt

/-!
# the head machine: its state

A run has a part of the scratch stack for itself: the arguments that wait, growing down to `t`, and the environments, growing up from `t + 16384`.  **`Rn`**: what every step
keeps.  **`Mst`**: the term that the state stands for is one the term at the start reduces to.  **`cell_st`**: a cell is written.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {m0 mc m m' : W → W} {g0 gc g g' : Gs} {T t : Nat} {d d' : Den} {vs : List Nat}

/-- Words keep their meaning while what they use stays. -/
theorem Ent.tr {D D' : Nat → Option Expr} {A A' : Atoms} (hD : Le D D') (hA : A.Ext A') (hlo : d'.lo = d.lo) (hhi : d.hi ≤ d'.hi) (hh : ∀ c E, d.c c = some E → c < d.hi)
    (hT : ssp m' = ssp m ∨ d.hi ≤ ssp m') (hc : ∀ k, d.lo ≤ k → k < d.hi → d'.c k = d.c k ∧ (d.c k = none → m' (nw k) = m (nw k))) {w : W} {E : Expr} (h : Ent m D A d w E) : Ent m' D' A' d' w E := by
  rcases h with ⟨n, h1, h2⟩ | ⟨x, t, l, n, v, I, Y, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨n, h1, hD _ _ h2⟩
  · have lo := h3.lo
    refine .inr ⟨x, t, l, n, v, I, Y, h1, hD _ _ h2, ⟨h3.al, by rw [hlo]; exact lo, h3.hi, fun j hj => ?_⟩, ?_, h5⟩
    · have a := h3.at_ j hj
      rw [(hc _ (by omega) (hh _ _ a)).1]; exact a
    · refine h4.imp id ?_
      rintro ⟨h1, h2, i, h0, h3, h4, ⟨h5, h7, h8⟩, h6⟩
      obtain ⟨c1, c2⟩ := hc t (by omega) h7
      exact ⟨h1, h2, i, h0, Nat.lt_of_lt_of_le h3 hA.nin, by rw [c2 h5]; exact h4, ⟨by rw [c1]; exact h5, by omega, by omega⟩, by rw [hA.inst i h3]; exact h6⟩

theorem Nst.self (h : Nst m0 g0 t vs mc gc m g) : Nst m0 g0 t vs m g m g := ⟨h.D, h.A, h.gn, h.wk, h.op, h.ops, h.fv, h.top, h.le, h.ss, fun _ _ _ _ => rfl, Up.refl _⟩

/-- **What a run keeps**, with the top of the stack at `T`. -/
structure Rn (m0 : W → W) (g0 : Gs) (T : Nat) (d : Den) (mc : W → W) (gc : Gs) (m : W → W) (g : Gs) : Prop where
  bs : Nst m0 g0 T [] m g m g
  dk : ∀ c E, d.c c = some E → ssp m0 ≤ c ∧ c < T ∧ c < d.hi
  dh : ssp m0 ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ T
  env : CEnv m g.D g.A d
  cel : ∀ k, 143881404416 ≤ k → k < T → d.c k = none → m (nw k) = mc (nw k)
  up : Up gc g

theorem Rn.self (h : Rn m0 g0 T d mc gc m g) : Rn m0 g0 T d m g m g := ⟨h.bs, h.dk, h.dh, h.env, fun _ _ _ _ => rfl, Up.refl _⟩

theorem Rn.clp (h0 : 143881404416 ≤ ssp m0) (hT : T ≤ 148176367616) : Clp (Rn m0 g0 T d mc gc) := fun m m' g g' h h' => by
  have tp := h.bs.top
  have e : ∀ k, 143881404416 ≤ k → k < T → m' (nw k) = m (nw k) := fun k h1 h2 => h'.ss k h1 (by omega) (by omega)
  have dh := h.dh
  refine ⟨(Nst.clp _ _ _ _ h.bs h').self, h.dk, h.dh, fun c E hc => ?_, fun k h1 h2 h3 => (e k h1 h2).trans (h.cel k h1 h2 h3), h.up.trans h'.up⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.env c E hc
  obtain ⟨b1, b2, b3⟩ := h.dk c E hc
  have tt : ssp m' = ssp m := by unfold ssp; rw [h'.top]
  exact ⟨a1, a2, ⟨a3.1, by rw [tt]; exact a3.2⟩, a4, by rw [e c a2 b2]; exact a5.tr h'.D h'.A rfl (Nat.le_refl _) (fun c E h' => (h.dk c E h').2.2) (.inl tt) fun k k1 k2 => ⟨rfl, fun _ => e k (by omega) (by omega)⟩⟩

theorem Rn.tp (hT : T % 8 = 0 ∧ 143881404416 ≤ T ∧ T ≤ 148176367616) : ∀ m g, Rn m0 g0 T d mc gc m g → Tp m := fun m g h => by unfold Tp; rw [h.bs.top]; exact hT
theorem Rn.cle (hT : T % 8 = 0 ∧ 143881404416 ≤ T ∧ T ≤ 148176367616) : ClE d (Rn m0 g0 T d mc gc) := ⟨fun m m' g g' h h' => by
  have b := h.bs
  have le := b.le
  refine ⟨⟨b.D.trans h'.D, b.A.trans h'.A, Nat.le_trans b.gn h'.gn, fun x hx => (h'.wk x (Nat.le_trans hx b.gn)).trans (b.wk x hx), h'.op.trans b.op, fun i n hi => ?_, fun n hn => ?_, ?_, le, fun k h1 h2 h3 => ?_, fun _ _ _ _ => rfl, Up.refl _⟩,
    h.dk, h.dh, h'.env h.env, fun k h1 h2 h3 => (h'.cel k h1 (by omega) (by rw [b.top]; exact h2) h3).trans (h.cel k h1 h2 h3), h.up.trans h'.up⟩
  · rw [h'.op] at hi
    obtain ⟨T, hT⟩ := b.fv n (List.mem_of_getElem? hi)
    rw [h'.pl n T hT]; exact b.ops i n hi
  · rw [h'.op] at hn; obtain ⟨T, hT⟩ := b.fv n hn; exact ⟨T, h'.D _ _ hT⟩
  · have := b.top; unfold ssp at this ⊢; rw [h'.top]; exact this
  · refine (h'.cel k h1 h3 (by rw [b.top]; omega) ?_).trans (b.ss k h1 h2 h3)
    cases hc : d.c k with
    | none => rfl
    | some E => have := (h.dk k E hc).1; omega, Rn.tp hT⟩

theorem Rn.cg (h0 : 143881404416 ≤ ssp m0) (hT : T % 8 = 0 ∧ 143881404416 ≤ T ∧ T ≤ 148176367616) : Cg (Rn m0 g0 T d mc gc) g0.op T :=
  ⟨Rn.clp h0 hT.2.2, fun _ _ h => ⟨by rw [h.bs.op, List.append_nil], by have := h.bs.ops; rwa [h.bs.op, List.append_nil] at this⟩, fun _ _ h => h.bs.top, hT⟩
end

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T t : Nat} {d d' : Den}

theorem At.sf {s : St σ} {g : Gs} (h : At p (Rn m0 g0 T d mc gc) φ N s g) : At p (Rn m0 g0 T d s.mem g) φ N s g := ⟨h.inv, h.r.self, h.ffi, h.clk⟩

/-- **A cell is written**: one below the environments, one behind them, or one with the same meaning. -/
theorem cell_st (K : Kx p φ X) (h0 : 143881404416 ≤ ssp m0) (hT : T ≤ 148176367616) {s : St σ} {g : Gs} (hA : At p (Rn m0 g0 T d mc gc) φ N s g) {k : Nat} {w : W} (k8 : k % 8 = 0) (h1 : ssp m0 ≤ k) (h2 : k < T)
    (hlo : d'.lo = d.lo) (hhi : d.hi ≤ d'.hi ∧ d'.hi ≤ T) (hc : ∀ j, j ≠ k → d'.c j = d.c j) (hk : k < d.lo ∨ d.hi ≤ k ∨ d'.c k = d.c k ∧ d.c k ≠ none)
    (hE : ∀ E, d'.c k = some E → k < d'.hi ∧ NM.rng E = 0 ∧ Ent s.mem g.D g.A d w E) {x : W} (hx : x = nw k) {K' : PM σ α} {Q : α → St σ → Prop}
    (hK : ∀ s', At p (Rn m0 g0 T d' s'.mem g) φ N s' g → s'.mem (nw k) = w → (∀ j, j < 2 ^ 64 → j ≠ k → s'.mem (nw j) = s.mem (nw j)) → (∀ w E, Ent s.mem g.D g.A d w E → Ent s'.mem g.D g.A d' w E) → wp K' Q X s') :
    wp (PM.upd (fun y => st64 p.C y x w) K') Q X s := by
  subst hx
  have e : ∀ j, j < 2 ^ 64 → j ≠ k → upd1 s.mem (nw k) w (nw j) = s.mem (nw j) := fun j a b => upd1_ne _ _ (nw_ne a (by omega) b)
  have r := hA.r
  have b := r.bs
  have dh := r.dh
  have tp := b.top
  have hn := Nst.wr (p := p) (φ := φ) (N := N) (s := s) (m' := upd1 s.mem (nw k) w) (t' := T) K.hY.fr K.hY.dm h0 ⟨hA.inv, b, hA.ffi, hA.clk⟩ (fun j a1 a2 a3 => e j a1 (by omega)) (by unfold ssp at tp ⊢; rw [e _ (by decide) (by omega)]; exact tp) b.le
  have tt : ssp (upd1 s.mem (nw k) w) = ssp s.mem := by unfold ssp; rw [e _ (by decide) (by omega)]
  have tr : ∀ w' E, Ent s.mem g.D g.A d w' E → Ent (upd1 s.mem (nw k) w) g.D g.A d' w' E := fun w' E h => h.tr (Le.refl _) (Atoms.Ext.refl _) hlo hhi.1 (fun c E h => (r.dk c E h).2.2) (.inl tt) fun j j1 j2 => by
    by_cases c : j = k
    · subst c
      rcases hk with q | q | ⟨q1, q2⟩
      · omega
      · omega
      · exact ⟨q1, fun q => absurd q q2⟩
    · exact ⟨hc j c, fun _ => e j (by omega) c⟩
  refine wp_upd (st64_nw K.hY.dm w k8 (by omega) (by omega)) (hK _ ⟨hn.inv, ⟨hn.r, fun c E hcE => ?_, by rw [hlo]; omega, fun c E hcE => ?_, fun _ _ _ _ => rfl, Up.refl _⟩, hn.ffi, hn.clk⟩ (upd1_self _ _ _) e tr)
  · by_cases c' : c = k
    · subst c'; exact ⟨h1, h2, (hE _ hcE).1⟩
    · rw [hc c c'] at hcE; have := r.dk c E hcE; omega
  · by_cases c' : c = k
    · subst c'
      obtain ⟨-, a2, a3⟩ := hE _ hcE
      refine ⟨k8, by omega, ⟨by omega, by show c < ssp (upd1 s.mem (nw c) w); rw [tt, tp]; exact h2⟩, a2, ?_⟩
      show Ent _ _ _ _ (upd1 s.mem (nw c) w (nw c)) E
      rw [upd1_self]; exact tr _ _ a3
    · rw [hc c c'] at hcE
      obtain ⟨a1, a2, a3, a4, a5⟩ := r.env c E hcE
      refine ⟨a1, a2, ⟨a3.1, by show c < ssp (upd1 s.mem (nw k) w); rw [tt]; exact a3.2⟩, a4, ?_⟩
      show Ent _ _ _ _ (upd1 s.mem (nw k) w (nw c)) E
      rw [e c (by omega) c']; exact tr _ _ a5

/-! ## The state -/

/-- The levels that wait. -/
def LvS (m : W → W) (A : Atoms) (d : Den) (top x : Nat) (lw : W) (I : NM.Inst) : Prop :=
  (lw = 0 ∧ I = NM.Inst.id) ∨ (x < N1 ∧ ∃ i, i ≠ 0 ∧ i < A.nin ∧ lw = nw i ∧ m (nw top) = nw i ∧ (d.c top = none ∧ top < d.hi ∧ top < ssp m) ∧ I = A.inst i)

theorem LvS.lvc {m : W → W} {A : Atoms} {top x : Nat} {lw : W} {I : NM.Inst} (h : LvS m A d top x lw I) : ∃ l, Lvc m A d top x l I ∧ ((l = 0 ∧ lw = 0) ∨ (l = 1 ∧ lw = m (nw top))) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, i, h2, h3, h4, h5, h6, h7⟩
  · exact ⟨0, .inl ⟨rfl, h2⟩, .inl ⟨rfl, h1⟩⟩
  · exact ⟨1, .inr ⟨rfl, h1, i, h2, h3, h5, h6, h7⟩, .inr ⟨rfl, h4.trans h5.symm⟩⟩

theorem LvS.child {m : W → W} {A : Atoms} {top x y : Nat} {lw : W} {I : NM.Inst} (h : LvS m A d top x lw I) (hy : y < x) : LvS m A d top y lw I := h.imp id fun ⟨a, b⟩ => ⟨by omega, b⟩

/-- **The state of a run**: `x` in the environment that ends at `top`, applied to the arguments from `sp`. -/
structure Mst (p : Pm) (E : Expr) (t : Nat) (d : Den) (lw : W) (x top sp n : Nat) (v : Nat → Expr) (I : NM.Inst) (Y : Expr) (as : List Expr) (m : W → W) (g : Gs) : Prop where
  lo : d.lo = t + 16384
  hi : d.hi % 8 = 0 ∧ d.hi ≤ t + 61456
  dx : g.D x = some Y
  fr : Frm d top n v
  tp : top ≤ d.hi
  lv : LvS m g.A d top x lw I
  rn : NM.rng Y ≤ n
  sh : sp + 8 * as.length = t + 16384 ∧ t ≤ sp
  ar : ∀ j (h : j < as.length), d.c (sp + 8 * j) = some as[j]
  rd : Der p.env (.rd E (Expr.mkAppN (inl I v n Y 0) as))
  ls : LeavesSub (Expr.mkAppN (inl I v n Y 0) as) E

theorem Mst.step {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs} (h : Mst p E t d lw x top sp n v I Y as m g) (r : Rn m0 g0 T d m g m' g') : Mst p E t d lw x top sp n v I Y as m' g' := by
  refine { h with dx := r.up.D _ _ h.dx, lv := h.lv.imp id ?_ }
  rintro ⟨h1, i, h2, h3, h4, h5, h6, h7⟩
  have := h.fr.lo; have := h.fr.hi; have := r.dh
  exact ⟨h1, i, h2, Nat.lt_of_lt_of_le h3 r.up.A.nin, h4, by rw [r.cel top (by omega) (by omega) h6.1]; exact h5, ⟨h6.1, h6.2.1, by rw [r.bs.top]; omega⟩, by rw [r.up.A.inst i h3]; exact h7⟩

theorem leaves_mkAppN_inv {F T : Expr} : ∀ {as : List Expr}, LeavesSub (Expr.mkAppN F as) T → LeavesSub F T ∧ ∀ a ∈ as, LeavesSub a T := by
  intro as
  induction as generalizing F with
  | nil => exact fun h => ⟨h, fun _ h => nomatch h⟩
  | cons a as ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (F := .app F a) h
    have ha : ∀ l, l ∈ F.fvarLeaves ∨ l ∈ a.fvarLeaves → l ∈ T.fvarLeaves := fun l q => h1 l (by rw [Expr.fvarLeaves]; exact List.mem_append.2 q)
    refine ⟨fun l q => ha l (.inl q), fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact fun l q => ha l (.inr q)
    · exact h2 b hb

section
variable {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m : W → W} {g : Gs}

theorem Mst.val (h : Mst p E t d lw x top sp n v I Y as m g) (r : CEnv m g.D g.A d) : ∀ j, j < n → NM.rng (v j) = 0 := fun j hj => (r _ _ (h.fr.at_ j hj)).2.2.2.1
theorem Mst.arg (h : Mst p E t d lw x top sp n v I Y as m g) (r : CEnv m g.D g.A d) : ∀ a ∈ as, NM.rng a = 0 := fun a ha => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  exact (r _ _ (h.ar j hj)).2.2.2.1
/-- What `x` stands for is a term of the run. -/
theorem Mst.hd (h : Mst p E t d lw x top sp n v I Y as m g) (r : CEnv m g.D g.A d) : NM.rng (inl I v n Y 0) = 0 ∧ LeavesSub (inl I v n Y 0) E := by
  have := h.fr.hi; have := h.rn
  exact ⟨Nat.le_zero.1 (rng_ins (h.val r) (by rw [rng_lf]; omega) (by rw [rng_lf]; omega)).2, (leaves_mkAppN_inv h.ls).1⟩
/-- And so is the whole. -/
theorem Mst.all (h : Mst p E t d lw x top sp n v I Y as m g) (r : CEnv m g.D g.A d) : NM.rng (Expr.mkAppN (inl I v n Y 0) as) = 0 := rng_mkAppN (h.hd r).1 (h.arg r)

theorem Mst.sb {op : List Nat} (hE : Sb op E) (h : Mst p E t d lw x top sp n v I Y as m g) (r : CEnv m g.D g.A d) : Sb op (inl I v n Y 0) ∧ (∀ a ∈ as, Sb op a) ∧ Sb op (Expr.mkAppN (inl I v n Y 0) as) :=
  ⟨hE.sub (h.hd r).1 (h.hd r).2, fun a ha => hE.sub (h.arg r a ha) ((leaves_mkAppN_inv h.ls).2 a ha), hE.sub (h.all r) h.ls⟩
end

/-- The frame of a run, as the loop sees it. -/
def Run (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (t : Nat) (E : Expr) (e want : W) (vs : List W) (s : St σ) : Prop :=
  ∃ g d lw x top sp dl n v I Y as, vs = [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g ∧ Mst p E t d lw x top sp n v I Y as s.mem g

/-- The state without an environment, and without arguments. -/
theorem Mst.fresh {E Z : Expr} {x : Nat} {m : W → W} {g : Gs} (ht : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hx : g.D x = some Z) (h0 : NM.rng Z = 0) (h1 : Der p.env (.rd E Z)) (h2 : LeavesSub Z E) :
    Mst p E t ⟨fun _ => none, t + 16384, t + 16384⟩ 0 x (t + 16384) (t + 16384) 0 (fun _ => default) NM.Inst.id Z [] m g := by
  have e : inl NM.Inst.id (fun _ => default) 0 Z 0 = Z := by rw [inl_id, ins_zero]
  exact ⟨rfl, ⟨by show (t + 16384) % 8 = 0; omega, by show t + 16384 ≤ _; omega⟩, hx, ⟨by omega, ⟨by show _ < t + 16384; omega, Nat.le_refl _⟩, ⟨by omega, by omega⟩, fun j h => absurd h (Nat.not_lt_zero _)⟩, Nat.le_refl _, .inl ⟨rfl, rfl⟩, Nat.le_of_eq h0, ⟨rfl, by omega⟩,
    fun j h => absurd h (Nat.not_lt_zero _), by rw [e]; exact h1, by rw [e]; exact h2⟩

theorem Rn.fresh {m : W → W} {g : Gs} (h : Rn m0 g0 (t + 65536) d mc gc m g) (ht : ssp m0 = t) : Rn m0 g0 (t + 65536) ⟨fun _ => none, t + 16384, t + 16384⟩ m g m g :=
  ⟨h.bs, (fun _ _ h => nomatch h), ⟨by show ssp m0 ≤ t + 16384; omega, Nat.le_refl _, by show t + 16384 ≤ _; omega⟩, (fun _ _ h => nomatch h), fun _ _ _ _ => rfl, Up.refl _⟩
end

end ConPanqueque.Lift.Sh
