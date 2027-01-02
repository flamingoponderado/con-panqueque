import ConPanqueque.Lift.Checker.BkWx

/-!
# what the positivity walk promises

`PosK f`: `nest_pos` with the fuel `f` is `nestPos` with this fuel, for every model of the state left.  `kdW`: the word of a
kind.  `Kx.KsA`: a stored list of kinds.  Then the small steps that the functions of the walk share.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The word of a kind.** -/
def kdW : NestFieldKind → W
  | .ordinary => 0
  | .recursive t => 1 ||| nw t <<< (8 : Nat)
  | .reflexive t => 2 ||| nw t <<< (8 : Nat)
  | .inProgress => 3
  | .nested r => 4 ||| (if r then 1 else 0) <<< (8 : Nat)

theorem kdW_zero {k : NestFieldKind} : kdW k = 0 ↔ k = .ordinary := by
  have hs : ∀ (w : W) (i : Nat), i < 8 → (w <<< (8 : Nat)).getLsbD i = false := fun w i hi => by rw [BitVec.getLsbD_shiftLeft]; simp [hi]
  cases k with
  | ordinary => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | recursive t =>
    refine ⟨fun h => ?_, fun h => nomatch h⟩
    have := congrArg (fun w : W => w.getLsbD 0) h
    simp [kdW] at this
  | reflexive t =>
    refine ⟨fun h => ?_, fun h => nomatch h⟩
    have := congrArg (fun w : W => w.getLsbD 1) h
    simp [kdW] at this
  | inProgress => exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩
  | nested r => refine ⟨fun h => ?_, fun h => nomatch h⟩; cases r <;> exact absurd h (by decide)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **`nestPos` runs** in every environment of the block's stages. -/
def PosR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (ctx : NestCtx) (f : Nat) (prog : List NestHole) (dep kb : Nat) (E : Expr) (st : NestState) (k : NestFieldKind) (nd : Expr) (st' : NestState) : Prop :=
  ∀ env' ps, Stg q T env env' ps → EnvX env env' → StoredFacts env' → nestPos (semOps V env M ctx.sort) env' ctx f prog dep kb E st = .ok (k, nd, st')

variable (V G g0) in
/-- **The contract of `nest_pos`** at the fuel `f`. -/
def PosK (ctx : NestCtx) (q : QCtx) (T : Nat → Expr) (f : Nat) : Prop :=
  ∀ {s : St σ} (x : Kx V G g0 s) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} {pp e : W} {prog : List NestHole} {dep kb : Nat} {E : Expr}, x.Wx ctx q T → x.Wks H st l t → (∀ a, H a → a < x.top) → x.Frm ctx pp prog t →
    x.D e E → E.looseBVarsBounded 0 = true → kb ≤ dep → dep ≤ 2 ^ 30 →
    wp (Nm.l_nest_pos C (nw f) pp (nw prog.length) (nw dep) (nw kb) e) (fun w s' => ∃ (y : Kx V G g0 s') (k : NestFieldKind) (nd : Expr) (st' : NestState), x.Le x.top (WkZ t) y ∧ y.Wks H st' l t ∧ y.D w nd ∧ nd.looseBVarsBounded 0 = true ∧
      s'.mem 68719478576 = kdW k ∧ (kdW k).toNat < 2 ^ 32 ∧ ∀ m, y.P m → x.P m ∧ PosR G.env m.M q T ctx f prog dep kb E st k nd st') X s

/-! ### Small steps -/

/-- One variable abstracted. -/
theorem range_one (e : Expr) (d c : Nat) : e.abstractRange d 1 c = e.abstract1 d c := by rw [abstractRange_succ, abstractRange_zero]; rfl

/-- **The bit of the variable 0**: clear only when the variable does not occur. -/
theorem Kx.nm1 (x : Kx V G g0 s) {N : W} {t : Expr} (hd : x.D N t) : ∃ w, ld32 C s.mem (N >>> (2 : Nat) + 536870912) = some w ∧ (w &&& 1 = 0 → t.hasLooseBVarB 0 = false) := by
  obtain ⟨_, _, _, _, _, _, q⟩ := x.Q.inv.nd
  obtain ⟨-, -, ⟨M, F, ⟨-, -, w, w1, w2⟩, hM⟩, -⟩ := q.all N t hd
  refine ⟨w, w1, fun h => ?_⟩
  have key : (ow M).keep 0 = false → t.hasLooseBVarB 0 = false := fun h => by
    rw [Expr.hasLooseBVarB_eq]
    cases e : t.hasLooseBVar 0 with
    | false => rfl
    | true => have : (NM.nmaskF t).1.keep 0 = true := NM.nmask_sound t 0 e; rw [← hM.1, h] at this; exact nomatch this
  rcases w2 with ⟨-, rfl⟩ | ⟨-, k, hk, rfl, -⟩
  · exact key (bit0.1 h)
  · have : k < 2 ^ 28 := by have := q.wm; unfold WmN at this; omega
    have := (wide_rd this M).2.2.2.2.1 h
    refine key (bit0.1 (BitVec.eq_of_toNat_eq ?_))
    rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact this

/-! ### A stored list of kinds -/

/-- **The kinds `ks` lie at `p`.** -/
def Kx.KsA (x : Kx V G g0 s) (p : W) (ks : List NestFieldKind) : Prop := x.Buf p ks.length ∧ ∀ j (h : j < ks.length), ld32 C s.mem (ad4 p j) = some (kdW ks[j]) ∧ (kdW ks[j]).toNat < 2 ^ 32

theorem Kx.Frd.ksA {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} (h : x.Frd H s') {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {p : W} {ks : List NestFieldKind} (hd : x.KsA p ks) (ha : Avd H p.toNat ks.length) : y.KsA p ks := by
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hd
  have hx := x.th
  refine ⟨⟨a1, a2, Nat.le_trans a3 hl.top⟩, fun j hj => ?_⟩
  have e := ad4_toNat (p := p) (i := j) (by omega)
  exact ⟨(h _ (by omega) (by omega) (by omega) (ha _ (by omega) (by omega))).trans (a4 j hj).1, (a4 j hj).2⟩

theorem Kx.Frd.map {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} (h : x.Frd H s') {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {p : W} {n lo : Nat} {f : Nat → Option Expr} (hd : x.Map p n lo f) (ha : Avd H p.toNat n) : y.Map p n lo f := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hd
  have hx := x.th
  refine ⟨⟨h1, h2, Nat.le_trans h3 hl.top⟩, h4, fun j hj => ?_, h6⟩
  obtain ⟨w, w1, w2, w3⟩ := h5 j hj
  have e := ad4_toNat (p := p) (i := j) (by omega)
  exact ⟨w, (h _ (by omega) (by omega) (by omega) (ha _ (by omega) (by omega))).trans w1, w2, fun w0 => (w3 w0).imp fun t q => ⟨q.1, hl.den q.2⟩⟩

theorem Kx.Frd.trans {x : Kx V G g0 s} {y : Kx V G g0 s'} {s2 : St σ} {H : Nat → Prop} (h : x.Frd H s') (h' : y.Frd H s2) (hk : x.top ≤ y.top) : x.Frd H s2 := fun a a1 a2 a3 a4 => (h' a a1 a2 (by omega) a4).trans (h a a1 a2 a3 a4)

theorem Kx.Frd.mono {x : Kx V G g0 s} {H H' : Nat → Prop} (h : x.Frd H s') (hh : ∀ a, H a → H' a) : x.Frd H' s' := fun a a1 a2 a3 a4 => h a a1 a2 a3 fun q => a4 (hh _ q)

/-- **One more kind** in the free part of an array. -/
theorem Kx.KsA.snoc {x : Kx V G g0 s} {p : W} {ks : List NestFieldKind} (h : x.KsA p ks) {n : Nat} (hb : x.Buf p n) (hn : ks.length < n) {k : NestFieldKind} (hk : (kdW k).toNat < 2 ^ 32) {Z : W → Prop} :
    ∃ m', ConPanqueque.Lift.st32 C s.mem (ad4 p ks.length) (kdW k) = some m' ∧ (∀ b : W, b.toNat % 4 = 0 → b ≠ ad4 p ks.length → ld32 C m' b = ld32 C s.mem b) ∧
      ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), x.Le (p.toNat / 8 * 8) Z y ∧ y.top = x.top ∧ y.KsA p (ks ++ [k]) := by
  obtain ⟨-, h4⟩ := h
  obtain ⟨h1, h2, h3⟩ := hb
  have hx := x.th
  have at' : ∀ {i : Nat}, i < n → (ad4 p i).toNat = p.toNat + 4 * i := fun hi => ad4_toNat (by omega)
  have ej := at' hn
  obtain ⟨m', e1, e2, e3, y, y1, y2, -⟩ := x.st32 (Z := Z) (k := p.toNat / 8 * 8) (a := ad4 p ks.length) (kdW k) (by omega) (by omega) (by omega) (by omega)
  refine ⟨m', e1, e3, y, y1, y2, ⟨h1, h2, by rw [y2, List.length_append, List.length_singleton]; omega⟩, fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases e : i < ks.length
  · rw [List.getElem_append_left e]
    have ei := at' (Nat.lt_trans e hn)
    exact ⟨(e3 _ (by omega) fun q => by have := congrArg BitVec.toNat q; omega).trans (h4 i e).1, (h4 i e).2⟩
  · obtain rfl : i = ks.length := by omega
    rw [List.getElem_concat_length rfl]
    exact ⟨by rw [lo32_small hk] at e2; exact e2, hk⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.nm1
#print axioms ConPanqueque.Lift.Front.kdW_zero
#print axioms ConPanqueque.Lift.Front.Kx.KsA.snoc
