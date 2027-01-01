import ConPanqueque.Lift.Checker.ShG19

/-!
# the head machine: a rule fires

`rec_end`: the values that the body of the rule is over (the parameters, motives and minors of the recursor, and the fields of the constructor) become the next
environment, and the body, at the levels of the recursor, the next head.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- Cells behind the others: these values. -/
def dcl (d : Den) (vals : List Expr) : Den := ⟨fun a => if d.hi ≤ a ∧ a < d.hi + 8 * vals.length ∧ a % 8 = 0 then vals[(a - d.hi) / 8]? else d.c a, d.lo, d.hi + 8 * vals.length⟩

theorem dcl_lt {d : Den} {vals : List Expr} {a : Nat} (h : a < d.hi) : (dcl d vals).c a = d.c a := ite_eq_right fun c => by omega
theorem dcl_at {d : Den} {vals : List Expr} {j : Nat} (h8 : d.hi % 8 = 0) (h : j < vals.length) : (dcl d vals).c (d.hi + 8 * j) = some vals[j] := by
  show (if _ then _ else _) = _
  rw [ite_eq_left ⟨by omega, by omega, by omega⟩, show (d.hi + 8 * j - d.hi) / 8 = j by omega]; exact List.getElem?_eq_getElem h

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T t : Nat} {d d' : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs}

theorem At.dcl {s : St σ} (hA : At p (Rn m0 g0 T d s.mem g) φ N s g) {vals : List Expr} (h0 : 143881404416 ≤ ssp m0) (hT : T ≤ 148176367616) (h8 : d.hi % 8 = 0) (hh : d.hi + 8 * vals.length ≤ T) (hv : ∀ j (h : j < vals.length), NM.rng vals[j] = 0 ∧ Ent s.mem g.D g.A d (s.mem (nw (d.hi + 8 * j))) vals[j]) :
    At p (Rn m0 g0 T (dcl d vals) s.mem g) φ N s g := by
  have r := hA.r
  have dh := r.dh
  have tr : ∀ w E, Ent s.mem g.D g.A d w E → Ent s.mem g.D g.A (Sh.dcl d vals) w E := fun w E h => h.tr (d := d) (d' := Sh.dcl d vals) (Le.refl _) (Atoms.Ext.refl _) rfl (Nat.le_add_right _ _) (fun c E h => (r.dk c E h).2.2) (.inl rfl) fun k _ k2 => ⟨dcl_lt k2, fun _ => rfl⟩
  have cs : ∀ c E, (Sh.dcl d vals).c c = some E → (c < d.hi ∧ d.c c = some E) ∨ ∃ j, ∃ h : j < vals.length, c = d.hi + 8 * j ∧ E = vals[j] := fun c E hc => by
    by_cases q : d.hi ≤ c ∧ c < d.hi + 8 * vals.length ∧ c % 8 = 0
    · rw [show (Sh.dcl d vals).c c = vals[(c - d.hi) / 8]? from ite_eq_left q] at hc
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
      exact .inr ⟨_, h1, by omega, h2.symm⟩
    · rw [show (Sh.dcl d vals).c c = d.c c from ite_eq_right q] at hc
      exact .inl ⟨(r.dk c E hc).2.2, hc⟩
  refine ⟨hA.inv, ⟨r.bs, fun c E hc => ?_, ⟨dh.1, by show d.lo ≤ d.hi + _; omega, hh⟩, fun c E hc => ?_, fun _ _ _ _ => rfl, Up.refl _⟩, hA.ffi, hA.clk⟩
  · show _ ∧ _ ∧ c < d.hi + 8 * vals.length
    rcases cs c E hc with ⟨-, h⟩ | ⟨j, h, rfl, -⟩
    · have := r.dk c E h; omega
    · omega
  · rcases cs c E hc with ⟨-, h⟩ | ⟨j, h, rfl, rfl⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := r.env c E h
      exact ⟨a1, a2, a3, a4, tr _ _ a5⟩
    · obtain ⟨b1, b2⟩ := hv j h
      exact ⟨by omega, by omega, by have := r.bs.top; omega, b1, tr _ _ b2⟩

/-- A word above the cells is written. -/
theorem raw_st (K : Kx p φ X) (h0 : 143881404416 ≤ ssp m0) (hT : T ≤ 148176367616) {s : St σ} (hA : At p (Rn m0 g0 T d s.mem g) φ N s g) {k : Nat} {w : W} (k8 : k % 8 = 0) (h1 : d.hi ≤ k) (h2 : k < T) {x : W} (hx : x = nw k) {K' : PM σ α} {Q : α → St σ → Prop}
    (hK : ∀ s', At p (Rn m0 g0 T d s'.mem g) φ N s' g → s'.mem (nw k) = w → (∀ j, j < 2 ^ 64 → j ≠ k → s'.mem (nw j) = s.mem (nw j)) → wp K' Q X s') : wp (PM.upd (fun y => st64 p.C y x w) K') Q X s := by
  have dh := hA.r.dh
  refine cell_st K (d' := d) h0 hT hA k8 (by omega) h2 rfl ⟨Nat.le_refl _, dh.2.2⟩ (fun _ _ => rfl) (.inr (.inl h1)) (fun E' hE' => absurd (hA.r.dk _ _ hE').2.2 (by omega)) hx fun s3 h3 w1 w2 _ => hK s3 h3 w1 w2

variable (K : Kx p φ X) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ht tk

set_option maxHeartbeats 1600000 in
/-- **The rule fires.** -/
theorem rec_end {s : St σ} {c i r mj mI rP cnP : Nat} {us : List Level} {lps : List Name} {rl : RecRule} {M : Expr} {e dl want z : W} {Q : SR → St σ → Prop} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g)
    (hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s.mem g) (hmi : mI < as.length) (hrP : rP ≤ mI) (hi : i < g.A.nin) (hI : g.A.inst i = NM.Inst.mk' lps us) (hu : us.length = lps.length)
    (hrl : ∀ m g', Inv p m g' → g'.A.name = g.A.name → RlR p m g' r rP rl) (hj : g.D mj = some M) (hM0 : NM.rng M = 0) (hMl : LeavesSub M E) (hMa : M.getAppArgs.length = cnP + rl.nfields)
    (hd : Der p.env (.rd (Expr.mkAppN (.const (g.A.name c) us) as) (Expr.mkAppN (rl.iotaReduct lps us rP (as.take rP ++ M.getAppArgs.drop cnP)) (as.drop (mI + 1)))))
    (hz : nw (t + 61440) = z) (w0 w4 w5 w6 w8 w9 w11 w12 w14 w16 : W)
    (hQ : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : W) vs s', Run p φ N m0 g0 t E e want vs s' → Q (.cont (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: vs)) s')
    (hN : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : W) vs s', Run p φ N m0 g0 t E e want vs s' → Q (.norm (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: vs)) s') :
    wp (run_48 p.C [w0, nw i, nw rP, nw rl.nfields, w4, w5, w6, nw r, w8, w9, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  subst hz
  have hC := K.hY.dm
  have hr := hrl _ _ hA.inv rfl
  have nf32 := hr.nf.2
  have sh := hM.sh
  have rP32 : rP < 2 ^ 32 := by omega
  have hhi := hM.hi
  have dh := hA.r.dh
  have f1 := hM.fr.lo
  have lo := hM.lo
  have tp := hM.tp
  generalize hnf : rl.nfields = nf at *
  have e1 : ((nw rP + nw nf) <<< (3 : Nat) : W) = nw (8 * (rP + nf)) := by rw [nw_add, nw_shl (by omega)]
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  delta run_48
  generalize hL : ([w0, nw i, nw rP, nw nf, w4, w5, w6, nw r, w8, w9, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] : List W) = L
  refine wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_) <;> subst hL
  · fds K.ctx
    refine wp_seqS (reset_wp K ht tk hA hM fun s3 g3 r' Z h3 hM3 => wp_pure ?_)
    show wp (run_41 p.C [w0, nw i, nw rP, nw nf, w4, w5, w6, nw r, w8, w9, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw r', nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) _ _ _
    generalize hL : ([w0, nw i, nw rP, nw nf, w4, w5, w6, nw r, w8, w9, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw r', nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] : List W) = L
    delta run_41
    split
    · exact wp_throw (bad h3)
    refine wp_pure ?_
    subst hL
    exact hQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨g3, ⟨fun _ => none, t + 16384, t + 16384⟩, 0, r', t + 16384, t + 16384, dl, 0, fun _ => default, NM.Inst.id, Z, [], rfl, h3, hM3⟩
  have q : ¬ nw (t + 61440) ≤ nw d.hi + (nw rP + nw nf) <<< (3 : Nat) := q
  rw [e1, nw_add, nw_le (by omega) (by omega)] at q
  have fl : (M.getAppArgs.drop cnP).length = nf := by rw [List.length_drop]; omega
  generalize hvals : as.take rP ++ M.getAppArgs.drop cnP = vals at hd
  have vl : vals.length = rP + nf := by rw [← hvals, List.length_append, List.length_take, fl]; omega
  -- the arguments of the recursor
  delta run_47
  refine wp_seqS (wp_popS (wp_while (fun vs s' => ∃ k w20, k ≤ rP ∧ vs = [nw k, w0, nw i, nw rP, nw nf, w4, w5, w6, nw r, w8, w9, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, nw (t + 61440), w20, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ w20 = nw (d.hi + 8 * k) ∧
    At p (Rn m0 g0 (t + 65536) d s'.mem g) φ N s' g ∧ (∀ j, j < 2 ^ 64 → ¬ (d.hi ≤ j ∧ j < d.hi + 8 * k) → s'.mem (nw j) = s.mem (nw j)) ∧ ∀ j, j < k → s'.mem (nw (d.hi + 8 * j)) = s.mem (nw (sp + 8 * j))) ?_ ⟨0, _, Nat.zero_le _, rfl, rfl, hA, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩))
  rintro _ s1 ⟨k, _, k1, rfl, rfl, h1, e2, e3⟩
  refine ⟨if nw k < nw rP then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw k < nw rP := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_lt (by omega) (by omega)] at q
    have h1 := h1.dec.sf
    have e2 : ∀ j, j < 2 ^ 64 → ¬ (d.hi ≤ j ∧ j < d.hi + 8 * k) → s1.dec.mem (nw j) = s.mem (nw j) := e2
    have e3 : ∀ j, j < k → s1.dec.mem (nw (d.hi + 8 * j)) = s.mem (nw (sp + 8 * j)) := e3
    revert h1 e2 e3; generalize s1.dec = s2; intro h1 e2 e3
    delta run_42
    have ea : (nw sp + nw k <<< (3 : Nat) : W) = nw (sp + 8 * k) := by rw [nw_shl (by omega), nw_add]
    refine wp_ev (a := s2.mem (nw (sp + 8 * k))) (by show ld64 _ _ (nw sp + nw k <<< (3 : Nat)) = _; rw [ea]; exact ld64_nw hC (by omega) (by omega) (by omega)) ?_
    refine raw_st K (by omega) tk.2.2 h1 (k := d.hi + 8 * k) (by omega) (by omega) (by omega) rfl fun s3 h3 a1 a2 => wp_pure ⟨k + 1, nw (d.hi + 8 * (k + 1)), by omega, ?_, rfl, h3, fun j j1 j2 => (a2 j j1 (by omega)).trans (e2 j j1 (by omega)), fun j hj => ?_⟩
    · show (nw k + 1) :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: (nw (d.hi + 8 * k) + 8) :: _ = _
      rw [show (nw (d.hi + 8 * k) + 8 : W) = nw (d.hi + 8 * k + 8) from nw_add _ 8, show d.hi + 8 * k + 8 = d.hi + 8 * (k + 1) by omega, show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    · by_cases c : j = k
      · subst c; rw [a1]; exact e2 _ (by omega) (by omega)
      · rw [a2 _ (by omega) (by omega)]; exact e3 j (by omega)
  have q : ¬ nw k < nw rP := fun c => absurd q (by rw [ite_eq_left c]; decide)
  rw [nw_lt (by omega) (by omega)] at q
  obtain ⟨k', hk'⟩ : ∃ k', k' = k := ⟨_, rfl⟩
  obtain rfl : k' = rP := by omega
  subst hk'
  clear k1 q
  delta run_46
  -- the fields of the constructor
  refine wp_seqS (wp_popS (wp_while (fun vs s' => ∃ k y My, k ≤ nf ∧ vs = [nw y, nw k, w0, nw i, nw k', nw nf, w4, w5, w6, nw r, w8, w9, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, nw (t + 61440), nw (d.hi + 8 * k'), nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧
    At p (Rn m0 g0 (t + 65536) d s'.mem g) φ N s' g ∧ g.D y = some My ∧ My.getAppArgs = M.getAppArgs.take (cnP + k) ∧ (∀ j, j < 2 ^ 64 → ¬ (d.hi ≤ j ∧ j < d.hi + 8 * (k' + nf)) → s'.mem (nw j) = s.mem (nw j)) ∧ (∀ j, j < k' → s'.mem (nw (d.hi + 8 * j)) = s.mem (nw (sp + 8 * j))) ∧
    ∀ j, k ≤ j → j < nf → ∃ b, s'.mem (nw (d.hi + 8 * (k' + j))) = nw b ∧ g.D b = M.getAppArgs[cnP + j]?) ?_
    ⟨nf, mj, M, Nat.le_refl _, rfl, h1, hj, by rw [List.take_of_length_le (Nat.le_of_eq hMa)], fun j j1 j2 => e2 j j1 (by omega), e3, fun j j1 j2 => absurd j1 (by omega)⟩))
  clear h1 e2 e3
  rintro _ s1 ⟨k, y, My, k1, rfl, h1, hy, hMy, e2, e3, e4⟩
  refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : k ≠ 0 := fun c => q (congrArg nw c)
    have h1 := h1.dec.sf
    have e2 : ∀ j, j < 2 ^ 64 → ¬ (d.hi ≤ j ∧ j < d.hi + 8 * (k' + nf)) → s1.dec.mem (nw j) = s.mem (nw j) := e2
    have e3 : ∀ j, j < k' → s1.dec.mem (nw (d.hi + 8 * j)) = s.mem (nw (sp + 8 * j)) := e3
    have e4 : ∀ j, k ≤ j → j < nf → ∃ b, s1.dec.mem (nw (d.hi + 8 * (k' + j))) = nw b ∧ g.D b = M.getAppArgs[cnP + j]? := e4
    revert h1 e2 e3 e4; generalize s1.dec = s2; intro h1 e2 e3 e4
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hlt : cnP + k < M.getAppArgs.length := by omega
    obtain ⟨F, Z, rfl⟩ : ∃ F Z, My = .app F Z := Classical.byContradiction fun c => by
      have := congrArg List.length ((args_none c).1.symm.trans hMy)
      rw [List.length_take] at this; simp only [List.length_nil] at this; omega
    obtain ⟨hF, hZ⟩ : F.getAppArgs = M.getAppArgs.take (cnP + k) ∧ Z = M.getAppArgs[cnP + k] := by
      rw [Expr.getAppArgs, show cnP + (k + 1) = cnP + k + 1 from rfl, List.take_add_one, List.getElem?_eq_getElem hlt] at hMy
      obtain ⟨h1, h2⟩ := List.append_inj' hMy rfl
      exact ⟨h1, by simpa using h2⟩
    obtain ⟨-, a, b, _, r1, r2, -, d1, d2, -⟩ := h1.inv.rdApp hC hy
    delta run_43
    have ek : (nw (k + 1) - 1 : W) = nw k := nw_sub (b := 1) (by omega) (by omega)
    have ea : (nw (d.hi + 8 * k') + (nw (k + 1) - 1) <<< (3 : Nat) : W) = nw (d.hi + 8 * (k' + k)) := by rw [ek, nw_shl (by omega), nw_add]; exact congrArg nw (by omega)
    refine wp_ev r2 (raw_st K (by omega) tk.2.2 h1 (k := d.hi + 8 * (k' + k)) (by omega) (by omega) (by omega) ea fun s3 h3 a1 a2 => ?_)
    obtain ⟨-, a', b', _, r1, -, -, d1, -, -⟩ := h3.inv.rdApp hC hy
    refine wp_ev r1 (wp_pure ⟨k, a', F, by omega, ?_, h3, d1, hF, fun j j1 j2 => (a2 j j1 (by omega)).trans (e2 j j1 j2), fun j hj => (a2 _ (by omega) (by omega)).trans (e3 j hj), fun j j1 j2 => ?_⟩)
    · show _ :: (nw (k + 1) - 1) :: _ = _
      rw [ek]
    · by_cases c : j = k
      · subst c; exact ⟨b, a1, by rw [d2, hZ, List.getElem?_eq_getElem hlt]⟩
      · rw [a2 _ (by omega) (by omega)]; exact e4 j (by omega) j2
  have q : nw k = 0 := q
  obtain rfl : k = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 q
  clear q k1 hy hMy
  -- they are an environment
  have hva : ∀ j (h : j < vals.length), NM.rng vals[j] = 0 ∧ LeavesSub vals[j] E ∧ Ent s1.mem g.D g.A d (s1.mem (nw (d.hi + 8 * j))) vals[j] := by
    intro j hj
    have hvj : vals[j]? = some vals[j] := List.getElem?_eq_getElem hj
    have hr0 := rng_args hM0
    by_cases c : j < k'
    · have ja : j < as.length := by omega
      have e : vals[j] = as[j] := by
        have e : vals[j]? = some as[j] := by rw [← hvals, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt c, List.getElem?_eq_getElem ja]
        exact Option.some.inj (hvj.symm.trans e)
      obtain ⟨-, -, -, b4, b5⟩ := hA.r.env _ _ (hM.ar j ja)
      rw [e, e3 j c]
      exact ⟨b4, (leaves_mkAppN_inv hM.ls).2 _ (List.getElem_mem ja), b5.tr (Le.refl _) (Atoms.Ext.refl _) rfl (Nat.le_refl _) (fun c E h => (hA.r.dk c E h).2.2) (.inl (by rw [h1.r.bs.top, hA.r.bs.top])) fun k k2 k3 => ⟨rfl, fun _ => e2 k (by omega) (by omega)⟩⟩
    · have ja : cnP + (j - k') < M.getAppArgs.length := by omega
      have e : vals[j] = M.getAppArgs[cnP + (j - k')] := by
        have e : vals[j]? = some M.getAppArgs[cnP + (j - k')] := by rw [← hvals, List.getElem?_append_right (by rw [List.length_take]; omega), List.getElem?_drop, List.length_take, show min k' as.length = k' by omega, List.getElem?_eq_getElem ja]
        exact Option.some.inj (hvj.symm.trans e)
      obtain ⟨b, b1, b2⟩ := e4 (j - k') (Nat.zero_le _) (by omega)
      rw [show k' + (j - k') = j by omega] at b1
      rw [e, b1]
      exact ⟨hr0.2 _ (List.getElem_mem ja), LeavesSub.trans' (leaves_args _ (List.getElem_mem ja)) hMl, .inl ⟨b, rfl, by rw [b2, List.getElem?_eq_getElem ja]⟩⟩
  have hva0 : ∀ a ∈ vals, NM.rng a = 0 := fun a ha => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; exact (hva j hj).1
  have hM1 : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s1.mem g := hM.grow (fun c E h => (hA.r.dk c E h).2.2) rfl ⟨Nat.le_refl _, hhi⟩ (fun _ _ => rfl) (.inl (by rw [h1.r.bs.top, hA.r.bs.top])) fun k _ k2 _ => e2 k (by omega) (by omega)
  have h2 := h1.dcl (vals := vals) (by omega) tk.2.2 hhi.1 (by omega) fun j h => ⟨(hva j h).1, (hva j h).2.2⟩
  have dhi : (Sh.dcl d vals).hi = d.hi + 8 * (k' + nf) := by show d.hi + 8 * vals.length = _; rw [vl]
  delta run_45
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := (hrl _ _ h2.inv rfl).body
  fds K.ctx
  refine wp_ev b1 (wp_seqS (cA h2 (sc_instlv_wp K.ctx K.hY K.hS ((Rn.clp (by omega) tk.2.2).clt (Rn.tp ⟨by omega, by omega, tk.2.2⟩)) K.hφ h2.dec b3 b2 hi) fun s3 g3 xb h3 u3 hx => wp_pure ?_))
  delta run_44
  obtain ⟨w, w1, w2⟩ := h3.inv.hw hC hx
  refine wp_ev w1 (wp_ite (fun _ => wp_throw (bad h3)) fun q => wp_pure ?_)
  rw [hnf] at b4 b5 hx w2
  obtain ⟨h3, hM3⟩ := nxt K ht tk (hM1.grow (d' := Sh.dcl d vals) (fun c E h => (hA.r.dk c E h).2.2) rfl ⟨by rw [dhi]; omega, by rw [dhi]; omega, by rw [dhi]; omega⟩ (fun _ h => dcl_lt h) (.inl rfl) fun _ _ _ _ => rfl) h3
  generalize hB : rl.rhs.lamBody (k' + nf) = B at b4 b5 hx w2
  have hq : NM.rng (lf (g.A.inst i) B) < 65535 := by
    have h1 := NM.rng_le (lf (g.A.inst i) B)
    have h2 : NM.rng (lf (g.A.inst i) B) ≠ 65535 := fun c => q (w2.r.trans (by rw [c]; rfl))
    omega
  have hrn : NM.rng (lf (g.A.inst i) B) ≤ k' + nf := rng_of_bd hq (by rw [bd_lf]; exact b5)
  have key : inl NM.Inst.id (argV vals (k' + nf)) (k' + nf) (lf (g.A.inst i) B) 0 = rl.iotaReduct lps us k' vals := by
    rw [inl_id, ← vl, ins_args _ hva0]
    unfold RecRule.iotaReduct
    rw [hnf, hB]
    have : lf (g.A.inst i) B = B.instantiateLevelParams lps us := by rw [hI]; exact NM.Inst.mk'_inst B hu
    rw [this]
  have lvs := leaves_mkAppN_inv hM.ls
  refine hN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨g3, Sh.dcl d vals, 0, xb, (Sh.dcl d vals).hi, sp + 8 * (mI + 1), dl, k' + nf, argV vals (k' + nf), NM.Inst.id, lf (g.A.inst i) B, as.drop (mI + 1), ?_, h3,
    ⟨lo, ⟨by rw [dhi]; omega, by rw [dhi]; omega⟩, hx, ⟨by rw [dhi]; omega, ⟨f1.1, by rw [dhi]; show d.lo + _ ≤ _; omega⟩, ⟨by rw [dhi]; omega, by omega⟩, fun j hj => ?_⟩, Nat.le_refl _, .inl ⟨rfl, rfl⟩, hrn, ⟨by rw [List.length_drop]; omega, by omega⟩, fun j hj => ?_,
      by rw [key]; exact .rdTrans hM.rd (by rw [inl_const]; exact hd), leaves_mkAppN (fun l hl => ?_) fun a ha => lvs.2 a (List.mem_of_mem_drop ha)⟩⟩
  · show 0 :: nw xb :: nw (t + 61440) :: (nw (d.hi + 8 * k') + nw nf <<< (3 : Nat)) :: (nw (d.hi + 8 * k') + nw nf <<< (3 : Nat)) :: (nw sp + (nw mI + 1) <<< (3 : Nat)) :: _ = _
    rw [dhi, nw_shl (by omega), nw_add, show (nw mI + 1 : W) = nw (mI + 1) from nw_add mI 1, nw_shl (by omega), nw_add, show d.hi + 8 * k' + 2 ^ 3 * nf = d.hi + 8 * (k' + nf) by omega]
  · rw [dhi, show d.hi + 8 * (k' + nf) - 8 * (j + 1) = d.hi + 8 * (k' + nf - 1 - j) by omega, dcl_at hhi.1 (by omega)]
    unfold argV; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · have hj : j < as.length - (mI + 1) := by rw [List.length_drop] at hj; exact hj
    have ha := hM.ar (mI + 1 + j) (by omega)
    rw [show sp + 8 * (mI + 1) + 8 * j = sp + 8 * (mI + 1 + j) by omega, dcl_lt (hA.r.dk _ _ ha).2.2, ha, List.getElem_drop]
  · rw [inl_id] at hl
    rcases leaves_ins _ _ hl with h | ⟨j, hj, h⟩
    · rw [lf_leaves b4] at h; exact nomatch h
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (argV_mem (Nat.le_of_eq vl.symm) j hj)
      rw [← e] at h; exact (hva k hk).2.1 l h
end

end ConPanqueque.Lift.Sh
