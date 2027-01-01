import ConPanqueque.Lift.Checker.ShG20

/-!
# the head machine: the certificates of a rule

`rec_certs`: unless the family is never a proposition, the arguments are built and put side by side behind the run's part of the stack, those of the recursor first and
those of the constructor behind them, for `sc_certs`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T T' t : Nat} {d d' : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs}

/-- Something changes above the cells, maybe the top of the stack. -/
theorem At.retop (K : Kx p φ X) {s : St σ} (hA : At p (Rn m0 g0 T d s.mem g) φ N s g) (h0 : 143881404416 ≤ ssp m0) {B : Nat} (e : ∀ k, k < 2 ^ 64 → k ≠ 68719477760 → ¬ (B ≤ k ∧ k < 148176371712) → m' (nw k) = s.mem (nw k)) (e' : ssp m' = T') (hB : d.hi ≤ B) (hh : d.hi ≤ T') :
    At p (Rn m0 g0 T' d m' g) φ N { s with mem := m' } g := by
  have r := hA.r
  have dh := r.dh
  have f := r.env
  have hT : T < 2 ^ 64 := by rw [← r.bs.top]; exact BitVec.isLt _
  have hn := Nst.wr (p := p) (φ := φ) (N := N) (s := s) (m' := m') (t' := T') K.hY.fr K.hY.dm h0 ⟨hA.inv, r.bs, hA.ffi, hA.clk⟩ (fun j a1 a2 a3 => e j a1 a2 (by omega)) e' (by omega)
  refine ⟨hn.inv, ⟨hn.r, fun c E hc => by have := r.dk c E hc; omega, ⟨dh.1, dh.2.1, hh⟩, fun c E hc => ?_, fun _ _ _ _ => rfl, Up.refl _⟩, hn.ffi, hn.clk⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := f c E hc
  have b := r.dk c E hc
  have e2 : ∀ k, k < d.hi → d.lo ≤ k ∨ k = c → m' (nw k) = s.mem (nw k) := fun k k1 k2 => e k (by omega) (by omega) (by omega)
  have tp' : ssp m' = T' := hn.r.top
  refine ⟨a1, a2, ⟨a3.1, by rw [tp']; omega⟩, a4, ?_⟩
  show Ent _ _ _ _ (m' (nw c)) E
  rw [e2 c b.2.2 (.inr rfl)]
  exact a5.tr (Le.refl _) (Atoms.Ext.refl _) rfl (Nat.le_refl _) (fun c E h => (r.dk c E h).2.2) (.inr (by rw [tp']; exact hh)) fun k k1 k2 => ⟨rfl, fun _ => e2 k k2 (.inl k1)⟩

theorem ssp_nw (h : ssp m = T) : m (nw 68719477760) = nw T := by rw [← h]; exact nw_eq rfl

/-- The rest of the state does not see it. -/
theorem Mst.above (h : Mst p E t d lw x top sp n v I Y as m g) (r : ∀ c E, d.c c = some E → c < d.hi) (hT : ssp m' = ssp m ∨ d.hi ≤ ssp m') (e : ∀ k, d.lo ≤ k → k < d.hi → m' (nw k) = m (nw k)) : Mst p E t d lw x top sp n v I Y as m' g :=
  h.grow r rfl ⟨Nat.le_refl _, h.hi⟩ (fun _ _ => rfl) hT fun k k1 k2 _ => e k k1 k2

variable (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ht tk

/-- A word of 32 bits above the stack of the run. -/
theorem st32_up {s : St σ} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) {k : Nat} {u : Nat} (k4 : k % 4 = 0) (h1 : t + 65536 ≤ k) (h2 : k < 148176371712) (hu : u < 2 ^ 32) {y : W} (hy : y = nw k) {K' : PM σ α} {Q : α → St σ → Prop}
    (hK : ∀ s', At p (Rn m0 g0 (t + 65536) d s'.mem g) φ N s' g → Mst p E t d lw x top sp n v I Y as s'.mem g → rd s'.mem k = u → (∀ j, j < 2 ^ 64 → j % 4 = 0 → j ≠ k → rd s'.mem j = rd s.mem j) → (∀ j, j < t + 65536 → s'.mem (nw j) = s.mem (nw j)) → wp K' Q X s') : wp (PM.upd (fun z => st32 p.C z y (nw u)) K') Q X s := by
  subst hy
  have dh := hA.r.dh
  have tp := hA.r.bs.top
  have ne : ∀ j, j < 2 ^ 64 → j ≠ k - k % 8 → w32 s.mem k (nw u) (nw j) = s.mem (nw j) := fun j h1 h2 => w32_ne _ (by omega) h1 h2
  have h3 := hA.retop (T' := t + 65536) (B := t + 65536) (m' := w32 s.mem k (nw u)) K (by omega) (fun j j1 j2 j3 => ne j j1 (by omega)) (by unfold ssp at tp ⊢; rw [ne _ (by decide) (by omega)]; exact tp) dh.2.2 dh.2.2
  refine wp_upd (st32_w K.hY.dm _ k4 (by omega) (by omega)) (hK _ h3 (hM.above (fun c E h => (hA.r.dk c E h).2.2) (.inr (by rw [h3.r.bs.top]; exact h3.r.dh.2.2)) fun j _ j2 => ne j (by omega) (by omega)) ?_ (fun j j1 j4 j2 => rd_ne _ (by omega) j1 k4 j4 j2) fun j j1 => ne j (by omega) (by omega))
  exact rd_w32_self k4 hu

include ih hE
set_option maxHeartbeats 1600000 in
/-- **The certificates.** -/
theorem rec_certs {s : St σ} {c i r mj mh mI rP cnP cnF cj : Nat} {us usj : List Level} {cv cvj : ConstantVal} {isK : Bool} {TN : Name} {rules : List RecRule} {rl : RecRule} {M : Expr} {e dl want nz z : W} {Q : SR → St σ → Prop} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g)
    (hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s.mem g) (hmi : mI < as.length) (c27 : c < 2 ^ 27) (hc : p.env.find? (g.A.name c) = some (.recInfo cv mI rP isK rules)) (hm : rl ∈ rules) (cj27 : cj < 2 ^ 27) (hcj : p.env.find? (g.A.name cj) = some (.ctorInfo cvj cnP cnF TN)) (nP32 : cnP < 2 ^ 32)
    (hi : i < g.A.nin) (hI : g.A.inst i = NM.Inst.mk' cv.levelParams us) (hu : us.length = cv.levelParams.length)
    (hrl : ∀ m g', Inv p m g' → g'.A.name = g.A.name → RlR p m g' r rP rl) (hj : g.D mj = some M) (hM0 : NM.rng M = 0) (hMl : LeavesSub M E) (hMa : M.getAppArgs.length = cnP + rl.nfields) (hh : g.D mh = some (.const (g.A.name cj) usj))
    (hz : nw (t + 61440) = z) (hnz : nz ≠ 0 → CaseOk p.env isK TN (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take mI) rP).1 false)
    (w5 w6 w11 w12 w14 w16 : W)
    (hB : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : W) vs s', Run p φ N m0 g0 t E e want vs s' → Q (.brk (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: vs)) s')
    (hK : ∀ s' g', At p (Rn m0 g0 (t + 65536) d s'.mem g') φ N s' g' → Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s'.mem g' → Up g g' → CertP p.env isK TN cvj cnP cv us usj rl rP mI (as.take mI) M.getAppArgs →
      wp (run_48 p.C [nz, nw i, nw rP, nw rl.nfields, nw cnP, w5, w6, nw r, nw cj, nw mh, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s') :
    wp (run_49 p.C [nz, nw i, nw rP, nw rl.nfields, nw cnP, w5, w6, nw r, nw cj, nw mh, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  have hC := K.hY.dm
  have nf32 := (hrl _ _ hA.inv rfl).nf.2
  have sh := hM.sh
  have hhi := hM.hi
  have dh := hA.r.dh
  have lo := hM.lo
  have m32 : mI < 2 ^ 32 := by omega
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have hall := hM.sb hE hA.r.env
  delta run_49
  refine wp_seqS ?_
  split
  rotate_left
  · rename_i q
    have k := hK s g hA hM (Up.refl _) ⟨false, .bvar 0, hnz q, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun h => nomatch h⟩
    refine wp_pure ?_
    exact k
  rename_i q
  clear hnz q
  have ld : ∀ {s1 : St σ} {g1 : Gs}, At p (Rn m0 g0 (t + 65536) d s1.mem g1) φ N s1 g1 → ld64 p.C s1.mem 68719477760 = some (nw (t + 65536)) := fun h => ld_top' K h.r.bs
  refine wp_ev (ld hA) ?_
  split
  · exact wp_throw (bad hA)
  rename_i q
  generalize hnf : rl.nfields = nf at *
  have es : ((nw mI + nw cnP + nw nf + 8) <<< (2 : Nat) : W) = nw (4 * (mI + cnP + nf + 8)) := by rw [show (8 : W) = nw 8 from rfl, nw_add, nw_add, nw_add, nw_shl (by omega)]
  have q : ¬ (148176367616 : W) < nw (t + 65536) + (nw mI + nw cnP + nw nf + 8) <<< (2 : Nat) := q
  rw [es, nw_add, show (148176367616 : W) = nw 148176367616 from rfl, nw_lt (by omega) (by omega)] at q
  have ea : ∀ {k : Nat}, k < 2 ^ 32 → (nw sp + nw k <<< (3 : Nat) : W) = nw (sp + 8 * k) := fun h => by rw [nw_shl (by omega), nw_add]
  -- they are built
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ k g1, k ≤ mI ∧ vs = [nw k, nw (t + 65536), nz, nw i, nw rP, nw nf, nw cnP, w5, w6, nw r, nw cj, nw mh, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d s'.mem g1) φ N s' g1 ∧
    Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s'.mem g1 ∧ Up g g1) ?_ ⟨0, g, Nat.zero_le _, rfl, hA, hM, Up.refl _⟩))
  clear hA hM
  rintro _ s1 ⟨k, g1, k1, rfl, h1, hM, u1⟩
  refine ⟨if nw k < nw mI then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw k < nw mI := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_lt (by omega) (by omega)] at q
    have h1 := h1.dec.sf
    have hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s1.dec.mem g1 := hM
    revert h1 hM; generalize s1.dec = s2; intro h1 hM
    have ka : k < as.length := by omega
    have hak := hM.ar k ka
    obtain ⟨c1, c2, c3, c4, c5⟩ := h1.r.env _ _ hak
    delta run_36
    fds K.ctx
    refine wp_ev (a := s2.mem (nw (sp + 8 * k))) (by show ld64 _ _ (nw sp + nw k <<< (3 : Nat)) = _; rw [ea (by omega)]; exact ld64_nw hC (by omega) (by omega) (by omega)) ?_
    refine wp_popS (wp_seqS (cA h1 (sc_fo_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) h1.dec c5) fun s3 g3 r3 h3 u3 hr3 => wp_pure ?_))
    obtain ⟨h3, hM⟩ := nxt K ht tk hM h3
    delta run_35
    refine cell_st K (d' := d) (w := nw r3) (by omega) tk.2.2 h3 (k := sp + 8 * k) (by omega) (by omega) (by omega) rfl ⟨Nat.le_refl _, dh.2.2⟩ (fun _ _ => rfl) (.inr (.inr ⟨rfl, by rw [hak]; exact Option.some_ne_none _⟩)) (fun E' hE' => ?_) (ea (by omega)) fun s4 h4 a1 a2 _ =>
      wp_pure ⟨k + 1, g3, by omega, ?_, h4, hM.above (fun c E h => (h3.r.dk c E h).2.2) (.inr (by rw [h4.r.bs.top]; exact h4.r.dh.2.2)) fun j j1 j2 => a2 j (by omega) (by omega), u1.trans u3⟩
    · rw [hak] at hE'; obtain rfl := Option.some.inj hE'
      exact ⟨(h3.r.dk _ _ hak).2.2, c4, .inl ⟨r3, rfl, hr3⟩⟩
    · show (nw k + 1) :: _ = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
  clear k1 q
  -- and put side by side
  delta run_40
  refine wp_seqS (wp_while (fun vs s' => ∃ k, k ≤ mI ∧ vs = [nw k, nw (t + 65536), nz, nw i, nw rP, nw nf, nw cnP, w5, w6, nw r, nw cj, nw mh, nw mj, w11, w12, nw mI, w14, nw c, w16, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d s'.mem g1) φ N s' g1 ∧
    Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s'.mem g1 ∧ ∀ j, j < k → g1.D (rd s'.mem (t + 65536 + 4 * j)) = as[j]?) ?_ ⟨0, Nat.zero_le _, rfl, h1, hM, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  clear h1 hM
  rintro _ s1 ⟨k, k1, rfl, h1, hM, e1⟩
  refine ⟨if nw k < nw mI then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw k < nw mI := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_lt (by omega) (by omega)] at q
    have h1 := h1.dec.sf
    have hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s1.dec.mem g1 := hM
    have e1 : ∀ j, j < k → g1.D (rd s1.dec.mem (t + 65536 + 4 * j)) = as[j]? := e1
    revert h1 hM e1; generalize s1.dec = s2; intro h1 hM e1
    have ka : k < as.length := by omega
    obtain ⟨c1, c2, c3, c4, c5⟩ := h1.r.env _ _ (hM.ar k ka)
    delta run_37
    refine wp_ev (a := s2.mem (nw (sp + 8 * k))) (by show ld64 _ _ (nw sp + nw k <<< (3 : Nat)) = _; rw [ea (by omega)]; exact ld64_nw hC (by omega) (by omega) (by omega)) ?_
    refine wp_ite (fun q0 => ?_) fun _ => wp_throw (bad h1)
    have q0 : s2.mem (nw (sp + 8 * k)) >>> (32 : Nat) = 0 := q0
    obtain ⟨n0, e5, d5⟩ : ∃ n0, s2.mem (nw (sp + 8 * k)) = nw n0 ∧ g1.D n0 = some as[k] := by
      rcases c5 with h | ⟨x', t', l, n', v', I', Y', e', d1, f1, l1, -⟩
      · exact h
      · have := f1.lo; have := f1.hi
        rw [e'] at q0
        exact absurd q0 (clo_ne (h1.inv.rows.lt32 d1) this.1 (by rcases l1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega) f1.al (by omega))
    rw [e5]
    refine st32_up K ht tk h1 hM (k := t + 65536 + 4 * k) (by omega) (by omega) (by omega) (h1.inv.rows.lt32 d5) (by show nw (t + 65536) + nw k <<< (2 : Nat) = _; rw [nw_shl (by omega), nw_add]) fun s3 h3 hM3 a1 a2 _ => wp_pure ⟨k + 1, by omega, ?_, h3, hM3, fun j hj => ?_⟩
    · show (nw k + 1) :: _ = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    · by_cases c : j = k
      · subst c; rw [a1, d5, List.getElem?_eq_getElem ka]
      · rw [a2 _ (by omega) (by omega) (by omega)]; exact e1 j (by omega)
  have q : ¬ nw k < nw mI := fun c => absurd q (by rw [ite_eq_left c]; decide)
  rw [nw_lt (by omega) (by omega)] at q
  obtain ⟨m, hm'⟩ : ∃ m, m = k := ⟨_, rfl⟩
  obtain rfl : m = mI := by omega
  subst hm'
  clear k1 q
  delta run_39
  have eb : (nw (t + 65536) + nw m <<< (2 : Nat) : W) = nw (t + 65536 + 4 * m) := by rw [nw_shl (by omega), nw_add]
  have hj1 := u1.D _ _ hj
  refine wp_popS (wp_seqS (wp_callN h1.clk (fun _ => by
    show wp (Nm.l_sc_args p.C (nw mj) (nw (t + 65536) + nw m <<< (2 : Nat))) _ _ _
    rw [eb]; exact sc_args4_wp K.hY K.hφ ⟨h1.dec.inv, ⟨rfl, rfl⟩, h1.dec.ffi, h1.dec.clk⟩ hj1 (by omega) (by omega) (by omega)) ?_))
  rintro _ s3 - ⟨-, b2, b3, -, b4, b5, b6, b7⟩
  have h3 := h1.retop (T' := t + 65536) (B := t + 65536) (m' := s3.mem) K (by omega) (fun k k1 _ k3 => b6 k k1 (by omega)) (by have := h1.r.bs.top; unfold ssp at this ⊢; rw [b6 _ (by decide) (by omega)]; exact this) dh.2.2 dh.2.2
  have h3 : At p (Rn m0 g0 (t + 65536) d s3.mem g1) φ N s3 g1 := ⟨h3.inv, h3.r, b4, b5⟩
  have hM3 := hM.above (m' := s3.mem) (fun c E h => (h1.r.dk c E h).2.2) (.inr (by rw [h3.r.bs.top]; exact dh.2.2)) fun j _ j2 => b6 j (by omega) (by omega)
  have ag : Args s3.mem g1.D (t + 65536) (as.take m ++ M.getAppArgs) := by
    refine ⟨by omega, by omega, by rw [List.length_append, List.length_take]; omega, fun j hj => ?_⟩
    rw [← List.getElem?_eq_getElem hj]
    rw [List.length_append, List.length_take] at hj
    by_cases c : j < m
    · rw [List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt c, b7 _ (by omega) (by omega)]; exact e1 j c
    · rw [List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, show min m as.length = m by omega]
      have jm : j - m < M.getAppArgs.length := by omega
      have := b3 (j - m) _ (List.getElem?_eq_getElem jm)
      rw [show t + 65536 + 4 * m + 4 * (j - m) = t + 65536 + 4 * j by omega] at this
      rw [this, List.getElem?_eq_getElem jm]
  clear h1 hM e1 b2 b3 b4 b5 b6 b7
  refine wp_pure ?_
  show wp (run_38 p.C [nw (t + 65536) + nw m <<< (2 : Nat), nw m, nw (t + 65536), nz, nw i, nw rP, nw nf, nw cnP, w5, w6, nw r, nw cj, nw mh, nw mj, w11, w12, nw m, w14, nw c, w16, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) _ _ _
  rw [eb]
  delta run_38
  have er : (nw (t + 65536 + 4 * m) + (nw cnP + nw nf + 2) <<< (2 : Nat) &&& 18446744073709551608 : W) = nw ((t + 65536 + 4 * m + 4 * (cnP + nf + 2)) / 8 * 8) := by rw [nw_add cnP nf]; exact round8 (by omega) (by omega)
  generalize hT' : (t + 65536 + 4 * m + 4 * (cnP + nf + 2)) / 8 * 8 = T' at er
  have tu : ∀ (s : St σ) (w : W) k, k < 2 ^ 64 → k ≠ 68719477760 → upd1 s.mem (nw 68719477760) w (nw k) = s.mem (nw k) := fun s w k k1 k2 => upd1_ne _ _ (nw_ne k1 (by decide) k2)
  have ts : ∀ (s : St σ) k, k < 2 ^ 64 → ssp (upd1 s.mem (nw 68719477760) (nw k)) = k := fun s k h => by unfold ssp; rw [upd1_self]; exact nw64 h
  have dks : ∀ c E, d.c c = some E → c < d.hi := fun c E h => (h3.r.dk c E h).2.2
  refine wp_upd (by show st64 _ _ 68719477760 (nw (t + 65536 + 4 * m) + (nw cnP + nw nf + 2) <<< (2 : Nat) &&& 18446744073709551608) = _; rw [er]; exact st64_nw hC (k := 68719477760) _ (by decide) (by decide) (by decide)) ?_
  have h4 : At p (Rn m0 g0 T' d ({ s3 with mem := upd1 s3.mem (nw 68719477760) (nw T') } : St σ).mem g1) φ N ({ s3 with mem := upd1 s3.mem (nw 68719477760) (nw T') } : St σ) g1 := h3.retop (T' := T') (B := t + 65536) K (by omega) (fun k k1 k2 _ => tu s3 (nw T') k k1 k2) (ts s3 T' (by omega)) dh.2.2 (by omega)
  have hM4 : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as ({ s3 with mem := upd1 s3.mem (nw 68719477760) (nw T') } : St σ).mem g1 := hM3.above dks (.inr (by rw [h4.r.bs.top]; exact h4.r.dh.2.2)) fun j _ j2 => tu s3 (nw T') j (by omega) (by omega)
  have ag4 : Args ({ s3 with mem := upd1 s3.mem (nw 68719477760) (nw T') } : St σ).mem g1.D (t + 65536) (as.take m ++ M.getAppArgs) := ag.cp fun k k1 k2 => tu s3 (nw T') k (by rw [List.length_append, List.length_take] at k2; omega) (by omega)
  generalize ({ s3 with mem := upd1 s3.mem (nw 68719477760) (nw T') } : St σ) = s4 at h4 hM4 ag4 ⊢
  clear h3 hM3 ag
  obtain ⟨-, _, ls, -, r2, -, l1, l2, -, eus⟩ := h4.inv.rdConst hC (u1.D _ _ hh)
  have un : g1.A.name = g.A.name := u1.A.name
  fds K.ctx
  refine wp_ev r2 (cBo h4 (fun hc' => (ih _ hc').certs _ _ _ (Rn.cg (T := T') (by omega) ⟨by omega, by omega, by omega⟩) _ g1 r i c cj ls mj (t + 65536) (as.take m) M.getAppArgs cv cvj m rP cnP cnF isK TN rules rl us h4.dc c27 (by rw [un]; exact hc) hm
    (fun m g' h1 h2 => hrl m g' h1 (h2.trans un)) cj27 (by rw [un]; exact hcj) l1 (Nat.lt_of_lt_of_le hi u1.A.nin) (by rw [u1.A.inst i hi]; exact hI) hu (by rw [List.length_take]; omega) (by rw [hnf]; exact hMa)
    (fun m' g' r => ag4.mono r.up.D fun k k1 k2 => r.cel k (by omega) (by rw [List.length_append, List.length_take] at k2; omega) (by
      cases h : d.c k with
      | none => rfl
      | some E' => exact absurd (dks _ _ h) (by omega)))
    (fun a ha => ?_)) fun w s5 g5 h5 u5 hw => ?_)
  · rcases List.mem_append.1 ha with ha | ha
    · exact hall.2.1 a (List.mem_of_mem_take ha)
    · exact (hE.sub hM0 hMl).sub ((rng_args hM0).2 a ha) (leaves_args a ha)
  have hM5 := hM4.step h5.r
  have h5 := h5.sf
  refine wp_upd (by show st64 _ _ 68719477760 (nw (t + 65536)) = _; exact st64_nw hC (k := 68719477760) _ (by decide) (by decide) (by decide)) ?_
  have h6 : At p (Rn m0 g0 (t + 65536) d ({ s5 with mem := upd1 s5.mem (nw 68719477760) (nw (t + 65536)) } : St σ).mem g5) φ N ({ s5 with mem := upd1 s5.mem (nw 68719477760) (nw (t + 65536)) } : St σ) g5 := h5.retop (T' := t + 65536) (B := t + 65536) K (by omega) (fun k k1 k2 _ => tu s5 (nw (t + 65536)) k k1 k2) (ts s5 (t + 65536) (by omega)) dh.2.2 dh.2.2
  have hM6 : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as ({ s5 with mem := upd1 s5.mem (nw 68719477760) (nw (t + 65536)) } : St σ).mem g5 := hM5.above dks (.inr (by rw [h6.r.bs.top]; exact h6.r.dh.2.2)) fun j _ j2 => tu s5 (nw (t + 65536)) j (by omega) (by omega)
  generalize ({ s5 with mem := upd1 s5.mem (nw 68719477760) (nw (t + 65536)) } : St σ) = s6 at h6 hM6 ⊢
  refine wp_ite (fun _ => wp_pure (hB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨g5, d, 0, x, top, sp, dl, n, v, _, _, as, by rw [← hz], h6, hM6⟩)) fun q => wp_pure (hK s6 g5 h6 hM6 (u1.trans u5) ?_)
  rw [eus]; exact hw q
end

end ConPanqueque.Lift.Sh
