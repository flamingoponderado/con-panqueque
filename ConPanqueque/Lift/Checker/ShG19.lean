import ConPanqueque.Lift.Checker.ShG18

/-!
# the head machine: definitions

`case_defn`: a constant that unfolds.  An operation on two numbers is tried first; the value is then put at the head, with its levels beside it the first times, and as a
term of its own later.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem and01 {P Q : Prop} [Decidable P] [Decidable Q] : ((if P then (1 : W) else 0) &&& if Q then 1 else 0) ≠ 0 → P ∧ Q := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T t : Nat} {d d' : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs}

/-- The whole term is replaced by what it reduces to. -/
theorem Mst.whole (ht : t % 8 = 0) (h : Mst p E t d lw x top sp n v I Y as m g) {x' : Nat} {F : Expr} (hx : g.D x' = some F) (h0 : NM.rng F = 0) (hl : LeavesSub F (Expr.mkAppN (inl I v n Y 0) as)) (hd : Der p.env (.rd (Expr.mkAppN (inl I v n Y 0) as) F)) :
    Mst p E t d 0 x' top (t + 16384) n v NM.Inst.id F [] m g := by
  have e : inl NM.Inst.id v n F 0 = F := by rw [inl_id]; exact ins_self (bounded_of_rng (by decide) (Nat.le_of_eq h0))
  exact { h with dx := hx, lv := .inl ⟨rfl, rfl⟩, rn := by rw [h0]; exact Nat.zero_le _, sh := ⟨rfl, by omega⟩, ar := fun j h => absurd h (Nat.not_lt_zero _), rd := by rw [e]; exact .rdTrans h.rd hd, ls := by rw [e]; exact LeavesSub.trans' hl h.ls }

theorem inl_const {n' : Nat} {k : Name} {us : List Level} {j : Nat} : inl NM.Inst.id v n' (.const k us) j = .const k us := by rw [inl_id]; rfl

variable (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ht tk

/-- Levels are put behind the values. -/
theorem lvl_push {s : St σ} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hP : Pst p E t d lw x sp n v I Y as g) (q : lw ≠ 0) {K' : PM σ α} {Q : α → St σ → Prop}
    (hK : ∀ s', At p (Rn m0 g0 (t + 65536) ⟨d.c, d.lo, d.hi + 8⟩ s'.mem g) φ N s' g → Mst p E t ⟨d.c, d.lo, d.hi + 8⟩ lw x d.hi sp n v I Y as s'.mem g → wp K' Q X s') : wp (PM.upd (fun y => st64 p.C y (nw d.hi) lw) K') Q X s := by
  have r := hA.r
  have dh := r.dh
  have hi := hP.hi
  have lo := hP.lo
  have f1 := hP.fr.lo
  have no : d.c d.hi = none := by
    cases h : d.c d.hi with
    | none => rfl
    | some E' => exact absurd (r.dk _ _ h).2.2 (Nat.lt_irrefl _)
  refine cell_st K (d' := ⟨d.c, d.lo, d.hi + 8⟩) (by omega) tk.2.2 hA (k := d.hi) hi.1 (by omega) (by omega) rfl ⟨by show d.hi ≤ d.hi + 8; omega, by show d.hi + 8 ≤ _; omega⟩ (fun _ _ => rfl) (.inr (.inl (Nat.le_refl _)))
    (fun E' hE' => by rw [show (⟨d.c, d.lo, d.hi + 8⟩ : Den).c d.hi = none from no] at hE'; exact nomatch hE') rfl fun s3 h3 w1 w2 tr => hK s3 h3 ?_
  refine ⟨lo, ⟨by show (d.hi + 8) % 8 = 0; omega, by show d.hi + 8 ≤ _; omega⟩, hP.dx, hP.fr.tr rfl (fun c E h => (r.dk c E h).2.2) fun _ _ _ => rfl, by show d.hi ≤ d.hi + 8; omega, ?_, hP.rn, hP.sh, hP.ar, hP.rd, hP.ls⟩
  rcases hP.lv with ⟨h, -⟩ | ⟨h0, i, h1, h2, hw3, h4⟩
  · exact absurd h q
  · exact .inr ⟨h0, i, h1, h2, hw3, w1.trans hw3, ⟨no, by show d.hi < d.hi + 8; omega, by rw [h3.r.bs.top]; have : d.hi + 8 ≤ t + 65536 := h3.r.dh.2.2; omega⟩, h4⟩

include ih hE
/-- **A definition.** -/
theorem case_defn {s : St σ} {c : Nat} {us : List Level} {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} {a0 a2 e dl want : W} {Q : SR → St σ → Prop} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g)
    (hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s.mem g) (c27 : c < 2 ^ 27) (hc : p.env.find? (g.A.name c) = some (.defnInfo cv val hint)) (ec : ld32 p.C s.mem (nw x <<< (4 : Nat)) = some (nw c))
    (hQ : ∀ b0 b1 b2 vs s', Run p φ N m0 g0 t E e want vs s' → Q (.cont (b0 :: b1 :: b2 :: vs)) s') (hB : ∀ b0 b1 b2 vs s', Run p φ N m0 g0 t E e want vs s' → Q (.brk (b0 :: b1 :: b2 :: vs)) s') :
    wp (run_31 p.C [a0, nw c, a2, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  have hC := K.hY.dm
  obtain ⟨Rl, row⟩ := K.hT.row
  have run0 : ∀ {s' : St σ} {g' : Gs} {dl : W}, At p (Rn m0 g0 (t + 65536) d s'.mem g') φ N s' g' → Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s'.mem g' → Run p φ N m0 g0 t E e want [0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] s' :=
    fun h1 h2 => ⟨_, d, 0, x, top, sp, _, n, v, _, _, as, rfl, h1, h2⟩
  delta run_31
  obtain ⟨w, hw⟩ := row _ _ hA.inv c c27
  obtain ⟨_, _, _, _, -, -, g3, -⟩ := hw.gen _ hc
  obtain ⟨-, _, ls, -, r2, -, l1, l2, -, eus⟩ := hA.inv.rdConst hC hM.dx
  obtain ⟨L1, L2⟩ := K.hT.ll _ _ hA.inv ls l1
  refine wp_ev hw.ix (wp_ev g3 (wp_ev r2 (wp_ev L1 (wp_seqS (wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 hA hM))) fun q => wp_pure ?_)))))
  have hu : us.length = cv.levelParams.length := by
    obtain ⟨_, -, h3, -⟩ := K.hT.ln _ _ hA.inv _ _ (hw.gen _ hc).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have q : nw (ConstantInfo.defnInfo cv val hint).toConstantVal.levelParams.length = nw (g.A.lvls ls).length := Classical.not_not.1 q
    have : cv.levelParams.length < 2 ^ 64 := by
      obtain ⟨_, -, -, h3, -⟩ := K.hT.ln _ _ hA.inv _ _ (hw.gen _ hc).choose_spec.choose_spec.choose_spec.choose_spec.2.1
      have : cv.levelParams.length < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h3
      omega
    rw [eus]; exact ((nw_iff this (by omega)).1 q).symm
  clear r2 L1 L2 l1 l2 eus g3 hw q
  have nm : ∀ {g' : Gs}, Up g g' → g'.A.name c = g.A.name c := fun u => by rw [u.A.name]
  -- unfolding
  have unf : ∀ {s1 : St σ} {g1 : Gs}, At p (Rn m0 g0 (t + 65536) d s1.mem g1) φ N s1 g1 → Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s1.mem g1 → Up g g1 →
      wp (run_29 p.C [a0, nw c, a2, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s1 := by
    intro s1 g1 h1 hM u1
    delta run_29
    refine wp_seqS (cTick K (rn_clo K ht tk) h1 fun _ s2 h2 => wp_pure ?_)
    obtain ⟨h2, hM⟩ := nxt K ht tk hM h2
    have go : ∀ dl, wp (run_27 p.C [a0, nw c, a2, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s2 := by
      intro dl
      have hr := (h2.inv.rows.Rng hM.dx).ad; have hr' := h2.inv.rows.Rng hM.dx; unfold Rng at hr'
      have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
      have a4 : (214748366848 : W) + nw x <<< (4 : Nat) + 4 = nw (col x + 4) := by rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add, cn]
      have a8 : (214748366848 : W) + nw x <<< (4 : Nat) + 8 = nw (col x + 8) := by rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (8 : W) = nw 8 from rfl, nw_add, nw_add, cn]
      have r4 : ∀ m, ld32 p.C m (214748366848 + nw x <<< (4 : Nat) + 4) = some (nw (rd m (col x + 4))) := fun m => by rw [a4]; exact ld32_rd hC (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega)
      have r8 : ∀ m, ld32 p.C m (214748366848 + nw x <<< (4 : Nat) + 8) = some (nw (rd m (col x + 8))) := fun m => by rw [a8]; exact ld32_rd hC (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega)
      -- the value as a term
      have cvl : ∀ {s3 : St σ} {g3 : Gs}, At p (Rn m0 g0 (t + 65536) d s3.mem g3) φ N s3 g3 → Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s3.mem g3 →
          wp (run_26 p.C [a0, nw c, a2, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s3 := by
        intro s3 g3 h3 hM
        delta run_26
        fds K.ctx
        refine wp_seqS (cFc h3 (fun _ => sc_cval_wp K.ctx K.hY K.hS K.hT (Rn.clp (by omega) tk.2.2) (Rn.tp ⟨by omega, by omega, tk.2.2⟩) K.hφ h3.dc hM.dx hc hu) fun s4 g4 r Z h4 u4 c1 c2 c3 c4 => wp_pure ?_)
        obtain ⟨h4, hM⟩ := nxt K ht tk hM h4
        delta run_25
        exact wp_pure (hQ _ _ _ _ _ ⟨g4, d, 0, r, top, sp, dl, n, v, _, Z, as, rfl, h4, hM.repl c1 c4 (LeavesSub.trans' c3 (by rw [← inl_const (v := v) (n' := n) (j := 0) (k := g.A.name c) (us := us)]; exact (leaves_mkAppN_inv hM.ls).1)) (by rw [inl_const]; exact c2)⟩)
      delta run_27
      refine wp_ev (r8 _) (wp_seqS (wp_ite (fun _ => wp_ev (r4 _) (wp_ite (fun _ => wp_pure (cvl h2 hM)) fun q => ?_)) fun _ => wp_pure (cvl h2 hM)))
      have q := (and01 q).2
      have hi := hM.hi
      have dh := h2.r.dh
      have q : nw d.hi < nw (t + 61440) := q
      rw [nw_lt (by omega) (by omega)] at q
      obtain ⟨m', m1, h3⟩ := h2.cst K.hY (rn_clo K ht tk) hM.dx (nw (rd s2.mem (col x + 4)) + 64)
      refine wp_ev (r4 _) (wp_upd m1 ?_)
      obtain ⟨h3, hM⟩ := nxt K ht tk hM h3
      generalize ({ s2 with mem := m' } : St σ) = s3 at h3 hM ⊢
      obtain ⟨w, hw⟩ := row _ _ h3.inv c c27
      obtain ⟨b, d1, d2, d3, d4, d5⟩ := hw.dfn cv val hint (by rw [nm u1]; exact hc)
      obtain ⟨fl, -, f1, -⟩ := h3.inv.rdFl hC d3
      refine wp_ev hw.ix (wp_ev d1 (wp_ev f1 (wp_ite (fun _ => wp_pure (cvl h3 hM)) fun _ => ?_)))
      obtain ⟨_, _, _, _, g1', g2', -⟩ := hw.gen _ (by rw [nm u1]; exact hc)
      obtain ⟨-, _, ls, -, r2, -, l1, l2, -, eus⟩ := h3.inv.rdConst hC hM.dx
      refine wp_ev hw.ix (wp_ev g1' (wp_ev r2 (wp_seqS (wp_nx (rn_clo K ht tk) h3 (K.hS.im X _ _ _ ls _ K.hY h3.dec.inv (K.hφ.same h3.dec.ffi) g2' l1) ?_))))
      rintro _ s4 g4 h4 u4 ⟨i, rfl, i1, i2⟩
      obtain ⟨h4, hM⟩ := nxt K ht tk hM h4
      refine wp_pure ?_
      delta run_24
      refine wp_ite (fun q => wp_pure ?_) fun q => ?_
      · have q : nw i = 0 := q
        show wp (run_26 p.C [a0, nw c, a2, nw i, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s4
        rw [q]; exact cvl h4 hM
      have q : nw i ≠ 0 := q
      have i0 : i ≠ 0 := fun h => q (by rw [h]; rfl)
      obtain ⟨w', hw'⟩ := row _ _ h4.inv c c27
      obtain ⟨b', d1, d2, d3, d4, d5⟩ := hw'.dfn cv val hint (by rw [nm (u1.trans u4)]; exact hc)
      obtain ⟨v1, e1, e2⟩ := h4.inv.hw hC d3
      refine wp_ev hw'.ix (wp_ev d1 (wp_ev e1 (wp_ite (fun _ => wp_throw (K.hY.ex _ _ _ h4.inv (K.hφ.same h4.ffi))) fun q0 => ?_)))
      have q0 : NM.rng val = 0 := by
        have q1 : nw (NM.rng val) = 0 := e2.r.symm.trans (Classical.not_not.1 q0)
        exact (nw_iff (b := 0) (by have := NM.rng_le val; omega) (by decide)).1 q1
      have hv : inl (g4.A.inst i) (fun _ => default) 0 val 0 = val.instantiateLevelParams cv.levelParams us := by
        unfold inl; rw [ins_zero, i2, eus]; exact NM.Inst.mk'_inst val (by rw [← eus]; exact hu)
      have lvs := leaves_mkAppN_inv hM.ls
      have hP : Pst p E t d (nw i) b' sp 0 (fun _ => default) (g4.A.inst i) val as g4 :=
        ⟨hM.lo, ⟨hi.1, by omega⟩, d3, ⟨hi.1, by have := hM.fr.lo; exact ⟨this.1, by omega⟩, by omega, fun j h => absurd h (Nat.not_lt_zero _)⟩, .inr ⟨d2, i, i0, i1, rfl, rfl⟩, Nat.le_of_eq q0, hM.sh, hM.ar,
          by rw [hv]; refine .rdTrans hM.rd (rd_mkAppN ?_ as); rw [inl_const]; exact .delta hc hu,
          leaves_mkAppN (fun l hl => by unfold inl at hl; rw [ins_zero, lf_leaves d4] at hl; exact nomatch hl) lvs.2⟩
      refine lvl_push K ht tk h4 hP q fun s5 h5 hM5 => wp_pure (hQ _ _ _ _ _ ⟨g4, ⟨d.c, d.lo, d.hi + 8⟩, nw i, b', d.hi, sp, dl, 0, _, _, val, as, ?_, h5, hM5⟩)
      show _ :: _ :: _ :: (nw d.hi + 8) :: _ = _
      rw [show (nw d.hi + 8 : W) = nw (d.hi + 8) from nw_add _ 8]; rfl
    delta run_28
    exact wp_seqS (wp_ite (fun _ => wp_pure (go _)) fun _ => wp_pure (go _))
  delta run_30
  refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (unf hA hM (Up.refl _)))
  refine wp_callN hA.clk (fun _ => sc_isop_wp K.hY (rn_clo K ht tk) hA.dec hM.dx) fun o s1 _ h1 => ?_
  obtain ⟨h1, hM⟩ := nxt K ht tk hM h1
  refine wp_ite (fun _ => wp_pure (unf h1 hM (Up.refl _))) fun _ => ?_
  generalize hL : ([a0, nw c, a2, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] : List W) = L
  refine wp_ite (fun q => ?_) fun _ => wp_pure ?_ <;> subst hL
  rotate_left
  · exact unf h1 hM (Up.refl _)
  have sh := hM.sh
  have q : nw (t + 16384) - nw sp = nw 16 := q
  rw [nw_sub (by omega) (by omega), nw_iff (by omega) (by omega)] at q
  obtain ⟨a, b, rfl⟩ : ∃ a b, as = [a, b] := by
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · simp only [List.length_nil] at sh; omega
    · simp only [List.length_cons, List.length_nil] at sh; omega
    · exact ⟨a, b, rfl⟩
    · simp only [List.length_cons] at sh; omega
  fds K.ctx
  obtain ⟨l, L1, L2⟩ := hM.lv.lvc
  have hall := hM.all h1.r.env
  have hsb := hM.sb hE h1.r.env
  refine wp_popS (cA h1 (by show wp (Nm.l_sc_rb p.C (nw x) (nw top) (nw sp) (nw (t + 16384)) 0) _ _ _; rw [← sh.1]; exact sc_rb_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) h1.dec hM.dx hM.fr L1 hM.rn L2 (by omega) hM.ar) fun s2 g2 y h2 u2 hy => ?_)
  obtain ⟨h2, hM2⟩ := nxt K ht tk hM h2
  refine wp_popS (cO h2 (fun hc => (ih _ hc).nat _ _ _ (rn_cg K ht tk) _ _ _ _ h2.dc hy hsb.2.2) (fun s3 g3 h3 u3 => ?_) fun s3 g3 r Z h3 u3 z1 z2 z3 z4 z0 => ?_)
  · obtain ⟨h3, hM3⟩ := nxt K ht tk hM2 h3
    refine wp_popS (wp_seqS (wp_pos rfl (wp_pure ?_)))
    delta run_23
    have hy3 := u3.D _ _ hy
    rw [inl_const] at hy3 hsb
    obtain ⟨-, f, b', _, r1, r2, -, d1, d2, -⟩ := h3.inv.rdApp hC (F := .app (.const (g.A.name c) us) a) (X := b) hy3
    obtain ⟨-, _, a', _, -, r3, -, -, d3, -⟩ := h3.inv.rdApp hC d1
    fds K.ctx
    refine wp_ev r1 (wp_ev r3 (wp_ev r2 (wp_seqS (cAn h3 (fun hc => (ih _ hc).blk _ _ _ (rn_cg K ht tk) _ _ _ _ _ _ h3.dc d3 d2 (hsb.2.1 a (by simp)) (hsb.2.1 b (by simp))) fun w s4 g4 h4 u4 => ?_))))
    obtain ⟨h4, hM4⟩ := nxt K ht tk hM3 h4
    refine wp_pure ?_
    delta run_22
    refine wp_ite (fun _ => wp_pure (unf h4 hM4 (u2.trans (u3.trans u4)))) fun _ => wp_pure ?_
    exact hB _ _ _ _ _ ⟨g4, d, 0, y, top, t + 16384, dl, n, v, _, _, [], rfl, h4, hM4.whole tk.2.1 (u4.D _ _ (u3.D _ _ hy)) hall (fun _ h => h) .rdRefl⟩
  · obtain ⟨h3, hM3⟩ := nxt K ht tk hM2 h3
    refine wp_popS (wp_seqS (wp_neg z0 (wp_pure ?_)))
    exact hB _ _ _ _ _ ⟨g3, d, 0, r, top, t + 16384, dl, n, v, _, Z, [], rfl, h3, hM3.whole tk.2.1 z1 z4 z3 z2⟩
end

end ConPanqueque.Lift.Sh
