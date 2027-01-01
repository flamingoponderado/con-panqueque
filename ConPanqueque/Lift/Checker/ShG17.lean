import ConPanqueque.Lift.Checker.ShG16

/-!
# the head machine: applications, variables, fields

One round of the loop of `sc_run`, by what stands at the head: an application (`case_app`: its arguments wait), a variable of the environment (`case_bvar`), a field of
a structure (`case_proj`).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T t : Nat} {d d' : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs}

/-- The cells of a frame stay. -/
theorem Frm.tr {t : Nat} (h : Frm d t n v) (hlo : d'.lo = d.lo) (hh : ∀ c E, d.c c = some E → c < d.hi) (hc : ∀ k, d.lo ≤ k → k < d.hi → d'.c k = d.c k) : Frm d' t n v :=
  ⟨h.al, by rw [hlo]; exact h.lo, h.hi, fun j hj => by
    have a := h.at_ j hj
    have := h.lo
    rw [hc _ (by omega) (hh _ _ a)]; exact a⟩

theorem LvS.tr {A : Atoms} (h : LvS m A d top x lw I) (hhi : d.hi ≤ d'.hi) (ht : d.lo ≤ top) (hT : ssp m' = ssp m ∨ d.hi ≤ ssp m') (hc : ∀ k, d.lo ≤ k → k < d.hi → d'.c k = d.c k ∧ (d.c k = none → m' (nw k) = m (nw k))) : LvS m' A d' top x lw I :=
  h.imp id fun ⟨h1, i, h2, h3, h4, h5, ⟨h6, h8, h9⟩, h7⟩ => by
    obtain ⟨c1, c2⟩ := hc top ht h8
    exact ⟨h1, i, h2, h3, h4, by rw [c2 h6]; exact h5, ⟨by rw [c1]; exact h6, by omega, by omega⟩, h7⟩

/-- The head of the state is replaced by what it reduces to. -/
theorem Mst.repl (h : Mst p E t d lw x top sp n v I Y as m g) {x' : Nat} {F : Expr} (hx : g.D x' = some F) (h0 : NM.rng F = 0) (hl : LeavesSub F E) (hd : Der p.env (.rd (inl I v n Y 0) F)) : Mst p E t d 0 x' top sp n v NM.Inst.id F as m g := by
  have e : inl NM.Inst.id v n F 0 = F := by rw [inl_id]; exact ins_self (bounded_of_rng (by decide) (Nat.le_of_eq h0))
  exact { h with dx := hx, lv := .inl ⟨rfl, rfl⟩, rn := by rw [h0]; exact Nat.zero_le _, rd := by rw [e]; exact .rdTrans h.rd (rd_mkAppN hd as), ls := by rw [e]; exact leaves_mkAppN hl (leaves_mkAppN_inv h.ls).2 }

/-- All ends of a round: the loop goes on, or stops. -/
def RQ (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (t : Nat) (E : Expr) (e want : W) : SR → St σ → Prop := Rq (Run p φ N m0 g0 t E e want) (fun _ _ => False) (Run p φ N m0 g0 t E e want) (Run p φ N m0 g0 t E e want)

variable (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ht tk

theorem rn_cle : ClE d (Rn m0 g0 (t + 65536) d mc gc) := Rn.cle ⟨by omega, by omega, tk.2.2⟩
theorem rn_clo : Clo (Rn m0 g0 (t + 65536) d mc gc) := (Rn.clp (by omega) tk.2.2).cla.clo
theorem rn_cg : Cg (Rn m0 g0 (t + 65536) d mc gc) g0.op (t + 65536) := Rn.cg (by omega) ⟨by omega, by omega, tk.2.2⟩

/-- The state after a step that the relation allows. -/
theorem nxt {s s' : St σ} (h : Mst p E t d lw x top sp n v I Y as s.mem g) (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s' g') : At p (Rn m0 g0 (t + 65536) d s'.mem g') φ N s' g' ∧ Mst p E t d lw x top sp n v I Y as s'.mem g' :=
  ⟨hA.sf, h.step hA.r⟩

/-- What `sc_en` does, written out in the loop (only levels at a closed term need the call). -/
noncomputable def enB (C : Ctx) (h y ev top lv : W) (L : W → List W) : PM σ SR :=
  if 65536 ≤ h then
    if h &&& 255 = 1 then PM.ev (fun s => ld32 C s.mem (y)) fun a => PM.ev (fun s => ld64 C s.mem (top - (a + 1) <<< (3 : Nat))) fun w => if w >>> (32 : Nat) = 0 then PM.pure (.norm (L w)) else PM.pure (.norm (L (y ||| ev)))
    else PM.pure (.norm (L (y ||| ev)))
  else if h &&& 256 = 0 then PM.pure (.norm (L y)) else if lv = 0 then PM.pure (.norm (L y)) else (Nm.l_sc_en C y top lv).call (fun w => PM.pure (.norm (L w))) PM.throw

omit ht tk in
theorem enB_wp {R : (W → W) → Gs → Prop} (hR : Clu R) (hE : ∀ m g, R m g → CEnv m g.D g.A d) {s : St σ} {g : Gs} (hA : At p R φ N s g) {x t l n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} (hx : g.D x = some Y)
    (hF : Frm d t n v) (hL : Lvc s.mem g.A d t x l I) (hr : NM.rng Y ≤ n) {lw h ev : W} (hev : ev = (nw t - 143881404416) >>> (3 : Nat) <<< (32 : Nat) ||| (if lw ≠ 0 then 1 else 0 : W) <<< (63 : Nat)) (hl : (l = 0 ∧ lw = 0) ∨ (l = 1 ∧ lw = s.mem (nw t))) (hw : Hw x Y h) {L : W → List W} {Q : SR → St σ → Prop}
    (hQ : ∀ w s', Ens p R φ N d g (inl I v n Y 0) w s' → Q (.norm (L w)) s') :
    wp (enB p.C h (nw x) ev (nw t) lw L) Q X s := by
  have hC := K.hY.dm
  have x32 := hA.inv.rows.lt32 hx
  have f1 := hF.lo; have f2 := hF.hi
  have l2 : l < 2 := by rcases hL with h | h <;> omega
  have hb := NM.rng_le Y
  have ok3 := (K.hS.ok _ _ hA.inv).2.2.2
  have lw0 : lw = 0 ↔ l = 0 := by
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · rcases hL with ⟨h3, -⟩ | ⟨-, -, i, i0, i1, i2, -⟩
      · omega
      · rw [h2, i2]; exact ⟨fun c => absurd c (nw_ne0 (by omega) i0), fun c => by omega⟩
  have e0 : (if lw ≠ 0 then 1 else 0 : W) = nw l := by
    by_cases c : l = 0
    · rw [ite_eq_right (not_not_intro (lw0.2 c)), c]; rfl
    · rw [ite_eq_left (mt lw0.1 c), show l = 1 by omega]; rfl
  have kr : (65536 : W) ≤ h ↔ 1 ≤ NM.rng Y := by have q := hw.k 0 (by decide); unfold kk at q; exact q
  unfold enB
  refine wp_ite (fun c => ?_) fun c => ?_
  · have r0 : NM.rng Y ≠ 0 := by have := kr.1 c; omega
    have fin : Ens p R φ N d g (inl I v n Y 0) (nw x ||| ev) s := by
      rw [hev, e0, ← BitVec.or_assoc, clo_or x32 f2.1 l2 hF.al (by omega)]
      exact ⟨g, hA, Up.refl _, .inr ⟨x, t, l, n, v, I, Y, rfl, hx, hF, hL, hr, fun _ => r0, rfl⟩⟩
    refine wp_ite (fun c1 => ?_) fun _ => wp_pure (hQ _ _ fin)
    obtain ⟨i, rfl⟩ := hw.t.1 c1
    obtain ⟨-, -, q1⟩ := hA.inv.rdBvar hC hx
    have hin : i < n := bv_lt hr f2.2
    obtain ⟨q2, q3, q4, q5⟩ := (hE _ _ hA.r).look hC hF hin
    refine wp_ev q1 (wp_ev (by rw [q2]; exact q3) (wp_ite (fun c2 => wp_pure (hQ _ _ ?_)) fun _ => wp_pure (hQ _ _ fin)))
    obtain ⟨r, e1, e2⟩ := q5.node (fun h => hA.inv.rows.lt32 h) c2
    exact ⟨g, hA, Up.refl _, .inl ⟨r, e1, by show g.D r = some (ins v n (.bvar i) 0); rw [ins_bvar (Nat.zero_le _) (by omega)]; exact e2⟩⟩
  · have r0 : NM.rng Y = 0 := by have := mt kr.2 c; omega
    have node : lf I Y = Y → Ens p R φ N d g (inl I v n Y 0) (nw x) s := fun h => ⟨g, hA, Up.refl _, .inl ⟨x, rfl, by rw [inl_out (bounded_of_rng (by decide) (by omega)), h]; exact hx⟩⟩
    refine wp_ite (fun c1 => wp_pure (hQ _ _ (node ?_))) fun _ => wp_ite (fun c1 => wp_pure (hQ _ _ (node ?_))) fun _ => ?_
    · rcases hL with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]; exact lf_id _
      · exact lf_none (hw.l h c1)
    · rcases hL with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; exact lf_id _
      · have := lw0.1 c1; omega
    · refine wp_callN hA.clk (fun _ => sc_en_wp K.ctx K.hY K.hS hR K.hφ hE hA.dec hx hF hL hr hl) ?_
      rintro w s2 - h
      exact wp_pure (hQ _ _ h)

omit K ht tk in
/-- The first tests, backwards: what stands behind them. -/
theorem skip4' {C : Ctx} {tg : Nat} {L : List W} {s : St σ} {Q : SR → St σ → Prop} (hr : ld8 C s.mem (L.getD 1 0 + 12) = some (nw tg)) (h4 : ¬ nw tg = 4) (h : wp (run_68 C L) Q X s) : wp (run_67 C (nw tg :: L)) (popQ List.tail Q) X s := by
  delta run_68 at h
  unfold wp at h ⊢
  have e : ∀ m : PM σ SR, PM.seqS (if nw tg = 4 then m else PM.pure (SR.norm (nw tg :: L))) (run_67 C) s = run_67 C (nw tg :: L) s := fun m => by rw [ite_eq_right h4]; rfl
  simp only [PM.ev, hr, PM.popS] at h
  rw [e] at h
  rcases hm : run_67 C (nw tg :: L) s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h <;> exact h

/-- **An application**: its arguments are put on the stack, and the round goes on with the head. -/
theorem case_app {s : St σ} {F A : Expr} {e dl want : W} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I (.app F A) as s.mem g)
    (rest : ∀ {s : St σ} {g : Gs} {d : Den} {x sp : Nat} {Y : Expr} {as : List Expr}, At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g → Mst p E t d lw x top sp n v I Y as s.mem g → (∀ F A, Y ≠ .app F A) →
      wp (run_68 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (RQ p φ N m0 g0 t E e want) X s) :
    wp (run_68 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (RQ p φ N m0 g0 t E e want) X s := by
  have hC := K.hY.dm
  obtain ⟨ev, hev⟩ : ∃ ev : W, ev = (nw top - 143881404416) >>> (3 : Nat) <<< (32 : Nat) ||| (if lw ≠ 0 then 1 else 0 : W) <<< (63 : Nat) := ⟨_, rfl⟩
  delta run_68
  refine wp_ev (hA.inv.rdApp hC hM.dx).1 (wp_popS (wp_seqS (wp_pos rfl (wp_popS (wp_while (fun vs s' => ∃ g d x sp Y as tg,
    vs = [ev, nw tg, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧
      ld8 p.C s'.mem (nw x + 12) = some (nw tg) ∧ At p (Rn m0 g0 (t + 65536) d s'.mem g) φ N s' g ∧ Mst p E t d lw x top sp n v I Y as s'.mem g) ?_ ⟨g, d, x, sp, _, as, 4, by rw [hev]; rfl, (hA.inv.rdApp hC hM.dx).1, hA, hM⟩)))))
  clear hM hA
  rintro _ s1 ⟨g, d, x, sp, Y, as, tg, rfl, r1, hA, hM⟩
  obtain ⟨tg', _, _, _, rr, t1, -, -, -, r1', -⟩ := hA.inv.dec hC hM.dx
  obtain e1 : nw tg' = nw tg := Option.some.inj (r1'.symm.trans r1)
  refine ⟨if nw tg = 4 then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have n4 : ¬ nw tg = 4 := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    refine skip4' r1 n4 (rest hA hM fun F A c => n4 ?_)
    subst c
    exact Option.some.inj (r1.symm.trans (hA.inv.rdApp hC hM.dx).1)
  have q : nw tg = 4 := Classical.byContradiction fun c => q (ite_eq_right c)
  obtain rfl := (tgt t1 (by decide)).1 (e1.trans q)
  obtain ⟨F, A, rfl⟩ : ∃ F A, Y = .app F A := by cases rr; exact ⟨_, _, rfl⟩
  clear rr r1 r1'
  have hA := hA.dec.sf
  have hM : Mst p E t d lw x top sp n v I (.app F A) as s1.dec.mem g := hM
  revert hA hM; generalize s1.dec = s; intro hA hM
  obtain ⟨-, a, b, _, -, r2, -, d1, d2, -, l1, l2⟩ := hA.inv.rdApp hC hM.dx
  have sh := hM.sh
  have lo := hM.lo
  delta run_2
  fds K.ctx
  refine wp_ite (fun _ => wp_throw (K.hY.ex _ _ _ hA.inv (K.hφ.same hA.ffi))) fun q => wp_ev r2 ?_
  have q : ¬ nw sp = nw t := q
  rw [nw_iff (by omega) (by omega)] at q
  obtain ⟨l, L1, L2⟩ := hM.lv.lvc
  have rn := hM.rn
  have rY : NM.rng (.app F A) = max (NM.rng F) (NM.rng A) := rfl
  rw [rY] at rn
  obtain ⟨hw, w1, w2⟩ := hA.inv.hw hC d2
  refine wp_ev w1 (wp_popS (wp_seqS (enB_wp K ((Rn.clp (by omega) tk.2.2).clu (Rn.tp ⟨by omega, by omega, tk.2.2⟩)) (fun _ _ h => h.env) hA d2 hM.fr (by rcases L1 with h | ⟨h1, h2, h3⟩; exact .inl h; exact .inr ⟨h1, by omega, h3⟩) (by omega) hev L2 w2
    (L := fun w => hw :: nw b :: w :: nw x :: [ev, nw tg, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp - 8, nw (t + 16384), nw t, nw t, e, dl, want]) ?_)))
  clear w1 w2
  rintro w s2 ⟨g2, h2, u2, e2⟩
  delta run_1
  have hM2 := hM.step h2.r
  have h2 := h2.sf
  have r := h2.r
  have rA : NM.rng (inl I v n A 0) = 0 := by
    have := hM.fr.hi
    exact Nat.le_zero.1 (rng_ins (hM.val hA.r.env) (by rw [rng_lf]; omega) (by rw [rng_lf]; omega)).2
  refine cell_st K (d' := ⟨fun j => if j = sp - 8 then some (inl I v n A 0) else d.c j, d.lo, d.hi⟩) (by omega) tk.2.2 h2 (k := sp - 8) (by omega) (by omega) (by omega) rfl ⟨Nat.le_refl _, r.dh.2.2⟩ (fun j hj => ite_eq_right hj) (.inl (by omega))
    (fun E' hE' => ?_) (show nw sp - 8 = _ from nw_sub (b := 8) (by omega) (by omega)) fun s3 h3 w1 w2 tr => ?_
  · obtain rfl : inl I v n A 0 = E' := by rw [show (⟨fun j => if j = sp - 8 then some (inl I v n A 0) else d.c j, d.lo, d.hi⟩ : Den).c (sp - 8) = some (inl I v n A 0) from ite_eq_left rfl] at hE'; exact Option.some.inj hE'
    have := r.dh
    exact ⟨by show sp - 8 < d.hi; omega, rA, e2⟩
  obtain ⟨-, a', b', _, k1, -, -, k2, -⟩ := h3.inv.rdApp hC hM2.dx
  obtain ⟨tg', -, -, -, -, -, -, -, -, r3, -⟩ := h3.inv.dec hC k2
  have hcc : ∀ k, d.lo ≤ k → k < d.hi → (if k = sp - 8 then some (inl I v n A 0) else d.c k) = d.c k ∧ (d.c k = none → s3.mem (nw k) = s2.mem (nw k)) := fun k k1 k2 => by
    have := r.dh
    exact ⟨ite_eq_right (by omega), fun _ => w2 k (by omega) (by omega)⟩
  refine wp_ev k1 (wp_ev r3 (wp_pure ⟨g2, ⟨fun j => if j = sp - 8 then some (inl I v n A 0) else d.c j, d.lo, d.hi⟩, a', sp - 8, F, inl I v n A 0 :: as, tg', ?_, r3, h3, ?_⟩))
  · show _ :: _ :: _ :: _ :: _ :: _ :: _ :: (nw sp - 8) :: _ = _
    rw [show (nw sp - 8 : W) = nw (sp - 8) from nw_sub (b := 8) (by omega) (by omega)]
  · have a'x : a' < x := by
      obtain ⟨-, a2, _, _, m1, -, -, -, -, -, m2, -⟩ := h3.inv.rdApp hC hM2.dx
      have := h3.inv.rows.lt32 k2
      have := h3.inv.rows.lt32 hM2.dx
      rw [(nw_iff (by omega) (by omega)).1 (Option.some.inj (k1.symm.trans m1))]; exact m2
    have tp := hM.fr.lo
    exact { lo := lo, hi := hM.hi, dx := k2, fr := hM.fr.tr rfl (fun c E h => (r.dk c E h).2.2) fun k a b => (hcc k a b).1, tp := hM.tp, lv := (hM2.lv.child a'x).tr (Nat.le_refl _) (by omega) (.inr (by rw [h3.r.bs.top]; exact h3.r.dh.2.2)) hcc, rn := by omega, sh := ⟨by rw [List.length_cons]; omega, by omega⟩,
            ar := fun j hj => by
              cases j with
              | zero => exact ite_eq_left rfl
              | succ j =>
                show (if sp - 8 + 8 * (j + 1) = sp - 8 then some (inl I v n A 0) else d.c (sp - 8 + 8 * (j + 1))) = _
                rw [ite_eq_right (by omega), show sp - 8 + 8 * (j + 1) = sp + 8 * j by omega]
                exact hM.ar j (by rw [List.length_cons] at hj; omega)
            rd := hM.rd, ls := hM.ls }

omit K ht tk in
/-- The first tests. -/
theorem skip4 {C : Ctx} {tg : Nat} {L : List W} {s : St σ} {Q : SR → St σ → Prop} (hr : ld8 C s.mem (L.getD 1 0 + 12) = some (nw tg)) (h4 : ¬ nw tg = 4) (h : wp (run_67 C (nw tg :: L)) (popQ List.tail Q) X s) : wp (run_68 C L) Q X s := by
  delta run_68
  exact wp_ev hr (wp_popS (wp_seqS (wp_neg h4 (wp_pure h))))

theorem case_bvar {s : St σ} {i : Nat} {e dl want : W} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I (.bvar i) as s.mem g) :
    wp (run_68 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (RQ p φ N m0 g0 t E e want) X s := by
  have hC := K.hY.dm
  obtain ⟨r1, -, r2⟩ := hA.inv.rdBvar hC hM.dx
  refine skip4 r1 (by decide) ?_
  delta run_67
  have hi := bv_lt hM.rn hM.fr.hi.2
  obtain ⟨c1, c2, c3, c4⟩ := hA.r.env.look hC hM.fr hi
  refine wp_seqS (wp_pos rfl (wp_ev r2 (wp_ev (a := s.mem (nw (top - 8 * (i + 1)))) (by show ld64 _ _ (nw top - (nw i + 1) <<< (3 : Nat)) = _; rw [c1]; exact c2) (wp_popS (wp_seqS ?_)))))
  generalize s.mem (nw (top - 8 * (i + 1))) = w at c4
  have ev : inl I v n (.bvar i) 0 = v i := by
    show (if i < 0 then Expr.bvar i else if i - 0 < n then v (i - 0) else .bvar (i - n)) = _
    rw [ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero, ite_eq_left hi]
  have lo := hM.lo
  have hhi := hM.hi
  rcases c4 with ⟨nm', rfl, d1⟩ | ⟨x', t', l, n', v', I', Y', rfl, d1, f1, l1, r3, r4, e5⟩
  · have x32 := hA.inv.rows.lt32 d1
    refine wp_ite (fun _ => wp_pure ?_) fun q => absurd (node_hi x32) q
    delta run_3
    refine wp_pure ⟨g, d, 0, nm', top, sp, dl, n, v, NM.Inst.id, v i, as, ?_, hA, hM.repl d1 c3 (by rw [← ev]; exact (hM.hd hA.r.env).2) (by rw [ev]; exact .rdRefl)⟩
    show (0 : W) :: (nw nm' &&& 4294967295) :: _ = _
    rw [show (4294967295 : W) = nw (2 ^ 32 - 1) from rfl, nw_and (by omega), Nat.mod_eq_of_lt x32]
  · have x32 := hA.inv.rows.lt32 d1
    have f2 := f1.lo; have f3 := f1.hi; have f4 := f1.al
    have l2 : l < 2 := by rcases l1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have tp : t' ≤ d.hi := by
      by_cases c : n' = 0
      · rcases l1 with ⟨rfl, -⟩ | ⟨-, -, _, -, -, -, h, -⟩
        · exact absurd (by omega) (r4 rfl)
        · omega
      · have := (hA.r.dk _ _ (f1.at_ 0 (by omega))).2.2
        omega
    have rd' : Der p.env (.rd E (Expr.mkAppN (inl I' v' n' Y' 0) as)) := by rw [← e5, ← ev]; exact hM.rd
    have ls' : LeavesSub (Expr.mkAppN (inl I' v' n' Y' 0) as) E := by rw [← e5, ← ev]; exact hM.ls
    refine wp_ite (fun q => absurd q (clo_ne x32 f3.1 l2 f4 (by omega))) fun _ => ?_
    have e1 := clo_lo (x := x') (t := t') (l := l) x32 f3.1 l2
    have e2 := clo_top (x := x') (t := t') (l := l) x32 f3.1 l2 f4 (by omega)
    refine wp_ite (fun q => wp_pure ?_) fun q => ?_
    · rw [clo_lv x32 f3.1 l2] at q
      obtain rfl : l = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 q
      obtain ⟨-, rfl⟩ : 0 = 0 ∧ I' = NM.Inst.id := by rcases l1 with h | ⟨h, -⟩; exact h; exact nomatch h
      delta run_3
      refine wp_pure ⟨g, d, 0, x', t', sp, dl, n', v', _, Y', as, ?_, hA, { hM with dx := d1, fr := f1, tp := tp, lv := .inl ⟨rfl, rfl⟩, rn := r3, rd := rd', ls := ls' }⟩
      show (0 : W) :: (clo x' t' 0 &&& 4294967295) :: _ :: _ :: (143881404416 + (clo x' t' 0 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat)) :: _ = _
      rw [e1, e2]
    · rw [clo_lv x32 f3.1 l2] at q
      obtain ⟨rfl, h1, j, h2, h3, h4, h5, h6⟩ : l = 1 ∧ x' < N1 ∧ ∃ i, i ≠ 0 ∧ i < g.A.nin ∧ s.mem (nw t') = nw i ∧ (d.c t' = none ∧ t' < d.hi ∧ t' < ssp s.mem) ∧ I' = g.A.inst i := by
        rcases l1 with ⟨rfl, -⟩ | h
        · exact absurd rfl q
        · exact h
      refine wp_ev (a := nw j) (by show ld64 _ _ (143881404416 + (clo x' t' 1 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat)) = _; rw [e2, ld64_nw hC f4 (by omega) (by omega), h4]) (wp_pure ?_)
      delta run_3
      refine wp_pure ⟨g, d, nw j, x', t', sp, dl, n', v', _, Y', as, ?_, hA, { hM with dx := d1, fr := f1, tp := tp, lv := .inr ⟨h1, j, h2, h3, rfl, h4, h5, h6⟩, rn := r3, rd := rd', ls := ls' }⟩
      show nw j :: (clo x' t' 1 &&& 4294967295) :: _ :: _ :: (143881404416 + (clo x' t' 1 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat)) :: _ = _
      rw [e1, e2]

include ih hE
theorem case_proj {s : St σ} {S : Name} {i : Nat} {U : Expr} {e dl want : W} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I (.proj S i U) as s.mem g) :
    wp (run_68 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (RQ p φ N m0 g0 t E e want) X s := by
  have hC := K.hY.dm
  refine skip4 (hA.inv.rdProj hC hM.dx).1 (by decide) ?_
  delta run_67
  sk (show ¬ nw 12 = 1 by decide)
  delta run_66
  refine wp_pos (show BitVec.toNat (nw 12) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 12) &&& 160 = 0 by decide) (wp_pure ?_)))
  delta run_65
  refine wp_seqS (wp_pos rfl (wp_seqS (cTick K (rn_clo K ht tk) hA fun _ s1 h1 => wp_pure ?_)))
  obtain ⟨h1, hM⟩ := nxt K ht tk hM h1
  clear hA
  obtain ⟨-, i32, -, b, -, r2, -, -, -, d2, bx⟩ := h1.inv.rdProj hC hM.dx
  delta run_20
  fds K.ctx
  refine wp_ev r2 ?_
  obtain ⟨l, L1, L2⟩ := hM.lv.lvc
  have rY : NM.rng (.proj S i U) = NM.rng U := rfl
  have rn := hM.rn
  rw [rY] at rn
  refine wp_callN h1.clk (fun _ => sc_en_wp K.ctx K.hY K.hS ((Rn.clp (by omega) tk.2.2).clu (Rn.tp ⟨by omega, by omega, tk.2.2⟩)) K.hφ (fun _ _ h => h.env) h1.dec d2 hM.fr (by rcases L1 with h | ⟨h1, h2, h3⟩; exact .inl h; exact .inr ⟨h1, by omega, h3⟩) rn L2) ?_
  rintro en s2 - ⟨g2, h2, u2, e2⟩
  have hd := hM.hd h1.r.env
  have hdE := hM.sb hE h1.r.env
  have ev : inl I v n (.proj S i U) 0 = .proj S i (inl I v n U 0) := rfl
  rw [ev] at hd hdE
  have hV : Sb g0.op (inl I v n U 0) := hE.sub hd.1 fun l q => hd.2 l (by rw [Expr.fvarLeaves]; exact q)
  have hVl : LeavesSub (inl I v n U 0) E := fun l q => hd.2 l (by rw [Expr.fvarLeaves]; exact q)
  generalize inl I v n U 0 = V at ev e2 hd hdE hV hVl
  obtain ⟨h2, hM⟩ := nxt K ht tk hM h2
  refine wp_popS (cA h2 (sc_fo_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) h2.dec e2) fun s3 g3 u h3 u3 hu => ?_)
  obtain ⟨h3, hM⟩ := nxt K ht tk hM h3
  refine wp_popS (cFc h3 (fun hc => (ih _ hc).core _ _ _ (rn_cg K ht tk) _ _ _ _ h3.dc hu hV) fun s4 g4 c C h4 u4 c1 c2 c3 c4 => ?_)
  obtain ⟨h4, hM⟩ := nxt K ht tk hM h4
  have hu := u4.D _ _ hu
  -- the two ends
  have fin1 : ∀ {s5 : St σ} {g5 : Gs} {r : Nat} {Z : Expr} (w2 w1 w0 : W), At p (Rn m0 g0 (t + 65536) d s5.mem g5) φ N s5 g5 → Mst p E t d lw x top sp n v I (.proj S i U) as s5.mem g5 → g5.D r = some Z → Der p.env (.rd (.proj S i V) Z) → LeavesSub Z V → NM.rng Z = 0 → nw r ≠ 0 →
      wp (run_19 p.C [nw r, w2, w1, w0, nw 12, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want])
        (popQ List.tail (popQ List.tail (popQ List.tail (popQ List.tail (seqQ (run_64 p.C) (popQ List.tail (RQ p φ N m0 g0 t E e want)) X))))) X s5 := by
    intro s5 g5 r Z w2 w1 w0 h5 hM5 hr z1 z2 z3 h0
    delta run_19
    sk (show ¬ _ from h0)
    delta run_18
    exact wp_pure ⟨g5, d, 0, r, top, sp, dl, n, v, _, Z, as, rfl, h5, hM5.repl hr z3 (fun l q => hVl l (z2 l q)) (by rw [ev]; exact z1)⟩
  have fin0 : ∀ {s5 : St σ} {g5 : Gs} (w2 w0 : W), At p (Rn m0 g0 (t + 65536) d s5.mem g5) φ N s5 g5 → Mst p E t d lw x top sp n v I (.proj S i U) as s5.mem g5 → g5.D u = some V →
      wp (run_19 p.C [0, w2, nw u, w0, nw 12, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want])
        (popQ List.tail (popQ List.tail (popQ List.tail (popQ List.tail (seqQ (run_64 p.C) (popQ List.tail (RQ p φ N m0 g0 t E e want)) X))))) X s5 := by
    intro s5 g5 w2 w0 h5 hM5 hu
    delta run_19
    obtain ⟨-, i32, a, b, r1, -, r3, a27, rfl, -, -⟩ := h5.inv.rdProj hC hM5.dx
    refine wp_seqS (wp_pos rfl (wp_ev r1 (wp_ev r3 (wp_seqS (wp_mk (rn_clo K ht tk) h5 (mkProj_wp K.hY K.hS h5.dec.inv (K.hφ.same h5.dec.ffi) a27 i32 hu) ?_)))))
    rintro _ s6 ⟨g6, r, rfl, hr, h6, u6⟩
    obtain ⟨h6, hM6⟩ := nxt K ht tk hM5 h6
    refine wp_pure ?_
    delta run_17
    exact wp_pure ⟨g6, d, 0, r, top, sp, dl, n, v, _, _, as, rfl, h6, hM6.repl hr hd.1 hd.2 (by rw [ev]; exact .rdRefl)⟩
  obtain ⟨-, -, a, _, r1, -, r3, a27, hS, -, -⟩ := h4.inv.rdProj hC hM.dx
  refine wp_ev r1 (wp_ev r3 (wp_popS (cO h4 (fun _ => sc_projf_wp K.hY K.hT h4.dc a27 i32 c1 c4) (fun s5 g5 h5 u5 => ?_) fun s5 g5 r Z h5 u5 z1 z2 z3 z4 z0 => ?_)))
  · obtain ⟨h5, hM5⟩ := nxt K ht tk hM h5
    have hu := u5.D _ _ hu
    refine wp_popS (wp_seqS (wp_pos rfl (wp_ite (fun _ => ?_) fun _ => wp_pure (fin0 _ _ h5 hM5 hu))))
    obtain ⟨-, -, a, _, r1, -, r3, a27, hS, -, -⟩ := h5.inv.rdProj hC hM5.dx
    refine wp_ev r1 (wp_ev r3 (cO h5 (fun hc => (ih _ hc).fld _ _ _ (rn_cg K ht tk) _ _ _ _ _ _ h5.dc hu hV a27 i32) (fun s6 g6 h6 u6 => ?_) fun s6 g6 r Z h6 u6 z1 z2 z3 z4 z0 => ?_))
    · obtain ⟨h6, hM6⟩ := nxt K ht tk hM5 h6
      exact wp_pure (fin0 _ _ h6 hM6 (u6.D _ _ hu))
    · obtain ⟨h6, hM6⟩ := nxt K ht tk hM5 h6
      exact wp_pure (fin1 _ _ _ h6 hM6 z1 (by rw [hS]; exact z2) z3 z4 z0)
  · obtain ⟨h5, hM5⟩ := nxt K ht tk hM h5
    exact wp_popS (wp_seqS (wp_neg z0 (wp_pure (fin1 _ _ _ h5 hM5 z1 (.rdTrans (.rdArg c2) (by rw [hS]; exact z2)) (LeavesSub.trans' z3 c3) z4 z0))))
end

end ConPanqueque.Lift.Sh
