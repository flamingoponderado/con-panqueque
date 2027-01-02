import ConPanqueque.Lift.Checker.ShG6

/-!
# is a term certainly no proof?

**`sc_np_wp`**: the program looks at the type of the constant at the head, and keeps what it finds beside the constant.  The answer claims nothing: the
caller only leaves out a search for a proof when it is 1.  So all there is to show is that every cell may be read.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

theorem Fd_li_never {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [a0] = Nm.l_lv_never_zero C a0 := by unfold Fd; rw [Nm.F_lv_never_zero h]; rfl

noncomputable def nzP (C : Ctx) (a0 : W) : PM σ W :=
  PM.ev (fun s => ld8 C s.mem (86973087744 + a0 <<< (4 : Nat) + 8)) fun v =>
    if v = 1 then PM.pure 1
    else
      ((Nm.l_lv_never_zero C a0).call
          (fun w => PM.pure (SR.retv w)) PM.throw).retS

/-- The family at the head of what a type gives. -/
noncomputable def np1H (C : Ctx) (x : List W) : PM σ SR :=
  (Nm.l_sc_hd C (x.getD 2 0)).call
    (fun w =>
      PM.ev (fun s => ld8 C s.mem (w + 12)) fun v =>
        if v ≠ 3 then PM.pure (SR.retv 0)
        else
          PM.ev (fun x => ld32 C x.mem (w)) fun v =>
            PM.popS (fun vs => vs.tail.tail)
              ((Nm.l_sc_nargs C (x.getD 2 0)).call
                (fun w =>
                  PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v_1 =>
                    PM.ev (fun s => ld8 C s.mem (94489280512 + v_1 <<< (7 : Nat))) fun v_2 =>
                      if v_2 = 0 then PM.pure (SR.retv 0)
                      else
                        PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v_3 =>
                          PM.ev (fun s => ld32 C s.mem (94489280512 + v_3 <<< (7 : Nat) + 20)) fun v_4 =>
                            if v_4 ≠ w then PM.pure (SR.retv 0)
                            else
                              PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v_5 =>
                                PM.ev (fun s => ld32 C s.mem (94489280512 + v_5 <<< (7 : Nat) + 24))
                                  fun v_6 =>
                                  if v_6 = 4294967295 then PM.pure (SR.retv 0)
                                  else
                                    PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v =>
                                      PM.ev (fun s => ld32 C s.mem (94489280512 + v <<< (7 : Nat) + 24))
                                        fun v =>
                                        PM.popS List.tail
                                          ((Nm.l_sc_nz C v).call
                                            (fun w => PM.pure (SR.retv w)) PM.throw))
                PM.throw))
    PM.throw

/-- A variable at its place. -/
noncomputable def np1V (C : Ctx) (v : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun y =>
    if x.getD 0 0 ≤ x.getD 0 0 - 1 - y then PM.pure (SR.retv 0)
    else
      PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 2 0 <<< (2 : Nat))) fun v_1 =>
        PM.ev (fun s => ld32 C s.mem (94489280512 + v_1 <<< (7 : Nat) + 4)) fun v_2 =>
          PM.popS List.tail
            ((PM.while (fun x1 x2 => some (x1.getD 0 0))
                  (fun x =>
                    PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + 4)) fun v =>
                      PM.pure (SR.norm ((x.set 3 v).set 0 (x.getD 0 0 - 1))))
                  ((x.getD 0 0 - 1 - y) :: v :: x.set 1 v_2)).seqS
              fun x =>
              PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0)) fun v =>
                PM.ev (fun s => ld8 C s.mem ((x.set 3 v).getD 3 0 + 12)) fun v_3 =>
                  if v_3 = 2 then
                    PM.ev (fun s => ld32 C s.mem ((x.set 3 v).getD 3 0)) fun y =>
                      (Nm.l_sc_nz C y).call
                        (fun w => PM.pure (SR.retv w)) PM.throw
                  else PM.pure (SR.retv 0))

noncomputable def np1P (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + a0 <<< (2 : Nat))) fun v =>
    PM.ev (fun s => ld8 C s.mem (94489280512 + v <<< (7 : Nat))) fun v_1 =>
      if v_1 = 0 then PM.pure 0
      else
        PM.ev (fun s => ld32 C s.mem (98784247808 + a0 <<< (2 : Nat))) fun v =>
          PM.ev (fun s => ld32 C s.mem (94489280512 + v <<< (7 : Nat) + 4)) fun v =>
            ((PM.while (fun x1 x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0))
                    (fun x =>
                      PM.ev (fun s => ld8 C s.mem (x.getD 1 0 + 12)) fun v =>
                        if v ≠ 6 then PM.pure (SR.retv 0)
                        else
                          PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 4)) fun v =>
                            PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1))))
                    [0, v, a0, a1]).seqS
                fun x =>
                (PM.while
                      (fun x1 x2 => (ld8 C x2.mem (x1.getD 1 0 + 12)).bind fun x => some (if x = 6 then 1 else 0))
                      (fun x =>
                        PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 4)) fun v =>
                          PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1))))
                      x).seqS
                  fun x =>
                  PM.ev (fun x_1 => ld8 C x_1.mem (x.getD 1 0 + 12)) fun v =>
                    if v = 2 then PM.pure (SR.retv 1)
                    else
                      PM.popS List.tail
                        ((if v = 1 then
                              np1V C v x
                                              else PM.pure (SR.norm (v :: x))).seqS
                          fun x =>
                          np1H C x)).retS

noncomputable def npP (C : Ctx) (a0 : W) : PM σ W :=
  ((Nm.l_sc_hd C a0).call
      (fun w =>
        PM.ev (fun s => ld8 C s.mem (w + 12)) fun v =>
          if v ≠ 3 then PM.pure (SR.retv 0)
          else
            PM.popS List.tail
              ((Nm.l_sc_nargs C a0).call
                (fun w_1 =>
                  PM.ev (fun x => ld32 C x.mem (246960621568 + w + 4)) fun v =>
                    if v >>> (10 : Nat) &&& 255 = w_1 + 1 then PM.pure (SR.retv 1)
                    else
                      if v >>> (18 : Nat) &&& 255 = w_1 + 1 then PM.pure (SR.retv 0)
                      else
                        if 255 ≤ w_1 then PM.pure (SR.retv 0)
                        else
                          PM.ev (fun s => ld32 C s.mem (w)) fun v_1 =>
                            PM.popS (fun vs => vs.tail.tail)
                              ((Nm.l_sc_np1 C v_1 w_1).call
                                (fun w_2 =>
                                  PM.popS List.tail
                                    ((if w_2 = 0 then
                                          PM.pure (SR.norm [w_2, v &&& 4228120575 ||| (w_1 + 1) <<< (18 : Nat), w_1, w, a0])
                                        else
                                          PM.pure
                                            (SR.norm [w_2, v &&& 4294706175 ||| (w_1 + 1) <<< (10 : Nat), w_1, w, a0])).seqS
                                      fun x =>
                                      PM.upd
                                        (fun x_1 => st32 C x_1 (246960621568 + x.getD 3 0 + 4) (x.getD 1 0))
                                        (PM.pure (SR.retv (x.getD 0 0)))))
                                PM.throw))
                PM.throw))
      PM.throw).retS
end

/-- The body behind `n` products. -/
def bodyN : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .forallE _ b => bodyN n b
  | _ + 1, _ => none

theorem bodyN_succ : ∀ {n : Nat} {e T B : Expr}, bodyN n e = some (.forallE T B) → bodyN (n + 1) e = some B
  | 0, e, T, B, h => by obtain rfl := Option.some.inj h; rfl
  | n + 1, .forallE _ b, T, B, h => bodyN_succ (n := n) (e := b) h
  | n + 1, .bvar _, _, _, h => nomatch h
  | n + 1, .sort _, _, _, h => nomatch h
  | n + 1, .const _ _, _, _, h => nomatch h
  | n + 1, .app _ _, _, _, h => nomatch h
  | n + 1, .lam _ _, _, _, h => nomatch h
  | n + 1, .letE _ _ _, _, _, h => nomatch h
  | n + 1, .lit _, _, _, h => nomatch h
  | n + 1, .proj _ _ _, _, _, h => nomatch h
  | n + 1, .fvar _ _, _, _, h => nomatch h

theorem bodyN_pi : ∀ {n k : Nat} {e E F : Expr}, bodyN n e = some E → k < n → bodyN k e = some F → ∃ T B, F = .forallE T B
  | 0, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, .forallE T b, E, F, _, _, h => ⟨T, b, (Option.some.inj h).symm⟩
  | n + 1, k + 1, .forallE _ b, E, F, h1, h2, h3 => bodyN_pi (n := n) (k := k) (e := b) h1 (Nat.lt_of_succ_lt_succ h2) h3
  | n + 1, _, .bvar _, _, _, h, _, _ => nomatch h
  | n + 1, _, .sort _, _, _, h, _, _ => nomatch h
  | n + 1, _, .const _ _, _, _, h, _, _ => nomatch h
  | n + 1, _, .app _ _, _, _, h, _, _ => nomatch h
  | n + 1, _, .lam _ _, _, _, h, _, _ => nomatch h
  | n + 1, _, .letE _ _ _, _, _, h, _, _ => nomatch h
  | n + 1, _, .lit _, _, _, h, _, _ => nomatch h
  | n + 1, _, .proj _ _ _, _, _, h, _, _ => nomatch h
  | n + 1, _, .fvar _ _, _, _, h, _, _ => nomatch h

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {g : Gs}

/-- What the row of a constant gives: its kind and, if it is declared, its type, its arity and the sort of its family. -/
theorem np_row (K : Kx p φ X) {m : W → W} {g : Gs} (h : Inv p m g) {c : Nat} (hc : c < 2 ^ 27) : ∃ w k, ld32 p.C m (98784247808 + nw c <<< (2 : Nat)) = some (nw w) ∧ ld8 p.C m (94489280512 + nw w <<< (7 : Nat)) = some (nw k) ∧ k < 256 ∧ w < 2 ^ 25 ∧
    (k ≠ 0 → ∃ ty ar res T, ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 4) = some (nw ty) ∧ g.D ty = some T ∧ (∃ ci, p.env.find? (g.A.name c) = some ci ∧ T = ci.toConstantVal.type) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 20) = some (nw ar) ∧
      ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 24) = some (nw res) ∧ (res = 4294967295 ∨ res < g.A.nl)) := by
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ h c hc
  refine ⟨w, _, hw.ix, hw.kd, kind_lt _, hw.lt, fun hk => ?_⟩
  obtain ⟨ci, hci⟩ := kind_none hk
  obtain ⟨q, ty, ar, res, -, -, -, t1, ⟨-, t2, -⟩, a1, -, -, r1, r2⟩ := hw.gen ci hci
  exact ⟨ty, ar, res, _, t1, t2, ⟨ci, hci, rfl⟩, a1, r1, r2.imp (·.1) (·.1)⟩

theorem nz_wp (K : Kx p φ X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {l : Nat} (hl : l < g.A.nl) : wp (nzP p.C (nw l)) (fun _ s' => At p R φ N s' g) X s := by
  obtain ⟨t, x, y, t1, -⟩ := lvTag (K.hS.lr _ _ hA.inv) hl
  refine wp_ev t1 (wp_ite (fun _ => wp_pure hA) fun _ => wp_retS (wp_callN hA.clk (fun _ => K.hS.nz X s.dec g l hA.dec.inv hl) ?_))
  rintro w s1 n1 ⟨m1, f1, -⟩
  exact wp_pure ⟨by rw [m1]; exact hA.inv, by rw [m1]; exact hA.r, by rw [f1]; exact hA.ffi, n1⟩

/-- The family of a term. -/
theorem np1H_wp (K : Kx p φ X) (hz : ∀ {s : St σ} {l : Nat}, At p R φ N s g → l < g.A.nl → wp (Nm.l_sc_nz p.C (nw l)) (fun _ s' => At p R φ N s' g) X s) {s : St σ} (hA : At p R φ N s g) {t : Nat} {T : Expr} (ht : g.D t = some T) {i j : W} {tl : List W} {Q : SR → St σ → Prop} (hQ : ∀ w s', At p R φ N s' g → Q (.retv w) s') :
    wp (np1H p.C (i :: j :: nw t :: tl)) Q X s := by
  have hC := K.hY.dm
  refine wp_callN hA.clk (fun _ => sc_hd_wp K.hY hA.dec ht) ?_
  rintro _ s1 c1 ⟨rfl, h, rfl, d1⟩
  have h1 : At p R φ N s.dec g := hA.dec
  obtain ⟨tg, a, b, c, r, t1, -, -, -, r1, r2, -⟩ := h1.inv.dec hC d1
  refine wp_ev r1 (wp_ite (fun _ => wp_pure (hQ _ _ h1)) fun q => wp_ev r2 (wp_popS (wp_callN h1.clk (fun _ => sc_nargs_wp K.hY h1.dec ht) ?_)))
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  rintro _ s2 _ ⟨rfl, -, -, h2⟩
  generalize T.getAppFn = F at r
  cases r with | const c27 cls =>
  obtain ⟨w, k, k1, k2, k3, -, k4⟩ := np_row K h2.inv c27
  refine wp_ev k1 (wp_ev k2 (wp_ite (fun _ => wp_pure (hQ _ _ h2)) fun q => ?_))
  obtain ⟨ty, ar, res, _, -, -, -, a1, a2, a3⟩ := k4 fun c => q (by rw [c]; rfl)
  refine wp_ev k1 (wp_ev a1 (wp_ite (fun _ => wp_pure (hQ _ _ h2)) fun _ => wp_ev k1 (wp_ev a2 (wp_ite (fun _ => wp_pure (hQ _ _ h2)) fun q => wp_ev k1 (wp_ev a2 (wp_popS ?_))))))
  exact wp_callN h2.clk (fun _ => (hz ⟨h2.inv, h2.r, h2.ffi, Nat.le_trans (Nat.sub_le _ _) h2.clk⟩ (a3.resolve_left fun c => q (by rw [c]; rfl)))) fun _ _ _ h => wp_pure (hQ _ _ h)

/-- **`sc_np1`** -/
theorem np1_wp (K : Kx p φ X) (hz : ∀ {s : St σ} {l : Nat}, At p R φ N s g → l < g.A.nl → wp (Nm.l_sc_nz p.C (nw l)) (fun _ s' => At p R φ N s' g) X s) {s : St σ} (hA : At p R φ N s g) {c n : Nat} (hc : c < 2 ^ 27) :
    wp (np1P p.C (nw c) (nw n)) (fun _ s' => At p R φ N s' g) X s := by
  have hC := K.hY.dm
  obtain ⟨w, k, k1, k2, k3, -, k4⟩ := np_row K hA.inv hc
  refine wp_ev k1 (wp_ev k2 (wp_ite (fun _ => wp_pure hA) fun q => ?_))
  obtain ⟨ty, _, _, T, a1, a2, ⟨ci, hci, hT⟩, -⟩ := k4 fun c => q (by rw [c]; rfl)
  have ty32 := hA.inv.rows.lt32 a2
  refine wp_ev k1 (wp_ev a1 (wp_retS (wp_seqS ?_)))
  refine wp_while (fun vs s' => ∃ i t E, vs = [nw i, nw t, nw c, nw n] ∧ At p R φ N s' g ∧ g.D t = some E ∧ t + i ≤ ty ∧ bodyN i T = some E) ?_ ⟨0, ty, T, rfl, hA, a2, Nat.le_refl _, rfl⟩
  rintro _ s1 ⟨i, t, E, rfl, h1, d1, l1, b1⟩
  refine ⟨_, rfl, fun _ => ?_, fun _ => ?_⟩
  rotate_left
  · obtain ⟨tg, _, _, _, r, t1, -, -, -, r1, -⟩ := h1.dec.inv.dec hC d1
    refine wp_ev r1 (wp_ite (fun _ => wp_pure h1.dec) fun q => ?_)
    obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
    obtain ⟨T', B, rfl⟩ : ∃ T' B, E = .forallE T' B := by cases r; exact ⟨_, _, rfl⟩
    obtain ⟨-, _, b, -, r2, -, d2, -, l2⟩ := h1.dec.inv.rdPi hC d1
    refine wp_ev r2 (wp_pure ⟨i + 1, b, B, ?_, h1.dec, d2, by omega, bodyN_succ b1⟩)
    show [nw i + 1, nw b, nw c, nw n] = _
    rw [show (1 : W) = nw 1 from rfl, nw_add]
  refine wp_seqS (wp_while (fun vs s' => ∃ i t E, vs = [nw i, nw t, nw c, nw n] ∧ At p R φ N s' g ∧ g.D t = some E ∧ t + i ≤ ty ∧ bodyN i T = some E) ?_ ⟨i, t, E, rfl, h1, d1, l1, b1⟩)
  clear h1 d1 l1 b1
  rintro _ s1 ⟨i, t, E, rfl, h1, d1, l1, b1⟩
  obtain ⟨tg, _, _, _, r, t1, -, -, -, r1, -⟩ := h1.inv.dec hC d1
  refine ⟨if nw tg = 6 then 1 else 0, by show (ld8 p.C s1.mem (nw t + 12)).bind _ = _; rw [r1]; rfl, fun _ => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw tg = 6 := Classical.byContradiction fun c => q (ite_eq_right c)
    obtain rfl := (tgt t1 (by decide)).1 q
    obtain ⟨T', B, rfl⟩ : ∃ T' B, E = .forallE T' B := by cases r; exact ⟨_, _, rfl⟩
    obtain ⟨-, _, b, -, r2, -, d2, -, l2⟩ := h1.dec.inv.rdPi hC d1
    refine wp_ev r2 (wp_pure ⟨i + 1, b, B, ?_, h1.dec, d2, by omega, bodyN_succ b1⟩)
    show [nw i + 1, nw b, nw c, nw n] = _
    rw [show (1 : W) = nw 1 from rfl, nw_add]
  refine wp_ev r1 (wp_ite (fun _ => wp_pure h1) fun _ => wp_popS (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (np1H_wp K hz h1 d1 fun _ _ h => h))))
  obtain rfl := (tgt t1 (by decide)).1 q
  obtain ⟨y, rfl⟩ : ∃ y, E = .bvar y := by cases r; exact ⟨_, rfl⟩
  obtain ⟨-, y32, r2⟩ := h1.inv.rdBvar hC d1
  refine wp_ev r2 (wp_ite (fun _ => wp_pure h1) fun q => ?_)
  have q : ¬ nw i ≤ nw i - 1 - nw y := q
  have hy : y < i := Classical.byContradiction fun c => q (by
    rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_sub, nw64 (by omega), nw64 (by omega), show BitVec.toNat (1 : W) = 1 from rfl]; omega)
  obtain ⟨w', k', k1', k2', k3', k5', k4'⟩ := np_row K h1.inv hc
  have hk : k' ≠ 0 := by
    obtain ⟨Rl, row⟩ := K.hT.row
    obtain ⟨w2, hw2⟩ := row _ _ h1.inv c hc
    intro c0
    obtain rfl : w' = w2 := (nw_iff (by omega) (by have := hw2.lt; omega)).1 (Option.some.inj (k1'.symm.trans hw2.ix))
    have e := Option.some.inj (k2'.symm.trans hw2.kd)
    rw [hci, c0] at e
    have e := (nw_iff (by decide) (by have := kind_lt (some ci); omega)).1 e
    revert e; cases ci <;> exact fun e => nomatch e
  obtain ⟨ty', _, _, _, a1', a2', ⟨ci', hci', rfl⟩, -⟩ := k4' hk
  obtain rfl := Option.some.inj (hci.symm.trans hci')
  refine wp_ev k1' (wp_ev a1' (wp_popS (wp_seqS ?_)))
  show wp (PM.while _ _ ((nw i - 1 - nw y) :: _ :: _ :: _ :: _ :: _ :: [])) _ _ _
  rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega), nw_sub (by omega) (by omega)]
  refine wp_while (fun vs s' => ∃ j k t E, vs = [nw j, nw 1, nw i, nw t, nw c, nw n] ∧ At p R φ N s' g ∧ g.D t = some E ∧ k + j = i - 1 - y ∧ bodyN k T = some E) ?_ ⟨i - 1 - y, 0, ty', _, rfl, h1, a2', Nat.zero_add _, by rw [hT]; rfl⟩
  have i32 : i < 2 ^ 32 := by omega
  clear h1 d1 l1 a1' a2' k1' k2' k4' hk r1 r2 r
  rintro _ s1 ⟨j, k, t, E, rfl, h1, d1, l1, b2⟩
  obtain ⟨T', B, rfl⟩ := bodyN_pi b1 (by omega) b2
  refine ⟨nw j, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · obtain ⟨-, _, b, -, r2, -, d2, -, l2⟩ := h1.dec.inv.rdPi hC d1
    have hj : j ≠ 0 := fun c => q (by rw [c]; rfl)
    refine wp_ev r2 (wp_pure ⟨j - 1, k + 1, b, B, ?_, h1.dec, d2, by omega, bodyN_succ b2⟩)
    show [nw j - 1, nw 1, nw i, nw b, nw c, nw n] = _
    rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega)]
  obtain ⟨-, a, b, r2, -, d2, -⟩ := h1.inv.rdPi hC d1
  obtain ⟨tg, a', _, _, r, t1, -, -, -, r3, r4, -⟩ := h1.inv.dec hC d2
  refine wp_ev r2 (wp_ev r3 (wp_ite (fun q => wp_ev r4 ?_) fun _ => wp_pure h1))
  obtain rfl := (tgt t1 (by decide)).1 q
  cases r with | sort l2 =>
  exact wp_callN h1.clk (fun _ => hz ⟨h1.inv, h1.r, h1.ffi, Nat.le_trans (Nat.sub_le _ _) h1.clk⟩ l2) fun _ _ _ h => wp_pure h

/-- **`sc_np`** -/
theorem np_wp (K : Kx p φ X) (hR : Clo R) (h1 : ∀ {s : St σ} {g : Gs} {c n : Nat}, At p R φ N s g → c < 2 ^ 27 → wp (Nm.l_sc_np1 p.C (nw c) (nw n)) (fun _ s' => At p R φ N s' g) X s) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    wp (npP p.C (nw e)) (fun _ s' => At p R φ N s' g) X s := by
  have hC := K.hY.dm
  refine wp_retS (wp_callN hA.clk (fun _ => sc_hd_wp K.hY hA.dec he) ?_)
  rintro _ s1 c1 ⟨rfl, h, rfl, d1⟩
  have hB : At p R φ N s.dec g := hA.dec
  obtain ⟨tg, a, b, c, r, t1, -, -, -, r1, r2, -⟩ := hB.inv.dec hC d1
  refine wp_ev r1 (wp_ite (fun _ => wp_pure hB) fun q => wp_popS (wp_callN hB.clk (fun _ => sc_nargs_wp K.hY hB.dec he) ?_))
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  rintro _ s2 _ ⟨rfl, -, m2, h2⟩
  generalize E.getAppArgs.length = n
  generalize E.getAppFn = F at r d1
  cases r with | const c27 cls =>
  refine wp_ev (h2.inv.cw hC d1).1.2 (wp_ite (fun _ => wp_pure h2) fun _ => wp_ite (fun _ => wp_pure h2) fun _ => wp_ite (fun _ => wp_pure h2) fun _ => wp_ev (by rw [m2]; exact r2) (wp_popS ?_))
  refine wp_callN h2.clk (fun _ => h1 ⟨h2.inv, h2.r, h2.ffi, Nat.le_trans (Nat.sub_le _ _) h2.clk⟩ c27) fun r s3 _ h3 => wp_popS (wp_seqS ?_)
  have fin : ∀ (v : W) {Q : SR → St σ → Prop}, (∀ s', At p R φ N s' g → Q (.retv r) s') → wp (PM.upd (fun m => st32 p.C m (246960621568 + nw h + 4) v) (PM.pure (SR.retv r))) Q X s3 := fun v Q hQ => by
    obtain ⟨m', e1, e2⟩ := h3.cst K.hY hR d1 v
    exact wp_upd e1 (wp_pure (hQ _ e2))
  exact wp_ite (fun _ => wp_pure (fin _ fun _ h => h)) fun _ => wp_pure (fin _ fun _ h => h)

theorem sc_nz_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Nm.l_sc_nz (σ := σ) C a0 = nzP C a0 := by
  unfold nzP; rw [← Fd_li_never h]; rfl

theorem sc_np1_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_np1 (σ := σ) C a0 a1 = np1P C a0 a1 := by
  have e : Nm.l_sc_nz (σ := σ) C = fun x0 => Fd C Nm.prog (nm [115, 99, 95, 110, 122]) [x0] := by funext x0; exact (Fd_sc_nz h _).symm
  unfold np1P np1V np1H
  rw [e]; rfl

theorem sc_np_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Nm.l_sc_np (σ := σ) C a0 = npP C a0 := by
  have e : Nm.l_sc_np1 (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 110, 112, 49]) [x0, x1] := by funext x0 x1; exact (Fd_sc_np1 h _ _).symm
  unfold npP; rw [e]; rfl

/-- **The quick test changes nothing but a word beside a constant.** -/
theorem sc_np_wp (K : Kx p φ X) (hR : Clo R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) : wp (Nm.l_sc_np p.C (nw e)) (fun _ s' => At p R φ N s' g) X s := by
  rw [sc_np_eq K.ctx]
  refine np_wp K hR (fun hA hc => ?_) hA he
  rw [sc_np1_eq K.ctx]
  refine np1_wp K (fun hA hl => ?_) hA hc
  rw [sc_nz_eq K.ctx]
  exact nz_wp K hA hl

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_np_wp
