import ConPanqueque.Lift.Trial.LazyRuns

/-!
# Trial: `cv_lazy`
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

/-! ### The text -/

abbrev nUnf : MlS := nm [117, 110, 102, 111, 108, 100]
abbrev nWc : MlS := nm [119, 104, 110, 102, 95, 99, 111, 114, 101]
abbrev nWf : MlS := nm [119, 104, 110, 102, 95, 99, 111, 114, 101, 95, 102, 117, 108, 108]
abbrev nOne : MlS := nm [111, 110, 101, 95, 115, 105, 100, 101, 100]
abbrev nApp : MlS := nm [97, 112, 112, 95, 114, 117, 108, 101]
abbrev nLam : MlS := nm [108, 97, 109, 95, 114, 117, 108, 101]
abbrev nLit : MlS := nm [114, 101, 100, 117, 99, 101, 95, 110, 97, 116]
abbrev nSeta : MlS := nm [115, 101, 116, 97, 95, 114, 117, 108, 101]
abbrev nUnit : MlS := nm [117, 110, 105, 116, 95, 114, 117, 108, 101]
abbrev nCv : MlS := nm [99, 118]
abbrev nCu : MlS := nm [99, 111, 110, 118, 95, 117]
abbrev nHd : MlS := nm [104, 101, 97, 100, 95, 111, 107]

/-- Both sides unfold. -/
noncomputable def lzBoth (C : Ctx) (x : List W) : PM σ SR :=
  (Fd C Nm.prog nUnf [x.getD 10 0]).call (fun w => PM.popS List.tail
    (((Fd C Nm.prog nWc [w]).call (fun w_2 => PM.pure (SR.norm (w :: x.set 10 w_2))) PM.throw).seqS fun x =>
      (Fd C Nm.prog nUnf [x.getD 12 0]).call (fun w => PM.popS List.tail
        ((Fd C Nm.prog nWc [w]).call (fun w_2 => PM.pure (SR.norm (w :: x.set 12 w_2))) PM.throw)) PM.throw)) PM.throw

/-- The same head on both sides. -/
noncomputable def lzHead (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 3 0 = x.getD 2 0 then
    if ((if x.getD 9 0 = 11 then 1 else 0) &&& if x.getD 8 0 = 11 then (1 : W) else 0) = 0 then PM.pure (SR.norm x) else
    PM.ev (fun s => ld32 C s.mem (x.getD 10 0 <<< 5 + 20)) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 11 0 <<< 5 + 20)) fun y_1 =>
    if y >>> 16 = y_1 >>> 16 then
      PM.ev (fun s => ld64 C s.mem 68719477800) fun v => PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 3 0 <<< 2)) fun v_4 => PM.ev (fun s => ld8 C s.mem (94489280512 + v_4 <<< 7 + 1)) fun v_5 =>
      PM.popS (fun vs => vs.tail.tail) ((if ((if v_5 &&& 1 = 0 then 1 else 0) &&& if v = 18446744073709551615 then (1 : W) else 0) = 0 then
          (Fd C Nm.prog nApp [x.getD 10 0, x.getD 11 0]).call (fun w => PM.pure (SR.norm (v :: w :: x))) PM.throw
        else PM.upd (fun m => st64 C m 68719477800 512) (((Fd C Nm.prog nApp [x.getD 10 0, x.getD 11 0]).call (fun w => PM.pure (SR.norm (v :: w :: x))) PM.throw).seqS fun x =>
          PM.upd (fun m => st64 C m 68719477800 18446744073709551615) (PM.pure (SR.norm x)))).seqS fun x =>
        if x.getD 1 0 = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 1))
    else PM.pure (SR.norm x)
  else PM.pure (SR.norm x)

/-- The higher rank first. -/
noncomputable def lzRank (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 1 0 <<< 2)) fun y => PM.ev (fun s => ld64 C s.mem (94489280512 + y <<< 7 + 56)) fun v =>
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< 2)) fun v_2 => PM.ev (fun s => ld64 C s.mem (94489280512 + v_2 <<< 7 + 56)) fun v_3 =>
  PM.popS (fun vs => vs.tail.tail)
    ((if v_3 < v then
      (Fd C Nm.prog nUnf [x.getD 8 0]).call (fun w => PM.popS List.tail
        (((Fd C Nm.prog nWc [w]).call (fun w_2 => PM.pure (SR.norm (w :: v_3 :: v :: x.set 8 w_2))) PM.throw).seqS fun x => PM.pure (SR.cont x))) PM.throw
      else PM.pure (SR.norm (v_3 :: v :: x))).seqS fun x =>
    (if x.getD 1 0 < x.getD 0 0 then
      (Fd C Nm.prog nUnf [x.getD 11 0]).call (fun w => PM.popS List.tail
        (((Fd C Nm.prog nWc [w]).call (fun w_2 => PM.pure (SR.norm (w :: x.set 11 w_2))) PM.throw).seqS fun x => PM.pure (SR.cont x))) PM.throw
      else PM.pure (SR.norm x)).seqS fun x => (lzHead C x).seqS fun x => lzBoth C x)

/-- Only one side unfolds. -/
noncomputable def lzOne (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 0 0 = 0 then
    (Fd C Nm.prog nOne [x.getD 9 0, x.getD 8 0]).call (fun w => PM.popS List.tail
      ((if w = 0 then (Fd C Nm.prog nUnf [x.getD 8 0]).call (fun w_2 => PM.popS List.tail
          ((Fd C Nm.prog nWc [w_2]).call (fun w_3 => PM.pure (SR.norm (w_2 :: w :: x.set 8 w_3))) PM.throw)) PM.throw
        else PM.pure (SR.norm (w :: x.set 9 w))).seqS fun x => PM.pure (SR.cont x))) PM.throw
    else PM.pure (SR.norm x)).seqS fun x =>
  (if x.getD 1 0 = 0 then
    (Fd C Nm.prog nOne [x.getD 8 0, x.getD 9 0]).call (fun w => PM.popS List.tail
      ((if w = 0 then (Fd C Nm.prog nUnf [x.getD 9 0]).call (fun w_2 => PM.popS List.tail
          ((Fd C Nm.prog nWc [w_2]).call (fun w_3 => PM.pure (SR.norm (w_2 :: w :: x.set 9 w_3))) PM.throw)) PM.throw
        else PM.pure (SR.norm (w :: x.set 8 w))).seqS fun x => PM.pure (SR.cont x))) PM.throw
    else PM.pure (SR.norm x)).seqS fun x => lzRank C x

/-- The two heads. -/
noncomputable def lzDel (C : Ctx) (x : List W) : PM σ SR :=
  (Nm.l_unfoldable C (x.getD 6 0)).call (fun w => PM.popS List.tail
    ((Nm.l_unfoldable C (x.getD 7 0)).call (fun w_1 => PM.popS List.tail
      ((if w ||| w_1 = 0 then PM.pure (SR.brk (w_1 :: w :: x)) else PM.pure (SR.norm (w_1 :: w :: x))).seqS fun x => lzOne C x)) PM.throw)) PM.throw

/-- A closed right side that computes. -/
noncomputable def lzLitB (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 6 0 <<< 5 + 12)) fun v => PM.popS List.tail
    ((if v = 0 then (Fd C Nm.prog nLit [x.getD 6 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (0 :: x))).seqS fun x =>
      (if x.getD 0 0 = 0 then PM.pure (SR.norm x) else
        ((Fd C Nm.prog nWc [x.getD 0 0]).call (fun w => PM.pure (SR.norm (x.set 7 w))) PM.throw).seqS fun x => PM.pure (SR.cont x)).seqS fun x => lzDel C x)

/-- A closed left side that computes. -/
noncomputable def lzLitA (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< 5 + 12)) fun v => PM.popS List.tail
    ((if v = 0 then (Fd C Nm.prog nLit [x.getD 4 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (0 :: x))).seqS fun x =>
      (if x.getD 0 0 = 0 then PM.pure (SR.norm x) else
        ((Fd C Nm.prog nWc [x.getD 0 0]).call (fun w => PM.pure (SR.norm (x.set 5 w))) PM.throw).seqS fun x => PM.pure (SR.cont x)).seqS fun x => lzLitB C x)

/-- The rule of `Nat`. -/
noncomputable def lzNat (C : Ctx) (x : List W) : PM σ SR :=
  if ((if x.getD 1 0 = 2 then 1 else 0) ||| if x.getD 1 0 = 3 then (1 : W) else 0) ||| ((if x.getD 0 0 = 2 then 1 else 0) ||| if x.getD 0 0 = 3 then 1 else 0) = 0 then
    PM.pure (SR.norm (((if x.getD 0 0 = 2 then 1 else 0) ||| if x.getD 0 0 = 3 then 1 else 0) :: ((if x.getD 1 0 = 2 then 1 else 0) ||| if x.getD 1 0 = 3 then 1 else 0) :: x))
  else (Nm.l_nat_zero_like C (x.getD 2 0)).call (fun w => PM.popS List.tail
    ((if w = 0 then PM.pure (SR.norm (w :: ((if x.getD 0 0 = 2 then 1 else 0) ||| if x.getD 0 0 = 3 then 1 else 0) :: ((if x.getD 1 0 = 2 then 1 else 0) ||| if x.getD 1 0 = 3 then 1 else 0) :: x))
      else (Nm.l_nat_zero_like C (x.getD 3 0)).call (fun w_1 => if w_1 = 0 then
          PM.pure (SR.norm (w :: ((if x.getD 0 0 = 2 then 1 else 0) ||| if x.getD 0 0 = 3 then 1 else 0) :: ((if x.getD 1 0 = 2 then 1 else 0) ||| if x.getD 1 0 = 3 then 1 else 0) :: x))
        else PM.pure (SR.retv 1)) PM.throw).seqS fun x =>
      (Nm.l_nat_pred_of C (x.getD 5 0)).call (fun w => if w = 0 then PM.pure (SR.norm x) else PM.popS List.tail
        ((Nm.l_nat_pred_of C (x.getD 6 0)).call (fun w_1 => if w_1 = 0 then PM.pure (SR.norm (w :: x)) else PM.popS List.tail
          ((Fd C Nm.prog nCv [w, w_1, 0]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw)) PM.throw)) PM.throw

/-- Behind the quick tests. -/
noncomputable def lzRest (C : Ctx) (x : List W) : PM σ SR := PM.popS (fun vs => vs.tail.tail) ((lzNat C x).seqS fun x => lzLitA C x)

/-- One round, behind the budget. -/
noncomputable def lzTags (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld8 C x_1.mem (x.getD 0 0 <<< 5 + 20)) fun v => PM.ev (fun x_1 => ld8 C x_1.mem (x.getD 1 0 <<< 5 + 20)) fun v_1 =>
  PM.popS (fun vs => vs.tail.tail)
    ((if v = v_1 then
        if v = 1 then PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< 5)) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< 5)) fun y_1 =>
          (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [y, y_1]).call (fun w => PM.pure (SR.retv w)) PM.throw
        else if v = 9 then (Fd C Nm.prog (nm [99, 118, 95, 112, 105]) [x.getD 0 0, x.getD 1 0]).call (fun w => PM.pure (SR.retv w)) PM.throw
        else if v = 8 then (Fd C Nm.prog nLam [x.getD 0 0, x.getD 1 0, x.getD 2 0]).call (fun w => PM.pure (SR.retv w)) PM.throw
        else PM.pure (SR.norm (v_1 :: v :: x))
      else PM.pure (SR.norm (v_1 :: v :: x))).seqS fun x =>
    (if ((if 2 ≤ x.getD 1 0 then 1 else 0) &&& if x.getD 1 0 ≤ 5 then (1 : W) else 0) = 0 then PM.pure (SR.norm x) else
      if ((if 2 ≤ x.getD 0 0 then 1 else 0) &&& if x.getD 0 0 ≤ 5 then (1 : W) else 0) = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 0)).seqS fun x => lzRest C x)

/-- One round. -/
noncomputable def lzBody (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 0 0 = x.getD 1 0 then PM.pure (SR.retv 1) else
  PM.ev (fun s => ld64 C s.mem 68719477800) fun v =>
    (if v ≠ 18446744073709551615 then
        if v = 0 then PM.pure (SR.retv 0) else PM.upd (fun m => st64 C m 68719477800 (v - 1)) (PM.pure (SR.norm x))
      else PM.pure (SR.norm x)).seqS fun x => lzTags C x

/-- The last rules. -/
noncomputable def lzMore2 (C : Ctx) (x : List W) : PM σ SR :=
  ((Fd C Nm.prog nSeta [x.getD 6 0, x.getD 7 0]).call (fun w => if w = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 1)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog nSeta [x.getD 7 0, x.getD 6 0]).call (fun w => if w = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 1)) PM.throw).seqS fun x =>
  (Fd C Nm.prog nUnit [x.getD 6 0, x.getD 7 0, x.getD 8 0]).call (fun w => PM.pure (SR.retv w)) PM.throw

/-- Both sides against a variable. -/
noncomputable def lzExt (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.popS List.tail
    ((if x.getD 8 0 = 0 then (Fd C Nm.prog nCu [x.getD 6 0, x.getD 7 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else
      PM.ev (fun s => ld8 C s.mem (x.getD 8 0 <<< 5 + 20)) fun v => PM.popS List.tail
        ((if v ≠ 9 then (Fd C Nm.prog (nm [119, 104, 110, 102]) [x.getD 8 0]).call (fun w => PM.pure (SR.norm (w :: 0 :: x))) PM.throw else PM.pure (SR.norm (x.getD 8 0 :: 0 :: x))).seqS fun x =>
          PM.ev (fun s => ld8 C s.mem (x.getD 0 0 <<< 5 + 20)) fun y =>
          if y = 9 then (Fd C Nm.prog nLam [x.getD 8 0, x.getD 9 0, x.getD 10 0]).call (fun w => PM.pure (SR.norm (x.set 1 w))) PM.throw else PM.pure (SR.norm x))).seqS fun x =>
      if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 1))

/-- The gates, then the last rules. -/
noncomputable def lzMore (C : Ctx) (x : List W) : PM σ SR :=
  (Nm.l_ext_gate C (x.getD 5 0)).call (fun w => PM.popS List.tail
    ((if w = 0 then (Nm.l_ext_gate C (x.getD 6 0)).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (w :: x))).seqS fun x =>
      (lzExt C x).seqS fun x => lzMore2 C x)) PM.throw

/-- η, by tags. -/
noncomputable def lzEta (C : Ctx) (x : List W) : PM σ SR :=
  PM.popS List.tail
    ((if x.getD 3 0 = 8 then
        if ((((if x.getD 2 0 = 11 then 1 else 0) ||| if x.getD 2 0 = 6 then 1 else 0) ||| if x.getD 2 0 = 7 then 1 else 0) ||| if x.getD 2 0 = 12 then (1 : W) else 0) = 0 then PM.pure (SR.norm (0 :: x)) else PM.pure (SR.norm (1 :: x))
      else PM.pure (SR.norm (0 :: x))).seqS fun x =>
    (if x.getD 3 0 = 8 then
        if ((((if x.getD 4 0 = 11 then 1 else 0) ||| if x.getD 4 0 = 6 then 1 else 0) ||| if x.getD 4 0 = 7 then 1 else 0) ||| if x.getD 4 0 = 12 then (1 : W) else 0) = 0 then PM.pure (SR.norm x) else PM.pure (SR.norm (x.set 0 1))
      else PM.pure (SR.norm x)).seqS fun x =>
    (if x.getD 0 0 = 0 then PM.pure (SR.norm x) else
      (Fd C Nm.prog nLam [x.getD 5 0, x.getD 6 0, x.getD 7 0]).call (fun w => if w = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 1)) PM.throw).seqS fun x => lzMore C x)

/-- Both sides in full. -/
noncomputable def lzFull (C : Ctx) (x : List W) : PM σ SR :=
  (Fd C Nm.prog nWf [x.getD 2 0]).call (fun w => PM.popS List.tail
    ((Fd C Nm.prog nWf [x.getD 3 0]).call (fun w_1 =>
      if ((if w ≠ x.getD 2 0 then 1 else 0) ||| if w_1 ≠ x.getD 3 0 then (1 : W) else 0) = 0 then PM.popS List.tail
        (((Fd C Nm.prog nApp [x.getD 2 0, x.getD 3 0]).call (fun w_2 => if w_2 = 0 then PM.pure (SR.norm (w_1 :: w :: x)) else PM.pure (SR.retv 1)) PM.throw).seqS fun x => lzEta C x)
      else PM.popS List.tail ((Fd C Nm.prog nCv [w, w_1, x.getD 4 0]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw)) PM.throw

/-- The stuck phase. -/
noncomputable def lzStuck (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld8 C x_1.mem (x.getD 0 0 <<< 5 + 20)) fun v => PM.ev (fun x_1 => ld8 C x_1.mem (x.getD 1 0 <<< 5 + 20)) fun v_1 => PM.popS (fun vs => vs.tail.tail)
    ((if v = v_1 then if ((if v = 6 then 1 else 0) ||| if v = 12 then (1 : W) else 0) = 0 then PM.pure (SR.norm (v_1 :: v :: x)) else
        (Fd C Nm.prog nHd [x.getD 0 0, x.getD 1 0]).call (fun w => if w = 0 then PM.pure (SR.norm (v_1 :: v :: x)) else PM.pure (SR.retv 1)) PM.throw
      else PM.pure (SR.norm (v_1 :: v :: x))).seqS fun x => lzFull C x)

theorem lazy_text (C : Ctx) (a b c : W) : Nm.l_cv_lazy (σ := σ) C a b c = ((PM.while (fun _ _ => some 1) (lzBody C) [a, b, c]).seqS fun x => lzStuck C x).retS := by
  dsimp only [Nm.l_cv_lazy, Nm.s_cv_lazy]
  rfl
end ConPanqueque.Lift.Stores
