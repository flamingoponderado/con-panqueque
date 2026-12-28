import ConPanqueque.Lift.Trial.AppBlk

/-!
# Trial: the walk of `infer_app`

The main loop of `infer_app` is the model's `walkT2`.  **`IaP`**: what holds throughout; **`IaA`**: a type and its origin (no telescope); **`IaB`**: a telescope is open and it is
not yet decided whether it goes on; **`IaC`**: it goes on.  The model's side is **`Goes`**: any run from here is a run from the start.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 nodeRow appSpine WArg nodeArg telRd telMore telArg2 walkT2 walkPi2 walkLam2 checkArg2 evalN ovfN usesVar rowD ensurePi2 checkT2 whnf2)

variable {σ : Type}

/-- A telescope that cannot go on is evaluated. -/
noncomputable def iaP1 (C : Ctx) (x : List W) (v : W) : PM σ SR :=
  (if x.getD 1 0 = 0 then PM.pure (SR.norm (v :: x.set 0 (x.getD 0 0 - 1)))
      else
        PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 8 0 + 8)) fun v_1 =>
          PM.ev (fun s => ld8 C s.mem (v_1 <<< (4 : Nat) + 12)) fun v_2 =>
            PM.popS (fun vs => vs.tail.tail)
              ((if v_2 ≠ 6 then
                    PM.pure (SR.norm (1 :: v_1 :: v :: x.set 0 (x.getD 0 0 - 1)))
                  else
                    PM.ev (fun s => ld32 C s.mem (v_1 <<< (4 : Nat) + 4)) fun v_3 =>
                      PM.ev (fun s => ld32 C s.mem (v_3 <<< (2 : Nat))) fun v_4 =>
                        (if v_4 >>> (30 : Nat) = 3 then
                              PM.pure
                                (SR.norm
                                  (1 :: v_1 :: v :: x.set 0 (x.getD 0 0 - 1)))
                            else
                              PM.pure
                                (SR.norm
                                  (0 ::
                                    v_1 :: v :: x.set 0 (x.getD 0 0 - 1)))).seqS
                          fun x =>
                          PM.ev (fun s => ld32 C s.mem (x.getD 11 0)) fun y =>
                            if 16 ≤ y then PM.pure (SR.norm (x.set 0 1))
                            else PM.pure (SR.norm x)).seqS
                fun x =>
                if x.getD 0 0 = 0 then PM.pure (SR.norm x)
                else
                  (if x.getD 14 0 = 0 then
                        PM.ev (fun s => ld32 C s.mem (x.getD 11 0 + 16)) fun y =>
                          PM.ev (fun s => ld32 C s.mem (x.getD 11 0)) fun y_1 =>
                            (Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110])
                                  [x.getD 1 0, y, x.getD 11 0 + 24, y_1]).call
                              (fun w => PM.pure (SR.norm (x.set 8 w))) PM.throw
                      else
                        PM.ev (fun s => ld32 C s.mem (x.getD 11 0 + 16)) fun y =>
                          PM.ev (fun s => ld32 C s.mem (x.getD 11 0)) fun y_1 =>
                            (Fd C Nm.prog (nm [101, 118, 97, 108, 119, 95, 110])
                                  [x.getD 1 0, y, x.getD 11 0 + 24, y_1]).call
                              (fun w => PM.pure (SR.norm (x.set 8 w)))
                              PM.throw).seqS
                    fun x => PM.pure (SR.norm (x.set 4 0))))

/-- Without a telescope: the type is a `∀`; one is opened, or the argument is a step. -/
noncomputable def iaP2 (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 2 0 = 0 then
        (Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105])
              [x.getD 6 0]).call
          (fun w =>
            PM.ev (fun s => ld8 C s.mem (w <<< (5 : Nat) + 20)) fun v =>
              PM.popS List.tail
                ((if v = 9 then
                      PM.ev (fun x => ld32 C x.mem (w <<< (5 : Nat))) fun v =>
                        PM.ev (fun s => ld32 C s.mem (v <<< (2 : Nat))) fun v_1 =>
                          if v_1 >>> (30 : Nat) = 3 then PM.pure (SR.norm (w :: x))
                          else
                            PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 4))
                              fun v_2 =>
                              PM.ev (fun s => ld32 C s.mem (v_2 <<< (2 : Nat)))
                                fun v_3 =>
                                if v_3 >>> (30 : Nat) = 3 then
                                  PM.pure (SR.norm (w :: x))
                                else
                                  PM.upd (fun x_1 => st32 C x_1 (x.getD 9 0) 0)
                                    (PM.upd
                                      (fun x_1 => st32 C x_1 (x.getD 9 0 + 8) v)
                                      (PM.ev
                                        (fun x => ld32 C x.mem (w <<< (5 : Nat) + 4))
                                        fun v =>
                                        PM.upd
                                          (fun x_1 =>
                                            st32 C x_1 (x.getD 9 0 + 16) v)
                                          (PM.pure (SR.norm (w :: x.set 2 1)))))
                    else PM.pure (SR.norm (w :: x))).seqS
                  fun x =>
                  if x.getD 3 0 = 0 then
                    ((Fd C Nm.prog
                              (nm
                                [105, 110, 102, 101, 114, 95, 97, 112, 112, 95,
                                  115, 116, 101, 112])
                              [x.getD 0 0, x.getD 1 0, x.getD 12 0, x.getD 13 0,
                                x.getD 6 0]).call
                          (fun w => PM.pure (SR.norm (x.set 7 w)))
                          PM.throw).seqS
                      fun x => PM.pure (SR.cont x)
                  else PM.pure (SR.norm x)))
          PM.throw
      else PM.pure (SR.norm x))

/-- An argument of an open telescope. -/
noncomputable def iaP3 (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 9 0 + 8)) fun v =>
    PM.popS List.tail
      ((if x.getD 12 0 = 0 then PM.pure (SR.norm (v :: x))
          else
            (Fd C Nm.prog (nm [105, 110, 102, 101, 114])
                  [x.getD 0 0, x.getD 11 0, 1]).call
              (fun w =>
                PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat))) fun v_1 =>
                  PM.ev (fun s => ld32 C s.mem (x.getD 9 0 + 16)) fun v_2 =>
                    PM.ev (fun s => ld32 C s.mem (x.getD 9 0)) fun v_3 =>
                      PM.popS List.tail
                        ((Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110])
                              [v_1, v_2, x.getD 9 0 + 24, v_3]).call
                          (fun w_1 =>
                            PM.popS List.tail
                              ((Fd C Nm.prog
                                    (nm
                                      [99, 104, 101, 99, 107, 95, 97, 114,
                                        103])
                                    [x.getD 0 0, x.getD 11 0, w, w_1]).call
                                (fun x_1 =>
                                  PM.pure (SR.norm (w_1 :: w :: v :: x)))
                                PM.throw))
                          PM.throw))
              PM.throw).seqS
        fun x =>
        PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v =>
          PM.ev (fun s => ld32 C s.mem (v <<< (2 : Nat))) fun v_1 =>
            PM.popS (fun vs => vs.tail.tail)
              ((if v_1 &&& 1 = 0 then PM.pure (SR.norm (v :: 0 :: x))
                  else
                    (Fd C Nm.prog (nm [101, 118, 97, 108])
                          [x.getD 1 0, x.getD 12 0]).call
                      (fun w => PM.pure (SR.norm (v :: w :: x)))
                      PM.throw).seqS
                fun x =>
                PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 12 0)) fun v =>
                  PM.upd
                    (fun x_1 =>
                      st32 C x_1 (x.getD 12 0 + 24 + v <<< (2 : Nat)) (x.getD 1 0))
                    (PM.upd (fun x_1 => st32 C x_1 (x.getD 12 0) (v + 1))
                      (PM.upd
                        (fun x_1 => st32 C x_1 (x.getD 12 0 + 8) (x.getD 0 0))
                        (PM.pure (SR.norm x))))))

/-- A telescope is open at the end. -/
noncomputable def iaP4 (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 1 0 = 0 then PM.pure (SR.norm x)
      else
        if x.getD 11 0 = 0 then
          PM.ev (fun s => ld32 C s.mem (x.getD 8 0 + 8)) fun y =>
            PM.ev (fun s => ld32 C s.mem (x.getD 8 0 + 16)) fun y_1 =>
              PM.ev (fun s => ld32 C s.mem (x.getD 8 0)) fun y_2 =>
                (Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110])
                      [y, y_1, x.getD 8 0 + 24, y_2]).call
                  (fun w => PM.pure (SR.norm (x.set 5 w))) PM.throw
        else
          PM.ev (fun s => ld32 C s.mem (x.getD 8 0 + 8)) fun y =>
            PM.ev (fun s => ld32 C s.mem (x.getD 8 0 + 16)) fun y_1 =>
              PM.ev (fun s => ld32 C s.mem (x.getD 8 0)) fun y_2 =>
                (Fd C Nm.prog (nm [101, 118, 97, 108, 119, 95, 110])
                      [y, y_1, x.getD 8 0 + 24, y_2]).call
                  (fun w => PM.pure (SR.norm (x.set 5 w))) PM.throw)

/-- The variables of the loop. -/
def iaL (i : Nat) (pend t lsp b hw cw nw' fw : W) : List W := [nw i, pend, 1, lsp, b + 88, t, hw, cw, b, nw', fw, 1]

/-! ### The model's side -/

section
/-- Any run of `k` from here is a run of `w` from `fs0`. -/
def Goes {α : Type} (w : Nat × Nat → K α) (fs0 : State) (k : Nat × Nat → K α) (fs : State) : Prop := ∀ r fs', Runs k fs r fs' → Runs w fs0 r fs'

variable {ops : AtomOps} {Wh : Nat × Nat → Nat → K Nat} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool} {f : Nat}

/-- The rest of the walk. -/
def wkM (ops : AtomOps) (Wh : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K T2) (Ck : Nat × Nat → T2 → Nat → K Bool) (f : Nat) (As : List Nat) (W : NM.L2.WSt) (i : Nat × Nat) : K (T2 × Pend2) :=
  walkT2 ops i.1 (Wh i) (In i) (Ck i) (As.map (nodeArg ops i.1 (In i) f)) W

/-- The rest of the walk behind an argument of a telescope. -/
def tkM (ops : AtomOps) (Wh : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K T2) (Ck : Nat × Nat → T2 → Nat → K Bool) (f : Nat) (As : List Nat) (pb pf : Nat) (P : List Nat) (i : Nat × Nat) :
    K (T2 × Pend2) :=
  K.read (fun s => telMore s pb P.length As.isEmpty) >>= fun more => match more with
    | true => K.snap >>= fun _ => wkM ops Wh In Ck f As (.tel pb pf P) i
    | false => K.hook (evalN ops true i.1 pb pf P) >>= fun c => wkM ops Wh In Ck f As (.ty (.val c) none) i

/-- An argument at an open telescope, and the rest of the walk. -/
def taM (ops : AtomOps) (Wh : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K T2) (Ck : Nat × Nat → T2 → Nat → K Bool) (f a : Nat) (As : List Nat) (pn pf : Nat) (P : List Nat) (i : Nat × Nat) :
    K (T2 × Pend2) :=
  telArg2 ops i.1 (Ck i) pn pf P (nodeArg ops i.1 (In i) f a) As.isEmpty fun S => wkM ops Wh In Ck f As S i

theorem isEmpty_map {α β : Type} (g : α → β) (l : List α) : (l.map g).isEmpty = l.isEmpty := by cases l <;> rfl

theorem wkM_tel (a : Nat) (As : List Nat) (pn pf : Nat) (P : List Nat) (i : Nat × Nat) : wkM ops Wh In Ck f (a :: As) (.tel pn pf P) i = taM ops Wh In Ck f a As pn pf P i := by
  unfold wkM taM
  rw [List.map_cons, walkT2, isEmpty_map]
  rfl

theorem wkM_nil (T : T2) (og : Pend2) (i : Nat × Nat) : wkM ops Wh In Ck f [] (.ty T og) i = pure (T, og) := by
  unfold wkM; rw [List.map_nil, walkT2]

theorem wkM_val (a : Nat) (As : List Nat) (t : Nat) (og : Pend2) (i : Nat × Nat) : wkM ops Wh In Ck f (a :: As) (.ty (.val t) og) i =
    (ensurePi2 (Wh i) t >>= fun w => K.read (fun s => telRd s w) >>= fun q => match q with
      | some (pn, pf) => taM ops Wh In Ck f a As pn pf [] i
      | none => walkPi2 ops i.1 (Ck i) (nodeArg ops i.1 (In i) f a) w fun T og => wkM ops Wh In Ck f As (.ty T og) i) := by
  unfold wkM taM
  rw [List.map_cons, walkT2, isEmpty_map]
  rfl

theorem wkM_lam (a : Nat) (As : List Nat) (n f0 : Nat) (og : Pend2) (i : Nat × Nat) : wkM ops Wh In Ck f (a :: As) (.ty (.lamTy n f0) og) i =
    walkLam2 ops i.1 (In i) (Ck i) (nodeArg ops i.1 (In i) f a) n f0 og fun T og => wkM ops Wh In Ck f As (.ty T og) i := by
  unfold wkM
  rw [List.map_cons, walkT2]
end

/-! ### The machine's side -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **`eval_n`** and **`evalw_n`** in the engine; an argument that is not used is 0. -/
theorem evalN_engw (hops : ops.OK) (hctx : CtxOK C Nm.prog Nm.exns) (hV : EnvN L) (wr : Bool)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {n src : Nat} {fr : FRec} {P : List Nat} {p : W} (hn : n < nn) (hf : fs.frames[src]? = some fr)
    (hA : ArgSrc C ty.sp b s.mem I p P) (hP : ∀ x ∈ P, x < fs.vals.size) :
    wp (lEvalN C wr (I.N n) (I.F src) p (nw P.length)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => EvalsN ops wr n src P fs v fs' ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨sp, hpool, hsp⟩ := h.pool
  have hb := h.top.hi
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hle := hpool.le
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  have hpa : PendAt C s.mem I fs.vals.size p P := ⟨hP, by have := hA.loc; omega, hA.at_, by have := hA.loc; omega⟩
  refine (evalN_wp hctx hops hV (fun wr cells N => hE wr cells ty N) _ cells s I fs n src fr P p (Nat.lt_succ_self _) hp hT hn hf hpa).imp ?_ fun _ _ _ x => x
  intro x s' hr
  refine (ResG.eng hV.fuel hCo hJ hp.evc hp.top hr ?_).imp ?_
  · rintro v fs' I' ⟨⟨K0, q1⟩, -⟩
    obtain ⟨c1, c2, c3, -, -, -, c7⟩ := NM.L2.evalN_sim hops hp.wf hp.cok hf hP (q1 K0 (Nat.le_refl _))
    exact ⟨c1, c2, c3, c7.t⟩
  · rintro v fs' I' ⟨⟨K0, q1⟩, q2⟩
    obtain ⟨-, -, -, c4, c5, -, -⟩ := NM.L2.evalN_sim hops hp.wf hp.cok hf hP (q1 K0 (Nat.le_refl _))
    exact ⟨⟨K0, q1⟩, ⟨c4, c5⟩, q2⟩

theorem EPre.ovf (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : ∃ w, ld32 C s.mem (I.N n <<< (2 : Nat)) = some w ∧ (w >>> (30 : Nat) = 3 ↔ ovfN fs n = true) := by
  obtain ⟨cells, hp, -⟩ := h.far; exact ovf_rd hp.evm.nod hn

theorem EPre.N32 (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : (I.N n).toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far; obtain ⟨S, F, hM⟩ := hp.evm.mach; exact hM.st.vf.ids.N_lt n hn
theorem EPre.F32 (h : EPre L T nn ty b s I fs) {f : Nat} (hf : f < fs.frames.size) : (I.F f).toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far; obtain ⟨S, F, hM⟩ := hp.evm.mach; exact hM.st.vf.ids.F_lt f hf
theorem EPre.V0 (h : EPre L T nn ty b s I fs) : I.V 0 = 0 := by
  obtain ⟨cells, hp, -⟩ := h.far; obtain ⟨S, F, hM⟩ := hp.evm.mach; exact hM.v0

/-- The block below the raised top, in numbers. -/
structure IaF (b b1 : W) (cnt : Nat) : Prop where
  lo : SSBn ≤ b.toNat
  al : b.toNat % 4 = 0
  up : b.toNat + 104 + 4 * cnt ≤ b1.toNat
  hi : b1.toNat ≤ SSE + 128

theorem IaF.k {b1 : W} {cnt : Nat} (h : IaF b b1 cnt) (k : W) (hk : k.toNat ≤ 104) : (b + k).toNat = b.toNat + k.toNat := by
  have := h.up; have := h.hi
  have : SSE = 148176367616 := rfl
  rw [BitVec.toNat_add]; omega

theorem IaF.og {b1 : W} {cnt : Nat} (h : IaF b b1 cnt) : OgOK (b + 88) b1 := by
  have := h.up; have := h.lo; have := h.al
  have e := h.k 88 (by decide)
  have e' : (88 : W).toNat = 88 := rfl
  exact ⟨by omega, by omega, by omega⟩

/-- **An open telescope in the block.** -/
structure TelB (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (fs : State) (b : W) (pn pf : Nat) (P : List Nat) : Prop where
  wpk : ld32 C m b = some (nw P.length)
  wpn : ld32 C m (b + 8) = some (I.N pn)
  wpf : ld32 C m (b + 16) = some (I.F pf)
  buf : ArgsAt C m (b + 24) (P.map I.V)
  og : ld32 C m (b + 88) = some 0
  len : P.length ≤ 16
  lt : ∀ x ∈ P, x < fs.vals.size
  fr : ∃ fr, fs.frames[pf]? = some fr
  nlt : pn < nn

theorem TelB.congr {m m' : W → W} {I' : IdMap} {fs' : State} {b1 : W} {cnt pn pf : Nat} {P : List Nat} (h : TelB C m I nn fs b pn pf P) (hF : IaF b b1 cnt) (hx : IdExt I I' fs) (hle : fs.Le fs')
    (hm : ∀ a : W, a.toNat % 4 = 0 → b.toNat ≤ a.toNat → a.toNat + 4 ≤ b.toNat + 104 → ld32 C m' a = ld32 C m a) : TelB C m' I' nn fs' b pn pf P := by
  have hal := hF.al; have hl := h.len
  have e8 := hF.k 8 (by decide); have e16 := hF.k 16 (by decide); have e24 := hF.k 24 (by decide); have e88 := hF.k 88 (by decide)
  have c8 : (8 : W).toNat = 8 := rfl
  have c16 : (16 : W).toNat = 16 := rfl
  have c24 : (24 : W).toNat = 24 := rfl
  have c88 : (88 : W).toNat = 88 := rfl
  obtain ⟨fr, hfr⟩ := h.fr
  have eV : P.map I'.V = P.map I.V := List.map_congr_left fun x hx' => hx.V x (h.lt x hx')
  refine ⟨(hm _ hal (Nat.le_refl _) (by omega)).trans h.wpk, ?_, ?_, ?_, (hm _ (by omega) (by omega) (by omega)).trans h.og, hl, fun x hx' => hle.vlt (h.lt x hx'), ⟨fr, hle.frames _ _ hfr⟩, h.nlt⟩
  · rw [hx.N]; exact (hm _ (by omega) (by omega) (by omega)).trans h.wpn
  · rw [hx.F _ (Array.getElem?_eq_some_iff.mp hfr).1]; exact (hm _ (by omega) (by omega) (by omega)).trans h.wpf
  · rw [eV]
    exact argsAt_congr h.buf fun a a1 a2 a3 => hm a a1 (by omega) (by rw [List.length_map] at a3; omega)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty1 ty2 : Gh} {b b1 : W} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I I1 I2 : IdMap} {fs fs1 fs2 : State} {c c1 c2 : Lsp} {D : List Nat} {N : Nat}

/-- **What holds throughout the walk.** -/
structure IaP (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (ty : Gh) (b b1 : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (c : Lsp) (D : List Nat) (N : Nat)
    (ty1 : Gh) (s1 : St σ) (I1 : IdMap) (fs1 : State) (c1 : Lsp) : Prop where
  le : c.Le c1
  mid : EMid (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty b b1 m φ I fs ty1 s1 I1 fs1
  args : ArgsAt C s1.mem (b + 104) (D.reverse.map I.N)
  num : IaF b b1 D.length
  clk : s1.clock ≤ N

theorem IaP.dec (h : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1) : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1.dec I1 fs1 c1 :=
  ⟨h.le, h.mid.dec, h.args, h.num, Nat.le_trans (Nat.sub_le _ _) h.clk⟩

theorem IaP.argK (h : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1) {m' : W → W}
    (hm : ∀ a : W, a.toNat % 4 = 0 → b.toNat + 104 ≤ a.toNat → a.toNat + 4 ≤ b1.toNat → ld32 C m' a = ld32 C s1.mem a) : ArgsAt C m' (b + 104) (D.reverse.map I.N) := by
  have e := h.num.k 104 (by decide)
  have e' : (104 : W).toNat = 104 := rfl
  have := h.num.up
  exact argsAt_congr h.args fun a a1 a2 a3 => hm a a1 (by omega) (by rw [List.length_map, List.length_reverse] at a3; omega)

theorem IaP.step (h : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1)
    (st : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) (hN : s2.clock ≤ N) :
    IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty2 s2 I2 fs2 c1 :=
  ⟨h.le, h.mid.step st, h.argK fun a a1 a2 a3 => st.keep a (by have := h.num.lo; omega) a1 a3, h.num, hN⟩

theorem IaP.og (h : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1) (hc : c1.Le c2)
    (st : OMid (lvlSvc hctx hD hX slot S) (T.withLsp c2) nn ty1 (b + 88) b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) (hN : s2.clock ≤ N) :
    IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty2 s2 I2 fs2 c2 := by
  have e := h.num.k 88 (by decide)
  have e' : (88 : W).toNat = 88 := rfl
  exact ⟨h.le.trans hc, h.mid.omid (by omega) st, h.argK fun a a1 a2 a3 => st.keepB a a1 (by have := h.num.lo; omega) (.inr ⟨by omega, a3⟩), h.num, hN⟩

/-- A word of the block is written. -/
theorem IaP.wr (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1) {p w : W} (h4 : p.toNat % 4 = 0) (h1 : b.toNat ≤ p.toNat) (h2 : p.toNat + 4 ≤ b.toNat + 104)
    (hw : w.toNat < 2 ^ 32) : ∃ m1, st32 C s1.mem p w = some m1 ∧ IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 { s1 with mem := m1 } I1 fs1 c1 ∧ ld32 C m1 p = some w ∧
      ∀ q : W, q.toNat % 4 = 0 → q ≠ p → ld32 C m1 q = ld32 C s1.mem q := by
  have := h.num.up; have := h.num.hi
  have ose : SSE = 148176367616 := rfl
  obtain ⟨m1, r1, r2, r3, r4⟩ := h.mid.wr hV h4 h1 h.num.lo (by omega) hw
  exact ⟨m1, r1, ⟨h.le, r2, h.argK fun a a1 a2 a3 => r4 a a1 (ne_of_toNat (by omega)), h.num, h.clk⟩, r3, r4⟩

theorem TelB.step {pn pf cnt : Nat} {P : List Nat} (h : TelB C s1.mem I1 nn fs1 b pn pf P) (hF : IaF b b1 cnt) (st : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    TelB C s2.mem I2 nn fs2 b pn pf P :=
  h.congr hF st.ext st.le fun a a1 a2 a3 => st.keep a (by have := hF.lo; omega) a1 (by have := hF.up; omega)

theorem TelB.src {pn pf cnt : Nat} {P : List Nat} (h : TelB C s1.mem I1 nn fs1 b pn pf P) (hF : IaF b b1 cnt) (sp : Nat) : ArgSrc C sp b1 s1.mem I1 (b + 24) P := by
  have e := hF.k 24 (by decide)
  have e' : (24 : W).toNat = 24 := rfl
  have := h.len; have := hF.up; have := hF.lo
  exact ⟨h.buf, .inr ⟨by omega, by omega⟩⟩

variable {Wh : Nat × Nat → Nat → K Nat} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool} {f n0 : Nat} {fs0 : State} {whole : Nat × Nat → K (T2 × Pend2)}

/-- **The walk has a type and its origin.** -/
def IaA (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (ty : Gh) (b b1 : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (c : Lsp) (D : List Nat) (N : Nat)
    (whole : Nat × Nat → K (T2 × Pend2)) (k : T2 → Pend2 → Nat × Nat → K (T2 × Pend2)) (t : W) (s1 : St σ) : Prop :=
  ∃ ty1 I1 fs1 c1 tt p, IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1 ∧ TyR I1 fs1 tt ∧ t = tyW I1 tt ∧ OgAt C s1.mem I1 fs1 c1.n (b + 88) tt p ∧ Goes whole fs (k tt p) fs1

/-- **The walk has an open telescope.** -/
def IaB (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (ty : Gh) (b b1 : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (c : Lsp) (D : List Nat) (N : Nat)
    (whole : Nat × Nat → K (T2 × Pend2)) (Q : State → Nat → List Nat → Prop) (k : Nat → Nat → List Nat → Nat × Nat → K (T2 × Pend2)) (s1 : St σ) : Prop :=
  ∃ ty1 I1 fs1 c1 pn pf P, IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1 ∧ TelB C s1.mem I1 nn fs1 b pn pf P ∧ Q fs1 pn P ∧ Goes whole fs (k pn pf P) fs1

/-- The telescope goes on. -/
def TelOn (fs : State) (pn : Nat) (P : List Nat) : Prop := (∃ pd pb, nodeRow fs pn = some (.pi pd pb)) ∧ P.length < 16

/-- The end of a telescope: it is evaluated. -/
theorem tel_end_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    {pn pf : Nat} {P As : List Nat} (h : IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1) (hB : TelB C s1.mem I1 nn fs1 b pn pf P) (hm : telMore fs1 pn P.length As.isEmpty = false)
    (hG : Goes whole fs (tkM (lvlOps slot) Wh In Ck f As pn pf P) fs1) {Q : SR → St σ → Prop} {g : W → SR}
    (hQ : ∀ t s2, IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f As (.ty t p)) t s2 → Q (g t) s2) :
    wp ((Fd C Nm.prog (nm [101, 118, 97, 108, 119, 95, 110]) [I1.N pn, I1.F pf, b + 24, nw P.length]).call (fun w => PM.pure (g w)) PM.throw) Q X s1 := by
  obtain ⟨fr, hfr⟩ := hB.fr
  rw [Fd_evalw_n hctx]
  refine wp_callC (N := N) h.clk (fun _ => evalN_engw (s := s1.dec) hops hctx hV true hE h.mid.pre.dec hB.nlt hfr (hB.src h.num _) hB.lt) ?_
  rintro _ s2 hc ⟨v, fs2, I2, ty2, ⟨⟨K0, q1⟩, q2, rfl⟩, q3⟩
  have q3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := q3
  refine wp_pure (hQ _ s2 ⟨ty2, I2, fs2, c1, .val v, none, h.step q3 hc, q2, rfl, (hB.step h.num q3).og, fun r fs' hr => hG r fs' ?_⟩)
  refine runs_rd (g := fun s => telMore s pn P.length As.isEmpty) (G := fun i more => match more with
    | true => K.snap >>= fun _ => wkM (lvlOps slot) Wh In Ck f As (.tel pn pf P) i
    | false => K.hook (evalN (lvlOps slot) true i.1 pn pf P) >>= fun c => wkM (lvlOps slot) Wh In Ck f As (.ty (.val c) none) i) ?_
  rw [hm]
  exact (runs_hook (k := fun k => evalN (lvlOps slot) true k pn pf P) q1).bind (g := fun i c => wkM (lvlOps slot) Wh In Ck f As (.ty (.val c) none) i) hr

theorem telMore_iff {s : State} {pb j : Nat} {last : Bool} : telMore s pb j last = true ↔ ∃ d b, nodeRow s pb = some (.pi d b) ∧ last = false ∧ ovfN s b = false ∧ j < 16 := by
  unfold telMore
  cases h : nodeRow s pb with
  | none => exact ⟨(fun q => nomatch q), (fun ⟨_, _, q, _⟩ => nomatch q)⟩
  | some r =>
    cases r with
    | pi d b =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨fun q => ⟨d, b, rfl, q.1.1, q.1.2, q.2⟩, fun ⟨_, _, e, q1, q2, q3⟩ => by cases e; exact ⟨⟨q1, q2⟩, q3⟩⟩
    | _ => exact ⟨(fun q => nomatch q), (fun ⟨_, _, q, _⟩ => nomatch q)⟩

set_option maxHeartbeats 2000000 in
/-- **A telescope that cannot go on is evaluated**, otherwise it stays open. -/
theorem iaP1_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    {a : Nat} {As : List Nat} {pend t av lsp hw cw nw' fw : W} {Q : SR → St σ → Prop}
    (h : (pend = 0 ∧ IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f (a :: As) (.ty t p)) t s1) ∨
      (pend = 1 ∧ IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun _ _ _ => True) (tkM (lvlOps slot) Wh In Ck f (a :: As)) s1))
    (hQA : ∀ t s2, IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f (a :: As) (.ty t p)) t s2 → Q (.norm (av :: iaL As.length 0 t lsp b hw cw nw' fw)) s2)
    (hQB : ∀ t s2, IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole TelOn (taM (lvlOps slot) Wh In Ck f a As) s2 → Q (.norm (av :: iaL As.length 1 t lsp b hw cw nw' fw)) s2) :
    wp (iaP1 C (iaL (As.length + 1) pend t lsp b hw cw nw' fw) av) Q X s1 := by
  have ei : nw (As.length + 1) - 1 = nw As.length := by
    rw [show nw (As.length + 1) = nw As.length + 1 from BitVec.ofNat_add _ _]; exact BitVec.add_sub_cancel _ _
  unfold iaP1
  rcases h with ⟨rfl, h⟩ | ⟨rfl, ty1, I1, fs1, c1, pb, pf, P, hP, hB, -, hG⟩
  · refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
    show Q (.norm (av :: (nw (As.length + 1) - 1) :: _)) s1
    rw [ei]; exact hQA t s1 h
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  have hpre := hP.mid.pre
  obtain ⟨r, tg, n1, n2, n3, -, -, n6⟩ := hpre.ntag hB.nlt
  refine wp_ev (a := I1.N pb) (by exact hB.wpn) (wp_ev (a := tg) (by exact n3) (wp_popS (wp_seqM (fun vs s' => s' = s1 ∧ ∃ st : W, vs = st :: I1.N pb :: av :: iaL As.length 1 t lsp b hw cw nw' fw ∧
    ((st = 0 ∧ TelOn fs1 pb P ∧ telMore fs1 pb P.length (a :: As).isEmpty = true) ∨ (st = 1 ∧ telMore fs1 pb P.length (a :: As).isEmpty = false))) ?_ ?_)))
  · refine wp_ite (fun q => wp_pure ⟨rfl, 1, ?_, .inr ⟨rfl, ?_⟩⟩) fun q => ?_
    · show 1 :: I1.N pb :: av :: (nw (As.length + 1) - 1) :: _ = _; rw [ei]; rfl
    · refine Bool.eq_false_iff.mpr fun e => ?_
      obtain ⟨d, b', e1, -⟩ := telMore_iff.mp e
      exact q (n6.mpr ⟨d, b', Option.some.inj (n1.symm.trans e1)⟩)
    have q : tg = 6 := Decidable.byContradiction q
    obtain ⟨pd, bb, rfl⟩ := n6.mp q
    obtain ⟨-, -, r3, -, r5⟩ := n2
    obtain ⟨wm, w1, w2⟩ := hpre.ovf r5
    refine wp_ev (a := I1.N bb) (by exact r3) (wp_ev (a := wm) (by exact w1) (wp_seqM (fun vs s' => s' = s1 ∧ ∃ st : W, vs = st :: I1.N pb :: av :: iaL As.length 1 t lsp b hw cw nw' fw ∧
      ((st = 0 ∧ ovfN fs1 bb = false) ∨ (st = 1 ∧ ovfN fs1 bb = true))) ?_ ?_))
    · refine wp_ite (fun q => wp_pure ⟨rfl, 1, ?_, .inr ⟨rfl, w2.mp q⟩⟩) fun q => wp_pure ⟨rfl, 0, ?_, .inl ⟨rfl, Bool.eq_false_iff.mpr fun e => q (w2.mpr e)⟩⟩
      · show 1 :: I1.N pb :: av :: (nw (As.length + 1) - 1) :: _ = _; rw [ei]; rfl
      · show 0 :: I1.N pb :: av :: (nw (As.length + 1) - 1) :: _ = _; rw [ei]; rfl
    rintro _ _ ⟨rfl, st, rfl, hst⟩
    refine wp_ev (a := nw P.length) (by exact hB.wpk) (wp_ite (fun q => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, ?_⟩⟩) fun q => wp_pure ⟨rfl, st, rfl, ?_⟩)
    · rw [BitVec.le_def, nw_toNat (by have := hB.len; omega), show (16 : W).toNat = 16 from rfl] at q
      refine Bool.eq_false_iff.mpr fun e => ?_
      obtain ⟨_, _, _, _, _, e4⟩ := telMore_iff.mp e
      omega
    · rw [BitVec.le_def, nw_toNat (by have := hB.len; omega), show (16 : W).toNat = 16 from rfl] at q
      rcases hst with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · exact .inl ⟨rfl, ⟨⟨pd, bb, n1⟩, by omega⟩, telMore_iff.mpr ⟨pd, bb, n1, rfl, ho, by omega⟩⟩
      · refine .inr ⟨rfl, Bool.eq_false_iff.mpr fun e => ?_⟩
        obtain ⟨d, b', e1, -, e3, -⟩ := telMore_iff.mp e
        cases e1.symm.trans n1
        rw [ho] at e3; cases e3
  rintro _ _ ⟨rfl, st, rfl, hst⟩
  rcases hst with ⟨rfl, hon, hmore⟩ | ⟨rfl, hmore⟩
  · refine wp_ite (fun _ => wp_pure (hQB t _ ⟨ty1, I1, fs1, c1, pb, pf, P, hP, hB, hon, fun r fs' hr => hG r fs' ?_⟩)) fun q => absurd rfl q
    refine runs_rd (g := fun s => telMore s pb P.length (a :: As).isEmpty) (G := fun i more => match more with
      | true => K.snap >>= fun _ => wkM (lvlOps slot) Wh In Ck f (a :: As) (.tel pb pf P) i
      | false => K.hook (evalN (lvlOps slot) true i.1 pb pf P) >>= fun c => wkM (lvlOps slot) Wh In Ck f (a :: As) (.ty (.val c) none) i) ?_
    rw [hmore]
    exact runs_sn (G := fun i _ => wkM (lvlOps slot) Wh In Ck f (a :: As) (.tel pb pf P) i) (hr.eq fun i => by rw [wkM_tel])
  · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
    refine wp_seqM (fun vs s2 => ∃ t', vs = 1 :: I1.N pb :: av :: iaL As.length 1 t' lsp b hw cw nw' fw ∧
      IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f (a :: As) (.ty t p)) t' s2) ?_ ?_
    · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
      refine wp_ev (a := I1.F pf) (by exact hB.wpf) (wp_ev (a := nw P.length) (by exact hB.wpk) ?_)
      exact tel_end_wp hops hV hE hP hB hmore hG (g := fun w => .norm (1 :: I1.N pb :: av :: iaL As.length 1 w lsp b hw cw nw' fw)) fun t s2 q => ⟨t, rfl, q⟩
    rintro _ s2 ⟨t', rfl, q⟩
    exact wp_pure (hQA t' s2 q)

theorem walkPi2_eq {γ : Type} (ops : AtomOps) (k : Nat) (chk2 : T2 → Nat → K Bool) (g : WArg) (w : Nat) (cont : T2 → Pend2 → K γ) :
    walkPi2 ops k chk2 g w cont = walkPi2 ops k chk2 g w (fun t p => pure (t, p)) >>= fun q => cont q.1 q.2 := by
  unfold walkPi2
  rw [kbind_assoc]
  congr 1; funext r
  cases r with
  | pi pn pf =>
    dsimp only
    rw [kbind_assoc]
    congr 1; funext nr
    split
    · simp only [kbind_assoc]
      congr 1; funext _; congr 1; funext Ta; congr 1; funext d; congr 1; funext r
      cases r with
      | false => rfl
      | true => dsimp only; simp only [kbind_assoc, kpure_bind]
    · rfl
  | _ => rfl

theorem walkLam2_cont {γ : Type} (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K T2) (chk2 : T2 → Nat → K Bool) (g : WArg) (n f : Nat) (og : Pend2) (cont : T2 → Pend2 → K γ) :
    walkLam2 ops k inf2 chk2 g n f og cont = walkLam2 ops k inf2 chk2 g n f og (fun t p => pure (t, p)) >>= fun q => cont q.1 q.2 := by
  rw [walkLam2_eq, walkLam2_eq, kbind_assoc]
  congr 1; funext nr
  split
  · simp only [kbind_assoc]
    congr 1; funext _; congr 1; funext Ta; congr 1; funext d; congr 1; funext r
    cases r with
    | false => rfl
    | true => dsimp only; simp only [kbind_assoc, kpure_bind]
  · rfl

theorem read_bind_at {α β : Type} (g : State → α) (G : α → K β) (s : State) : (K.read g >>= G) s = G (g s) s := by
  show NM.L2.K.bind (K.read g) G s = _
  unfold NM.L2.K.bind K.read
  dsimp only
  cases G (g s) s <;> rfl

/-- `ensure_pi` with its check. -/
theorem runs_ensPi {wh : Nat × Nat → Nat → K Nat} {t w n f : Nat} (h : Runs (fun i => ensPi (wh i) t) fs w fs1) (hw : fs1.vals[w]? = some (.pi n f)) : Runs (fun i => ensurePi2 (wh i) t) fs w fs1 := by
  have h0 : Runs (fun i => if (rowD fs t).kind = 6 then pure t else wh i t) fs w fs1 := Runs.eq h fun i => (read_bind_at (fun s => (rowD s t).kind) (fun kd => if kd = 6 then pure t else wh i t) fs).symm
  unfold ensurePi2
  refine runs_rd (g := fun s => (rowD s t).kind) (G := fun i k => if k = 6 then pure t else wh i t >>= fun w => K.read (fun s => (rowD s w).kind) >>= fun k' => if k' = 6 then pure w else K.fail .internal) ?_
  by_cases hk : (rowD fs t).kind = 6
  · exact runs_if hk (h0.eq fun i => by rw [ite_eq_left hk])
  · refine runs_el hk ((h0.eq fun i => by rw [ite_eq_right hk]).bind (g := fun i w => K.read (fun s => (rowD s w).kind) >>= fun k' => if k' = 6 then pure w else K.fail .internal) ?_)
    refine runs_rd (g := fun s => (rowD s w).kind) (G := fun i k' => if k' = 6 then pure w else K.fail .internal) (runs_if ?_ (Runs.pure _ _))
    rw [NM.L2.rowD_of hw]; rfl

theorem OgAt.val {m : W → W} {cn t : Nat} {og : W} {p : Pend2} (h : OgAt C m I fs cn og (.val t) p) : ld32 C m og = some 0 := by
  cases p with
  | none => exact h
  | some q => obtain ⟨_, _, e, -⟩ := h; cases e

variable {Sx : Nat → NM.L2.Steps} {Cv : Nat × Nat → Nat → Nat → K Bool}

set_option maxHeartbeats 4000000 in
/-- **Without a telescope** the type is made a `∀`; one is opened there, or the argument is a step of its own. -/
theorem iaP2_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hSu : SubIn C T) (hF : LspFree T)
    {a : Nat} {As : List Nat} (ha : a < nn) {fr : FRec} (hf : fs.frames[f]? = some fr) {pend t lsp hw cw nw' : W} {Q : SR → St σ → Prop}
    (h : (pend = 0 ∧ IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f (a :: As) (.ty t p)) t s1) ∨
      (pend = 1 ∧ IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole TelOn (taM (lvlOps slot) Wh In Ck f a As) s1))
    (hQA : ∀ t s2, IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f As (.ty t p)) t s2 → Q (.cont (I.N a :: iaL As.length 0 t lsp b hw cw nw' (I.F f))) s2)
    (hQB : ∀ t s2, IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole TelOn (taM (lvlOps slot) Wh In Ck f a As) s2 → Q (.norm (I.N a :: iaL As.length 1 t lsp b hw cw nw' (I.F f))) s2) :
    wp (iaP2 C (I.N a :: iaL As.length pend t lsp b hw cw nw' (I.F f))) Q X s1 := by
  unfold iaP2
  rcases h with ⟨rfl, ty1, I1, fs1, c1, tt, p, hP, htt, rfl, hO, hgo⟩ | ⟨rfl, h⟩
  rotate_left
  · exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (hQB t s1 h)
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  have hfl := (Array.getElem?_eq_some_iff.mp hf).1
  -- the step of `infer_app_step`
  have fin : ∀ {ty2 : Gh} {s2 : St σ} {I2 : IdMap} {fs2 : State} {c2 : Lsp} {w x : W} {ks : Nat × Nat → K (T2 × Pend2)}, IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty2 s2 I2 fs2 c2 →
      (s2.dec.clock ≤ N → wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112, 95, 115, 116, 101, 112]) [w, I.N a, I.F f, 1, b + 88])
        (WRes hctx hD hX slot S T nn ty2 (b + 88) b1 s2.mem s2.ffi I2 fs2 c2 ks) X s2.dec) →
      (∀ tt p fs3, Runs ks fs2 (tt, p) fs3 → Goes whole fs (fun i => wkM (lvlOps slot) Wh In Ck f As (.ty tt p) i) fs3) →
      wp ((fun x => if x.getD 3 0 = 0 then
        ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112, 95, 115, 116, 101, 112]) [x.getD 0 0, x.getD 1 0, x.getD 12 0, x.getD 13 0, x.getD 6 0]).call
          (fun w => PM.pure (SR.norm (x.set 7 w))) PM.throw).seqS fun x => PM.pure (SR.cont x) else PM.pure (SR.norm x) : List W → PM σ SR) (w :: I.N a :: iaL As.length 0 x lsp b hw cw nw' (I.F f))) (popQ List.tail Q) X s2 := by
    intro ty2 s2 I2 fs2 c2 w x ks hP2 hstep hgo2
    refine wp_ite (fun _ => wp_seqS ?_) fun q => absurd rfl q
    refine wp_callC (N := N) hP2.clk (Q' := WRes hctx hD hX slot S T nn ty2 (b + 88) b1 s2.mem s2.ffi I2 fs2 c2 ks) (fun hl => hstep (Nat.le_of_lt hl)) ?_
    rintro _ s3 hc3 ⟨tt, p, fs3, I3, ty3, c3, a1, a2, rfl, a4, a5, a6⟩
    exact wp_pure (wp_pure (hQA _ s3 ⟨ty3, I3, fs3, c3, tt, p, hP2.og a4 a6 hc3, a2, rfl, a5, hgo2 tt p fs3 a1⟩))
  cases tt with
  | lamTy n f0 =>
    have h0 : I1.T n f0 ≠ 0 := htt.1
    obtain ⟨-, dn, bn, hn⟩ := id htt
    have hR := hP.mid.pre.lmRd h0 hn
    refine wp_callC (N := N) hP.clk (fun _ => ensure_pi_id_wp (s := s1.dec) hctx hR.tag (.inr rfl)) ?_
    rintro _ s2 hc2 ⟨rfl, e1, e2⟩
    have e1 : s2.mem = s1.mem := e1
    have e2 : s2.ffi = s1.ffi := e2
    have hP2 := hP.step ((EStep.refl hP.mid.pre).at (s' := s2) e1 e2) hc2
    refine wp_ev (a := 10) (by show ld8 C s2.mem _ = _; rw [e1]; exact hR.tag) (wp_popS (wp_seqS (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ?_)))
    refine fin (ks := fun i => walkLam2 (lvlOps slot) i.1 (In i) (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) n f0 p fun t p => pure (t, p)) hP2 (fun hl => ?_) fun tt p' fs3 r1 r fs' r2 => hgo r fs' ?_
    · rw [← hP2.mid.ext.N, ← hP2.mid.ext.F f hfl]
      exact app_step_lam_wp (s := s2.dec) H hG hSu hF hl hP2.mid.pre.dec hP2.num.og htt (by show OgAt C s2.mem _ _ _ _ _ _; rw [e1]; exact hO) ha (hP2.mid.le.frames _ _ hf)
    · refine (r1.bind (g := fun i q => wkM (lvlOps slot) Wh In Ck f As (.ty q.1 q.2) i) r2).eq fun i => ?_
      show wkM _ _ _ _ _ _ _ i fs1 = _
      rw [wkM_lam, walkLam2_cont]
  | val tv =>
    refine wp_callC (N := N) hP.clk (fun hl => ensure_pi_wp (s := s1.dec) hctx (hWn c1) hWh (Nat.le_of_lt hl) hP.mid.pre.dec htt) ?_
    rintro _ s2 hc2 ⟨w, fs2, I2, ty2, ⟨r1, hwv, ⟨pn, pf, hrw⟩, rfl⟩, st⟩
    have st : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st
    have hP2 := hP.step st hc2
    have hp2 := hP2.mid.pre
    have hog : ld32 C s2.mem (b + 88) = some 0 := by
      have o := hP.num.og
      exact (st.keep _ o.lo o.al (by have := o.hi; omega)).trans hO.val
    obtain ⟨pd, pb, hnp⟩ : ∃ pd pb, nodeRow fs2 pn = some (.pi pd pb) := by
      obtain ⟨⟨e, pd, pb, he, her⟩, -⟩ := hp2.wf.rows w _ hrw
      exact ⟨pd, pb, by unfold nodeRow; rw [he]; exact congrArg some her⟩
    have hk := hp2.piRdOf hwv hrw hnp
    obtain ⟨r3, r4, -⟩ := hp2.vrow hwv.1 hrw rfl
    obtain ⟨ro, -, q1, q2, -⟩ := hp2.ntag (n := pn) (by
      obtain ⟨e, he, -⟩ := NM.L2.nodeRow_get hnp
      obtain ⟨cells, hp, -⟩ := hp2.far
      exact hp.evm.nod.sz ▸ (Array.getElem?_eq_some_iff.mp he).1)
    have hpn : pn < nn := by
      obtain ⟨e, he, -⟩ := NM.L2.nodeRow_get hnp
      obtain ⟨cells, hp, -⟩ := hp2.far
      exact hp.evm.nod.sz ▸ (Array.getElem?_eq_some_iff.mp he).1
    cases hnp.symm.trans q1
    obtain ⟨-, -, q2, -, -⟩ := q2
    obtain ⟨w1, w2, w3⟩ := hp2.ovf hpn
    obtain ⟨w4, w5, w6⟩ := hp2.ovf hk.blt
    refine wp_ev (a := 9) (by exact hk.tag) ?_
    have hgo2 : ∀ {q : Option (Nat × Nat)}, telRd fs2 w = q → Goes whole fs (fun i => match q with
        | some (pn, pf) => taM (lvlOps slot) Wh In Ck f a As pn pf [] i
        | none => walkPi2 (lvlOps slot) i.1 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) w fun T og => wkM (lvlOps slot) Wh In Ck f As (.ty T og) i) fs2 := by
      rintro _ rfl r fs' hr
      refine hgo r fs' (Runs.eq ?_ fun i => congrFun (wkM_val (ops := lvlOps slot) a As tv p i) fs1)
      refine (runs_ensPi r1 hrw).bind (g := fun i w => K.read (fun s => telRd s w) >>= fun q => match q with
        | some (pn, pf) => taM (lvlOps slot) Wh In Ck f a As pn pf [] i
        | none => walkPi2 (lvlOps slot) i.1 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) w fun T og => wkM (lvlOps slot) Wh In Ck f As (.ty T og) i) ?_
      exact runs_rd (g := fun s => telRd s w) (G := fun i q => match q with
        | some (pn, pf) => taM (lvlOps slot) Wh In Ck f a As pn pf [] i
        | none => walkPi2 (lvlOps slot) i.1 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) w fun T og => wkM (lvlOps slot) Wh In Ck f As (.ty T og) i) hr
    have htel : telRd fs2 w = if ovfN fs2 pn = true ∨ ovfN fs2 pb = true then none else some (pn, pf) := by
      unfold telRd; rw [NM.L2.rowD_of hrw]; dsimp only; rw [hnp]
    have single : telRd fs2 w = none → ∀ {x : W}, wp ((fun x => if x.getD 3 0 = 0 then
        ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112, 95, 115, 116, 101, 112]) [x.getD 0 0, x.getD 1 0, x.getD 12 0, x.getD 13 0, x.getD 6 0]).call
          (fun w => PM.pure (SR.norm (x.set 7 w))) PM.throw).seqS fun x => PM.pure (SR.cont x) else PM.pure (SR.norm x) : List W → PM σ SR) (I2.V w :: I.N a :: iaL As.length 0 x lsp b hw cw nw' (I.F f))) (popQ List.tail Q) X s2 := by
      intro e x
      refine fin (ks := fun i => walkPi2 (lvlOps slot) i.1 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) w fun t p => pure (t, p)) hP2 (fun hl => ?_) fun tt p' fs3 r1 r fs' r2 => hgo2 e r fs' ?_
      · rw [← hP2.mid.ext.N, ← hP2.mid.ext.F f hfl]
        exact app_step_pi_wp (s := s2.dec) H hG hl hp2.dec hP2.num.og hwv hrw ha (hP2.mid.le.frames _ _ hf)
      · refine (r1.bind (g := fun i q => wkM (lvlOps slot) Wh In Ck f As (.ty q.1 q.2) i) r2).eq fun i => ?_
        show walkPi2 _ _ _ _ _ _ fs2 = _
        rw [walkPi2_eq]
    refine wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q))
    refine wp_ev (a := I2.N pn) (by exact r3) (wp_ev (a := w1) (by exact w2) (wp_ite (fun q => wp_pure ?_) fun q => ?_))
    · have := single (by rw [htel, ite_eq_left (.inl (w3.mp q))]) (x := tyW I1 (.val tv))
      exact this
    refine wp_ev (a := I2.N pb) (by exact q2) (wp_ev (a := w4) (by exact w5) (wp_ite (fun q' => wp_pure ?_) fun q' => ?_))
    · have := single (by rw [htel, ite_eq_left (.inr (w6.mp q'))]) (x := tyW I1 (.val tv))
      exact this
    have e : telRd fs2 w = some (pn, pf) := by
      rw [htel, ite_eq_right]; rintro (e | e)
      · exact q (w3.mpr e)
      · exact q' (w6.mpr e)
    -- a telescope is opened
    have hal := hP2.num.al
    have e8 := hP2.num.k 8 (by decide); have e16 := hP2.num.k 16 (by decide); have e24 := hP2.num.k 24 (by decide); have e88 := hP2.num.k 88 (by decide)
    have c8 : (8 : W).toNat = 8 := rfl
    have c16 : (16 : W).toNat = 16 := rfl
    have c24 : (24 : W).toNat = 24 := rfl
    have c88 : (88 : W).toNat = 88 := rfl
    obtain ⟨frp, hfrp⟩ := hk.fr
    have u1 := hP2.num.up; have u2 := hP2.num.hi
    have ose : SSE = 148176367616 := rfl
    obtain ⟨m1, x1, x2, x3, x4⟩ := hP2.wr H.env (p := b) (w := 0) hal (Nat.le_refl _) (by omega) (by decide)
    obtain ⟨m2, y1, y2, y3, y4⟩ := x2.wr H.env (p := b + 8) (w := I2.N pn) (by omega) (by omega) (by omega) (hp2.N32 hpn)
    obtain ⟨m3, z1, z2, z3, z4⟩ := y2.wr H.env (p := b + 16) (w := I2.F pf) (by omega) (by omega) (by omega) (hp2.F32 (Array.getElem?_eq_some_iff.mp hfrp).1)
    refine wp_upd (by exact x1) (wp_upd (by exact y1) (wp_ev (a := I2.F pf) ?_ (wp_upd (by exact z1) (wp_pure ?_))))
    · obtain ⟨r5, r6, -⟩ := y2.mid.pre.vrow hwv.1 hrw rfl
      exact r6
    refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
    refine hQB _ _ ⟨ty2, I2, fs2, c1, pn, pf, [], z2, ⟨?_, ?_, z3, ⟨by omega, by show _ + 4 * 0 < _; omega, (fun j x hj => nomatch hj)⟩, ?_, by decide, (fun x hx => nomatch hx), ⟨frp, hfrp⟩, hpn⟩,
      ⟨⟨pd, pb, hnp⟩, by decide⟩, hgo2 e⟩
    · exact (z4 b hal (ne_of_toNat (by omega))).trans ((y4 b hal (ne_of_toNat (by omega))).trans x3)
    · exact (z4 _ (by omega) (ne_of_toNat (by omega))).trans y3
    · exact (z4 _ (by omega) (ne_of_toNat (by omega))).trans ((y4 _ (by omega) (ne_of_toNat (by omega))).trans ((x4 _ (by omega) (ne_of_toNat (by omega))).trans hog))

set_option maxHeartbeats 4000000 in
/-- **An argument of an open telescope**: its type against the domain, its value into the block. -/
theorem iaP3_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N)
    {a : Nat} {As : List Nat} (ha : a < nn) {fr : FRec} (hf : fs.frames[f]? = some fr) {t lsp hw cw nw' : W} {Q : SR → St σ → Prop}
    (h : IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole TelOn (taM (lvlOps slot) Wh In Ck f a As) s1)
    (hQB : ∀ s2, IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun _ _ _ => True) (tkM (lvlOps slot) Wh In Ck f As) s2 → Q (.norm (I.N a :: iaL As.length 1 t lsp b hw cw nw' (I.F f))) s2) :
    wp (iaP3 C (I.N a :: iaL As.length 1 t lsp b hw cw nw' (I.F f))) Q X s1 := by
  obtain ⟨ty1, I1, fs1, c1, pn, pf, P, hP, hB, ⟨⟨pd, pb, hnp⟩, hlen⟩, hgo⟩ := h
  have hfl := (Array.getElem?_eq_some_iff.mp hf).1
  have eN1 := hP.mid.ext.N
  have eF1 := hP.mid.ext.F f hfl
  obtain ⟨frp, hfrp⟩ := hB.fr
  -- the rows of the telescope's node, in any later state
  have node : ∀ {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : State}, EPre (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty' b1 s' I' fs' → fs1.Le fs' → I'.N = I1.N →
      ld32 C s'.mem (I1.N pn <<< (4 : Nat)) = some (I'.N pd) ∧ ld32 C s'.mem (I1.N pn <<< (4 : Nat) + 4) = some (I'.N pb) ∧ pd < nn ∧ pb < nn := by
    intro ty' s' I' fs' hp hle e
    obtain ⟨r, tg, n1, n2, -⟩ := hp.ntag hB.nlt
    cases (nodeRow_le hle hnp).symm.trans n1
    rw [← e]
    exact ⟨n2.2.1, n2.2.2.1, n2.2.2.2.1, n2.2.2.2.2⟩
  unfold iaP3
  refine wp_ev (a := I1.N pn) (by exact hB.wpn) (wp_popS (wp_seqM (fun vs s2 => ∃ ta d fsa fsb fs2 I2 ty2, vs = I1.N pn :: I.N a :: iaL As.length 1 t lsp b hw cw nw' (I.F f) ∧ s2.clock ≤ N ∧
    Runs (fun i => In i a f) fs1 ta fsa ∧ Runs (fun i => K.lift (evalN (lvlOps slot) false i.1 pd pf P)) fsa d fsb ∧ Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fsb true fs2 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) ?_ ?_))
  · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
    refine wp_callC (N := N) hP.clk (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty1 b1 s1.mem s1.ffi I1 fs1 (fun t fs' I' => Runs (fun i => In i a f) fs1 t fs' ∧ TyR I' fs' t ∧ x = tyW I' t) s')
      (fun hl => by
        show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N a, I.F f, 1]) _ _ _
        rw [← eN1, ← eF1]
        exact H.inf c1 ty1 b1 s1.dec I1 fs1 a f fr hl hP.mid.pre.dec ha (hP.mid.le.frames _ _ hf)) ?_
    rintro _ s2 hc2 ⟨ta, fsa, Ia, tya, ⟨q1, q2, rfl⟩, q3⟩
    have hBa := hB.step hP.num q3
    obtain ⟨n1, -, n3, -⟩ := node q3.pre q3.le q3.ext.N
    refine wp_ev (a := Ia.N pd) (by exact n1) (wp_ev (a := Ia.F pf) (by exact hBa.wpf) (wp_ev (a := nw P.length) (by exact hBa.wpk) (wp_popS ?_)))
    rw [Fd_eval_n hctx]
    refine wp_callC (N := N) hc2 (fun _ => evalN_engw (s := s2.dec) H.ops hctx H.env false H.ev q3.pre.dec n3 (q3.le.frames _ _ hfrp) (hBa.src hP.num _) hBa.lt) ?_
    rintro _ s3 hc3 ⟨d, fsb, Ib, tyb, ⟨⟨K0, u1⟩, u2, rfl⟩, u3⟩
    have u3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn tya b1 s2.mem s2.ffi Ia fsa tyb s3 Ib fsb := u3
    have q3b := q3.trans u3
    obtain ⟨v1, v2⟩ := q2.step u3
    refine wp_popS (wp_callC (N := N) hc3 (Q' := fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn tyb b1 s3.mem s3.ffi Ib fsb
      (fun (_ : Unit) fs' _ => Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fsb true fs') s') (fun hl => by
        show wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 97, 114, 103]) [I.N a, I.F f, tyW Ia ta, Ib.V d]) _ _ _
        rw [← v2, ← eN1, ← eF1, ← q3b.ext.N, ← q3b.ext.F f (Array.getElem?_eq_some_iff.mp (hP.mid.le.frames _ _ hf)).1]
        exact check_arg_wp (s := St.dec _) H (Nat.le_of_lt hl) q3b.pre.dec ha (q3b.le.frames _ _ (hP.mid.le.frames _ _ hf)) v1 u2) ?_)
    rintro _ s4 hc4 ⟨-, fs2, I2, ty2, w1, w2⟩
    exact wp_pure ⟨ta, d, fsa, fsb, fs2, I2, ty2, rfl, hc4, q1, runs_lift (m := fun k => evalN (lvlOps slot) false k pd pf P) u1, w1, q3b.trans w2⟩
  rintro _ s2 ⟨ta, d, fsa, fsb, fs2, I2, ty2, rfl, hc2, run1, run2, run3, st2⟩
  obtain ⟨-, n2, -, n4⟩ := node st2.pre st2.le st2.ext.N
  obtain ⟨wm, m1, m2⟩ := st2.pre.nm1 n4
  refine wp_ev (a := I2.N pb) (by exact n2) (wp_ev (a := wm) (by exact m1) (wp_popS (wp_seqM (fun vs s3 => ∃ va xw fs3 I3 ty3, vs = I2.N pb :: xw :: I1.N pn :: I.N a :: iaL As.length 1 t lsp b hw cw nw' (I.F f) ∧ s3.clock ≤ N ∧
    va < fs3.vals.size ∧ xw = I3.V va ∧ xw.toNat < 2 ^ 32 ∧ Runs (fun i => if usesVar fs2 pb = true then (nodeArg (lvlOps slot) i.1 (In i) f a).val else (nodeArg (lvlOps slot) i.1 (In i) f a).val0) fs2 va fs3 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty2 b1 s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hu := m2.mp q
      exact wp_pure ⟨0, 0, fs2, I2, ty2, rfl, hc2, NM.L2.lt_of_get st2.pre.wf.v0, st2.pre.V0.symm, by decide, runs_el (by rw [hu]; decide) (Runs.pure 0 fs2), .refl st2.pre⟩
    · have hu : usesVar fs2 pb = true := by cases e : usesVar fs2 pb with | true => rfl | false => exact absurd (m2.mpr e) q
      rw [Fd_eval hctx]
      refine wp_callC (N := N) hc2 (Q' := fun y s3 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty2 b1 s2.mem s2.ffi I2 fs2 (fun v fs' I' => (Evals (lvlOps slot) false a f fs2 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s3)
        (fun _ => by
          show wp (Nm.l_eval C (I.N a) (I.F f)) _ _ _
          rw [← eN1, ← eF1, ← st2.ext.N, ← st2.ext.F f (Array.getElem?_eq_some_iff.mp (hP.mid.le.frames _ _ hf)).1]
          exact eval_eng (s := St.dec _) H.ops H.env H.ev st2.pre.dec ha (st2.le.frames _ _ (hP.mid.le.frames _ _ hf))) ?_
      rintro _ s3 hc3 ⟨va, fs3, I3, ty3, ⟨⟨⟨K0, q1⟩, q2⟩, rfl⟩, q3⟩
      exact wp_pure ⟨va, _, fs3, I3, ty3, rfl, hc3, q2.2, rfl, q3.pre.vlt q2, runs_if hu (runs_lift (m := fun k => NM.L2.eval (lvlOps slot) false k a f) q1), q3⟩
  rintro _ s3 ⟨va, xw, fs3, I3, ty3, rfl, hc3, hva, hxw, hx32, run4, st3⟩
  have st23 := st2.trans st3
  have hP3 := hP.step st23 hc3
  have hB3 := hB.step hP.num st23
  have hal := hP3.num.al
  have e8 := hP3.num.k 8 (by decide); have e24 := hP3.num.k 24 (by decide); have e16 := hP3.num.k 16 (by decide); have e88 := hP3.num.k 88 (by decide)
  have c8 : (8 : W).toNat = 8 := rfl
  have c16 : (16 : W).toNat = 16 := rfl
  have c24 : (24 : W).toNat = 24 := rfl
  have c88 : (88 : W).toNat = 88 := rfl
  have u1 := hP3.num.up; have u2 := hP3.num.hi
  have ose : SSE = 148176367616 := rfl
  have es := slot4_toNat (b := b + 24) (j := P.length) (n := P.length) (by omega) (Nat.le_refl _)
  have ea : b + 24 + nw P.length <<< (2 : Nat) = slot4 (b + 24) P.length := by rw [slot4_shift, nw_toNat (by omega)]
  have en : nw P.length + 1 = nw (P.length + 1) := (BitVec.ofNat_add _ _).symm
  obtain ⟨m1, x1, x2, x3, x4⟩ := hP3.wr H.env (p := slot4 (b + 24) P.length) (w := xw) (by omega) (by omega) (by omega) hx32
  obtain ⟨m2, y1, y2, y3, y4⟩ := x2.wr H.env (p := b) (w := nw (P.length + 1)) hal (Nat.le_refl _) (by omega) (by rw [nw_toNat (by omega)]; omega)
  obtain ⟨m3, z1, z2, z3, z4⟩ := y2.wr H.env (p := b + 8) (w := I2.N pb) (by omega) (by omega) (by omega) (st2.pre.N32 n4)
  refine wp_ev (a := nw P.length) (by exact hB3.wpk) (wp_upd (m := m1) (by show st32 C s3.mem (b + 24 + nw P.length <<< (2 : Nat)) xw = _; rw [ea]; exact x1)
    (wp_upd (m := m2) (by show st32 C m1 b (nw P.length + 1) = _; rw [en]; exact y1) (wp_upd (m := m3) (by exact z1) (wp_pure ?_))))
  have hl : (P.map I3.V).length = P.length := List.length_map _
  have far : ∀ q : W, q.toNat % 4 = 0 → q ≠ slot4 (b + 24) P.length → q ≠ b → q ≠ b + 8 → ld32 C m3 q = ld32 C s3.mem q := fun q a1 a2 a3 a4 => (z4 q a1 a4).trans ((y4 q a1 a3).trans (x4 q a1 a2))
  refine hQB _ ⟨ty3, I3, fs3, c1, pb, pf, P ++ [va], z2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨frp, st23.le.frames _ _ hfrp⟩, n4⟩, trivial, fun r fs' hr => hgo r fs' ?_⟩
  · rw [List.length_append, List.length_singleton]; exact (z4 b hal (ne_of_toNat (by omega))).trans y3
  · rw [st3.ext.N]; exact z3
  · exact (far _ (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans hB3.wpf
  · rw [List.map_append]
    refine argsAt_congr (argsAt_snoc (m' := m1) (w := I3.V va) hB3.buf (by rw [hl]; omega) (by rw [hl, ← hxw]; exact x3) (by rw [hl]; exact x4)) fun q a1 a2 a3 => ?_
    exact (z4 q a1 (ne_of_toNat (by omega))).trans (y4 q a1 (ne_of_toNat (by omega)))
  · exact (far _ (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans hB3.og
  · rw [List.length_append, List.length_singleton]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hB3.lt x hx
    · rw [List.mem_singleton.mp hx]; exact hva
  -- the model's side
  unfold taM telArg2
  refine runs_rd (g := fun s => nodeRow s pn) (G := fun i nr => match nr with
    | some (.pi pd pb) => _
    | _ => K.fail .internal) ?_
  rw [hnp]
  refine runs_sn (run1.bind (g := fun i Ta => _ >>= _) (run2.bind (g := fun i d => _ >>= _) (runs_chk run3 ?_)))
  refine runs_rd (g := fun s => usesVar s pb) (G := fun i u => _ >>= _) (run4.bind (g := fun i va => _ >>= _) ?_)
  refine hr.eq fun i => ?_
  unfold tkM
  rw [List.length_append, List.length_singleton]
  rfl

theorem telMore_last {s : State} {pb j : Nat} : telMore s pb j true = false := Bool.eq_false_iff.mpr fun e => by obtain ⟨_, _, _, q, _⟩ := telMore_iff.mp e; cases q

/-- **The end of the walk**: an open telescope is evaluated. -/
theorem iaP4_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    {pend t lsp hw cw nw' fw : W} {Q : SR → St σ → Prop}
    (h : (pend = 0 ∧ IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f [] (.ty t p)) t s1) ∨
      (pend = 1 ∧ IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun _ _ _ => True) (tkM (lvlOps slot) Wh In Ck f []) s1))
    (hQ : ∀ t s2, IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f [] (.ty t p)) t s2 → Q (.norm (iaL 0 pend t lsp b hw cw nw' fw)) s2) :
    wp (iaP4 C (iaL 0 pend t lsp b hw cw nw' fw)) Q X s1 := by
  unfold iaP4
  rcases h with ⟨rfl, h⟩ | ⟨rfl, ty1, I1, fs1, c1, pb, pf, P, hP, hB, -, hG⟩
  · exact wp_ite (fun _ => wp_pure (hQ t s1 h)) fun q => absurd rfl q
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  refine wp_ev (a := I1.N pb) (by exact hB.wpn) (wp_ev (a := I1.F pf) (by exact hB.wpf) (wp_ev (a := nw P.length) (by exact hB.wpk) ?_))
  exact tel_end_wp hops hV hE hP hB telMore_last hG (g := fun w => .norm (iaL 0 1 w lsp b hw cw nw' fw)) hQ

/-- The loop's body. -/
noncomputable def iaBody (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 8 0 + 104 + (x.set 0 (x.getD 0 0 - 1)).getD 0 0 <<< (2 : Nat))) fun v =>
    PM.popS List.tail ((iaP1 C x v).seqS fun x => (iaP2 C x).seqS fun x => iaP3 C x)

theorem IaA.dec {k : T2 → Pend2 → Nat × Nat → K (T2 × Pend2)} {t : W} (h : IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole k t s1) : IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole k t s1.dec := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h; exact ⟨a1, a2, a3, a4, a5, a6, a7.dec, a8⟩
theorem IaB.dec {Q : State → Nat → List Nat → Prop} {k : Nat → Nat → List Nat → Nat × Nat → K (T2 × Pend2)} (h : IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole Q k s1) :
    IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole Q k s1.dec := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8.dec, a9⟩

theorem getElem_mid {α : Type} (pre As : List α) (a : α) : (pre ++ a :: As).reverse[As.length]? = some a := by
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _), List.length_reverse, Nat.sub_self]
  rfl

/-- What the walk has for the arguments `As`. -/
def IaI (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (ty : Gh) (b b1 : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (c : Lsp) (D : List Nat) (N : Nat) (whole : Nat × Nat → K (T2 × Pend2))
    (Wh : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K T2) (Ck : Nat × Nat → T2 → Nat → K Bool) (f : Nat) (As : List Nat) (pend t : W) (s1 : St σ) : Prop :=
  (pend = 0 ∧ IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f As (.ty t p)) t s1) ∨
    (pend = 1 ∧ IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun _ _ _ => True) (tkM (lvlOps slot) Wh In Ck f As) s1)

theorem IaI.pre {As : List Nat} {pend t : W} (h : IaI hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole Wh In Ck f As pend t s1) : ∃ ty1 I1 fs1 c1, IaP hctx hD hX slot S T nn ty b b1 m φ I fs c D N ty1 s1 I1 fs1 c1 := by
  rcases h with ⟨-, a1, a2, a3, a4, a5, a6, a7, -⟩ | ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, -⟩
  · exact ⟨a1, a2, a3, a4, a7⟩
  · exact ⟨a1, a2, a3, a4, a8⟩

/-- **The loop of `infer_app`.** -/
theorem iaLoop_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hSu : SubIn C T) (hF : LspFree T) (hDn : ∀ x ∈ D, x < nn) {fr : FRec} (hf : fs.frames[f]? = some fr) {t lsp hw cw nw' : W}
    {Q : SR → St σ → Prop} (h : IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f D (.ty t p)) t s1)
    (hQ : ∀ pend t s2, IaI hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole Wh In Ck f [] pend t s2 → Q (.norm (iaL 0 pend t lsp b hw cw nw' (I.F f))) s2) :
    wp (PM.while (fun x1 _ => some (x1.getD 0 0)) (iaBody C) (iaL D.length 0 t lsp b hw cw nw' (I.F f))) Q X s1 := by
  refine wp_while (fun vs s2 => ∃ As pend t pre, D = pre ++ As ∧ vs = iaL As.length pend t lsp b hw cw nw' (I.F f) ∧ IaI hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole Wh In Ck f As pend t s2) ?_
    ⟨D, 0, t, [], rfl, rfl, .inl ⟨rfl, h⟩⟩
  rintro _ s2 ⟨As, pend, t, pre, hAs, rfl, hI⟩
  obtain ⟨ty2, I2, fs2, c2, hP⟩ := hI.pre
  have hlen : D.length = pre.length + As.length := by rw [hAs, List.length_append]
  have ose : SSE = 148176367616 := rfl
  have osb : SSBn = 143881404416 := rfl
  have u1 := hP.num.up; have u2 := hP.num.hi; have u3 := hP.num.lo
  refine ⟨nw As.length, rfl, fun q => ?_, fun q => ?_⟩
  · have q := congrArg BitVec.toNat q
    rw [nw_toNat (by omega)] at q
    obtain rfl := List.length_eq_zero_iff.mp q
    exact hQ pend t s2 hI
  cases As with
  | nil => exact absurd rfl q
  | cons a As =>
    have ha : a < nn := hDn a (by rw [hAs]; simp)
    rw [List.length_cons] at hlen
    have ei : nw (As.length + 1) - 1 = nw As.length := by
      rw [show nw (As.length + 1) = nw As.length + 1 from BitVec.ofNat_add _ _]; exact BitVec.add_sub_cancel _ _
    have e104 := hP.num.k 104 (by decide)
    have c104 : (104 : W).toNat = 104 := rfl
    have hrd : ld32 C s2.mem (b + 104 + (nw (As.length + 1) - 1) <<< (2 : Nat)) = some (I.N a) := by
      rw [ei, slot4_shift, nw_toNat (by omega)]
      refine hP.args.rd As.length (I.N a) ?_
      rw [List.getElem?_map, hAs, getElem_mid]; rfl
    show wp (iaBody C _) _ _ _
    unfold iaBody
    refine wp_ev (a := I.N a) (by exact hrd) (wp_popS (wp_seqM (fun vs s3 => ∃ pend t, vs = I.N a :: iaL As.length pend t lsp b hw cw nw' (I.F f) ∧
      ((pend = 0 ∧ IaA hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole (fun t p => wkM (lvlOps slot) Wh In Ck f (a :: As) (.ty t p)) t s3) ∨
        (pend = 1 ∧ IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole TelOn (taM (lvlOps slot) Wh In Ck f a As) s3))) ?_ ?_))
    · exact iaP1_wp H.ops H.env H.ev (hI.imp (fun q => ⟨q.1, q.2.dec⟩) fun q => ⟨q.1, q.2.dec⟩) (fun t s3 q => ⟨0, t, rfl, .inl ⟨rfl, q⟩⟩) fun t s3 q => ⟨1, t, rfl, .inr ⟨rfl, q⟩⟩
    rintro _ s3 ⟨pend, t, rfl, h3⟩
    refine wp_seqI (fun vs s4 => ∃ t, vs = I.N a :: iaL As.length 1 t lsp b hw cw nw' (I.F f) ∧ IaB hctx hD hX slot S T nn ty b b1 m φ I fs c D N whole TelOn (taM (lvlOps slot) Wh In Ck f a As) s4) ?_ ?_
    · refine iaP2_wp H hWn hWh hG hSu hF ha hf h3 (fun t s4 q => ?_) fun t s4 q => ⟨t, rfl, q⟩
      exact ⟨As, 0, t, pre ++ [a], by rw [hAs, List.append_assoc]; rfl, rfl, .inl ⟨rfl, q⟩⟩
    rintro _ s4 ⟨t, rfl, h4⟩
    refine iaP3_wp H ha hf h4 fun s5 q => ?_
    exact ⟨As, 1, t, pre ++ [a], by rw [hAs, List.append_assoc]; rfl, rfl, .inr ⟨rfl, q⟩⟩

end
end ConPanqueque.Lift.Stores
