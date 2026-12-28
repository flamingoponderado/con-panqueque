import ConPanqueque.Lift.Trial.GuardLoops

/-!
# Trial: `check_proj_guard`

**`guard_wp`**: the guard of a projection is the model's `guardMemo2` around `guard2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr ne_of_toNat relName slot4 slot4_toNat slot4_shift lo32_small pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms VRec K VOK instFrame openParams2 guardRows2 rowsOk2 guardRowsTop2 guardTail2 guard2 guardMemo2 gsAt formerSort2 atomM mbind setT whnf2)

variable {σ : Type}

/-! ### The model's side -/

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {Wh Iv : Nat × Nat → Nat → K Nat} {fs fs1 fs2 fs3 fs4 fs5 fs' : NM.L2.State} {t ls i gs : Nat} {r : Bool}

theorem runs_top {tc np nf nl fe ct r1 : Nat} {rows : List Nat} (ht : (fs.ct t).tbl = some (tc, np, nf, nl)) (hk : (fs.ct tc).kind ≠ 0) (hl : (fs.ct tc).nlps = (fs.atoms.lvls ls).length)
    (h1 : instFrame io (fs.ct tc).lps ls [] fs = .ok (fe, fs1)) (h2 : Runs (fun k => K.lift (NM.L2.eval ops false k.1 (fs.ct tc).ty fe)) fs1 ct fs2)
    (h3 : Runs (fun k => openParams2 ops k.1 np 0 ct) fs2 r1 fs3) (h4 : Runs (fun k => guardRows2 ops k.1 i np r1) fs3 rows fs4)
    (h5 : Runs (fun k => rowsOk2 cmp (Wh k) (Iv k) gs rows) fs4 r fs5) : Runs (fun k => guardRowsTop2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) fs r fs5 := by
  refine Runs.eq ((Runs.read (fun s => ((s.ct t).tbl, s.ct, (s.atoms.lvls ls).length)) fs).bind (g := fun k q => match q.1 with
    | some (tc, np, _, _) =>
      if (q.2.1 tc).kind ≠ 0 ∧ (q.2.1 tc).nlps = q.2.2 then
        K.lift (instFrame io (q.2.1 tc).lps ls []) >>= fun fe =>
          K.lift (NM.L2.eval ops false k.1 (q.2.1 tc).ty fe) >>= fun ct =>
            openParams2 ops k.1 np 0 ct >>= fun r =>
              guardRows2 ops k.1 i np r >>= fun rows => rowsOk2 cmp (Wh k) (Iv k) gs rows
      else K.fail .internal
    | none => K.fail .internal) ?_) fun _ => rfl
  rw [ht]
  refine Runs.eq (k := fun k => K.lift (instFrame io (fs.ct tc).lps ls []) >>= fun fe => K.lift (NM.L2.eval ops false k.1 (fs.ct tc).ty fe) >>= fun ct =>
    openParams2 ops k.1 np 0 ct >>= fun r => guardRows2 ops k.1 i np r >>= fun rows => rowsOk2 cmp (Wh k) (Iv k) gs rows) ?_ fun k => by
      show (if _ then _ else _ : K Bool) fs = _
      rw [ite_eq_left ⟨hk, hl⟩]
  exact (runs_lift (m := fun _ => instFrame io (fs.ct tc).lps ls []) (K0 := 0) fun _ _ => h1).bind (g := fun k fe => K.lift (NM.L2.eval ops false k.1 (fs.ct tc).ty fe) >>= fun ct =>
      openParams2 ops k.1 np 0 ct >>= fun r => guardRows2 ops k.1 i np r >>= fun rows => rowsOk2 cmp (Wh k) (Iv k) gs rows)
    (h2.bind (g := fun k ct => openParams2 ops k.1 np 0 ct >>= fun r => guardRows2 ops k.1 i np r >>= fun rows => rowsOk2 cmp (Wh k) (Iv k) gs rows)
      (h3.bind (g := fun k r => guardRows2 ops k.1 i np r >>= fun rows => rowsOk2 cmp (Wh k) (Iv k) gs rows)
        (h4.bind (g := fun k rows => rowsOk2 cmp (Wh k) (Iv k) gs rows) h5)))

theorem runs_tail_true (h : cmp.never fs.atoms gs = true) : Runs (fun k => guardTail2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) fs true fs := by
  refine Runs.eq ((Runs.read (fun s => cmp.never s.atoms gs) fs).bind (g := fun k nz => match nz with
    | true => pure true
    | false => guardRowsTop2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) ?_) fun _ => rfl
  rw [h]; exact Runs.pure _ _

theorem runs_tail_rows (h : cmp.never fs.atoms gs = false) (h1 : Runs (fun k => guardRowsTop2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) fs r fs1) :
    Runs (fun k => guardTail2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) fs r fs1 := by
  refine Runs.eq ((Runs.read (fun s => cmp.never s.atoms gs) fs).bind (g := fun k nz => match nz with
    | true => pure true
    | false => guardRowsTop2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) ?_) fun _ => rfl
  rw [h]; exact h1

theorem runs_guard_some {rs : Nat} (hk : (fs.ct t).kind = 4) (hl : (fs.ct t).nlps = (fs.atoms.lvls ls).length) (hr : (fs.ct t).res = some rs)
    (h1 : gsAt ops io (fs.ct t).lps rs ls fs = .ok (gs, fs1)) (h2 : Runs (fun k => guardTail2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) fs1 r fs') :
    Runs (fun k => guard2 ops io cmp k.1 (Wh k) (Iv k) t ls i) fs r fs' := by
  refine Runs.eq ((runs_lift (m := fun _ => gsAt ops io (fs.ct t).lps rs ls) (K0 := 0) fun _ _ => h1).bind (g := fun k gs => guardTail2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) h2) fun k => ?_
  unfold guard2
  rw [read_bind]
  dsimp only
  rw [ite_eq_left ⟨hk, hl⟩, hr]

theorem kbind_assoc {α β γ : Type} (a : K α) (f : α → K β) (g : β → K γ) : (a >>= f) >>= g = a >>= fun x => f x >>= g := by
  funext s
  show NM.L2.K.bind (NM.L2.K.bind a f) g s = NM.L2.K.bind a (fun x => NM.L2.K.bind (f x) g) s
  unfold NM.L2.K.bind
  cases a s with
  | ok x s1 g1 =>
    dsimp only
    cases f x s1 with
    | ok y s2 g2 =>
      dsimp only
      cases g y s2 <;> simp [List.append_assoc]
    | _ => simp
  | _ => rfl

theorem runs_guard_none (hk : (fs.ct t).kind = 4) (hl : (fs.ct t).nlps = (fs.atoms.lvls ls).length) (hr : (fs.ct t).res = none)
    (h1 : Runs (fun k => walk2 ops io k.1 (Wh k) (fs.ct t) ls) fs (some gs) fs1) (h2 : Runs (fun k => guardTail2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs) fs1 r fs') :
    Runs (fun k => guard2 ops io cmp k.1 (Wh k) (Iv k) t ls i) fs r fs' := by
  refine Runs.eq (h1.bind (g := fun k r => match r with
    | some gs => guardTail2 ops io cmp k.1 (Wh k) (Iv k) t ls i gs
    | none => K.fail .internal) h2) fun k => ?_
  unfold guard2 walk2
  rw [read_bind]
  dsimp only
  rw [ite_eq_left ⟨hk, hl⟩, hr, kbind_assoc]
  simp only [kbind_assoc]
  rfl

theorem runs_memo_hit {v : Nat} {c : Nat × Nat → K Bool} (h : (v, i) ∈ fs.c.t.guard) : Runs (fun k => guardMemo2 v i (c k)) fs true fs := by
  refine Runs.eq ((Runs.read (fun s => decide ((v, i) ∈ s.c.t.guard)) fs).bind (g := fun k hit => match hit with
    | true => pure true
    | false => c k >>= fun r => match r with
      | true => NM.L2.putGuard2 v i >>= fun _ => pure true
      | false => pure false) ?_) fun _ => rfl
  rw [decide_eq_true h]; exact Runs.pure _ _

theorem runs_memo_miss {v : Nat} {c : Nat × Nat → K Bool} (h : (v, i) ∉ fs.c.t.guard) (h1 : Runs c fs true fs1) : Runs (fun k => guardMemo2 v i (c k)) fs true (setT (addGu v i) fs1) := by
  refine Runs.eq ((Runs.read (fun s => decide ((v, i) ∈ s.c.t.guard)) fs).bind (g := fun k hit => match hit with
    | true => pure true
    | false => c k >>= fun r => match r with
      | true => NM.L2.putGuard2 v i >>= fun _ => pure true
      | false => pure false) ?_) fun _ => rfl
  rw [decide_eq_false h]
  refine h1.bind (g := fun _ r => match r with
      | true => NM.L2.putGuard2 v i >>= fun _ => pure true
      | false => pure false) ?_
  exact Runs.bind (a := ()) (g := fun _ _ => pure true) ⟨0, [NM.L2.absOrg fs1], fun _ _ _ => rfl⟩ (Runs.pure _ _)
end

/-- The words the text puts between its part of the scratch stack and the callees'. -/
theorem spill_nat {b : W} {n : Nat} (hb : b.toNat < 2 ^ 40) (hn : 4 * n + 8 < 2 ^ 32) :
    b.toNat + 4 * n + 4 ≤ (b + ((nw n + 2) <<< (2 : Nat) &&& 4294967288) + 8).toNat ∧ (b + ((nw n + 2) <<< (2 : Nat) &&& 4294967288) + 8).toNat ≤ b.toNat + 4 * n + 16 ∧
      (b.toNat % 4 = 0 → (b + ((nw n + 2) <<< (2 : Nat) &&& 4294967288) + 8).toNat % 4 = 0) := by
  have e1 : ((nw n + 2) <<< (2 : Nat)).toNat = 4 * n + 8 := by
    simp only [nw, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (2 : W).toNat = 2 from rfl]; omega
  have e2 : ((nw n + 2) <<< (2 : Nat) &&& 4294967288 : W).toNat = (4 * n + 8) / 8 * 8 := by
    generalize (nw n + 2) <<< (2 : Nat) = y at e1
    have h3 : y &&& 4294967288 = (y >>> (3 : Nat) &&& 536870911) <<< (3 : Nat) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rcases Nat.lt_or_ge j 3 with q | q
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        all_goals simp
      · obtain ⟨u, rfl⟩ : ∃ u, j = u + 3 := ⟨j - 3, by omega⟩
        have : (4294967288 : W) = (536870911 : W) <<< (3 : Nat) := by decide
        rw [this]
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        simp [hj, Nat.add_comm]
        exact Bool.and_left_comm _ _ _
    rw [h3]
    have h4 : (y >>> (3 : Nat) &&& 536870911 : W).toNat = (4 * n + 8) / 8 := by
      rw [BitVec.toNat_and, show (536870911 : W).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow]
      omega
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h4]; omega
  have e3 : (b + ((nw n + 2) <<< (2 : Nat) &&& 4294967288) + 8).toNat = b.toNat + (4 * n + 8) / 8 * 8 + 8 := by
    simp only [BitVec.toNat_add, e2, show (8 : W).toNat = 8 from rfl]; omega
  rw [e3]; omega

/-- The rows of the guard, in the text. -/
noncomputable def mayB (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 6 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (94489280512 + y <<< (7 : Nat) + 80)) fun v =>
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 6 0 <<< (2 : Nat))) fun v3 => PM.ev (fun s => ld32 C s.mem (94489280512 + v3 <<< (7 : Nat) + 84)) fun v4 =>
  PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v5 => PM.ev (fun s => ld8 C s.mem (94489280512 + v5 <<< (7 : Nat))) fun v6 =>
  if v6 = 0 then PM.throw (nm [69, 114, 114]) 9 else
  PM.ev (fun s => ld32 C s.mem (91268055040 + x.getD 7 0 <<< (4 : Nat) + 4)) fun v7 => PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v8 =>
  PM.ev (fun s => ld32 C s.mem (94489280512 + v8 <<< (7 : Nat) + 16)) fun v9 => if v7 ≠ v9 then PM.throw (nm [69, 114, 114]) 9 else
  PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v10 => PM.ev (fun s => ld32 C s.mem (94489280512 + v10 <<< (7 : Nat) + 12)) fun v11 =>
  PM.popS (fun vs => vs.tail.tail) ((Nm.l_inst_mk C v11 (x.getD 7 0)).call (fun w => PM.popS List.tail ((Nm.l_fr_root C w).call (fun w1 =>
    PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< (2 : Nat))) fun v12 => PM.ev (fun s => ld32 C s.mem (94489280512 + v12 <<< (7 : Nat) + 4)) fun v13 =>
    PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108]) [v13, w1]).call (fun w2 => PM.popS (fun vs => vs.tail.tail)
      ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (parB C) (0 :: w2 :: w1 :: w :: v4 :: v :: x)).seqS fun x =>
        PM.ev (fun s => ld64 C s.mem 68719477760) fun v => if 148176367616 < v + x.getD 14 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
        PM.upd (fun m => st64 C m 68719477760 (v + ((x.getD 14 0 + 2) <<< (2 : Nat) &&& 4294967288) + 8)) (PM.popS (fun vs => vs.tail.tail.tail)
          ((PM.while (fun _ _ => some 1) (fldB C) (x.getD 14 0 :: 0 :: v :: x)).seqS fun x =>
            (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (rowB C) (x.set 0 0)).seqS fun x =>
              PM.upd (fun m => st64 C m 68719477760 (x.getD 2 0)) (PM.pure (SR.norm x)))))) PM.throw)) PM.throw)) PM.throw)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}
  {Sx : Nat → NM.L2.Steps} {cmp : LvlCmp} {Iv : Nat × Nat → Nat → K Nat}

set_option maxHeartbeats 2000000 in
/-- **The rows of the guard** are the model's `guardRowsTop2`. -/
theorem may_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hL : LeqIn C T) (hT : CtIn hctx hD hX slot S Lp Rl T nn)
    {N : Nat} (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N) (hIv : IoPAt (lvlSvc hctx hD hX slot S) T Iv nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {t ls i gs tc np nf nl : Nat} (ht : t < 2 ^ 27) (hls : ls < fs.atoms.nls) (hi : i + 1 < 2 ^ 32) (hgs : gs < fs.atoms.nl)
    (htb : (fs.ct t).tbl = some (tc, np, nf, nl)) {x0 x2 x3 x4 x5 : W} :
    wp (mayB C [x0, nw gs, x2, x3, x4, x5, nw t, nw ls, nw i]) (fun o s' => o = .norm [x0, nw gs, x2, x3, x4, x5, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧ ∃ fs' I' ty',
      Runs (fun k => guardRowsTop2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i gs) fs true fs' ∧
        EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs') X s := by
  have hX' : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  have hops := lvlOps_ok slot
  have hio := lvlInst_ok slot
  have hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr) := fun _ _ _ N => eval_lvl hctx hD hX slot S N
  have hIn : InstAt (lvlSvc hctx hD hX slot S) (lvlInst slot) (InstP C) := instAt_lvl hctx hD hX hX1 slot S _
  have htop := h.top
  have hb1 := htop.lo; have hb2 := htop.hi; have hb3 := htop.al
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  obtain ⟨w, w1, q⟩ := hT ty _ _ _ _ h.tab t ht
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := q.tbl _ _ _ _ htb
  obtain ⟨wc, c1, qc⟩ := hT ty _ _ _ _ h.tab tc p1
  obtain ⟨g1, g2⟩ := hT.rd.len ty b s I fs ls h hls
  unfold mayB
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw tc) (by exact p4) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw np) (by exact p5)
    (wp_ev (a := wc) (by exact c1) (wp_ev (a := nw (fs.ct tc).kind) (by exact qc.kind.1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hk0 => ?_))))))
  have hk : (fs.ct tc).kind ≠ 0 := fun e => hk0 (by rw [e]; rfl)
  refine wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact g1) (wp_ev (a := wc) (by exact c1) (wp_ev (a := nw (fs.ct tc).nlps) (by exact qc.nlps.1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hl0 => ?_)))
  have hl : (fs.ct tc).nlps = (fs.atoms.lvls ls).length := (nw_inj g2 qc.nlps.2 (Decidable.byContradiction hl0)).symm
  refine wp_ev (a := wc) (by exact c1) (wp_ev (a := nw (Lp tc)) (by exact qc.lps.1) (wp_popS ?_))
  refine wp_callC (N := N) hN (fun _ => inst_eng hio hV hIn h.dec hls ⟨h.rep.2.1 _ _ qc.lps.2, hls⟩) ?_
  rintro _ s1 hc1 ⟨inst, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
  have z5 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
  refine wp_popS (wp_callC (N := N) hc1 (fun _ => fr_root_wp hV z5.pre.dec z1 z2) ?_)
  rintro _ s2 hc2 ⟨fe, fs2, I2, ty2, ⟨y1, rfl, y2⟩, y3⟩
  have y3 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 { fs with atoms := a1 } ty2 s2 I2 fs2 := y3
  have st2 := z5.trans y3
  have ect2 : fs2.ct = fs.ct := st2.le.ct
  obtain ⟨wd, d1, qd⟩ := hT ty2 _ _ _ _ st2.pre.tab tc p1
  rw [ect2] at qd
  obtain ⟨-, -, d2, d3⟩ := qd.gen hk
  refine wp_ev (a := wd) (by exact d1) (wp_ev (a := I2.N (fs.ct tc).ty) (by exact d2) (wp_popS ?_))
  rw [Fd_eval hctx]
  refine wp_callC (N := N) hc2 (fun _ => eval_eng hops hV hE st2.pre.dec d3 y2) ?_
  rintro _ s3 hc3 ⟨t0, fs3, I3, ty3, ⟨⟨⟨K0, u1⟩, u2⟩, rfl⟩, u3⟩
  have u3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := u3
  have st3 := st2.trans u3
  -- the parameters
  refine wp_popS (wp_seqI (fun vs s' => ∃ ct' ty' I' fs', vs = [nw np, I'.V ct', I2.F fe, nw inst, nw np, nw tc, x0, nw gs, x2, x3, x4, x5, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty3 b s3.mem s3.ffi I3 fs3 ty' s' I' fs' ∧ VOK fs' ct' ∧ np < fs'.vals.size ∧ Runs (fun k => openParams2 (lvlOps slot) k.1 np 0 t0) fs3 ct' fs')
    ((params_wp hctx hops hV hE hc3 u3.pre p2 u2).imp (fun o s' q => ?_) fun _ _ _ x => x) ?_)
  · obtain ⟨ct', ty', I', fs', rfl, q⟩ := q
    exact ⟨ct', ty', I', fs', rfl, q⟩
  rintro _ s4 ⟨ct4, ty4, I4, fs4, rfl, hc4, e4, v4, l4, r4⟩
  have st4 := st3.trans e4
  refine wp_ev (a := b) (by exact e4.pre.ss.1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hcap => ?_)
  have hcap : ¬ 148176367616 < b + nw i <<< (2 : Nat) := hcap
  have hcap : b.toNat + 4 * i ≤ 148176367616 := by
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap
    have : (b + nw i <<< (2 : Nat)).toNat = b.toNat + 4 * i := by
      simp only [nw, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    omega
  obtain ⟨n1, n2, n3⟩ := spill_nat (b := b) (n := i) (by omega) (by omega)
  obtain ⟨b', hb'⟩ : ∃ b', b' = b + ((nw i + 2) <<< (2 : Nat) &&& 4294967288) + 8 := ⟨_, rfl⟩
  rw [← hb'] at n1 n2 n3
  obtain ⟨m1, hm1⟩ := (EMid.refl e4.pre).room hV (b2 := b') ⟨by omega, by omega, n3 hb3⟩ (by omega)
  refine wp_upd (m := upd1 s4.mem GSS b') (by show st64 C s4.mem GSS (b + ((nw i + 2) <<< (2 : Nat) &&& 4294967288) + 8) = _; rw [← hb']; exact m1) ?_
  -- the fields
  refine wp_popS (wp_seqI (fun vs s' => ∃ rows l' ct' ty' I' fs', vs = [0, nw rows.length, b, l', ct', I2.F fe, nw inst, nw np, nw tc, x0, nw gs, x2, x3, x4, x5, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧
      EMid (lvlSvc hctx hD hX slot S) T nn ty4 b b' s4.mem s4.ffi I4 fs4 ty' s' I' fs' ∧ ArgsAt C s'.mem b (rows.map I'.V) ∧ (∀ x ∈ rows, VOK fs' x) ∧ rows.length ≤ i + 1 ∧
      fs4.atoms.Ext fs'.atoms ∧ Runs (fun k => guardRows2 (lvlOps slot) k.1 i np ct4) fs4 rows fs')
    ((fields_wp hctx hops hV hE (s := { s4 with mem := upd1 s4.mem GSS b' }) hc4 hm1 htop (by omega) (by omega) l4 v4).imp (fun o s' q => ?_) fun _ _ _ x => x) ?_)
  · obtain ⟨rows, l', ct', ty', I', fs', rfl, q⟩ := q
    exact ⟨rows, l', ct', ty', I', fs', rfl, q⟩
  rintro _ s5 ⟨rows, l5, ct5, ty5, I5, fs5, rfl, hc5, e5, A5, v5, n5, x5', r5⟩
  have hg5 : gs < fs5.atoms.nl := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hgs st4.le.atoms.nl) x5'.nl
  -- their sorts
  refine wp_seqI (fun vs s' => ∃ k ty' I' fs', vs = [k, nw rows.length, b, l5, ct5, I2.F fe, nw inst, nw np, nw tc, x0, nw gs, x2, x3, x4, x5, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧
      EMid (lvlSvc hctx hD hX slot S) T nn ty4 b b' s4.mem s4.ffi I4 fs4 ty' s' I' fs' ∧
      Runs (fun k => rowsOk2 cmp (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) gs rows) fs5 true fs')
    ((rowsOk_wp hcmp hV hL hWn hIv hc5 e5 htop v5 A5 (by omega) (by omega) hg5).imp (fun o s' q => ?_) fun _ _ _ x => x) ?_
  · obtain ⟨k, ty', I', fs', rfl, q⟩ := q
    exact ⟨k, ty', I', fs', rfl, q⟩
  rintro _ s6 ⟨k6, ty6, I6, fs6, rfl, hc6, e6, r6⟩
  refine wp_upd (m := upd1 s6.mem GSS b) (by show st64 C s6.mem GSS b = _; rw [st64_upd1, ite_eq_left e6.pre.ss.2]) (wp_pure ⟨rfl, hc6, fs6, I6, ty6, ?_, st4.trans (e6.pop hV htop)⟩)
  refine runs_top htb hk hl (fs1 := fs2) (by unfold instFrame; rw [z3]; exact y1) (runs_lift u1) r4 r5 r6

set_option maxHeartbeats 2000000 in
/-- **`check_proj_guard`** is the model's guard and its memo. -/
theorem guard_wp {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tf)
    (hL : LeqIn C (Tf ch)) (hT : CtIn hctx hD hX slot S Lp Rl (Tf ch) nn)
    {N : Nat} (hWn : WnAt (lvlSvc hctx hD hX slot S) (Tf ch) Sx nn N) (hIv : IoPAt (lvlSvc hctx hD hX slot S) (Tf ch) Iv nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) {hv t ls i tc np nf nl : Nat} (hhv : VOK fs hv) (ht : t < 2 ^ 27) (hls : ls < fs.atoms.nls) (hi : i + 1 < 2 ^ 32)
    (htb : (fs.ct t).tbl = some (tc, np, nf, nl)) :
    wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 112, 114, 111, 106, 95, 103, 117, 97, 114, 100]) [I.V hv, nw t, nw ls, nw i]) (fun _ s' => ∃ fs' I' ty',
      Runs (fun k => guardMemo2 hv i (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i)) fs true fs' ∧
        EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty' s' I' fs') X s := by
  have hX' : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  have hops := lvlOps_ok slot
  have hio := lvlInst_ok slot
  have hIn : InstAt (lvlSvc hctx hD hX slot S) (lvlInst slot) (InstP C) := instAt_lvl hctx hD hX hX1 slot S _
  unfold Fd; rw [Nm.F_check_proj_guard hctx]
  show wp (Nm.l_check_proj_guard C (I.V hv) (nw t) (nw ls) (nw i)) _ _ _
  dsimp only [Nm.l_check_proj_guard, Nm.s_check_proj_guard]
  have ekey : I.V hv <<< (32 : Nat) ||| nw i + 1 = guKey I hv i := by unfold guKey pair; rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add _ _).symm]
  rw [ekey]
  refine wp_retS (wp_callC (N := N) hN (fun _ => gua_get_wp hTy h.dec hhv hi) ?_)
  rintro g s0 hc0 ⟨g1, g2, g3⟩
  have h0 := h.at (s' := s0) g2 g3
  have st0 := (EStep.refl h).at (s' := s0) g2 g3
  refine wp_ite (fun hg => ?_) fun hg => wp_pure ⟨fs, I, ty, runs_memo_hit (Decidable.byContradiction fun c => hg (g1.mpr c)), st0⟩
  have hmiss := g1.mp hg
  obtain ⟨w, w1, q⟩ := hT ty _ _ _ _ h0.tab t ht
  obtain ⟨l1, l2⟩ := hT.rd.len ty b s0 I fs ls h0 hls
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct t).kind) (by exact q.kind.1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hk0 => ?_))
  have hk : (fs.ct t).kind = 4 := nw_inj (by have := q.kind.2; omega) (by decide) (Decidable.byContradiction hk0)
  refine wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact l1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct t).nlps) (by exact q.nlps.1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hl0 => ?_)))
  have hl : (fs.ct t).nlps = (fs.atoms.lvls ls).length := (nw_inj l2 q.nlps.2 (Decidable.byContradiction hl0)).symm
  obtain ⟨rs1, rs2, -⟩ := q.gen (by rw [hk]; decide)
  obtain ⟨rsw, hrs⟩ : ∃ rsw, ld32 C s0.mem (94489280512 + w <<< (7 : Nat) + 24) = some rsw := by
    cases e : (fs.ct t).res with
    | none => exact ⟨_, rs1 e⟩
    | some rs => exact ⟨_, (rs2 rs e).1⟩
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := rsw) (by exact hrs) (wp_popS ?_))
  -- the sort of the structure
  refine wp_seqI (fun vs s' => ∃ gs m1 fs1 I1 ty1, vs = [m1, nw gs, rsw, g, guKey I hv i, I.V hv, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧ gs < fs1.atoms.nl ∧
      EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧ ((m1 = 0 ∧ cmp.never fs1.atoms gs = true) ∨ (m1 = 1 ∧ cmp.never fs1.atoms gs = false)) ∧
      ∀ r fs', Runs (fun k => guardTail2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i gs) fs1 r fs' →
        Runs (fun k => guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i) fs r fs') ?_ ?_
  · refine wp_ite (fun hne => ?_) fun he => ?_
    · obtain ⟨rs, hr⟩ : ∃ rs, (fs.ct t).res = some rs := by
        cases e : (fs.ct t).res with
        | none => exact absurd (Option.some.inj (hrs.symm.trans (rs1 e))) hne
        | some rs => exact ⟨rs, rfl⟩
      obtain ⟨r1, r2, r3⟩ := rs2 rs hr
      obtain rfl := Option.some.inj (hrs.symm.trans r1)
      refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (Lp t)) (by exact q.lps.1) ?_)
      refine wp_callC (N := N) hc0 (fun _ => inst_eng hio hV hIn h0.dec hls ⟨h0.rep.2.1 _ _ q.lps.2, hls⟩) ?_
      rintro _ s1 hc1 ⟨inst, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
      have z5 : EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s0.mem s0.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
      refine wp_popS (wp_seqI (fun vs s' => ∃ gs a2 ty2, vs = [nw inst, 0, nw gs, nw rs, g, guKey I1 hv i, I1.V hv, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧ gs < a2.nl ∧
        (lvlOps slot).linst a1 rs inst = .ok (gs, a2) ∧ EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty1 b s1.mem s1.ffi I1 { fs with atoms := a1 } ty2 s' I1 { fs with atoms := a2 }) ?_ ?_)
      · refine wp_callC (N := N) hc1 (fun _ => linst_eng hops hV z5.pre.dec (Nat.lt_of_lt_of_le r3 z5.le.atoms.nl) z2) ?_
        rintro _ s2 hc2 ⟨gs, a2, ty2, k1, rfl, k2, k3, k4, k5⟩
        exact wp_pure ⟨gs, a2, ty2, rfl, hc2, k4, k1, k5⟩
      rintro _ s2 ⟨gs, a2, ty2, rfl, hc2, k4, k1, k5⟩
      have st2 := (st0.trans z5).trans k5
      show wp ((Fd C Nm.prog (nm [108, 118, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [nw gs]).call _ _) _ _ _
      refine wp_callC (N := N) hc2 (fun _ => neverAt_lvl hctx hD hX slot S s2.dec a2 gs (by obtain ⟨cells, hp, -⟩ := k5.pre.far; exact hp.evm.lvl) k4) ?_
      rintro z s3 hc3 ⟨f1, f2, f3⟩
      have hnv := hcmp.never a2 gs k4
      have st3 := st2.at (s' := s3) f1 f2
      have run : ∀ r fs', Runs (fun k => guardTail2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i gs) { fs with atoms := a2 } r fs' →
          Runs (fun k => guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i) fs r fs' := fun r fs' q' =>
        runs_guard_some hk hl hr (fs1 := { fs with atoms := a2 }) (by unfold gsAt mbind atomM; dsimp only; rw [z3]; dsimp only; rw [k1]) q'
      refine wp_ite (fun hz => wp_pure ⟨gs, 1, _, I1, ty2, rfl, hc3, k4, st3, .inr ⟨rfl, hnv.trans (f3.mp hz)⟩, run⟩) fun hz =>
        wp_pure ⟨gs, 0, _, I1, ty2, rfl, hc3, k4, st3, .inl ⟨rfl, hnv.trans ((Bool.not_eq_false _).mp fun e => hz (f3.mpr e))⟩, run⟩
    · have he := Decidable.byContradiction he
      have hr : (fs.ct t).res = none := by
        cases e : (fs.ct t).res with
        | none => rfl
        | some rs =>
          obtain ⟨r1, r2, -⟩ := rs2 rs e
          have := congrArg BitVec.toNat ((Option.some.inj (hrs.symm.trans r1)).symm.trans he)
          rw [nw_toNat (by omega), show (4294967295 : W).toNat = 4294967295 from rfl] at this; omega
      refine wp_callC (N := N) hc0 (fun hlt => walk_wp hctx hops hio hV (fun _ _ _ N => eval_lvl hctx hD hX slot S N) hT.ind hIn hWn (Wh := fun k v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (fun _ _ => rfl)
        ty b s0.dec I fs t ls hlt h0.dec ht hk hls hl) ?_
      rintro x s1 hc1 ⟨o, fs1, I1, ty1, ⟨z1, z2⟩, z3⟩
      have z3 : EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s0.mem s0.ffi I fs ty1 s1 I1 fs1 := z3
      refine wp_ite (fun _ => wp_throw (hX' _ _)) fun hx => ?_
      cases o with
      | none => exact absurd z2 hx
      | some gs =>
      obtain ⟨rfl, k4, k5⟩ := z2
      have esub : nw (gs + 1) - 1 = nw gs := by
        apply BitVec.eq_of_toNat_eq
        simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
      rw [esub]
      refine wp_popS (wp_callC (N := N) hc1 (fun _ => neverAt_lvl hctx hD hX slot S s1.dec fs1.atoms gs (by obtain ⟨cells, hp, -⟩ := z3.pre.far; exact hp.evm.lvl) k4) ?_)
      rintro z s3 hc3 ⟨f1, f2, f3⟩
      have hnv := hcmp.never fs1.atoms gs k4
      have st3 := (st0.trans z3).at (s' := s3) f1 f2
      refine wp_ite (fun hz => wp_pure ⟨gs, 1, _, I1, ty1, rfl, hc3, k4, st3, .inr ⟨rfl, hnv.trans (f3.mp hz)⟩, fun r fs' q' => runs_guard_none hk hl hr z1 q'⟩) fun hz =>
        wp_pure ⟨gs, 0, _, I1, ty1, rfl, hc3, k4, st3, .inl ⟨rfl, hnv.trans ((Bool.not_eq_false _).mp fun e => hz (f3.mpr e))⟩, fun r fs' q' => runs_guard_none hk hl hr z1 q'⟩
  rintro _ s1 ⟨gs, m1, fs1, I1, ty1, rfl, hc1, hgs, st1, hm1, run⟩
  -- the rows, where the sort may be zero
  refine wp_seqI (fun vs s' => ∃ fs2 I2 ty2, vs = [m1, nw gs, rsw, g, guKey I hv i, I.V hv, nw t, nw ls, nw i] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty2 s' I2 fs2 ∧
      Runs (fun k => guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i) fs true fs2) ?_ ?_
  · refine wp_ite (fun hz => ?_) fun hz => ?_
    · rcases hm1 with ⟨rfl, hn⟩ | ⟨rfl, -⟩
      · exact wp_pure ⟨fs1, I1, ty1, rfl, hc1, st1, run _ _ (runs_tail_true hn)⟩
      · exact absurd (show (1 : W) = 0 from hz) (by decide)
    · rcases hm1 with ⟨rfl, -⟩ | ⟨rfl, hn⟩
      · exact absurd rfl hz
      · show wp (mayB C [1, nw gs, rsw, g, guKey I hv i, I.V hv, nw t, nw ls, nw i]) _ _ _
        have q' := may_wp (x0 := 1) (x2 := rsw) (x3 := g) (x4 := guKey I hv i) (x5 := I.V hv) hcmp hX1 hV hL hT hWn hIv hc1 st1.pre ht (Nat.lt_of_lt_of_le hls st1.le.atoms.nls) hi hgs
          (tc := tc) (np := np) (nf := nf) (nl := nl) (by rw [st1.le.ct]; exact htb)
        refine wp.imp q' (fun o s' q' => ?_) fun _ _ _ x => x
        obtain ⟨rfl, hc2, fs2, I2, ty2, q1, q2⟩ := q'
        exact ⟨fs2, I2, ty2, rfl, hc2, st1.trans q2, run _ _ (runs_tail_rows hn q1)⟩
  rintro _ s2 ⟨fs2, I2, ty2, rfl, hc2, st2, r2⟩
  have hv2 : VOK fs2 hv := ⟨hhv.1, st2.le.vlt hhv.2⟩
  have ek : guKey I hv i = guKey I2 hv i := by unfold guKey; rw [st2.ext.V hv hhv.2]
  refine wp_seqI (fun _ s' => EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty2 b s2.mem s2.ffi I2 fs2 ty2 s' I2 (setT (addGu hv i) fs2)) ?_ fun _ s3 e => wp_pure ⟨_, I2, ty2, runs_memo_miss hmiss r2, st2.trans e⟩
  show wp ((Nm.l_tab_put C 68719481600 (guKey I hv i) (1 + m1)).call _ _) _ _ _
  rw [ek]
  refine wp_callC (N := N) hc2 (fun _ => gua_put_wp hV hTy st2.pre.dec hv2 hi (w := 1 + m1) ?_) fun _ s3 _ e => wp_pure e
  rcases hm1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.may_wp
#print axioms ConPanqueque.Lift.Stores.guard_wp
