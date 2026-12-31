import ConPanqueque.Lift.Checker.CertsWalk

/-!
# `iota_certs`

**`certsAt_of`**: `iota_certs` is the model's `certs2`; so `CertsAt`, the contract of `iota`, follows from conversion, the check of an argument
against a domain, and the comparison of level lists.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms VRec K VOK T2 rowD Orc6 RuleEnt whnfCore2 whnf2 convAll2 pinsConv2 certWalk2 certsEnd2 certsRest2 certs2 instFrame prepareMajor2)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {Sx : Nat → NM.L2.Steps}
  {O : Nat × Nat → Orc6} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The type of a constructor, its level count and its level parameters. -/
def CtorTyRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 5 →
    ∃ w p, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw (fs.ct c).nlps) ∧
      (fs.ct c).nlps < 2 ^ 32 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some (nw p) ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some (I.N (fs.ct c).ty) ∧ (fs.ct c).ty < nn ∧ ∀ ls, ls < fs.atoms.nls → IP s.mem fs.atoms p (fs.ct c).lps ls

/-- The comparison of level lists, `lvs_eq`. -/
def LvsEqAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (cmp : LvlCmp) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (x y : Nat), EPre L T nn ty b s I fs → x < fs.atoms.nls → y < fs.atoms.nls → x < 2 ^ 32 → y < 2 ^ 32 →
    wp (Fd C Nm.prog (nm [108, 118, 115, 95, 101, 113]) [nw x, nw y]) (fun r s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun q fs' _ => fs' = fs ∧ q = cmp.eqs fs.atoms x y ∧ (r = 0 ↔ q = false)) s') X s

set_option maxHeartbeats 2000000 in
/-- **After the parameters.** -/
theorem crest_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hTy : CtorTyRd L T nn IP) (hIn : InstAt L io IP) {N : Nat} (hW : WhAt L T Sx nn N) (hCn : CnvAt L T O nn N) (hCk : ChkAt L T O nn N)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {cj lsj mh mi rp cnp n : Nat} {args margs : List Nat} {ap mp : W} {R : List W}
    (hmh : VOK fs mh) (hhr : fs.vals[mh]? = some (.const cj lsj)) (hk5 : (fs.ct cj).kind = 5) (hls : lsj < fs.atoms.nls)
    (hrp : rp ≤ mi) (hmi : mi < 2 ^ 32) (hcnp : cnp < 2 ^ 32) (hal : mi ≤ args.length)
    (hA : ArgSrc C ty.sp b s.mem I ap args) (hav : ∀ x ∈ args, VOK fs x) (hml : margs.length = n) (hn : n < 2 ^ 32)
    (hM : 0 < n → ArgSrc C ty.sp b s.mem I mp margs) (hmv : ∀ x ∈ margs, VOK fs x) :
    wp (certsRestT C (nw n :: mp :: ap :: nw rp :: nw mi :: nw cnp :: nw cj :: I.V mh :: R)) (retQ fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun q fs' _ => Runs (fun i => certsRest2 ops io i.1 (O i) (whnfCore2 ops (Sx i.1) i.2 true) cj lsj mi rp cnp args margs true) fs q fs' ∧ (x = 0 ↔ q = false)) s') X s := by
  obtain ⟨sp, hpool, -⟩ := h.pool
  have hcj := (h.vtag hmh.1 hhr).2.1
  obtain ⟨w, p, w1, -, -, w4, -, -, hip⟩ := hTy ty b s I fs cj h hcj hk5
  unfold certsRestT
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact w4) (wp_ev (a := nw lsj) (by exact (h.vrow hmh.1 hhr rfl).2.1) ?_))
  refine wp_callC (N := N) hN (fun _ => inst_eng hio hV hIn h.dec hls (hip lsj hls)) ?_
  rintro _ s1 hc1 ⟨i, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
  have z5 : EStep L T nn ty b s.mem s.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
  refine wp_popS (wp_callC (N := N) hc1 (fun _ => fr_root_wp hV z5.pre.dec z1 z2) ?_)
  rintro _ s2 hc2 ⟨fe, fs2, I2, ty2, ⟨y1, rfl, y2⟩, y3⟩
  have y3 : EStep L T nn ty1 b s1.mem s1.ffi I1 { fs with atoms := a1 } ty2 s2 I2 fs2 := y3
  have st2 := z5.trans y3
  have ect2 : fs2.ct = fs.ct := st2.le.ct
  obtain ⟨w', p', v1, -, -, -, v2, v3, -⟩ := hTy ty2 b s2 I2 fs2 cj st2.pre hcj (by rw [ect2]; exact hk5)
  rw [ect2] at v2 v3
  refine wp_ev (a := w') (by exact v1) (wp_ev (a := I2.N (fs.ct cj).ty) (by exact v2) (wp_popS ?_))
  rw [Fd_eval hctx]
  refine wp_callC (N := N) hc2 (fun _ => eval_eng hops hV hE st2.pre.dec v3 y2) ?_
  rintro _ s3 hc3 ⟨t0, fs3, I3, ty3, ⟨⟨⟨K0, u1⟩, u2⟩, rfl⟩, u3⟩
  have u3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := u3
  have st3 := st2.trans u3
  have start : ∀ r fs', Runs (fun i => certWalk2 ops i.1 (O i).check t0 margs >>= fun w => match w with
        | none => pure false
        | some res => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) fs3 r fs' →
      Runs (fun i => certsRest2 ops io i.1 (O i) (whnfCore2 ops (Sx i.1) i.2 true) cj lsj mi rp cnp args margs true) fs r fs' := fun r fs' q =>
    (Runs.read (fun s => s.ct cj) fs).bind (g := fun i ej => K.lift (instFrame io ej.lps lsj []) >>= fun cfr => K.lift (NM.L2.eval ops false i.1 ej.ty cfr) >>= fun ct =>
        certWalk2 ops i.1 (O i).check ct margs >>= fun w => match w with
        | none => pure false
        | some res => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res)
      ((runs_lift (m := fun _ => instFrame io (fs.ct cj).lps lsj []) (K0 := 0) fun _ _ => by unfold instFrame; rw [z3]; exact y1).bind
        (g := fun i cfr => K.lift (NM.L2.eval ops false i.1 (fs.ct cj).ty cfr) >>= fun ct => certWalk2 ops i.1 (O i).check ct margs >>= fun w => match w with
          | none => pure false
          | some res => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res)
        ((runs_lift u1).bind (g := fun i ct => certWalk2 ops i.1 (O i).check ct margs >>= fun w => match w with
          | none => pure false
          | some res => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) q))
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine cwalk_wp (R := ap :: nw rp :: nw mi :: nw cnp :: nw cj :: I1.V mh :: R) hctx hops hV hE hCk hc3 st3.pre u2 hml hn
    (fun z => (hM z).step (fun x hx => (hmv x hx).2) hpool st3) (fun x hx => ⟨(hmv x hx).1, st3.le.vlt (hmv x hx).2⟩) ?_ ?_
  · intro s4 I4 fs4 ty4 _ d1 d2
    exact ⟨false, fs4, I4, ty4, ⟨start _ _ (d1.bind (g := fun i w => match w with
        | none => pure false
        | some res => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) (Runs.pure _ _)), by decide⟩, st3.trans d2⟩
  · intro s4 I4 fs4 ty4 res hc4 d1 d2 d3
    have st4 := st3.trans d3
    refine (cend_wp (Sx := Sx) (R := nw cj :: I1.V mh :: R) hctx hX1 hW hCn hc4 d3.pre d2 hrp hmi hcnp hal
      (hA.step (fun x hx => (hav x hx).2) hpool st4) (fun x hx => ⟨(hav x hx).1, st4.le.vlt (hav x hx).2⟩)).imp (fun r s' hq => ?_) fun _ _ _ x => x
    match r, hq with
    | .retv x, hq =>
      obtain ⟨q, fs5, I5, ty5, ⟨e1, e2⟩, e3⟩ := hq
      exact ⟨q, fs5, I5, ty5, ⟨start _ _ (d1.bind (g := fun i w => match w with
        | none => pure false
        | some res => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) e1), e2⟩, st4.trans e3⟩

set_option maxHeartbeats 2000000 in
/-- **After the comparison of the levels.** -/
theorem cmid_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr)) (hCt : CtRd L T nn)
    (hTy : CtorTyRd L T nn IP) (hIn : InstAt L io IP) {N : Nat} (hW : WhAt L T Sx nn N) (hCn : CnvAt L T O nn N) (hCk : ChkAt L T O nn N)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {c cj lsj mh n i cm : Nat} {args margs : List Nat} {re : RuleEnt} {ap mp r x8 x9 x10 x12 x14 : W}
    (hre : ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct → RuleRow C s'.mem I' nn r re)
    (hmh : VOK fs mh) (hhr : fs.vals[mh]? = some (.const cj lsj)) (hk5 : (fs.ct cj).kind = 5) (hls : lsj < fs.atoms.nls) (heq : cmp.eqs fs.atoms lsj cm = true)
    (hrp : (fs.ct c).rp ≤ (fs.ct c).mi) (hmi : (fs.ct c).mi < 2 ^ 32) (hcnp : (fs.ct cj).cnp < 2 ^ 32) (hal : args.length = (fs.ct c).mi + 1)
    (hi : i < fs.atoms.nin) (hi32 : i < 2 ^ 32)
    (hA : ArgSrc C ty.sp b s.mem I ap args) (hav : ∀ x ∈ args, VOK fs x) (hml : margs.length = n) (hn : n < 2 ^ 32) (hcn : (fs.ct cj).cnp ≤ n)
    (hM : 0 < n → ArgSrc C ty.sp b s.mem I mp margs) (hmv : ∀ x ∈ margs, VOK fs x) :
    wp (certsMidT C [nw n, mp, ap, nw (fs.ct c).rp, nw (fs.ct c).mi, nw (fs.ct cj).cnp, nw cj, I.V mh, x8, x9, x10, r, x12, nw i, x14]) (retQ fun x s' =>
      ERes L T nn ty b s.mem s.ffi I fs
        (fun q fs' _ => Runs (fun j => certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm args margs) fs q fs' ∧ (x = 0 ↔ q = false)) s') X s := by
  obtain ⟨sp, hpool, hsp⟩ := h.pool
  have hcj := (h.vtag hmh.1 hhr).2.1
  obtain ⟨w, p, w1, w2, w3, -⟩ := hTy ty b s I fs cj h hcj hk5
  obtain ⟨n1, n2⟩ := hCt.len ty b s I fs lsj h hls
  have hrr := hre ty b s I fs h rfl
  have run : ∀ q fs', Runs (fun j => if cmp.eqs fs.atoms lsj cm = false ∨ (fs.atoms.lvls lsj).length ≠ (fs.ct cj).nlps then pure false
      else if re.fire = 1 then
        (if re.pins.length ≠ (fs.ct cj).cnp then pure false
          else pinsConv2 ops j.1 (O j).conv i (args.take (fs.ct c).rp) re.pins (margs.take (fs.ct cj).cnp) >>=
            certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs)
      else
        (if args.length < (fs.ct cj).cnp then pure false
          else convAll2 (O j).conv (margs.take (fs.ct cj).cnp) (args.take (fs.ct cj).cnp) >>=
            certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs)) fs q fs' →
      Runs (fun j => certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm args margs) fs q fs' := fun q fs' z =>
    (Runs.read (fun s => (s.ct c, s.ct cj, cmp.eqs s.atoms lsj cm, (s.atoms.lvls lsj).length)) fs).bind
      (g := fun j (q : NM.L2.CEnt × NM.L2.CEnt × Bool × Nat) => if q.2.2.1 = false ∨ q.2.2.2 ≠ q.2.1.nlps then pure false
        else if re.fire = 1 then
          (if re.pins.length ≠ q.2.1.cnp then pure false
            else pinsConv2 ops j.1 (O j).conv i (args.take q.1.rp) re.pins (margs.take q.2.1.cnp) >>=
              certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj q.1.mi q.1.rp q.2.1.cnp args margs)
        else
          (if args.length < q.2.1.cnp then pure false
            else convAll2 (O j).conv (margs.take q.2.1.cnp) (args.take q.2.1.cnp) >>=
              certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj q.1.mi q.1.rp q.2.1.cnp args margs)) z
  unfold certsMidT
  refine wp_ev (a := nw lsj) (by exact (h.vrow hmh.1 hhr rfl).2.1) (wp_ev (a := nw (fs.atoms.lvls lsj).length) (by exact n1) (wp_ev (a := w) (by exact w1)
    (wp_ev (a := nw (fs.ct cj).nlps) (by exact w2) (wp_ite (fun q => wp_pure ?_) fun q => ?_))))
  · exact ⟨false, fs, I, ty, ⟨run _ _ ((Runs.pure false fs).eq fun j => by rw [ite_eq_left (.inr fun e => q (by rw [e]))]), by decide⟩, EStep.refl h⟩
  have hnl : (fs.atoms.lvls lsj).length = (fs.ct cj).nlps := nw_inj n2 w3 (Decidable.byContradiction q)
  have hcond : ¬ (cmp.eqs fs.atoms lsj cm = false ∨ (fs.atoms.lvls lsj).length ≠ (fs.ct cj).nlps) := fun e => e.elim (fun e => by rw [heq] at e; exact nomatch e) fun e => e hnl
  refine wp_ev (a := nw re.fire) (by exact hrr.fire) ?_
  -- the rest, after the parameters
  refine wp_seqI (fun vs s' => vs = [nw n, mp, ap, nw (fs.ct c).rp, nw (fs.ct c).mi, nw (fs.ct cj).cnp, nw cj, I.V mh, x8, x9, x10, r, x12, nw i, x14] ∧ s'.clock ≤ N ∧
      ∃ I1 fs1 ty1, EStep L T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧ ∀ q fs', Runs (fun j => certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj
        (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs true) fs1 q fs' →
        Runs (fun j => certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm args margs) fs q fs') ?_ ?_
  rotate_left
  · rintro _ s1 ⟨rfl, hc1, I1, fs1, ty1, st, run1⟩
    have eV := st.ext.V mh hmh.2
    rw [← eV]
    refine (crest_wp (Sx := Sx) (io := io) hctx hops hio hX1 hV hE hTy hIn hW hCn hCk hc1 st.pre ⟨hmh.1, st.le.vlt hmh.2⟩ (st.le.vals _ _ hhr) (by rw [st.le.ct]; exact hk5)
      (Nat.lt_of_lt_of_le hls st.le.atoms.nls) hrp hmi hcnp (by omega) (hA.step (fun x hx => (hav x hx).2) hpool st) (fun x hx => ⟨(hav x hx).1, st.le.vlt (hav x hx).2⟩)
      hml hn (fun z => (hM z).step (fun x hx => (hmv x hx).2) hpool st) (fun x hx => ⟨(hmv x hx).1, st.le.vlt (hmv x hx).2⟩)).imp (fun q s' hq => ?_) fun _ _ _ x => x
    match q, hq with
    | .retv x, hq =>
      obtain ⟨q, fs5, I5, ty5, ⟨e1, e2⟩, e3⟩ := hq
      exact ⟨q, fs5, I5, ty5, ⟨run1 _ _ e1, e2⟩, st.trans e3⟩
  have mtl : (margs.take (fs.ct cj).cnp).length = (fs.ct cj).cnp := by rw [List.length_take]; omega
  refine wp_ite (fun q => ?_) fun q => ?_
  · have hf : re.fire = 1 := nw_inj (by have := hrr.fireLt; omega) (by decide) q
    obtain ⟨off, -, o2, o3, -⟩ := hrr.pins hf
    refine wp_ev (a := nw re.pins.length) (by exact o2) (wp_ite (fun z => wp_pure ?_) fun z => wp_popS ?_)
    · exact ⟨false, fs, I, ty, ⟨run _ _ ((Runs.pure false fs).eq fun j => by rw [ite_eq_right hcond, ite_eq_left hf, ite_eq_left fun e => z (by rw [e]; rfl)]), by decide⟩, EStep.refl h⟩
    have hpl : re.pins.length = (fs.ct cj).cnp := nw_inj (by omega) (by omega) (Decidable.byContradiction z)
    have run2 : ∀ (ok : Bool) q fs1 fs', Runs (fun j => pinsConv2 ops j.1 (O j).conv i (args.take (fs.ct c).rp) re.pins (margs.take (fs.ct cj).cnp)) fs ok fs1 →
        Runs (fun j => certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs ok) fs1 q fs' →
        Runs (fun j => certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm args margs) fs q fs' := fun ok q fs1 fs' z1 z2 =>
      run _ _ ((z1.bind (g := fun j => certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs) z2).eq
        fun j => by rw [ite_eq_right hcond, ite_eq_left hf, ite_eq_right fun e => e hpl])
    refine pins_loop_wp hctx hops hV hE hCn hN h (n := (fs.ct cj).cnp) (rp := (fs.ct c).rp) (as := args.take (fs.ct c).rp) (ms := margs.take (fs.ct cj).cnp) hf hre hpl mtl hcnp (by rw [List.length_take]; omega) hi hi32 (Nat.le_trans hpool.le hsp)
      (hA.take _) (fun z => (hM (by omega)).take _) (fun x hx => hav x (List.mem_of_mem_take hx)) (fun x hx => hmv x (List.mem_of_mem_take hx)) ?_ ?_
    · intro s1 I1 fs1 ty1 _ d1 d2
      exact ⟨false, fs1, I1, ty1, ⟨run2 _ _ _ _ d1 (Runs.pure _ _), by decide⟩, d2⟩
    · intro s1 I1 fs1 ty1 hc1 d1 d2
      exact ⟨rfl, hc1, I1, fs1, ty1, d2, fun q fs' z => run2 _ _ _ _ d1 z⟩
  · have hf : ¬ re.fire = 1 := fun e => q (by rw [e]; rfl)
    have emi : (nw (fs.ct c).mi + 1).toNat = (fs.ct c).mi + 1 := by
      rw [BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    have clt : nw (fs.ct c).mi + 1 < nw (fs.ct cj).cnp ↔ args.length < (fs.ct cj).cnp := by rw [BitVec.lt_def, emi, nw_toNat (by omega), hal]
    refine wp_ite (fun z => wp_pure ?_) fun z => wp_popS ?_
    · exact ⟨false, fs, I, ty, ⟨run _ _ ((Runs.pure false fs).eq fun j => by rw [ite_eq_right hcond, ite_eq_right hf, ite_eq_left (clt.mp z)]), by decide⟩, EStep.refl h⟩
    have hle : ¬ args.length < (fs.ct cj).cnp := fun e => z (clt.mpr e)
    have run2 : ∀ (ok : Bool) q fs1 fs', Runs (fun j => convAll2 (O j).conv (margs.take (fs.ct cj).cnp) (args.take (fs.ct cj).cnp)) fs ok fs1 →
        Runs (fun j => certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs ok) fs1 q fs' →
        Runs (fun j => certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm args margs) fs q fs' := fun ok q fs1 fs' z1 z2 =>
      run _ _ ((z1.bind (g := fun j => certsRest2 ops io j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) cj lsj (fs.ct c).mi (fs.ct c).rp (fs.ct cj).cnp args margs) z2).eq
        fun j => by rw [ite_eq_right hcond, ite_eq_right hf, ite_eq_right hle])
    refine conv_loop_wp (n := (fs.ct cj).cnp) (P := margs.take (fs.ct cj).cnp) (Q := args.take (fs.ct cj).cnp) (p := mp) (q := ap)
      (A := fun k => mp + nw k <<< (2 : Nat)) (B := fun k => ap + nw k <<< (2 : Nat))
      (R := [nw n, mp, ap, nw (fs.ct c).rp, nw (fs.ct c).mi, nw (fs.ct cj).cnp, nw cj, I.V mh, x8, x9, x10, r, x12, nw i, x14])
      hCn hN h mtl (by rw [List.length_take]; omega) hcnp (fun z => (hM (by omega)).take _) (fun _ => hA.take _)
      (fun x hx => hmv x (List.mem_of_mem_take hx)) (fun x hx => hav x (List.mem_of_mem_take hx)) (fun _ _ => rfl) (fun _ => rfl) (fun k => slot4_shl _ k) (fun k => slot4_shl _ k) ?_ ?_
    · intro s1 I1 fs1 ty1 _ d1 d2
      exact ⟨false, fs1, I1, ty1, ⟨run2 _ _ _ _ d1 (Runs.pure _ _), by decide⟩, d2⟩
    · intro s1 I1 fs1 ty1 hc1 d1 d2
      exact ⟨rfl, hc1, I1, fs1, ty1, d2, fun q fs' z => run2 _ _ _ _ d1 z⟩

set_option maxHeartbeats 2000000 in
/-- **`iota_certs`** is the model's `certs2`. -/
theorem certsAt_of (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr)) (hCt : CtRd L T nn)
    (hRc : RecRd L T nn IP) (hCr : CtorRd L T nn) (hTy : CtorTyRd L T nn IP) (hIn : InstAt L io IP) (hLe : LvsEqAt L T cmp nn)
    {Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}
    (hCe : ∀ j re c cj i lsj cm as ms, Ce j re c cj i lsj cm as ms = certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm as ms)
    {N : Nat} (hW : WhAt L T Sx nn N) (hCn : CnvAt L T O nn N) (hCk : ChkAt L T O nn N) : CertsAt L T Ce nn N := by
  intro ty b s I fs v hd c ls major cj lsj i cm as margs re r hlt h hv hvr hhr hk6 hal hmj hrule hre hi hi32 hcm hcm32
  have hN : s.clock ≤ N := Nat.le_of_lt hlt
  unfold Fd; rw [Nm.F_iota_certs hctx]
  show wp (Nm.l_iota_certs C (I.V v) r (I.V major) (nw i) (nw cm)) _ _ _
  dsimp only [Nm.l_iota_certs, Nm.s_iota_certs]
  obtain ⟨sp, pl, hp, hsp, hpp, hargs⟩ := h.pin
  have hhd : VOK fs hd := (hp.vtag hv.1 hvr).2.1
  have hc27 := (hp.vtag hhd.1 hhr).2.1
  obtain ⟨p, rl, b1, -, -, b4, -, hrow⟩ := hRc _ b s I fs c hp hc27 hk6
  obtain ⟨⟨w, r1, r2, -, -, -, -, -, r8, -⟩, -, -⟩ := hrow _ b s I fs hp rfl
  obtain ⟨o1, -, hk5, o4, o5⟩ := iotaRule_some hrule
  obtain ⟨mh, t, hh, hmh, -, -⟩ := hp.headArgs hmj
  rw [hh] at o1 o4
  have o4 : margs = argsD fs major := o4
  have hhj : fs.vals[mh]? = some (.const cj lsj) := by
    have q : fs.vals[mh]? = some (fs.vals[mh]'hmh.2) := Array.getElem?_eq_getElem hmh.2
    rw [q, ← NM.L2.rowD_of q]; exact congrArg some o1
  have hcj := (hp.vtag hmh.1 hhj).2.1
  have hls32 := (hp.vtag hmh.1 hhj).2.2
  have hls : lsj < fs.atoms.nls := hp.wf.rows mh _ hhj
  obtain ⟨pj, d1, -, hrowj⟩ := hCr _ b s I fs cj hp hcj hk5
  obtain ⟨⟨wj, t1, t2, -, -⟩, -⟩ := hrowj _ b s I fs hp rfl
  obtain ⟨wa, wa', q1, -, -, q4⟩ := hargs v hd as hv.1 hvr
  have hav : ∀ x ∈ as, VOK fs x := fun x hx => args_ok hp.wf hv.2 x (by unfold argsD; rw [hvr]; exact hx)
  have hmv : ∀ x ∈ margs, VOK fs x := fun x hx => args_ok hp.wf hmj.2 x (by rw [← o4]; exact hx)
  obtain ⟨wm, m1, m2⟩ : ∃ wm, ld32 C s.mem (I.V major <<< (5 : Nat)) = some wm ∧ (0 < margs.length → ArgSrc C sp b s.mem I (wm <<< (2 : Nat)) margs) := by
    have hr : fs.vals[major]? = some (fs.vals[major]'hmj.2) := Array.getElem?_eq_getElem hmj.2
    generalize fs.vals[major]'hmj.2 = rm at hr
    unfold NM.L2.headArgs2 at hh
    unfold argsD at o4 hh
    rw [NM.L2.rowD_of hr] at hh
    rw [hr] at o4 hh
    cases rm with
    | app h' as' =>
      obtain ⟨wm, wm', e1, -, -, e4⟩ := hargs major h' as' hmj.1 hr
      exact ⟨wm, e1, fun _ => by rw [show margs = as' from o4]; exact e4⟩
    | _ =>
      have e : major = mh := congrArg Prod.fst hh
      rw [e]
      exact ⟨_, (hp.vrow hmh.1 hhj rfl).1, fun z => by rw [show margs = [] from o4] at z; exact absurd z (by decide)⟩
  refine wp_ev (a := I.V hd) (by exact hp.vhead hv.1 hvr) (wp_ev (a := nw c) (by exact (hp.vrow hhd.1 hhr rfl).1) (wp_retS ?_))
  refine wp_callC (N := N) hN (fun _ => head_of_wp hp.dec hmj) ?_
  rintro _ s1 hc1 ⟨rfl, rfl⟩
  rw [hh]
  refine wp_ev (a := nw cj) (by exact (hp.vrow hmh.1 hhj rfl).1) (wp_ev (a := wj) (by exact t1) (wp_ev (a := nw (fs.ct cj).cnp) (by exact t2) (wp_ev (a := w) (by exact r1)
    (wp_ev (a := nw (fs.ct c).mi) (by exact r2) (wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs.ct c).rp) (by exact r8) (wp_ev (a := wa) (by exact q1) (wp_ev (a := wm) (by exact m1) (wp_popS ?_)))))))))
  refine wp_callC (N := N) hc1 (fun _ => nargs_of_wp hp.dec.dec hmj) ?_
  rintro _ s2 hc2 ⟨rfl, rfl, hml⟩
  rw [← o4] at hml ⊢
  refine wp_ev (a := nw lsj) (by exact (hp.vrow hmh.1 hhj rfl).2.1) (wp_popS ?_)
  have back : ∀ {q : Bool} {s' : St σ} {I' : IdMap} {fs' : NM.L2.State} {ty' : Gh} {x : W}, Runs (fun j => certs2 ops io cmp j.1 (O j) (whnfCore2 ops (Sx j.1) j.2 true) re c cj i lsj cm (as.take ((fs.ct c).mi + 1)) margs) fs q fs' →
      (x = 0 ↔ q = false) → EStep L T nn (ty.pin sp pl) b s.mem s.ffi I fs ty' s' I' fs' → ERes L T nn ty b s.mem s.ffi I fs
        (fun q fs' _ => Runs (fun j => Ce j re c cj i lsj cm (as.take ((fs.ct c).mi + 1)) margs) fs q fs' ∧ (x = 0 ↔ q = false)) s' := fun {q s' I' fs' ty' x} z1 z2 z3 =>
    ⟨q, fs', I', _, ⟨z1.eq fun j => by rw [hCe], z2⟩, z3.unpin hsp hpp⟩
  refine wp_seqI (fun vs s' => ∃ I1 ty1, vs = [nw margs.length, wm <<< (2 : Nat), wa <<< (2 : Nat), nw (fs.ct c).rp, nw (fs.ct c).mi, nw (fs.ct cj).cnp, nw cj, I.V mh, nw c, I.V hd, I.V v, r, I.V major, nw i, nw cm] ∧
      s'.clock ≤ N ∧ EStep L T nn (ty.pin sp pl) b s.mem s.ffi I fs ty1 s' I1 fs ∧ cmp.eqs fs.atoms lsj cm = true) ?_ ?_
  · refine wp_callC (N := N) hc2 (fun _ => hLe _ b _ I fs lsj cm hp.dec.dec.dec hls hcm hls32 hcm32) ?_
    rintro x s3 hc3 ⟨q, _, I1, ty1, ⟨rfl, e2, e3⟩, e4⟩
    have e4 : EStep L T nn (ty.pin sp pl) b s.mem s.ffi I _ ty1 s3 I1 _ := e4
    refine wp_ite (fun z => wp_pure ?_) fun z => wp_pure ⟨I1, ty1, rfl, hc3, e4, ?_⟩
    · obtain rfl := e3.mp z
      refine back (q := false) ?_ (by decide) e4
      exact (Runs.read (fun s : NM.L2.State => (s.ct c, s.ct cj, cmp.eqs s.atoms lsj cm, (s.atoms.lvls lsj).length)) _).bind (g := fun j q => _)
        ((Runs.pure false _).eq fun j => by rw [ite_eq_left (.inl e2.symm)])
    · rw [← e2]
      cases q with
      | true => rfl
      | false => exact absurd (e3.mpr rfl) z
  rintro _ s3 ⟨I1, ty1, rfl, hc3, st, heq⟩
  obtain ⟨sp0, hpool, -⟩ := hp.pool
  have eV := st.ext.V mh hmh.2
  show wp (certsMidT C _) _ _ _
  rw [← eV]
  refine (cmid_wp (Sx := Sx) (io := io) (cmp := cmp) (cm := cm) hctx hops hio hX1 hV hE hCt hTy hIn hW hCn hCk hc3 st.pre hre hmh hhj hk5 hls heq b4 b1 d1
    (args := as.take ((fs.ct c).mi + 1)) (margs := margs) (by rw [List.length_take]; omega) hi hi32 ((q4.step (fun x hx => (hav x hx).2) hpool st).take _)
    (fun x hx => hav x (List.mem_of_mem_take hx)) rfl hml (by omega) (fun z => (m2 z).step (fun x hx => (hmv x hx).2) hpool st) hmv).imp (fun q s' hq => ?_) fun _ _ _ x => x
  match q, hq with
  | .retv x, hq =>
    obtain ⟨q, fs5, I5, ty5, ⟨e1, e2⟩, e3⟩ := hq
    exact back e1 e2 (st.trans e3)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

theorem CtIn.ctorTy (h : CtIn hctx hD hX slot S Lp Rl T nn) : CtorTyRd (lvlSvc hctx hD hX slot S) T nn (InstP C) := fun ty b s I fs c hp hc hk => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  obtain ⟨-, -, -, -, q5, q6⟩ := q.ctor hk
  exact ⟨w, Lp c, w1, q.nlps.1, q.nlps.2, q.lps.1, q5, q6, fun ls hls => ⟨hp.rep.2.1 _ _ q.lps.2, hls⟩⟩

variable {Sx : Nat → NM.L2.Steps} {Sb : Nat → NM.L2.Sub} {O : Nat × Nat → Orc6} {cmp : LvlCmp} {li : NM.L2.LitOps}
  {Pm : Nat × Nat → Nat → Nat → K Nat} {Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}

/-- **The recursion with all of `iota`**: what is left are inference, conversion, the tests for proofs, the comparison of level lists and the literals. -/
theorem whnf_knot7 {M : Nat} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 (lvlOps slot) (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 (lvlOps slot) (lvlInst slot) k)
    (hSb : ∀ i : Nat × Nat, (Sb i.1).iota (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) =
      NM.L2.iota2 (lvlOps slot) (lvlInst slot) i.1 (O i) (Pm i) (Ce i))
    (hO : ∀ isk c ls fs r fs', Runs (fun i => NM.L2.case3_2 (lvlOps slot) (lvlInst slot) cmp i.1 (whnf2 (lvlOps slot) (Sx i.1) i.2) isk c ls) fs r fs' →
      Runs (fun i => (O i).case3 isk c ls) fs r fs')
    (hPm : ∀ i c v, Pm i c v = prepareMajor2 li (O i) (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) c v)
    (hCe : ∀ j re c cj i lsj cm as ms, Ce j re c cj i lsj cm as ms =
      certs2 (lvlOps slot) (lvlInst slot) cmp j.1 (O j) (whnfCore2 (lvlOps slot) (Sx j.1) j.2 true) re c cj i lsj cm as ms)
    (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hSu' : SuccRd (lvlSvc hctx hD hX slot S) T nn)
    (hLe : LvsEqAt (lvlSvc hctx hD hX slot S) T cmp nn)
    (hLc : LitCtorAt (lvlSvc hctx hD hX slot S) T li nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T Sb nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N →
      InferAt (lvlSvc hctx hD hX slot S) T O nn N ∧ ConvAt (lvlSvc hctx hD hX slot S) T O nn N ∧ PrfAt (lvlSvc hctx hD hX slot S) T O nn N ∧
      MajPrfAt (lvlSvc hctx hD hX slot S) T O nn N ∧ CnvAt (lvlSvc hctx hD hX slot S) T O nn N ∧ ChkAt (lvlSvc hctx hD hX slot S) T O nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N → LitAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WfAt (lvlSvc hctx hD hX slot S) T Sx nn N → WgAt (lvlSvc hctx hD hX slot S) T Sx nn N → MwAt (lvlSvc hctx hD hX slot S) T Sx nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧ WfAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T Sx nn N :=
  whnf_knot6 hcmp hX1 hV hSx hSp hSu hSd hSb hO hPm hT hSu' hLc hLit (fun N hN h1 h2 =>
    have ⟨i1, i2, i3, i4, i5, i6⟩ := hI N hN h1 h2
    ⟨i1, i2, i3, i4, certsAt_of hctx (lvlOps_ok slot) (lvlInst_ok slot) hX1 hV (fun _ _ _ N => eval_lvl hctx hD hX slot S N) hT.rd hT.recu hT.ctor hT.ctorTy
      (instAt_lvl hctx hD hX hX1 slot S _) hLe hCe h1 i5 i6⟩) hLi hMw
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.certsAt_of
#print axioms ConPanqueque.Lift.Stores.CtIn.ctorTy
#print axioms ConPanqueque.Lift.Stores.whnf_knot7
