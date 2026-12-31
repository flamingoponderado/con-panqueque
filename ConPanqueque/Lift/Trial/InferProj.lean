import ConPanqueque.Lift.Trial.ProjGuard

/-!
# Trial: `infer_proj`

**`infer_proj_wp`**: the type of a projection from the type of its subject is the model's `projType2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr ne_of_toNat relName slot4 slot4_toNat slot4_shift lo32_small pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms VRec K VOK guard2 guardMemo2 atomM whnf2 projType2 projHead rowD)

variable {σ : Type}

section
variable {ops : AtomOps} {io : InstOps} {Wh : Nat × Nat → Nat → K Nat} {G : Nat × Nat → Nat → Nat → Nat → K Bool} {fs fs1 fs2 fs3 fs' : NM.L2.State}

theorem runs_projType {sn i tp subj te body ls inst f r : Nat} {lps : List ConLeche.Name} {targs : List Nat} {a1 : Atoms} (h1 : Runs (fun k => Wh k tp) fs te fs1)
    (h2 : projHead fs1 te sn i = some (body, lps, ls, targs)) (h3 : Runs (fun k => guardMemo2 (NM.L2.headArgs2 fs1 te).1 i (G k sn ls i)) fs1 true fs2)
    (h4 : io.instMk fs2.atoms lps ls = .ok (inst, a1)) (h5 : NM.L2.frBuild body inst (targs ++ [subj]) { fs2 with atoms := a1 } = .ok (f, fs3))
    (h6 : Evals ops false body f fs3 r fs') : Runs (fun k => projType2 ops io k.1 (G k) (Wh k) pure sn i tp subj) fs r fs' := by
  obtain ⟨K6, h6⟩ := h6
  refine h1.bind (g := fun k te => K.read (fun s => projHead s te sn i) >>= fun q =>
      match q with
      | none => K.fail .internal
      | some (body, lps, ls, targs) =>
        K.read (fun s => (NM.L2.headArgs2 s te).1) >>= fun hv =>
        guardMemo2 hv i (G k sn ls i) >>= fun g =>
          match g with
          | false => K.fail .internal
          | true =>
            K.lift (atomM fun a => io.instMk a lps ls) >>= fun inst =>
              K.lift (NM.L2.frBuild body inst (targs ++ [subj])) >>= fun f2 =>
                K.lift (NM.L2.eval ops false k.1 body f2) >>= pure) ?_
  refine (Runs.read (fun s => projHead s te sn i) fs1).bind (g := fun k q =>
      match q with
      | none => K.fail .internal
      | some (body, lps, ls, targs) =>
        K.read (fun s => (NM.L2.headArgs2 s te).1) >>= fun hv =>
        guardMemo2 hv i (G k sn ls i) >>= fun g =>
          match g with
          | false => K.fail .internal
          | true =>
            K.lift (atomM fun a => io.instMk a lps ls) >>= fun inst =>
              K.lift (NM.L2.frBuild body inst (targs ++ [subj])) >>= fun f2 =>
                K.lift (NM.L2.eval ops false k.1 body f2) >>= pure) ?_
  rw [h2]
  refine (Runs.read (fun s => (NM.L2.headArgs2 s te).1) fs1).bind (g := fun k hv => guardMemo2 hv i (G k sn ls i) >>= fun g =>
          match g with
          | false => K.fail .internal
          | true =>
            K.lift (atomM fun a => io.instMk a lps ls) >>= fun inst =>
              K.lift (NM.L2.frBuild body inst (targs ++ [subj])) >>= fun f2 =>
                K.lift (NM.L2.eval ops false k.1 body f2) >>= pure) ?_
  refine h3.bind (g := fun k g =>
          match g with
          | false => K.fail .internal
          | true =>
            K.lift (atomM fun a => io.instMk a lps ls) >>= fun inst =>
              K.lift (NM.L2.frBuild body inst (targs ++ [subj])) >>= fun f2 =>
                K.lift (NM.L2.eval ops false k.1 body f2) >>= pure) ?_
  refine (runs_lift (m := fun _ => atomM fun a => io.instMk a lps ls) (K0 := 0) (fun _ _ => by unfold atomM; dsimp only; rw [h4])).bind (g := fun k inst =>
              K.lift (NM.L2.frBuild body inst (targs ++ [subj])) >>= fun f2 =>
                K.lift (NM.L2.eval ops false k.1 body f2) >>= pure) ?_
  refine (runs_lift (m := fun _ => NM.L2.frBuild body inst (targs ++ [subj])) (K0 := 0) fun _ _ => h5).bind (g := fun k f2 =>
                K.lift (NM.L2.eval ops false k.1 body f2) >>= pure) ?_
  exact (runs_lift (m := fun k => NM.L2.eval ops false k body f) (K0 := K6) h6).bind (g := fun _ r => pure r) (Runs.pure _ _)
end

/-- `infer_proj` after the guard. -/
noncomputable def prE (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68719477760) fun v =>
  if 148176367616 < v + x.getD 1 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
  PM.upd (fun m => st64 C m 68719477760 (v + ((x.getD 1 0 + 2) <<< (2 : Nat) &&& 4294967288) + 8)) (PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (5 : Nat))) fun v16 =>
    PM.popS List.tail ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 4 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + x.getD 1 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))
      (v16 <<< (2 : Nat) :: 0 :: v :: x))).seqS fun x =>
    PM.upd (fun m => st32 C m (x.getD 0 0 + x.getD 2 0 <<< (2 : Nat)) (x.getD 9 0)) (
    PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 3 0 <<< (2 : Nat))) fun y =>
    PM.ev (fun s => ld32 C s.mem (94489280512 + y <<< (7 : Nat) + 92)) fun y =>
    PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (5 : Nat) + 4)) fun y1 =>
    (Nm.l_inst_mk C y y1).call (fun w => PM.popS List.tail ((Nm.l_fr_build C w (x.getD 0 0) (x.getD 2 0 + 1) (x.getD 1 0)).call (fun w =>
      PM.upd (fun m => st64 C m 68719477760 (x.getD 0 0)) (PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108]) [x.getD 1 0, w]).call (fun w => PM.pure (SR.retv w)) PM.throw)))
      PM.throw)) PM.throw)))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Sx : Nat → NM.L2.Steps} {Iv : Nat × Nat → Nat → K Nat} {cmp : LvlCmp}
  {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The words of a spine or an atom. -/
theorem EPre.spineW (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {te hd t ls : Nat} {as : List Nat} (hte : VOK fs te) (hha : NM.L2.headArgs2 fs te = (hd, as))
    (hhr : fs.vals[hd]? = some (.const t ls)) : ∃ w, ld32 C s.mem (I.V te <<< (5 : Nat)) = some w ∧ ArgsAt C s.mem (w <<< (2 : Nat)) (as.map I.V) ∧ (w <<< (2 : Nat)).toNat + 4 * as.length < 2 ^ 34 := by
  have hr : fs.vals[te]? = some (fs.vals[te]'hte.2) := Array.getElem?_eq_getElem hte.2
  generalize fs.vals[te]'hte.2 = r at hr
  unfold NM.L2.headArgs2 at hha
  rw [NM.L2.rowD_of hr] at hha
  cases r with
  | app hd' as' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hha
    obtain ⟨w, w', w1, -, -, w2, -, w3⟩ := h.args hte.1 hr
    exact ⟨w, w1, w2, by omega⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hha
    have w1 := (h.vrow hte.1 hhr rfl).1
    have := (h.vtag hte.1 hhr).2.1
    have e : (nw t <<< (2 : Nat) : W).toNat = 4 * t := by simp only [nw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    exact ⟨_, w1, ⟨by omega, by show _ + 4 * 0 < _; omega, fun _ _ q => nomatch q⟩, by show _ + 4 * 0 < _; omega⟩

set_option maxHeartbeats 4000000 in
theorem prE_wp (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hT : CtIn hctx hD hX slot S Lp Rl T nn) {N : Nat} (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {body t ls hd te subj tc np nf nl : Nat} {as : List Nat} {x5 x6 x7 : W}
    (hbd : body < nn) (hte : VOK fs te) (hhd : VOK fs hd) (hhr : fs.vals[hd]? = some (.const t ls)) (hha : NM.L2.headArgs2 fs te = (hd, as)) (hls : ls < fs.atoms.nls)
    (htb : (fs.ct t).tbl = some (tc, np, nf, nl)) (hsub : VOK fs subj) :
    wp (prE C [I.N body, nw as.length, nw t, I.V hd, I.V te, x5, x6, x7, I.V subj]) (retQ fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (∃ inst a1 f fs1, (lvlInst slot).instMk fs.atoms (fs.ct t).lps ls = .ok (inst, a1) ∧
        NM.L2.frBuild body inst (as ++ [subj]) { fs with atoms := a1 } = .ok (f, fs1) ∧ Evals (lvlOps slot) false body f fs1 r fs') ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hops := lvlOps_ok slot
  have hio := lvlInst_ok slot
  have hIn : InstAt (lvlSvc hctx hD hX slot S) (lvlInst slot) (InstP C) := instAt_lvl hctx hD hX hX1 slot S _
  have hb := h.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have eG := GSS_nat
  obtain ⟨wv, a1, a2, a3⟩ := h.spineW hte hha hhr
  have hasv : ∀ x ∈ as, VOK fs x := by
    have q := args_ok h.wf hte.2
    obtain ⟨hd', _, e1, -⟩ := h.headArgs hte
    rw [hha] at e1
    rw [(Prod.mk.inj e1).2]; exact q
  have hal : as.length < 2 ^ 32 := by omega
  have ena : (nw as.length).toNat = as.length := nw_toNat hal
  unfold prE
  refine wp_ev (a := b) (by exact h.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_)
  have hcap : ¬ 148176367616 < b + nw as.length <<< (2 : Nat) := hcap
  have hbn : (b + nw as.length <<< (2 : Nat)).toNat = b.toNat + 4 * as.length := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ena]; omega
  have hcap : b.toNat + 4 * as.length ≤ 148176367616 := by
    rw [BitVec.lt_def, hbn, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap; omega
  obtain ⟨n1, n2, n3⟩ := spill_nat (b := b) (n := as.length) (by omega) (by omega)
  obtain ⟨b', hb'⟩ : ∃ b', b' = b + ((nw as.length + 2) <<< (2 : Nat) &&& 4294967288) + 8 := ⟨_, rfl⟩
  rw [← hb'] at n1 n2 n3
  obtain ⟨u1, hm1⟩ := (EMid.refl h).room hV (b2 := b') ⟨by omega, by omega, n3 hba⟩ (by omega)
  refine wp_upd (m := upd1 s.mem GSS b') (by show st64 C s.mem GSS (b + ((nw as.length + 2) <<< (2 : Nat) &&& 4294967288) + 8) = _; rw [← hb']; exact u1) ?_
  generalize hs1e : ({ s with mem := upd1 s.mem GSS b' } : St σ) = s1 at hm1
  have em1 : s1.mem = upd1 s.mem GSS b' := by rw [← hs1e]
  have eN1 : s1.clock ≤ N := by rw [← hs1e]; exact hN
  have gsame : ∀ a : W, a.toNat % 4 = 0 → a.toNat < 2 ^ 34 → ld32 C s1.mem a = ld32 C s.mem a := fun a a1 a2 => by
    have q := align8_toNat a
    rw [em1]; exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by omega)))
  have hdom : ∀ j, j < as.length → C.dom (align8 (slot4 b j)) = true := fun j hj => by
    have t : (slot4 b j).toNat = b.toNat + 4 * j := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have q := align8_toNat (slot4 b j)
    obtain ⟨cells, hp, -⟩ := h.far
    exact hp.evc.dom _ (by omega) (.inr (.inr (.inr (.inl (by unfold AreaT; omega)))))
  have hlo : ∀ x, VOK fs x → lo32 (I.V x) = I.V x := fun x hx => by
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S, F, hMa⟩ := hp.evm.mach
    exact lo32_small (hMa.V_lt hx.1 hx.2)
  have hat : ArgsAt C s1.mem (wv <<< (2 : Nat)) (as.map I.V) := a2.congr fun a a1 a2 a3 => gsame a a1 (by rw [List.length_map] at a3; omega)
  have l1 : (as.map I.V).length = as.length := List.length_map _
  have a1' : ld32 C s1.mem (I.V te <<< (5 : Nat)) = some wv := by
    have hv' : (I.V te).toNat < 2 ^ 28 := by
      obtain ⟨cells, hp, -⟩ := h.far
      obtain ⟨S, F, hMa⟩ := hp.evm.mach
      have := hMa.st.vf.ids.V_hi te hte.1 hte.2; omega
    have e5 : (I.V te <<< (5 : Nat)).toNat = 32 * (I.V te).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact (gsame _ (by omega) (by omega)).trans a1
  refine wp_ev (a := wv) (by exact a1') (wp_popS (wp_seqS (wp_popS ?_)))
  refine wp_copyK (s := s1) (m0 := s1.mem) (p := wv <<< (2 : Nat)) (d := b) (d' := b) (nW := nw as.length) (out := []) (l := as.map I.V) (N := as.length)
    (CopiedL.start hba (by omega)) hat (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hlo y (hasv y hy)) (by rw [l1]; show 0 + _ ≤ _; omega) (by omega) hdom
    (by rw [l1]; omega) (slot4_zero b).symm (by rw [ena, l1])
    (fun q => wv <<< (2 : Nat) :: q :: b :: [I.N body, nw as.length, nw t, I.V hd, I.V te, x5, x6, x7, I.V subj])
    (fun _ _ => rfl) (fun _ => rfl) ?_
  intro s2 hf2 hk2 hc2
  rw [List.nil_append] at hc2
  have hm2 := hm1.copied hV hc2 hf2 hb (by omega)
  obtain ⟨m3, k1, k2, hm3⟩ := hm2.put hV hc2.at_ hb (by rw [l1]; omega) (hlo subj hsub)
  have hda : b + nw as.length <<< (2 : Nat) = slot4 b (as.map I.V).length := by rw [slot4_shift, ena, l1]
  refine wp_upd (m := m3) (by show st32 C s2.mem (b + nw as.length <<< (2 : Nat)) (I.V subj) = _; rw [hda]; exact k1) ?_
  obtain ⟨w, w1, q⟩ := hT ty _ _ _ _ hm3.pre.tab t (h.vtag hhd.1 hhr).2.1
  obtain ⟨-, -, -, -, -, -, p, p1, p2, -, -⟩ := q.tbl _ _ _ _ htb
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact p1) (wp_ev (a := nw ls) (by exact (hm3.pre.vrow hhd.1 hhr rfl).2.1) ?_))
  refine wp_callC (N := N) (by exact Nat.le_trans hk2 eN1) (fun _ => inst_eng hio hV hIn hm3.pre.dec hls ⟨hm3.pre.rep.2.1 _ _ p2, hls⟩) ?_
  rintro _ s4 hc4 ⟨inst, fs4, I4, ty4, ⟨rfl, rfl, z1, z2, at4, z3, rfl⟩, z5⟩
  have hm4 := hm3.dec.step (s2 := s4) z5
  have k4 := argsAt_keep k2 z5.keep (by omega) (by rw [List.length_append, l1, List.length_singleton]; omega)
  have hPm : as.map I4.V ++ [I4.V subj] = (as ++ [subj]).map I4.V := by rw [List.map_append]; rfl
  rw [hPm] at k4
  have elen : nw as.length + 1 = BitVec.ofNat 64 (as ++ [subj]).length := by
    rw [List.length_append, List.length_singleton]; exact (BitVec.ofNat_add _ _).symm
  refine wp_popS ?_
  show wp (PM.call (Nm.l_fr_build C (nw inst) b (nw as.length + 1) (I4.N body)) _ _) _ _ _
  rw [elen]
  have hsz : ({ fs with atoms := at4 } : NM.L2.State).vals.size = fs.vals.size := rfl
  refine wp_callC (N := N) hc4 (fun _ => fr_build_eng hV hm4.pre.dec z2 z1 hbd (fun x hx => ?_) k4 (.inr ⟨hbl, by rw [List.length_append, List.length_singleton]; omega⟩)) ?_
  · rcases List.mem_append.mp hx with hx | hx
    · exact hasv x hx
    · obtain rfl := List.mem_singleton.mp hx; exact hsub
  rintro x s5 hc5 ⟨f, fs5, I5, ty5, ⟨⟨j1, fr, j2⟩, rfl⟩, j3⟩
  have hm5 := hm4.dec.step (s2 := s5) j3
  have hp5 := hm5.pop hV hb
  refine wp_upd (m := upd1 s5.mem GSS b) (by show st64 C s5.mem GSS b = _; rw [st64_upd1, ite_eq_left hm5.pre.ss.2]) (wp_popS ?_)
  rw [Fd_eval hctx]
  have eNm : I4.N body = I5.N body := by rw [hm5.ext.N]
  refine wp_callC (N := N) (by exact hc5) (fun _ => by
    show wp (Nm.l_eval C (I4.N body) _) _ _ _
    rw [eNm]; exact eval_eng hops hV hE hp5.pre.dec hbd j2) ?_
  rintro x s6 hc6 ⟨r1, fs6, I6, ty6, ⟨⟨e1, e2⟩, rfl⟩, e3⟩
  exact wp_pure ⟨r1, fs6, I6, ty6, ⟨⟨inst, at4, f, fs5, z3, j1, e1⟩, e2, rfl⟩, hp5.trans e3⟩

set_option maxHeartbeats 4000000 in
/-- **`infer_proj`** is the model's `projType2`. -/
theorem infer_proj_wp {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tf)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hL : LeqIn C (Tf ch)) (hT : CtIn hctx hD hX slot S Lp Rl (Tf ch) nn)
    {N : Nat} (hWn : WnAt (lvlSvc hctx hD hX slot S) (Tf ch) Sx nn N) (hIv : IoPAt (lvlSvc hctx hD hX slot S) (Tf ch) Iv nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) {sn i tp subj : Nat} (hsn : sn < 2 ^ 27) (hi : i < 2 ^ 32) (htp : VOK fs tp) (hsub : VOK fs subj) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 112, 114, 111, 106]) [nw sn, nw i, I.V tp, I.V subj]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun k => projType2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k))
        (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) pure sn i tp subj) fs r fs' ∧ (rowD fs tp).kind ≠ 6 ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hX' := h.evc.hX
  unfold Fd; rw [Nm.F_infer_proj hctx]
  show wp (Nm.l_infer_proj C (nw sn) (nw i) (I.V tp) (I.V subj)) _ _ _
  dsimp only [Nm.l_infer_proj, Nm.s_infer_proj]
  rw [Fd_whnf hctx]
  refine wp_retS (wp_callC (N := N) hN (fun hc => hWn _ _ _ _ _ tp hc h.dec htp) ?_)
  rintro _ s1 hc1 ⟨te, fs1, I1, ty1, ⟨r1, hte, rfl⟩, st1⟩
  have hsub1 : VOK fs1 subj := ⟨hsub.1, st1.le.vlt hsub.2⟩
  have esub : I.V subj = I1.V subj := (st1.ext.V subj hsub.2).symm
  rw [esub]
  refine wp_popS (wp_callC (N := N) hc1 (fun _ => head_of_wp st1.pre.dec hte) ?_)
  rintro _ s1' hc1' ⟨rfl, rfl⟩
  have st1 := st1.at (s' := s1.dec) rfl rfl
  have h1 := st1.pre
  obtain ⟨hd, _, hha, hhd, -⟩ := h1.headArgs hte
  rw [hha]
  have hhr : fs1.vals[hd]? = some (fs1.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
  generalize fs1.vals[hd]'hhd.2 = rr at hhr
  obtain ⟨hdt, hrng⟩ := h1.vtag hhd.1 hhr
  refine wp_ev (a := tagW rr) (by exact hdt) (wp_ite (fun _ => wp_throw (hX' _ _)) fun htg => ?_)
  obtain ⟨t, ls, rfl⟩ := tagW_const hrng (Decidable.byContradiction htg)
  have hls : ls < fs1.atoms.nls := h1.wf.rows _ _ hhr
  have ht : t < 2 ^ 27 := hrng.1
  obtain ⟨hva, hvb, -⟩ := h1.vrow hhd.1 hhr rfl
  refine wp_ev (a := nw t) (by exact hva) (wp_popS (wp_callC (N := N) hc1' (fun _ => nargs_of_wp h1.dec hte) ?_))
  rintro _ s2 hc2 ⟨rfl, rfl, hal⟩
  have st1 := st1.at (s' := s1.dec.dec) rfl rfl
  have h1 := st1.pre
  obtain ⟨hva, hvb, -⟩ := h1.vrow hhd.1 hhr rfl
  obtain ⟨w, w1, q⟩ := hT ty1 _ _ _ _ h1.tab t ht
  obtain ⟨fl, f1, f2, -⟩ := q.flags
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact f1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hfl => ?_))
  have htn : (fs1.ct t).tbl ≠ none := fun e => hfl (f2.mpr e)
  obtain ⟨⟨tc, np, nf, nl⟩, htb⟩ : ∃ q, (fs1.ct t).tbl = some q := Option.ne_none_iff_exists'.mp htn
  obtain ⟨-, b2, b3, -, t2, -, p, t3, t4, t5, t6⟩ := q.tbl _ _ _ _ htb
  obtain ⟨off, o1, o2, o3, o4⟩ := q.bod htn
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs1.ct t).bodies.length) (by exact o1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hib => ?_))
  have hib : i < (fs1.ct t).bodies.length := by
    have hib : ¬ nw (fs1.ct t).bodies.length ≤ nw i := hib
    rw [BitVec.le_def, nw_toNat (by omega), nw_toNat hi] at hib; omega
  obtain ⟨g1, g3⟩ := o4 i _ (List.getElem?_eq_getElem hib)
  have hbo : (fs1.ct t).bodies[i]? = some (fs1.ct t).bodies[i] := List.getElem?_eq_getElem hib
  generalize (fs1.ct t).bodies[i] = body at g1 g3 hbo
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw off) (by exact o2) (wp_ev (a := I1.N body) (by
    show ld32 C _ (103079215104 + (nw off + nw i) <<< (2 : Nat)) = _
    rw [show nw off + nw i = nw (off + i) from (BitVec.ofNat_add _ _).symm]; exact g1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hts => ?_)))
  have hts : t = sn := nw_inj (by omega) (by omega) (Decidable.byContradiction hts)
  subst hts
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw np) (by exact t2) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hnp => ?_))
  have hnp : (argsD fs1 te).length = np := nw_inj hal b2 (Decidable.byContradiction hnp)
  obtain ⟨l1, l2⟩ := hT.rd.len ty1 b _ I1 fs1 ls h1 hls
  obtain ⟨_, -, m1, m2, -⟩ := NmL.len (h1.rep.2.1 _ _ t4) h1.rep.1
  refine wp_ev (a := nw ls) (by exact hvb) (wp_ev (a := nw (fs1.atoms.lvls ls).length) (by exact l1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact t3)
    (wp_ev (a := nw (fs1.ct t).lps.length) (by exact m1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hle => ?_)))))
  have hle : (fs1.atoms.lvls ls).length = (fs1.ct t).lps.length := nw_inj l2 (by omega) (Decidable.byContradiction hle)
  have hpH : projHead fs1 te t i = some (body, (fs1.ct t).lps, ls, argsD fs1 te) := by
    unfold projHead
    rw [hha, NM.L2.rowD_of hhr]; dsimp only
    rw [htb]; dsimp only
    rw [hbo]; dsimp only
    exact ite_eq_left ⟨by omega, rfl, hnp, by omega⟩
  have k6 : (rowD fs tp).kind ≠ 6 := fun k6 => by
    obtain ⟨e1, e2⟩ := Runs.det r1 (runs0_wn_val (St := Sx) (ops := lvlOps slot) (v := tp) (fs := fs) (by rw [k6]; rfl))
    have ha := hha
    have hb := NM.L2.rowD_of hhr
    unfold NM.L2.headArgs2 at ha
    rw [e1, e2] at ha
    rw [e2] at hb
    cases hrw : rowD fs tp with
    | pi a c => rw [hrw] at ha; rw [← (Prod.mk.inj ha).1, hrw] at hb; exact nomatch hb
    | _ => rw [hrw] at k6; exact absurd k6 (by simp [VRec.kind])
  refine wp_ev (a := nw ls) (by exact hvb) (wp_popS (wp_seqI (fun vs s' => ∃ fs2 I2 ty2, vs = [I1.N body, nw (argsD fs1 te).length, nw t, I1.V hd, I1.V te, nw t, nw i, I.V tp, I1.V subj] ∧ s'.clock ≤ N ∧
      Runs (fun k => guardMemo2 hd i (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) t ls i)) fs1 true fs2 ∧
        EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty2 s' I2 fs2 ∧ fs1.Le fs2 ∧ IdExt I1 I2 fs1) ?_ ?_))
  · refine wp_callC (N := N) hc2 (fun _ => guard_wp hcmp hX1 hV hTy hL hT hWn hIv (by exact Nat.le_trans (Nat.sub_le _ _) hc2) h1.dec hhd ht hls (by omega) htb) ?_
    rintro x s3 hc3 ⟨fs2, I2, ty2, r2, st2⟩
    exact wp_pure ⟨fs2, I2, ty2, rfl, hc3, r2, st1.trans st2, st2.le, st2.ext⟩
  rintro _ s3 ⟨fs2, I2, ty2, rfl, hc3, r2, st3, le2, ex2⟩
  have hte2 : VOK fs2 te := ⟨hte.1, le2.vlt hte.2⟩
  obtain ⟨hh2, ha2⟩ := headArgs_le le2 hte
  have hsub2 : VOK fs2 subj := ⟨hsub1.1, le2.vlt hsub1.2⟩
  have ect : fs2.ct = fs1.ct := le2.ct
  rw [← ex2.V te hte.2, ← ex2.V hd hhd.2, ← ex2.V subj hsub1.2, ← ex2.N]
  refine wp.imp (prE_wp hX1 hV hE hT hc3 st3.pre (as := argsD fs1 te) (te := te) (hd := hd) (t := t) (ls := ls) g3 hte2 ⟨hhd.1, le2.vlt hhd.2⟩ (le2.vals _ _ hhr) (hh2.trans hha)
    (Nat.lt_of_lt_of_le hls le2.atoms.nls) (by rw [ect]; exact htb) hsub2) (fun o s' q' => ?_) fun _ _ _ x => x
  cases o with
  | retv x =>
    obtain ⟨r, fs3, I3, ty3, ⟨⟨inst, a1, f, fs4, e1, e2, e3⟩, e4, e5⟩, st4⟩ := q'
    exact ⟨r, fs3, I3, ty3, ⟨runs_projType r1 hpH (by rw [hha]; exact r2) (by rw [← ect]; exact e1) e2 e3, k6, e4, e5⟩, st3.trans st4⟩
  | _ => exact q'
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.prE_wp
#print axioms ConPanqueque.Lift.Stores.infer_proj_wp
