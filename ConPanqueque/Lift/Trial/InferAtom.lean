import ConPanqueque.Lift.Trial.ProjLitWp
import ConPanqueque.Lift.Trial.FastRd
import ConPanqueque.Lift.Trial.Walk
import ConPanqueque.NM.L2.IoVal

/-!
# Trial: the types of atoms

`lvlLo`: the level constructors of inference; `lv_succ_eng`, `lv_imax_eng`: `lv_mk` at them.  `const_type_wp`: `const_type` is `constTy2`.
**`infer_atom_wp`**: `infer_atom` is the model's `inferAtom2`.
-/

namespace ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LvlOps)

/-- **The level constructors of inference.** -/
noncomputable def lvlLo : LvlOps where
  succ a l := open Classical in if LvOK a ∧ l < a.nl then .ok (putLvl a (.succ (a.lvl l))) else .error .internal
  imax a l1 l2 := open Classical in if LvOK a ∧ l1 < a.nl ∧ l2 < a.nl then .ok (putLvl a (.imax (a.lvl l1) (a.lvl l2))) else .error .internal

theorem putLvl_inj {a : Atoms} {L : Level} (h : LvOK a) (hk : Kids a L) (hI : a.Inj) : (putLvl a L).2.Inj := by
  obtain ⟨h1, h2, -, -⟩ := putLvl_spec h hk
  exact ⟨h2.inj, by rw [h1.nls, h1.lvls]; exact hI.lvls, by rw [h1.nin, h1.inst]; exact hI.inst, by rw [h1.ext.name]; exact hI.name,
    by rw [h1.lit, h1.litR]; exact hI.lit⟩

theorem lvlLo_ok : lvlLo.OK where
  succ a a' l l' hl h := by
    dsimp only [lvlLo] at h
    split at h
    · rename_i hk
      have hp := putLvl_spec hk.1 (L := .succ (a.lvl l)) ⟨l, hl, rfl⟩
      rw [Except.ok.inj h] at hp
      exact ⟨hp.ext.ext, hp.lt, hp.eq⟩
    · exact nomatch h
  imax a a' l1 l2 l' h1 h2 h := by
    dsimp only [lvlLo] at h
    split at h
    · rename_i hk
      have hp := putLvl_spec hk.1 (L := .imax (a.lvl l1) (a.lvl l2)) ⟨⟨l1, h1, rfl⟩, ⟨l2, h2, rfl⟩⟩
      rw [Except.ok.inj h] at hp
      exact ⟨hp.ext.ext, hp.lt, hp.eq⟩
    · exact nomatch h
  succInj a a' l l' hI h := by
    dsimp only [lvlLo] at h
    split at h
    · rename_i hk
      have hp := putLvl_inj hk.1 (L := .succ (a.lvl l)) ⟨l, hk.2, rfl⟩ hI
      rw [Except.ok.inj h] at hp; exact hp
    · exact nomatch h
  imaxInj a a' l1 l2 l' hI h := by
    dsimp only [lvlLo] at h
    split at h
    · rename_i hk
      have hp := putLvl_inj hk.1 (L := .imax (a.lvl l1) (a.lvl l2)) ⟨⟨l1, hk.2.1, rfl⟩, ⟨l2, hk.2.2, rfl⟩⟩ hI
      rw [Except.ok.inj h] at hp; exact hp
    · exact nomatch h
end ConPanqueque.Lift.Lvl

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (FCell AtomOps InstOps LvlOps Atoms VRec K VOK internV atomM instFrame constTy2 litTyV2 inferAtom2)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- `intern` at a sort. -/
theorem mk_sort_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {l : Nat} (hl : l < fs.atoms.nl) (hl32 : l < 2 ^ 32) :
    wp (Nm.l_intern C 1 (nw l) 0 0) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV (.sort l) fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  refine (hp.evm.intern hp.evc hp.top (r := .sort l) (tag := 1) (a := nw l) (c := 0) (k := 0) (vd := 0) hl32 rfl
    ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g1, g2, -, -, -⟩ := NM.L2.internV_abs hp.wf (r := .sort l) hl (fun hh => nomatch hh) q1
    have hcc := NM.L2.internV_c q1
    exact ⟨g1, g2, hp.cok.mono hp.wf g1 hcc, by rw [hcc]⟩
  · rintro v fs' I' ⟨q1, q2, q3⟩
    obtain ⟨-, -, g3, g4, -⟩ := NM.L2.internV_abs hp.wf (r := .sort l) hl (fun hh => nomatch hh) q1
    exact ⟨q1, ⟨g3, g4⟩, q2⟩

/-- **`const_type`**. -/
theorem const_type_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr)) (hK : CtRd L T nn) (hId : GenRd L T nn IP) (hIn : InstAt L io IP)
    (h : EPre L T nn ty b s I fs) {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) :
    wp (Nm.l_const_type C (nw c) (nw ls)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun t fs' I' => Runs (fun i => constTy2 ops io i.1 c ls) fs t fs' ∧ VOK fs' t ∧ x = I'.V t) s') X s := by
  have hX : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  dsimp only [Nm.l_const_type, Nm.s_const_type]
  obtain ⟨u, u1, u2, u3, -⟩ := hK.row ty b s I fs c h hc
  obtain ⟨l1, l2⟩ := hK.len ty b s I fs ls h hls
  refine wp_ev (a := u) (by exact u1) (wp_ev (a := nw (fs.ct c).kind) (by exact u2) (wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_))
  have hk : (fs.ct c).kind ≠ 0 := fun e => q (by rw [e]; rfl)
  obtain ⟨w, p, w1, w2, w3, w4, hip, -, -, -, -⟩ := hId ty b s I fs c h hc hk
  refine wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact l1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).nlps) (by exact w2) (wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_)))
  have hnl : (fs.ct c).nlps = (fs.atoms.lvls ls).length := (nw_inj l2 w3 (Decidable.byContradiction q)).symm
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact w4) (wp_retS (wp_call ((inst_eng (s := s.dec) hio hV hIn h.dec hls (hip ls hls)).imp ?_ fun _ _ _ x => wp_throw x))))
  rintro _ s1 ⟨i, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
  have z5 : EStep L T nn ty b s.mem s.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
  refine wp_popS (wp_call ((fr_root_wp (s := s1.dec) hV z5.pre.dec z1 z2).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s2 ⟨fe, fs2, I2, ty2, ⟨y1, rfl, y2⟩, y3⟩
  have y3 : EStep L T nn ty1 b s1.mem s1.ffi I1 { fs with atoms := a1 } ty2 s2 I2 fs2 := y3
  have st2 := z5.trans y3
  have ect2 : fs2.ct = fs.ct := st2.le.ct
  obtain ⟨w', p', v1, -, -, -, -, -, -, v2, v3⟩ := hId ty2 b s2 I2 fs2 c st2.pre hc (by rw [ect2]; exact hk)
  rw [ect2] at v2 v3
  refine wp_ev (a := w') (by exact v1) (wp_ev (a := I2.N (fs.ct c).ty) (by exact v2) (wp_popS ?_))
  rw [Fd_eval hctx]
  refine wp_call ((eval_eng (s := s2.dec) hops hV hE st2.pre.dec v3 y2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s3 ⟨t0, fs3, I3, ty3, ⟨⟨⟨K0, u1⟩, u2⟩, rfl⟩, u3⟩
  refine wp_pure ⟨t0, fs3, I3, ty3, ⟨?_, u2, rfl⟩, st2.trans u3⟩
  have q1 : instFrame io (fs.ct c).lps ls [] fs = .ok (fe, fs2) := by unfold instFrame; rw [z3]; exact y1
  refine Runs.eq (Runs.bind (g := fun i q => if q.1.kind ≠ 0 ∧ q.1.nlps = q.2 then
      K.lift (instFrame io q.1.lps ls []) >>= fun fe => K.lift (NM.L2.eval ops false i.1 q.1.ty fe) else K.fail .internal)
    (Runs.read (fun s => (s.ct c, (s.atoms.lvls ls).length)) fs) ?_) fun _ => rfl
  exact Runs.eq ((runs_lift (m := fun _ => instFrame io (fs.ct c).lps ls []) (K0 := 0) fun _ _ => q1).bind (g := fun i fe => K.lift (NM.L2.eval ops false i.1 (fs.ct c).ty fe))
    (runs_lift u1)) fun _ => by dsimp only; rw [ite_eq_left ⟨hk, hnl⟩]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`lv_mk`** in the engine. -/
theorem lv_mk_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {t x y : Nat} {V : ConLeche.Level} (hL : LvDen fs.atoms fs.atoms.nl t x y V)
    (hk : Kids fs.atoms V) :
    wp (Nm.l_lv_mk C (nw t) (nw x) (nw y)) (fun w s' => ∃ j a' ty', putLvl fs.atoms V = (j, a') ∧ w = nw j ∧ j < 2 ^ 32 ∧ j < a'.nl ∧ LvOK fs.atoms ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  have hS := h.rep
  have hr : Reps C s.mem fs.atoms := hS.1
  have hf : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  refine (lv_mk_wp hD hX hr.lv hf hL).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, j, a', e2, rfl, e3, e4⟩
  have sp := putLvl_spec hr.lv.ok hk
  rw [e2] at sp
  have px : LExt fs.atoms a' := sp.ext
  have hlt : j < a'.nl := sp.lt
  have hcap := e3.cap
  have hR : RepsN C S s'.mem a' := hS.next (hr.lvl hD e3 px e4) px.ext (fun q c => e4 q fun d => d.sep.1 c.ls)
    (hS.2.2.frame hD.reg px.lit px.litR fun q c => e4 q fun d => LvA.nlt (.inl (.inl d)) c)
  obtain ⟨ty', st⟩ := h.atoms' hV e1 px.ext hR fun q hq => e4 q fun c => hq (.inl (.inl (.inl c)))
  exact ⟨j, a', ty', e2, rfl, by omega, hlt, hr.lv.ok, st⟩

theorem lv_succ_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {l : Nat} (hl : l < fs.atoms.nl) :
    wp (Nm.l_lv_mk C 1 (nw l) 0) (fun w s' => ∃ j a' ty', atomM (fun a => lvlLo.succ a l) fs = .ok (j, { fs with atoms := a' }) ∧ w = nw j ∧ j < 2 ^ 32 ∧ j < a'.nl ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  refine (lv_mk_eng (t := 1) (x := l) (y := 0) (V := .succ (fs.atoms.lvl l)) hV h (.inl ⟨rfl, rfl, hl, rfl⟩) ⟨l, hl, rfl⟩).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨j, a', ty', e1, e2, e3, e4, e5, e6⟩
  refine ⟨j, a', ty', ?_, e2, e3, e4, e6⟩
  have q : lvlLo.succ fs.atoms l = .ok (j, a') := by dsimp only [lvlLo]; rw [ite_eq_left ⟨e5, hl⟩, e1]
  unfold atomM; dsimp only; rw [q]

theorem lv_imax_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {l1 l2 : Nat} (h1 : l1 < fs.atoms.nl) (h2 : l2 < fs.atoms.nl) :
    wp (Nm.l_lv_mk C 3 (nw l1) (nw l2)) (fun w s' => ∃ j a' ty', atomM (fun a => lvlLo.imax a l1 l2) fs = .ok (j, { fs with atoms := a' }) ∧ w = nw j ∧ j < 2 ^ 32 ∧ j < a'.nl ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  refine (lv_mk_eng (t := 3) (x := l1) (y := l2) (V := .imax (fs.atoms.lvl l1) (fs.atoms.lvl l2)) hV h (.inr (.inr (.inl ⟨rfl, h1, h2, rfl⟩))) ⟨⟨l1, h1, rfl⟩, ⟨l2, h2, rfl⟩⟩).imp ?_
    fun _ _ _ x => x
  rintro w s' ⟨j, a', ty', e1, e2, e3, e4, e5, e6⟩
  refine ⟨j, a', ty', ?_, e2, e3, e4, e6⟩
  have q : lvlLo.imax fs.atoms l1 l2 = .ok (j, a') := by dsimp only [lvlLo]; rw [ite_eq_left ⟨e5, h1, h2⟩, e1]
  unfold atomM; dsimp only; rw [q]

/-- The type constant of a literal, given that its flag is set. -/
theorem lit_const (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c : Nat} (hc : c < 2 ^ 27) :
    wp (Nm.l_mk_const C (nw c) 0) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV (.const c 0) fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s :=
  (mk_const_eng (ls := 0) hV h hc h.wf.atoms.nls (by decide)).imp (fun _ _ q => q.imp fun _ _ _ ⟨a, b, _, d⟩ => ⟨a, b, d⟩) fun _ _ _ x => x

theorem nat_type_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    wp (Nm.l_nat_type C) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => fs.cfg.natLit = true ∧ internV (.const fs.cfg.natTy 0) fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨fw, f1, f2⟩ := (hG h.tab).natLit
  obtain ⟨c1, c2⟩ := (hG h.tab).nat
  dsimp only [Nm.l_nat_type, Nm.s_nat_type]
  refine wp_ev (a := fw) (by exact f1) (wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q => wp_ev (a := nw fs.cfg.natTy) (by exact c1) (wp_retS
    (wp_call ((lit_const (s := s.dec) hV h.dec c2).imp (fun _ _ r => wp_pure (r.imp fun _ _ _ z => ⟨?_, z⟩)) fun _ _ _ x => wp_throw x))))
  cases g : fs.cfg.natLit with
  | true => rfl
  | false => exact absurd (f2.mpr g) q

theorem str_type_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    wp (Nm.l_str_type C) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => fs.cfg.strOk = true ∧ internV (.const fs.cfg.strTy 0) fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨f, t, ⟨fw, f1, f2⟩, t1, t2⟩ := (hG h.tab).strT
  obtain ⟨⟨c1, c2⟩, c3⟩ := (hG h.tab).str
  dsimp only [Nm.l_str_type, Nm.s_str_type]
  refine wp_ev (a := fw) (by exact f1) (wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q => wp_retS ?_)
  rw [str_tblB]
  refine wp_call ((tblB_wp (s := s.dec) (n := 2) ⟨c1, c2⟩ t1 (hK.row ty b s I fs _ h c2) (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s1 ⟨rfl, hw⟩
  refine wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q4 => wp_ev (a := nw fs.cfg.strTy) (by exact c1) (wp_popS
    (wp_call ((lit_const (s := s.dec.dec) hV h.dec.dec c2).imp (fun _ _ r => wp_pure (r.imp fun _ _ _ z => ⟨?_, z⟩)) fun _ _ _ x => wp_throw x)))
  have f3 : f = true := by
    cases f with
    | true => rfl
    | false => exact absurd (f2.mpr rfl) q
  rw [t2, f3, Bool.true_and]
  cases g : tblIs (fs.ct fs.cfg.strTy) t 2 with
  | true => rfl
  | false => exact absurd (hw.mpr g) q4

theorem bytes_type_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    wp (Nm.l_bytes_type C) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => fs.cfg.bytesOk = true ∧ internV (.const fs.cfg.bytesTy 0) fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨fw, f1, f2⟩ := (hG h.tab).byteLit
  obtain ⟨t, t1, t2⟩ := (hG h.tab).bytT
  obtain ⟨⟨c1, c2⟩, c3⟩ := (hG h.tab).byt
  dsimp only [Nm.l_bytes_type, Nm.s_bytes_type]
  refine wp_ev (a := fw) (by exact f1) (wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q => wp_retS ?_)
  rw [byte_tblB]
  refine wp_call ((tblB_wp (s := s.dec) (n := 1) ⟨c1, c2⟩ t1 (hK.row ty b s I fs _ h c2) (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s1 ⟨rfl, hw⟩
  refine wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q4 => wp_ev (a := nw fs.cfg.bytesTy) (by exact c1) (wp_popS
    (wp_call ((lit_const (s := s.dec.dec) hV h.dec.dec c2).imp (fun _ _ r => wp_pure (r.imp fun _ _ _ z => ⟨?_, z⟩)) fun _ _ _ x => wp_throw x)))
  have f3 : fs.cfg.byteLit = true := by
    cases g : fs.cfg.byteLit with
    | true => rfl
    | false => exact absurd (f2.mpr g) q
  rw [t2, f3, Bool.true_and]
  cases g : tblIs (fs.ct fs.cfg.bytesTy) t 1 with
  | true => rfl
  | false => exact absurd (hw.mpr g) q4

/-- The model's type of a literal. -/
def litTyG (l : ConLeche.Literal) (cfg : NM.L2.LitCfg) : K Nat :=
  match l with
  | .natVal _ => if cfg.natLit = true then K.lift (internV (.const cfg.natTy 0)) else K.fail .internal
  | .strVal _ => if cfg.strOk = true then K.lift (internV (.const cfg.strTy 0)) else K.fail .internal
  | .byteArrayVal _ => if cfg.bytesOk = true then K.lift (internV (.const cfg.bytesTy 0)) else K.fail .internal

theorem runs_litTy {kd x : Nat} {t : Nat} {fs' : NM.L2.State} {l : ConLeche.Literal} (hl : fs.atoms.lit kd x = l) (h : Runs (fun _ => litTyG l fs.cfg) fs t fs') :
    Runs (fun _ => litTyV2 kd x) fs t fs' := by
  refine Runs.eq (Runs.bind (g := fun _ q => litTyG q.1 q.2) (Runs.read (fun s => (s.atoms.lit kd x, s.cfg)) fs) ?_) fun _ => rfl
  dsimp only; rw [hl]; exact h

/-- **`infer_atom`**. -/
theorem infer_atom_wp {io : InstOps} {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} (hio : io.OK) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)) (hK : CtRd (lvlSvc hctx hD hX slot S) T nn)
    (hId : GenRd (lvlSvc hctx hD hX slot S) T nn IP) (hIn : InstAt (lvlSvc hctx hD hX slot S) io IP) (hG : CfgIn C T)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) {r : VRec} (hr : fs.vals[v]? = some r) (hk : 1 ≤ r.kind ∧ r.kind ≤ 4) :
    wp (Nm.l_infer_atom C (I.V v) (tagW r)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun t fs' I' => Runs (fun i => inferAtom2 (lvlOps slot) io lvlLo i.1 r) fs t fs' ∧ VOK fs' t ∧ x = I'.V t) s') X s := by
  have hw := h.wf.rows v _ hr
  obtain ⟨-, hrng⟩ := h.vtag hv.1 hr
  dsimp only [Nm.l_infer_atom, Nm.s_infer_atom]
  cases r with
  | sort l =>
    have hl : l < fs.atoms.nl := hw
    obtain ⟨g1, -, -⟩ := h.vrow hv.1 hr rfl
    refine wp_retS (wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd rfl q) fun _ _ q => q.elim)
    refine wp_ev (a := nw l) (by exact g1) (wp_call ((lv_succ_eng (s := s.dec) hV h.dec hl).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s1 ⟨j, a', ty1, e1, rfl, e2, e3, st1⟩
    refine wp_popS (wp_call ((mk_sort_eng (s := s1.dec) hV st1.pre.dec e3 e2).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s2 ⟨t, fs2, I2, ty2, ⟨f1, f2, rfl⟩, st2⟩
    refine wp_pure ⟨t, fs2, I2, ty2, ⟨?_, f2, rfl⟩, st1.trans st2⟩
    exact (runs_lift (m := fun _ => atomM fun a => lvlLo.succ a l) (K0 := 0) fun _ _ => e1).bind (g := fun _ l2 => K.lift (internV (.sort l2)))
      (runs_lift (m := fun _ => internV (.sort j)) (K0 := 0) fun _ _ => f1)
  | const c ls =>
    obtain ⟨g1, g2, -⟩ := h.vrow hv.1 hr rfl
    refine wp_retS (wp_seqI (fun ws s' => s = s' ∧ ws = [I.V v, 6]) (wp_ite (fun q => absurd (show (6 : W) = 1 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_ev (a := nw c) (by exact g1) (wp_ev (a := nw ls) (by exact g2) ?_)
    have e : Fd (σ := σ) C Nm.prog (nm [99, 111, 110, 115, 116, 95, 116, 121, 112, 101]) [nw c, nw ls] = Nm.l_const_type C (nw c) (nw ls) := by
      unfold Fd; rw [Nm.F_const_type hctx]; rfl
    rw [e]
    exact wp_call ((const_type_wp (s := s.dec) hctx (lvlOps_ok slot) hio hV hE hK hId hIn h.dec hrng.1 hw).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)
  | var l t =>
    obtain ⟨-, g2, -⟩ := h.vrow hv.1 hr rfl
    refine wp_retS (wp_seqI (fun ws s' => s = s' ∧ ws = [I.V v, 7]) (wp_ite (fun q => absurd (show (7 : W) = 1 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_ite (fun q => absurd (show (7 : W) = 6 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
    exact wp_ev (a := I.V t) (by exact g2) (wp_pure ⟨t, fs, I, ty, ⟨.pure _ _, ⟨hrng.2.1, hrng.2.2⟩, rfl⟩, .refl h⟩)
  | lit k x =>
    have hl : fs.atoms.litR k x := hw
    obtain ⟨N, off, L, nb, P, F, B, e, -, -, h3⟩ := h.rep.2.2
    have num : ∀ {n : Nat}, (k = 2 ∨ k = 3) → fs.atoms.lit k x = .natVal n → wp (Nm.s_infer_atom C (I.V v) (nw k)).1 (fun x' s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
        (fun t fs' I' => Runs (fun i => inferAtom2 (lvlOps slot) io lvlLo i.1 (.lit k x)) fs t fs' ∧ VOK fs' t ∧ x' = I'.V t) s') X s := fun {n} hk e => by
      dsimp only [Nm.s_infer_atom]
      refine wp_retS (wp_seqI (fun ws s' => s = s' ∧ ws = [I.V v, nw k]) (wp_ite (fun q => absurd q (by rcases hk with rfl | rfl <;> decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd (show nw k = 6 from q) (by rcases hk with rfl | rfl <;> decide)) fun _ => wp_ite (fun q => absurd (show nw k = 7 from q) (by rcases hk with rfl | rfl <;> decide)) fun _ =>
        wp_ite (fun _ => ?_) fun q => absurd (show nw k ≤ 3 by rcases hk with rfl | rfl <;> decide) q
      refine wp_call ((nat_type_wp (s := s.dec) hV hG h.dec).imp (fun _ _ q => wp_pure (q.imp ?_)) fun _ _ _ x => wp_throw x)
      rintro t fs' I' ⟨p1, p2, p3, p4⟩
      exact ⟨runs_litTy e (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.natTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1]), p3, p4⟩
    rcases h3.oth k x hl with rfl | rfl | rfl | rfl
    · exact num (.inl rfl) (h3.natV x ((h3.nat x).mp hl))
    · obtain ⟨x0, x1⟩ := (h3.big x).mp hl
      exact num (.inr rfl) (h3.bigV x x0 x1)
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.str x).mp hl
      obtain ⟨z, z1, -⟩ := h3.strV x x0 x1 x2
      refine wp_retS (wp_seqI (fun ws s' => s = s' ∧ ws = [I.V v, 4]) (wp_ite (fun q => absurd (show (4 : W) = 1 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd (show (4 : W) = 6 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (4 : W) = 7 from q) (by decide)) fun _ =>
        wp_ite (fun q => absurd (show (4 : W) ≤ 3 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_call ((str_type_wp (s := s.dec) hV hG hK h.dec).imp (fun _ _ q => wp_pure (q.imp ?_)) fun _ _ _ x => wp_throw x)
      rintro t fs' I' ⟨p1, p2, p3, p4⟩
      exact ⟨runs_litTy z1 (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.strTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1]), p3, p4⟩
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.byt x).mp hl
      obtain ⟨z, z1, -⟩ := h3.bytV x x0 x1 x2
      refine wp_retS (wp_seqI (fun ws s' => s = s' ∧ ws = [I.V v, 5]) (wp_ite (fun q => absurd (show (5 : W) = 1 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd (show (5 : W) = 6 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (5 : W) = 7 from q) (by decide)) fun _ =>
        wp_ite (fun q => absurd (show (5 : W) ≤ 3 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (5 : W) = 4 from q) (by decide)) fun _ => ?_
      refine wp_call ((bytes_type_wp (s := s.dec) hV hG hK h.dec).imp (fun _ _ q => wp_pure (q.imp ?_)) fun _ _ _ x => wp_throw x)
      rintro t fs' I' ⟨p1, p2, p3, p4⟩
      exact ⟨runs_litTy z1 (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.bytesTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1]), p3, p4⟩
  | none => exact hrng.elim
  | _ => exact absurd hk.2 (by simp [VRec.kind])
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.const_type_wp
#print axioms ConPanqueque.Lift.Stores.infer_atom_wp
