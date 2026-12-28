import ConPanqueque.Lift.Trial.Certs

/-!
# Trial: the constructor's type in `iota_certs`

**`cwalk_wp`**: the walk of the type along the major's arguments is the model's `certWalk2`.  **`cend_wp`**: the comparison of the indices is `certsEnd2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms VRec K VOK T2 rowD Orc6 domM vdOf piKids piCod2 whnfCore2 convAll2 certWalk2 certsEnd2)

variable {σ : Type}

theorem tagW_c6 {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) : tagW r = 6 ↔ r.kind = 3 := by
  cases r with
  | lit k x =>
    have h2 := h.2.1
    refine ⟨fun q => ?_, fun q => absurd q (by simp only [VRec.kind]; decide)⟩
    have q := congrArg BitVec.toNat (show nw k = 6 from q)
    rw [nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at q; omega
  | _ => first | (simp only [tagW, VRec.kind]; done) | (simp only [tagW, VRec.kind]; decide)

theorem nw_sub {a c : Nat} (h : c ≤ a) (ha : a < 2 ^ 64) : nw a - nw c = nw (a - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem ArgSrc.mono {C : Ctx} {sp sp' : Nat} {b : W} {m : W → W} {I : IdMap} {p : W} {As : List Nat} (h : ArgSrc C sp b m I p As) (hs : sp ≤ sp') :
    ArgSrc C sp' b m I p As := ⟨h.at_, by have := h.loc; omega⟩

/-! ### The model's side -/

section
variable {ops : AtomOps} {O : Nat × Nat → Orc6} {fs fs1 fs2 fs3 : NM.L2.State}

theorem runs_cw_none {ct a : Nat} {as : List Nat} (hk : piKids fs ct = none) : Runs (fun i => certWalk2 ops i.1 (O i).check ct (a :: as)) fs none fs := by
  refine Runs.eq ((Runs.read (fun s => piKids s ct) fs).bind (g := fun i q => _) ?_) fun i => by rw [certWalk2]
  rw [hk]
  exact Runs.pure _ _

theorem runs_cw_false {ct a pd pb pf : Nat} {as : List Nat} (hk : piKids fs ct = some (pd, pb, pf)) (h1 : Runs (fun i => (O i).check a ct pd pf) fs false fs1) :
    Runs (fun i => certWalk2 ops i.1 (O i).check ct (a :: as)) fs none fs1 := by
  refine Runs.eq ((Runs.read (fun s => piKids s ct) fs).bind (g := fun i q => _) ?_) fun i => by rw [certWalk2]
  rw [hk]
  exact h1.bind (g := fun i r => match r with
    | false => pure none
    | true => piCod2 ops i.1 pb pf a >>= fun ct' => certWalk2 ops i.1 (O i).check ct' as) (Runs.pure _ _)

theorem runs_cw_true {ct a pd pb pf cod : Nat} {as : List Nat} {r : Option Nat} (hk : piKids fs ct = some (pd, pb, pf))
    (h1 : Runs (fun i => (O i).check a ct pd pf) fs true fs1) (h2 : Runs (fun i => piCod2 ops i.1 pb pf a) fs1 cod fs2)
    (h3 : Runs (fun i => certWalk2 ops i.1 (O i).check cod as) fs2 r fs3) :
    Runs (fun i => certWalk2 ops i.1 (O i).check ct (a :: as)) fs r fs3 := by
  refine Runs.eq ((Runs.read (fun s => piKids s ct) fs).bind (g := fun i q => _) ?_) fun i => by rw [certWalk2]
  rw [hk]
  exact h1.bind (g := fun i r => match r with
    | false => pure none
    | true => piCod2 ops i.1 pb pf a >>= fun ct' => certWalk2 ops i.1 (O i).check ct' as)
    (h2.bind (g := fun i ct' => certWalk2 ops i.1 (O i).check ct' as) h3)
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {O : Nat × Nat → Orc6} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **The check of an argument against a domain** at the full grade, in the program's three calls: `infer_val_full` gives a type, and in every later
state `check_ty_o` compares it with a value; the model's `check` is the two with the domain between them. -/
def ChkAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∃ (Inf : Nat × Nat → Nat → K T2) (Ck : Nat × Nat → T2 → Nat → K Bool),
    (∀ i a w pd pf, (O i).check a w pd pf = Inf i a >>= fun t => K.lift (domM ops i.1 (.val w) pd pf) >>= fun d => Ck i t d) ∧
    ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (a : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs a →
      wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [I.V a]) (fun x s' => ∃ t fs' I' ty',
        Runs (fun i => Inf i a) fs t fs' ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
        ∀ (ty2 : Gh) (s2 : St σ) (I2 : IdMap) (fs2 : NM.L2.State) (d : Nat), s2.clock < N → EStep L T nn ty' b s'.mem s'.ffi I' fs' ty2 s2 I2 fs2 → VOK fs2 d →
          wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121, 95, 111]) [nw (vdOf fs2 a), x, I2.V d]) (fun y s3 => ERes L T nn ty2 b s2.mem s2.ffi I2 fs2
            (fun q fs3 _ => Runs (fun i => Ck i t d) fs2 q fs3 ∧ (y = 0 ↔ q = false)) s3) X s2) X s

set_option maxHeartbeats 2000000 in
/-- **The walk of the constructor's type.** -/
theorem cwalk_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N n : Nat} (hCk : ChkAt L T O nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {ms : List Nat} {mp : W} {ct0 : Nat} (hct : VOK fs ct0)
    (hml : ms.length = n) (hn : n < 2 ^ 32) (hM : 0 < n → ArgSrc C ty.sp b s.mem I mp ms) (hmv : ∀ x ∈ ms, VOK fs x) {x2 x3 : W} {R : List W}
    {Post : SR → St σ → Prop}
    (hno : ∀ (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), s'.clock ≤ N → Runs (fun j => certWalk2 ops j.1 (O j).check ct0 ms) fs none fs' →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Post (.retv 0) s')
    (hyes : ∀ (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh) (res : Nat), s'.clock ≤ N → Runs (fun j => certWalk2 ops j.1 (O j).check ct0 ms) fs (some res) fs' →
      VOK fs' res → EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Post (.norm (nw n :: I'.V res :: x2 :: x3 :: nw n :: mp :: R)) s') :
    wp (certsWalkT C (0 :: I.V ct0 :: x2 :: x3 :: nw n :: mp :: R)) Post X s := by
  obtain ⟨sp, hpool, -⟩ := h.pool
  obtain ⟨Inf, Ck, eCk, hCk⟩ := hCk
  unfold certsWalkT
  refine wp_while (fun vs s' => ∃ k ct I' fs' ty', k ≤ n ∧ vs = nw k :: I'.V ct :: x2 :: x3 :: nw n :: mp :: R ∧ s'.clock ≤ N ∧ VOK fs' ct ∧
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ q fs'', Runs (fun j => certWalk2 ops j.1 (O j).check ct (ms.drop k)) fs' q fs'' → Runs (fun j => certWalk2 ops j.1 (O j).check ct0 ms) fs q fs'') ?_
    ⟨0, ct0, I, fs, ty, Nat.zero_le _, rfl, hN, hct, EStep.refl h, fun _ _ q => q⟩
  rintro _ s1 ⟨k, ct, I1, fs1, ty1, hk, rfl, hc1, hv1, st, run⟩
  have lt : nw k < nw n ↔ k < n := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have c : (if nw k < nw n then (1 : W) else 0) = 0 := c
    have hk' : ¬ k < n := fun q => by rw [ite_eq_left (lt.mpr q)] at c; exact absurd c (by decide)
    obtain rfl : k = n := by omega
    refine hyes s1 I1 fs1 ty1 ct hc1 (run _ _ ?_) hv1 st
    rw [List.drop_eq_nil_of_le (by omega)]
    exact (Runs.pure _ _).eq fun i => by rw [certWalk2]
  have c : ¬ (if nw k < nw n then (1 : W) else 0) = 0 := c
  have hk' : k < n := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (lt.mp e))
  have hkQ : k < ms.length := by omega
  have hdQ : ms.drop k = ms[k] :: ms.drop (k + 1) := List.drop_eq_getElem_cons hkQ
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  have r2 := ((hM (by omega)).step (fun x hx => (hmv x hx).2) hpool st).at_.rd k (I1.V ms[k]) (by rw [List.getElem?_map, List.getElem?_eq_getElem hkQ]; rfl)
  have va := hmv _ (List.getElem_mem hkQ)
  have va1 : VOK fs1 ms[k] := ⟨va.1, st.le.vlt va.2⟩
  generalize ms[k] = a at hdQ r2 va va1
  have hrw : fs1.vals[ct]? = some (fs1.vals[ct]'hv1.2) := Array.getElem?_eq_getElem hv1.2
  generalize fs1.vals[ct]'hv1.2 = rw' at hrw
  obtain ⟨t1, t2⟩ := st.pre.vtag hv1.1 hrw
  refine wp_ev (a := I1.V a) (by rw [← slot4_shl] at r2; exact r2) (wp_ev (a := tagW rw') (by exact t1) (wp_popS (wp_seqI (fun vs s' => s1.dec = s' ∧ (∃ n f, rw' = .pi n f) ∧
      vs = tagW rw' :: I1.V a :: nw k :: I1.V ct :: x2 :: x3 :: nw n :: mp :: R) ?_ ?_)))
  · refine wp_ite (fun q9 => wp_ite (fun _ => wp_pure ?_) fun q => absurd (Decidable.byContradiction q) (tagW_ne10 t2)) fun q9 =>
      wp_pure ⟨rfl, tagW_pi t2 (Decidable.byContradiction q9), rfl⟩
    refine hno s1.dec I1 fs1 ty1 hc1' (run _ _ ?_) { st with pre := st.pre.dec }
    rw [hdQ]
    exact runs_cw_none (piKids_no hrw fun n f e => q9 (by rw [e]; rfl))
  rintro _ _ ⟨rfl, ⟨pn, pf, rfl⟩, rfl⟩
  obtain ⟨pd, pb, hP⟩ := st.pre.piRd hv1 hrw
  show wp ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [I1.V a]).call _ _) _ _ _
  refine wp_callC (N := N) hc1' (fun hlt => hCk ty1 b s1.dec.dec I1 fs1 a hlt st.pre.dec.dec va1) ?_
  rintro ta s2 hc2 ⟨t, fs2, I2, ty2, a1, a3, later⟩
  have a3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := a3
  have hP2 := hP.step hv1 hrw a3
  have hv2 : VOK fs2 ct := ⟨hv1.1, a3.le.vlt hv1.2⟩
  have hr2 := a3.le.vals ct _ hrw
  refine wp_popS ?_
  show wp ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [I1.V ct]).call _ _) _ _ _
  rw [← a3.ext.V ct hv1.2]
  refine wp_callC (N := N) hc2 (fun _ => pi_dom_wp hctx hops hV hE a3.pre.dec hv2 hr2 ⟨hP2.kids, hP2.tag, hP2.wf, hP2.wd, hP2.dlt, hP2.blt, hP2.fr⟩) ?_
  rintro _ s3 hc3 ⟨d, fs3, I3, ty3, ⟨b1, b2, rfl⟩, b3⟩
  have b3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := b3
  have hP3 := hP2.step hv2 hr2 b3
  have hv3 : VOK fs3 ct := ⟨hv2.1, b3.le.vlt hv2.2⟩
  have hr3 := b3.le.vals ct _ hr2
  have va3 : VOK fs3 a := ⟨va.1, b3.le.vlt (a3.le.vlt va1.2)⟩
  have eVa : I3.V a = I1.V a := (b3.ext.V a (a3.le.vlt va1.2)).trans (a3.ext.V a va1.2)
  have r3 := (b3.pre.vdep va3).1
  rw [eVa] at r3
  refine wp_ev (a := nw (vdOf fs3 a)) (by exact r3) (wp_popS ?_)
  refine wp_callC (N := N) hc3 (fun hlt => later ty3 s3.dec I3 fs3 d hlt { b3 with pre := b3.pre.dec } b2) ?_
  rintro x s4 hc4 ⟨q, fs4, I4, ty4, ⟨d1, d2⟩, d3⟩
  have d3 : EStep L T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := d3
  have chk : Runs (fun i => (O i).check a ct pd pf) fs1 q fs4 :=
    (a1.bind (g := fun i t => K.lift (domM ops i.1 (.val ct) pd pf) >>= fun d => Ck i t d) (b1.bind (g := fun i d => Ck i t d) d1)).eq fun i => by rw [eCk]
  have st4 := ((st.trans a3).trans b3).trans d3
  refine wp_ite (fun z => wp_pure ?_) fun z => wp_popS (wp_seqI (fun vs s' => ∃ cod ty5 I5 fs5, vs = x :: I3.V d :: ta :: tagW (.pi pn pf) :: I1.V a :: nw k :: I5.V cod :: x2 :: x3 :: nw n :: mp :: R ∧
      s'.clock ≤ N ∧ EStep L T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s' I5 fs5 ∧ VOK fs5 cod ∧ Runs (fun i => piCod2 ops i.1 pb pf a) fs4 cod fs5) ?_ ?_)
  · obtain rfl := d2.mp z
    refine hno s4 I4 fs4 ty4 hc4 (run _ _ ?_) st4
    rw [hdQ]
    exact runs_cw_false hP.kids chk
  · have hP4 := hP3.step hv3 hr3 d3
    show wp ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I2.V ct, I1.V a]).call _ _) _ _ _
    rw [← b3.ext.V ct hv2.2, ← d3.ext.V ct hv3.2, ← eVa, ← d3.ext.V a va3.2]
    refine wp_callC (N := N) hc4 (fun _ => pi_cod_wp hctx hops hV hE d3.pre.dec ⟨va3.1, d3.le.vlt va3.2⟩ ⟨hP4.kids, hP4.tag, hP4.wf, hP4.wd, hP4.dlt, hP4.blt, hP4.fr⟩) ?_
    rintro _ s5 hc5 ⟨cod, fs5, I5, ty5, ⟨e1, e2, rfl⟩, e3⟩
    refine wp_pure ⟨cod, ty5, I5, fs5, ?_, hc5, e3, e2, e1⟩
    rw [d3.ext.V a va3.2, eVa]; rfl
  rintro _ s5 ⟨cod, ty5, I5, fs5, rfl, hc5, e3, e2, e1⟩
  obtain rfl : q = true := by
    cases q with
    | true => rfl
    | false => exact absurd (d2.mpr rfl) z
  refine wp_pure ⟨k + 1, cod, I5, fs5, ty5, hk', ?_, hc5, e2, st4.trans e3, fun r fs'' z => run r fs'' ?_⟩
  · rw [show nw (k + 1) = nw k + 1 from BitVec.ofNat_add _ _]; rfl
  · rw [hdQ]
    exact runs_cw_true hP.kids chk e1 z

set_option maxHeartbeats 2000000 in
/-- **The indices.** -/
theorem cend_wp (hctx : CtxOK C Nm.prog Nm.exns) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s)
    {N mi rp cnp res : Nat} (hW : WhAt L T Sx nn N) (hCn : CnvAt L T O nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) (hres : VOK fs res)
    {args : List Nat} {ap x1 x2 x3 mp : W} {R : List W} (hrp : rp ≤ mi) (hmi : mi < 2 ^ 32) (hcnp : cnp < 2 ^ 32) (hal : mi ≤ args.length)
    (hA : ArgSrc C ty.sp b s.mem I ap args) (hav : ∀ x ∈ args, VOK fs x) :
    wp (certsEndT C (I.V res :: x1 :: x2 :: x3 :: mp :: ap :: nw rp :: nw mi :: nw cnp :: R)) (retQ fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun q fs' _ => Runs (fun i => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) fs q fs' ∧ (x = 0 ↔ q = false)) s') X s := by
  unfold certsEndT
  refine wp_seqI (fun _ s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun q fs' _ => Runs (fun i => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) fs q fs' ∧ q = true) s') ?_ ?_
  rotate_left
  · rintro vs s' ⟨q, fs', I', ty', ⟨h1, rfl⟩, h2⟩
    exact wp_pure ⟨true, fs', I', ty', ⟨h1, by decide⟩, h2⟩
  refine wp_ite (fun q => ?_) fun q => wp_pure ?_
  rotate_left
  · obtain rfl : mi = rp := nw_inj (by omega) (by omega) (Decidable.byContradiction q)
    exact ⟨true, fs, I, ty, ⟨(Runs.pure true fs).eq fun i => by unfold certsEnd2; rw [ite_eq_left rfl], rfl⟩, EStep.refl h⟩
  have hne : ¬ mi = rp := fun e => q (by rw [e]; rfl)
  refine wp_seqI (fun vs s' => vs = I.V res :: x1 :: x2 :: x3 :: mp :: ap :: nw rp :: nw mi :: nw cnp :: R ∧ s'.clock ≤ N ∧ ∃ fs1 I1 ty1,
      Runs (fun i => whnfCore2 ops (Sx i.1) i.2 true res) fs res fs1 ∧ EStep L T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) ?_ ?_
  · show wp ((Fd C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [I.V res]).call _ _) _ _ _
    rw [Fd_whnf_core hctx]
    refine wp_callC (N := N) hN (fun hlt => hW ty b s.dec I fs res hlt h.dec hres) ?_
    rintro _ s1 hc1 ⟨r, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
    have a3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := a3
    refine wp_ite (fun _ => wp_throw (hX1 _)) fun z => wp_pure ?_
    have z : I1.V r = I.V res := Decidable.byContradiction z
    obtain rfl : r = res := a3.pre.V_inj a2 ⟨hres.1, a3.le.vlt hres.2⟩ (z.trans (a3.ext.V res hres.2).symm)
    exact ⟨rfl, hc1, fs1, I1, ty1, a1, a3⟩
  rintro _ s1 ⟨rfl, hc1, fs1, I1, ty1, a1, a3⟩
  have hr1 : VOK fs1 res := ⟨hres.1, a3.le.vlt hres.2⟩
  have eV := a3.ext.V res hres.2
  obtain ⟨hd, t, hh, hhd, -, -⟩ := a3.pre.headArgs hr1
  have hrw : fs1.vals[hd]? = some (fs1.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
  generalize fs1.vals[hd]'hhd.2 = rw' at hrw
  obtain ⟨t1, t2⟩ := a3.pre.vtag hhd.1 hrw
  have run : ∀ r fs', Runs (fun i => if rw'.kind = 3 then
        (if (argsD fs1 res).length < cnp ∨ (argsD fs1 res).length - cnp ≠ mi - rp then pure false
          else convAll2 (O i).conv ((argsD fs1 res).drop cnp) ((args.take mi).drop rp))
        else pure false) fs1 r fs' →
      Runs (fun i => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) fs r fs' := fun r fs' z => by
    refine Runs.eq (a1.bind (g := fun i res' => if res' ≠ res then K.fail .internal else
        K.read (fun s => ((rowD s (NM.L2.headArgs2 s res).1).kind, (NM.L2.headArgs2 s res).2)) >>= fun h =>
          if h.1 = 3 then
            (if h.2.length < cnp ∨ h.2.length - cnp ≠ mi - rp then pure false
              else convAll2 (O i).conv (h.2.drop cnp) ((args.take mi).drop rp))
          else pure false) ?_) fun i => by unfold certsEnd2; rw [ite_eq_right hne]
    refine Runs.eq ((Runs.read (fun s => ((rowD s (NM.L2.headArgs2 s res).1).kind, (NM.L2.headArgs2 s res).2)) fs1).bind (g := fun i h => if h.1 = 3 then
            (if h.2.length < cnp ∨ h.2.length - cnp ≠ mi - rp then pure false
              else convAll2 (O i).conv (h.2.drop cnp) ((args.take mi).drop rp))
          else pure false) ?_) fun i => by rw [ite_eq_right (fun e : res ≠ res => e rfl)]
    rw [hh]
    dsimp only
    rw [NM.L2.rowD_of hrw]
    exact z
  refine wp_seqI (fun vs s' => vs = I.V res :: x1 :: x2 :: x3 :: mp :: ap :: nw rp :: nw mi :: nw cnp :: R ∧ s'.clock ≤ N ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi ∧
      EPre L T nn ty1 b s' I1 fs1 ∧ rw'.kind = 3) ?_ ?_
  · show wp ((Nm.l_head_of C (I.V res)).call _ _) _ _ _
    rw [← eV]
    refine wp_callC (N := N) hc1 (fun _ => head_of_wp a3.pre.dec hr1) ?_
    rintro _ s2 hc2 ⟨rfl, rfl⟩
    rw [hh]
    refine wp_ev (a := tagW rw') (by exact t1) (wp_ite (fun z => wp_pure ?_) fun z => wp_pure ⟨rfl, hc2, rfl, rfl, a3.pre.dec, (tagW_c6 t2).mp (Decidable.byContradiction z)⟩)
    exact ⟨false, fs1, I1, ty1, ⟨run _ _ ((Runs.pure false fs1).eq fun i => by rw [ite_eq_right fun e => z ((tagW_c6 t2).mpr e)]), by decide⟩, { a3 with pre := a3.pre.dec }⟩
  rintro _ s2 ⟨rfl, hc2, em, ef, hp2, hk3⟩
  have st2 : EStep L T nn ty b s.mem s.ffi I fs ty1 s2 I1 fs1 := ⟨by rw [ef]; exact a3.sf, a3.ext, a3.nodes, a3.grow, a3.le, a3.gh, hp2, by rw [em]; exact a3.keep⟩
  have run : ∀ r fs', Runs (fun i => if (argsD fs1 res).length < cnp ∨ (argsD fs1 res).length - cnp ≠ mi - rp then pure false
          else convAll2 (O i).conv ((argsD fs1 res).drop cnp) ((args.take mi).drop rp)) fs1 r fs' →
      Runs (fun i => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) fs r fs' := fun r fs' z =>
    run r fs' (z.eq fun i => by rw [ite_eq_left hk3])
  show wp ((Nm.l_nargs_of C (I.V res)).call _ _) _ _ _
  rw [← eV]
  refine wp_callC (N := N) hc2 (fun _ => nargs_of_wp hp2.dec hr1) ?_
  rintro _ s3 hc3 ⟨rfl, rfl, hlen⟩
  have st3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s2.dec I1 fs1 := { st2 with pre := hp2.dec }
  have hargs : ∀ x ∈ argsD fs1 res, VOK fs1 x := args_ok hp2.wf hr1.2
  have hsrc : argsD fs1 res ≠ [] → ∃ hd as, fs1.vals[res]? = some (.app hd as) ∧ argsD fs1 res = as := fun z => by
    unfold argsD at z ⊢
    split at z
    · rename_i hd' as hq; exact ⟨hd', as, hq, rfl⟩
    · exact absurd rfl z
  generalize argsD fs1 res = ra at hlen hargs hsrc run
  have clt : (BitVec.ofNat 64 ra.length : W) < nw cnp ↔ ra.length < cnp := by
    show nw ra.length < nw cnp ↔ _
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine wp_ite (fun z => wp_pure ?_) fun z => ?_
  · exact ⟨false, fs1, I1, ty1, ⟨run _ _ ((Runs.pure false fs1).eq fun i => by rw [ite_eq_left (.inl (clt.mp z))]), by decide⟩, st3⟩
  have h1 : cnp ≤ ra.length := Nat.le_of_not_lt fun e => z (clt.mpr e)
  have e1 : (BitVec.ofNat 64 ra.length : W) - nw cnp = nw (ra.length - cnp) := nw_sub h1 (by omega)
  have e2 : nw mi - nw rp = nw (mi - rp) := nw_sub hrp (by omega)
  refine wp_ite (fun z => wp_pure ?_) fun z => ?_
  · have z : (BitVec.ofNat 64 ra.length : W) - nw cnp ≠ nw mi - nw rp := z
    rw [e1, e2] at z
    exact ⟨false, fs1, I1, ty1, ⟨run _ _ ((Runs.pure false fs1).eq fun i => by rw [ite_eq_left (.inr fun e => z (by rw [e]))]), by decide⟩, st3⟩
  have z : (BitVec.ofNat 64 ra.length : W) - nw cnp = nw mi - nw rp := Decidable.byContradiction z
  rw [e1, e2] at z
  have h2 : ra.length - cnp = mi - rp := nw_inj (by omega) (by omega) z
  obtain ⟨hd', as, hvr, rfl⟩ := hsrc fun e => by rw [e] at h2; simp only [List.length_nil] at h2; omega
  obtain ⟨sp, p, hp3, hsp, hpp, hargs3⟩ := hp2.dec.pin
  obtain ⟨w, w', q1, -, -, q4⟩ := hargs3 res hd' _ hr1.1 hvr
  obtain ⟨sp0, hpool, -⟩ := h.pool
  have hA1 := (hA.step (fun x hx => (hav x hx).2) hpool st3).mono hsp
  refine wp_ev (a := w) (by exact q1) (wp_popS ?_)
  have fin : ∀ {q : Bool} {s' : St σ} {I' : IdMap} {fs' : NM.L2.State} {ty' : Gh}, Runs (fun i => convAll2 (O i).conv (ra.drop cnp) ((args.take mi).drop rp)) fs1 q fs' →
      EStep L T nn (ty1.pin sp p) b s2.dec.mem s2.dec.ffi I1 fs1 ty' s' I' fs' →
      Runs (fun i => certsEnd2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) mi rp cnp args res) fs q fs' ∧ EStep L T nn ty b s.mem s.ffi I fs (ty'.pin ty1.sp ty1.pool) s' I' fs' :=
    fun z1 z2 => ⟨run _ _ (z1.eq fun i => by rw [ite_eq_right fun e => e.elim (fun e => by omega) fun e => e h2]), st3.trans (z2.unpin hsp hpp)⟩
  refine conv_loop_wp (n := mi - rp) (P := ra.drop cnp) (Q := (args.take mi).drop rp) (p := slot4 (w <<< (2 : Nat)) cnp) (q := slot4 ap rp)
    (A := fun k => w <<< (2 : Nat) + (nw cnp + nw k) <<< (2 : Nat)) (B := fun k => ap + (nw rp + nw k) <<< (2 : Nat))
    (R := w <<< (2 : Nat) :: BitVec.ofNat 64 ra.length :: I1.V res :: x1 :: x2 :: x3 :: mp :: ap :: nw rp :: nw mi :: nw cnp :: R)
    hCn hc3 hp3 (by rw [List.length_drop]; exact h2) (by rw [List.length_drop, List.length_take]; omega) (by omega) (fun _ => q4.drop h1)
    (fun _ => (hA1.take mi).drop (by rw [List.length_take]; omega)) (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (fun x hx => ⟨(hav x (List.mem_of_mem_take (List.mem_of_mem_drop hx))).1, st3.le.vlt (hav x (List.mem_of_mem_take (List.mem_of_mem_drop hx))).2⟩)
    (fun k s => by rw [← e2]; rfl) (fun k => by rw [eV]; rfl) (fun k => ?_) (fun k => ?_) ?_ ?_
  · show _ + (nw cnp + nw k) <<< (2 : Nat) = _
    rw [slot4_slot4, ← slot4_shl, show nw (cnp + k) = nw cnp + nw k from BitVec.ofNat_add _ _]
  · show _ + (nw rp + nw k) <<< (2 : Nat) = _
    rw [slot4_slot4, ← slot4_shl, show nw (rp + k) = nw rp + nw k from BitVec.ofNat_add _ _]
  · intro s' I' fs' ty' _ z1 z2
    obtain ⟨z3, z4⟩ := fin z1 z2
    exact ⟨false, fs', I', _, ⟨z3, by decide⟩, z4⟩
  · intro s' I' fs' ty' _ z1 z2
    obtain ⟨z3, z4⟩ := fin z1 z2
    exact ⟨true, fs', I', _, ⟨z3, rfl⟩, z4⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cwalk_wp
#print axioms ConPanqueque.Lift.Stores.cend_wp
