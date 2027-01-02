import ConPanqueque.Lift.Checker.IotaParts

/-!
# the end of `iota`

The reduct: the first arguments of the recursor and the fields of the constructor are copied to the scratch stack, the frame of the rule body is
built from them, the body is evaluated, and the arguments left are applied.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW slot4_shift)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps InstOps Atoms VRec NEnt K VOK rowD applyAll2)

variable {σ : Type}

/-- The text of `iota` after the certificates; `x`: comparand, top, instance, fields, parameters, body, rule, constructor, major's head, major,
number of arguments, major's index, recursor, head, value. -/
noncomputable def iotaEnd (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 12 0 <<< (2 : Nat))) fun y =>
  PM.ev (fun s => ld32 C s.mem (94489280512 + y <<< (7 : Nat) + 52)) fun v =>
  PM.ev (fun s => ld32 C s.mem (x.getD 14 0 <<< (5 : Nat))) fun v25 =>
  if 148176367616 < x.getD 1 0 + (v + x.getD 3 0 + 2) <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
  PM.upd (fun m => st64 C m 68719477760 (x.getD 1 0 + (v + x.getD 3 0 + 2) <<< (2 : Nat))) (PM.popS (fun vs => vs.tail.tail)
    ((PM.popS List.tail (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun m => st32 C m (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))
      (0 :: v25 <<< (2 : Nat) :: v :: x))).seqS fun x =>
    PM.ev (fun s => ld32 C s.mem (x.getD 11 0 <<< (5 : Nat))) fun v =>
    (PM.popS (fun vs => vs.tail.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 8 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 2 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun m => st32 C m (x.getD 0 0 + x.getD 2 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))))
      ((x.getD 3 0 + x.getD 1 0 <<< (2 : Nat)) :: (v + x.getD 6 0) <<< (2 : Nat) :: 0 :: x))).seqS fun x =>
    (Nm.l_fr_build C (x.getD 4 0) (x.getD 3 0) (x.getD 1 0 + x.getD 5 0) (x.getD 7 0)).call (fun w =>
      PM.upd (fun m => st64 C m 68719477760 (x.getD 3 0)) (PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108]) [x.getD 7 0, w]).call (fun w2 =>
        PM.popS List.tail ((if x.getD 13 0 + 1 < x.getD 12 0 then
            (Fd C Nm.prog (nm [97, 112, 112, 108, 121, 95, 97, 108, 108]) [w2, x.getD 0 0 + (x.getD 13 0 + 1) <<< (2 : Nat), x.getD 12 0 - x.getD 13 0 - 1]).call
              (fun w3 => PM.pure (SR.norm (w3 :: w :: x))) PM.throw
          else PM.pure (SR.norm (w2 :: w :: x))).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw))) PM.throw))

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **The arguments of a spine** in the pool. -/
theorem EPre.args (h : EPre L T nn ty b s I fs) {v hd : Nat} {as : List Nat} (v0 : 0 < v) (hv : fs.vals[v]? = some (.app hd as)) :
    ∃ w w', ld32 C s.mem (I.V v <<< (5 : Nat)) = some w ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 20) = some w' ∧ w' >>> (16 : Nat) = BitVec.ofNat 64 as.length ∧
      ArgsAt C s.mem (w <<< (2 : Nat)) (as.map I.V) ∧ 6442450944 ≤ (w <<< (2 : Nat)).toNat ∧ (w <<< (2 : Nat)).toNat + 4 * as.length ≤ 7516192768 := by
  obtain ⟨cells, h1, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := h1.evm.mach
  have hsp1 := hM.st.val.sp1
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := hM.st.vf.ids.V_lo v v0 hl
  have hrow := hM.st.val.rows (I.V v) (by omega) (hM.st.vf.lt v v0 hl)
  rw [hM.st.vf.row v _ v0 hv] at hrow
  obtain ⟨p, p1, p2, p3, -, -, -, p4, ⟨w, w1, w2⟩, p5, -⟩ := hrow
  rw [List.length_map] at p2 w2
  have e : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  exact ⟨p, w, p3, w1, w2, ⟨by omega, by rw [List.length_map]; omega, p5⟩, by omega, by omega⟩

theorem CopiedL.start {m : W → W} {d : W} {N : Nat} (al : d.toNat % 4 = 0) (hf : d.toNat < 2 ^ 63) : CopiedL C m m d N [] :=
  ⟨⟨⟨al, by show _ + 4 * 0 < _; omega, fun _ _ hx => nomatch hx⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩

variable {b1 : W} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh}

/-- Words copied to the room on the scratch stack. -/
theorem EMid.copied (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) {s2 : St σ} {N : Nat} {out : List W}
    (hc : CopiedL C s1.mem s2.mem b N out) (hf : s2.ffi = s1.ffi) (hb : TopOK b) (hr : b.toNat + 4 * N ≤ b1.toNat) : EMid L T nn ty b b1 m φ I fs ty1 s2 I1 fs1 := by
  have e1 := GSS_nat
  have ht := h.pre.top; have l1 := hb.lo; have l2 := ht.hi
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  obtain ⟨cells, hp, -⟩ := h.pre.far
  exact (h.scr hV (m' := s2.mem) (fun a a1 _ => hc.same a (by unfold AreaT at a1; omega)) ((hc.same GSS (by omega)).trans hp.evm.ss) ht h.up
    fun a _ a2 a3 => hc.low a a2 (by omega)).at rfl hf

theorem shl_add {w : W} {n : Nat} : (w + nw n) <<< (2 : Nat) = slot4 (w <<< (2 : Nat)) n := by
  apply BitVec.eq_of_toNat_eq
  simp only [slot4, nw, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem argsAt_drop {m : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) {i : Nat} (hi : i ≤ l.length) : ArgsAt C m (slot4 p i) (l.drop i) := by
  have hn := h.toNat hi; have hf := h.fits; have al := h.al
  refine ⟨by omega, by rw [List.length_drop]; omega, fun j x hj => ?_⟩
  have : slot4 (slot4 p i) j = slot4 p (i + j) := by
    unfold slot4; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [this]
  rw [List.getElem?_drop] at hj
  exact h.rd _ _ hj

theorem argsAt_take {m : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) (i : Nat) : ArgsAt C m p (l.take i) := by
  have hf := h.fits
  refine ⟨h.al, by rw [List.length_take]; omega, fun j x hj => h.rd _ _ ?_⟩
  rw [List.getElem?_take] at hj
  split at hj
  · exact hj
  · exact nomatch hj

theorem ERes_unpin_wp {sp : Nat} {pl : W → W} {k : PM σ SR} {P : W → Nat → NM.L2.State → IdMap → Prop} (hs : ty.sp ≤ sp)
    (hp : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * ty.sp → pl a = ty.pool a)
    (h : wp k (retQ fun x s' => ERes L T nn (ty.pin sp pl) b s.mem s.ffi I fs (P x) s') X s) :
    wp k (retQ fun x s' => ERes L T nn ty b s.mem s.ffi I fs (P x) s') X s :=
  h.imp (fun r s' hr => match r, hr with
    | .retv _, hr => ERes.unpin hs hp hr) fun _ _ _ x => x

set_option maxHeartbeats 4000000 in
/-- **The end of `iota`.** -/
theorem iota_end_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {v hd major mh c i body rp nf cnp mi : Nat} {as margs : List Nat}
    (hv : VOK fs v) (hvr : fs.vals[v]? = some (.app hd as)) (hmj : VOK fs major)
    (hma : fs.vals[major]? = some (.app mh margs) ∨ (margs = [] ∧ ∃ c ls, fs.vals[major]? = some (.const c ls)))
    (hi : i < fs.atoms.nin) (hi32 : i < 2 ^ 32) (hbd : body < nn) {w0 : W} (hc1 : ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w0)
    (hc2 : ld32 C s.mem (94489280512 + w0 <<< (7 : Nat) + 52) = some (nw rp)) (hrp : rp ≤ as.length) (hrp32 : rp < 2 ^ 32) (hnf : nf < 2 ^ 32) (hcnp : cnp < 2 ^ 32)
    (hml : margs.length = cnp + nf) (hmi : mi + 1 ≤ as.length) (hmi32 : mi < 2 ^ 32) {cmp rlw cjw hdw : W} :
    wp (iotaEnd C [cmp, b, nw i, nw nf, nw cnp, I.N body, rlw, cjw, hdw, I.V major, BitVec.ofNat 64 as.length, nw mi, nw c, I.V hd, I.V v])
      (retQ fun x s' => ERes L T nn ty b s.mem s.ffi I fs (fun r fs' I' => (∃ f fs1 r1 fs2, NM.L2.frBuild body i (as.take rp ++ margs.drop cnp) fs = .ok (f, fs1) ∧
        Evals ops false body f fs1 r1 fs2 ∧ Runs (fun i => applyAll2 ops (Sx i.1) i.2 r1 (as.drop (mi + 1))) fs2 r fs') ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hb := h.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have eG := GSS_nat
  have hX := (h.far.choose_spec.1.evc.hX)
  obtain ⟨sp, pl, hpin, hp1, hp2, hp3⟩ := h.pin
  obtain ⟨w, w', q1, q2, q3, q4⟩ := hp3 v hd as hv.1 hvr
  obtain ⟨wq, wq', q1', -, -, q4', q5, q6⟩ := h.args hv.1 hvr
  obtain rfl : wq = w := Option.some.inj (q1'.symm.trans q1)
  have has := args_ok h.wf hv.2
  have hasr : argsD fs v = as := by unfold argsD; rw [hvr]
  rw [hasr] at has
  have hmgs : ∀ x ∈ margs, VOK fs x := by
    rcases hma with q | ⟨rfl, -⟩
    · have := args_ok h.wf hmj.2; unfold argsD at this; rw [q] at this; exact this
    · exact fun _ hx => nomatch hx
  refine ERes_unpin_wp hp1 hp2 ?_
  have h := hpin
  clear hpin
  have erp : (nw rp).toNat = rp := nw_toNat (by omega)
  have enf : (nw nf).toNat = nf := nw_toNat (by omega)
  have emi : (nw mi).toNat = mi := nw_toNat (by omega)
  unfold iotaEnd
  refine wp_ev (a := w0) (by exact hc1) (wp_ev (a := nw rp) (by exact hc2) (wp_ev (a := wq) (by exact q1) (wp_ite (fun _ => wp_throw (hX _ _)) fun hcap => ?_)))
  have hcap : ¬ 148176367616 < b + (nw rp + nw nf + 2) <<< (2 : Nat) := hcap
  obtain ⟨b', hb'⟩ : ∃ b', b' = b + (nw rp + nw nf + 2) <<< (2 : Nat) := ⟨_, rfl⟩
  rw [← hb'] at hcap
  have hbn : b'.toNat = b.toNat + 4 * (rp + nf + 2) := by
    rw [hb']
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, erp, enf, show (2 : W).toNat = 2 from rfl]; omega
  have hcap : b'.toNat ≤ 148176367616 := by
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap; omega
  obtain ⟨u1, hm1⟩ := (EMid.refl h).room hV (b2 := b') ⟨by omega, by omega, by omega⟩ (by omega)
  refine wp_upd (m := upd1 s.mem GSS b') (by show st64 C s.mem GSS (b + (nw rp + nw nf + 2) <<< (2 : Nat)) = _; rw [← hb']; exact u1) ?_
  generalize hs1e : ({ s with mem := upd1 s.mem GSS b' } : St σ) = s1 at hm1
  have em1 : s1.mem = upd1 s.mem GSS b' := by rw [← hs1e]
  have eN1 : s1.clock ≤ N := by rw [← hs1e]; exact hN
  have gsame : ∀ a : W, a.toNat % 4 = 0 → a.toNat < 7516192768 → ld32 C s1.mem a = ld32 C s.mem a := fun a a1 a2 => by
    have q := align8_toNat a
    rw [em1]; exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by omega)))
  have hdom : ∀ j, j < rp + nf → C.dom (align8 (slot4 b j)) = true := fun j hj => by
    have t : (slot4 b j).toNat = b.toNat + 4 * j := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have q := align8_toNat (slot4 b j)
    obtain ⟨cells, hp, -⟩ := h.far
    exact hp.evc.dom _ (by omega) (.inr (.inr (.inr (.inl (by unfold AreaT; omega)))))
  have hlo : ∀ l : List Nat, (∀ x ∈ l, VOK fs x) → ∀ y ∈ l.map I.V, lo32 y = y := fun l hl y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S, F, hMa⟩ := hp.evm.mach
    exact lo32_small (hMa.V_lt (hl x hx).1 (hl x hx).2)
  have hat : ArgsAt C s1.mem (wq <<< (2 : Nat)) (as.map I.V) := q4'.congr fun a a1 a2 a3 => gsame a a1 (by rw [List.length_map] at a3; omega)
  have l1 : ((as.map I.V).take rp).length = rp := by rw [List.length_take, List.length_map]; omega
  -- the first copy
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine wp_copyK (s := s1) (m0 := s1.mem) (p := wq <<< (2 : Nat)) (d := b) (d' := b) (nW := nw rp) (out := []) (l := (as.map I.V).take rp) (N := rp + nf)
    (CopiedL.start hba (by omega)) (argsAt_take hat rp) (fun x hx => hlo as has x (List.mem_of_mem_take hx)) (by rw [l1]; show 0 + rp ≤ _; omega) (by omega) hdom
    (by rw [l1]; omega) (slot4_zero b).symm (by rw [erp, l1])
    (fun q => q :: wq <<< (2 : Nat) :: nw rp :: [cmp, b, nw i, nw nf, nw cnp, I.N body, rlw, cjw, hdw, I.V major, BitVec.ofNat 64 as.length, nw mi, nw c, I.V hd, I.V v])
    (fun _ _ => rfl) (fun _ => rfl) ?_
  intro s2 hf2 hk2 hc2'
  rw [List.nil_append] at hc2'
  have hm2 := hm1.copied hV hc2' hf2 hb (by omega)
  -- the major's arguments
  obtain ⟨wm, k1, k2⟩ : ∃ wm, ld32 C s2.mem (I.V major <<< (5 : Nat)) = some wm ∧ (margs = [] ∨ (ArgsAt C s2.mem (wm <<< (2 : Nat)) (margs.map I.V) ∧
      (wm <<< (2 : Nat)).toNat + 4 * margs.length ≤ 7516192768)) := by
    rcases hma with q | ⟨rfl, c', ls', q⟩
    · obtain ⟨wm, -, y1, -, -, y2, -, y3⟩ := hm2.pre.args hmj.1 q
      exact ⟨wm, y1, .inr ⟨y2, y3⟩⟩
    · exact ⟨_, (hm2.pre.vrow hmj.1 q rfl).1, .inl rfl⟩
  refine wp_ev (a := wm) (by exact k1) (wp_seqS (wp_popS ?_))
  have l2 : ((margs.map I.V).drop cnp).length = nf := by rw [List.length_drop, List.length_map]; omega
  have fin : ∀ s3 : St σ, s3.ffi = s2.ffi → s3.clock ≤ s2.clock → CopiedL C s1.mem s3.mem b (rp + nf) ((as.map I.V).take rp ++ (margs.map I.V).drop cnp) →
      wp ((fun x : List W => (Nm.l_fr_build C (x.getD 4 0) (x.getD 3 0) (x.getD 1 0 + x.getD 5 0) (x.getD 7 0)).call (fun w =>
      PM.upd (fun m => st64 C m 68719477760 (x.getD 3 0)) (PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108]) [x.getD 7 0, w]).call (fun w2 =>
        PM.popS List.tail ((if x.getD 13 0 + 1 < x.getD 12 0 then
            (Fd C Nm.prog (nm [97, 112, 112, 108, 121, 95, 97, 108, 108]) [w2, x.getD 0 0 + (x.getD 13 0 + 1) <<< (2 : Nat), x.getD 12 0 - x.getD 13 0 - 1]).call
              (fun w3 => PM.pure (SR.norm (w3 :: w :: x))) PM.throw
          else PM.pure (SR.norm (w2 :: w :: x))).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw))) PM.throw)
        (wq <<< (2 : Nat) :: nw rp :: [cmp, b, nw i, nw nf, nw cnp, I.N body, rlw, cjw, hdw, I.V major, BitVec.ofNat 64 as.length, nw mi, nw c, I.V hd, I.V v]))
        (popQ (fun vs => vs.tail.tail) (retQ fun x s' => ERes L T nn (ty.pin sp pl) b s.mem s.ffi I fs (fun r fs' I' => (∃ f fs1 r1 fs2,
          NM.L2.frBuild body i (as.take rp ++ margs.drop cnp) fs = .ok (f, fs1) ∧ Evals ops false body f fs1 r1 fs2 ∧
          Runs (fun i => applyAll2 ops (Sx i.1) i.2 r1 (as.drop (mi + 1))) fs2 r fs') ∧ VOK fs' r ∧ x = I'.V r) s')) X s3 := by
    intro s3 hf3 hk3 hc3
    have hm3 := hm1.copied hV hc3 (hf3.trans hf2) hb (by omega)
    have hN3 : s3.clock ≤ N := by omega
    have hPl : (as.take rp ++ margs.drop cnp).length = rp + nf := by rw [List.length_append, List.length_take, List.length_drop]; omega
    have hPm : (as.map I.V).take rp ++ (margs.map I.V).drop cnp = (as.take rp ++ margs.drop cnp).map I.V := by rw [List.map_append, List.map_take, List.map_drop]
    have hat3 := hc3.at_
    rw [hPm] at hat3
    have elen : nw rp + nw nf = BitVec.ofNat 64 (as.take rp ++ margs.drop cnp).length := by
      rw [hPl]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, erp, enf, BitVec.toNat_ofNat]
    show wp (PM.call (Nm.l_fr_build C (nw i) b (nw rp + nw nf) (I.N body)) _ _) _ _ _
    rw [elen]
    refine wp_callC (N := N) hN3 (fun _ => fr_build_eng hV hm3.pre.dec hi hi32 hbd (fun x hx => ?_) hat3 (.inr ⟨hbl, by rw [hPl]; omega⟩)) ?_
    · rcases List.mem_append.mp hx with hx | hx
      · exact has x (List.mem_of_mem_take hx)
      · exact hmgs x (List.mem_of_mem_drop hx)
    rintro x s4 hc4 ⟨f, fs4, I4, ty4, ⟨⟨j1, fr, j2⟩, rfl⟩, j3⟩
    have hm4 := hm3.dec.step (s2 := s4) j3
    have hp4 := hm4.pop hV hb
    refine wp_upd (m := upd1 s4.mem GSS b) (by show st64 C s4.mem GSS b = _; rw [st64_upd1, ite_eq_left hm4.pre.ss.2]) (wp_popS ?_)
    rw [Fd_eval hctx]
    have eNm : I.N body = I4.N body := by rw [hm4.ext.N]
    refine wp_callC (N := N) (by exact hc4) (fun _ => by
      show wp (Nm.l_eval C (I.N body) _) _ _ _
      rw [eNm]; exact eval_eng hops hV hE hp4.pre.dec hbd j2) ?_
    rintro x s5 hc5 ⟨r1, fs5, I5, ty5, ⟨⟨e1, e2⟩, rfl⟩, e3⟩
    have hp5 := hp4.trans e3
    refine wp_popS (wp_seqI (fun vs s' => ∃ rest r fs' I' ty', vs = I'.V r :: rest ∧ EStep L T nn (ty.pin sp pl) b s.mem s.ffi I fs ty' s' I' fs' ∧
      Runs (fun i => applyAll2 ops (Sx i.1) i.2 r1 (as.drop (mi + 1))) fs5 r fs' ∧ VOK fs' r) (wp_ite (fun q => ?_) fun q => ?_) ?_)
    · have q : nw mi + 1 < BitVec.ofNat 64 as.length := q
      obtain ⟨spx, pq1, pq2⟩ := h.pool
      have src := (q4.step (fun x hx => (has x hx).2) pq1 hp5).drop hmi
      rw [Fd_apply_all hctx]
      have a1 : wq <<< (2 : Nat) + (nw mi + 1) <<< (2 : Nat) = slot4 (wq <<< (2 : Nat)) (mi + 1) := by
        rw [slot4_shift, BitVec.toNat_add, emi, show (1 : W).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have a2 : BitVec.ofNat 64 as.length - nw mi - 1 = BitVec.ofNat 64 (as.drop (mi + 1)).length := by
        apply BitVec.eq_of_toNat_eq
        rw [List.length_drop, BitVec.toNat_sub, BitVec.toNat_sub, emi, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
      refine wp_callC (N := N) hc5 (fun _ => by
        show wp (Nm.l_apply_all C (I5.V r1) (wq <<< (2 : Nat) + (nw mi + 1) <<< (2 : Nat)) (BitVec.ofNat 64 as.length - nw mi - 1)) _ _ _
        rw [a1, a2]
        exact apply_all_wp hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) hc5) hp5.pre.dec e2
          (fun x hx => by
            have := has x (List.mem_of_mem_drop hx)
            exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hp5.grow.vals⟩) src) ?_
      rintro x s6 hc6 ⟨r, fs6, I6, ty6, ⟨g1, g2, rfl⟩, g3⟩
      exact wp_pure ⟨_, r, fs6, I6, ty6, rfl, hp5.trans g3, g1, g2⟩
    · have q : ¬ nw mi + 1 < BitVec.ofNat 64 as.length := q
      have : as.drop (mi + 1) = [] := List.drop_eq_nil_of_le (by
        rw [BitVec.lt_def, BitVec.toNat_add, emi, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl] at q; omega)
      rw [this]
      exact wp_pure ⟨_, r1, fs5, I5, ty5, rfl, hp5, (Runs.pure _ _).eq fun n => by rw [applyAll2_nil], e2⟩
    · rintro vs s6 ⟨rest, r, fs6, I6, ty6, rfl, g1, g2, g3⟩
      exact wp_pure ⟨r, fs6, I6, ty6, ⟨⟨f, fs4, r1, fs5, j1, e1, g2⟩, g3, rfl⟩, g1⟩
  -- the second copy
  have hzero : margs = [] → nf = 0 ∧ (margs.map I.V).drop cnp = [] := fun q => by
    subst q; exact ⟨by simp at hml; omega, by simp⟩
  have hpd : ∃ pm, (wm + nw cnp) <<< (2 : Nat) = pm ∧ ArgsAt C s1.mem pm ((margs.map I.V).drop cnp) ∧ pm.toNat + 4 * ((margs.map I.V).drop cnp).length ≤ b.toNat ∨ nf = 0 := by
    rcases k2 with q | ⟨y1, y2⟩
    · exact ⟨0, .inr (hzero q).1⟩
    · have y3 : ArgsAt C s1.mem (wm <<< (2 : Nat)) (margs.map I.V) := y1.congr fun a a1 a2 a3 => (hc2'.low a a1 (by rw [List.length_map] at a3; omega)).symm
      have y4 := y3.toNat (j := cnp) (by rw [List.length_map]; omega)
      exact ⟨slot4 (wm <<< (2 : Nat)) cnp, .inl ⟨shl_add, argsAt_drop y3 (by rw [List.length_map]; omega), by rw [l2, y4]; omega⟩⟩
  have hd' : b + nw rp <<< (2 : Nat) = slot4 b ((as.map I.V).take rp).length := by rw [slot4_shift, erp, l1]
  obtain ⟨pm, ⟨z1, z2, z3⟩ | z0⟩ := hpd
  · refine wp_copyK (s := s2) (m0 := s1.mem) (p := (wm + nw cnp) <<< (2 : Nat)) (d := b) (d' := b + nw rp <<< (2 : Nat)) (nW := nw nf) (out := (as.map I.V).take rp)
      (l := (margs.map I.V).drop cnp) (N := rp + nf) hc2' (by rw [z1]; exact z2) (fun x hx => hlo margs hmgs x (List.mem_of_mem_drop hx)) (by rw [l1, l2]; omega) (by omega) hdom
      (by rw [z1]; exact z3) hd' (by rw [enf, l2])
      (fun q => (b + nw rp <<< (2 : Nat)) :: (wm + nw cnp) <<< (2 : Nat) :: q :: wq <<< (2 : Nat) :: nw rp ::
        [cmp, b, nw i, nw nf, nw cnp, I.N body, rlw, cjw, hdw, I.V major, BitVec.ofNat 64 as.length, nw mi, nw c, I.V hd, I.V v])
      (fun _ _ => rfl) (fun _ => rfl) fin
  · refine wp_while (fun vs s' => s' = s2 ∧ vs = (b + nw rp <<< (2 : Nat)) :: (wm + nw cnp) <<< (2 : Nat) :: 0 :: wq <<< (2 : Nat) :: nw rp ::
        [cmp, b, nw i, nw nf, nw cnp, I.N body, rlw, cjw, hdw, I.V major, BitVec.ofNat 64 as.length, nw mi, nw c, I.V hd, I.V v]) ?_ ⟨rfl, rfl⟩
    rintro vs s' ⟨rfl, rfl⟩
    refine ⟨_, rfl, fun _ => ?_, fun q => absurd (ite_eq_right fun e => ?_) q⟩
    · have : (margs.map I.V).drop cnp = [] := List.length_eq_zero_iff.mp (by rw [l2]; exact z0)
      exact fin s' rfl (Nat.le_refl _) (by rw [this, List.append_nil]; exact hc2')
    · have e : (0 : W) < nw nf := e
      rw [z0] at e; exact absurd e (by decide)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.iota_end_wp
