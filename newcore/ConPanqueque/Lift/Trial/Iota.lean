import ConPanqueque.Lift.Trial.IotaEnd
import ConPanqueque.Lift.Trial.IotaRuns

/-!
# Trial: `iota`

**`iota_wp`**: `iota` is the model's `iota2` with the arguments left applied.  The preparation of the major (`PrepAt`), the family test
(`Case3At`) and the certificates (`CertsAt`) are contracts, and so are the rows of recursors and constructors (`RecRd`, `CtorRd`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW slot4_shift)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FCell AtomOps InstOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 Sub CEnt RuleEnt Orc6)

variable {σ : Type}

/-- The words of a recursor's row; `p`: its list of level parameters, `rl`: its first rule. -/
def RecRow (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (a : Atoms) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) (e : CEnt) (c p : Nat) (rl : W) : Prop :=
  (∃ w, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 48) = some (nw e.mi) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 16) = some (nw e.nlps) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 20) = some (nw e.arity) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 72) = some rl ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 76) = some (nw e.rules.length) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 12) = some (nw p) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 52) = some (nw e.rp) ∧
    ∃ fl, ld8 C m (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 8 = 0 ↔ e.isk = false)) ∧
  (∀ ls, ls < a.nls → e.nlps = (a.lvls ls).length → IP m a p e.lps ls) ∧
  ∀ (j : Nat) (re : RuleEnt), e.rules[j]? = some re → RuleRow C m I nn (rl + BitVec.ofNat 64 j) re ∧ (re.fire ≠ 0 → re.lvls < a.nls)

/-- The words of a constructor's row. -/
def CtorRow (C : Ctx) (m : W → W) (a : Atoms) (e : CEnt) (c p : Nat) : Prop :=
  (∃ w, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 36) = some (nw e.cnp) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 44) = some (nw e.induct) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 12) = some (nw p)) ∧ LpRow C m a p e.lps

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub}
  {O : Nat × Nat → Orc6} {Pm : Nat × Nat → Nat → Nat → K Nat}
  {Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **The rows of the recursors**: they do not move while the table of constants is the same. -/
def RecRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 6 →
    ∃ p rl, (fs.ct c).mi < 2 ^ 32 ∧ (fs.ct c).nlps < 2 ^ 32 ∧ (fs.ct c).arity < 2 ^ 32 ∧ (fs.ct c).rp ≤ (fs.ct c).mi ∧ rl.toNat + (fs.ct c).rules.length < 2 ^ 32 ∧
      ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct →
        RecRow C s'.mem I' nn fs'.atoms IP (fs.ct c) c p rl

/-- **The rows of the constructors.** -/
def CtorRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 5 →
    ∃ p, (fs.ct c).cnp < 2 ^ 32 ∧ (fs.ct c).induct < 2 ^ 27 ∧
      ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct → CtorRow C s'.mem fs'.atoms (fs.ct c) c p

/-- `prepare_major`. -/
def PrepAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Pm : Nat × Nat → Nat → Nat → K Nat) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c v : Nat), s.clock < N → EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 6 → VOK fs v →
    wp (Fd C Nm.prog (nm [112, 114, 101, 112, 97, 114, 101, 95, 109, 97, 106, 111, 114]) [nw c, I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => Pm i c v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- `iota_case3`. -/
def Case3At (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (k : W) (isk : Bool) (ind cm : Nat), s.clock < N → EPre L T nn ty b s I fs →
    (k = 0 ↔ isk = false) → ind < 2 ^ 27 → cm < fs.atoms.nls → cm < 2 ^ 32 →
    wp (Fd C Nm.prog (nm [105, 111, 116, 97, 95, 99, 97, 115, 101, 51]) [k, nw ind, nw cm]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (O i).case3 isk ind cm) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s

/-- `iota_certs`. -/
def CertsAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v hd c ls major cj lsj i cm : Nat) (as margs : List Nat) (re : RuleEnt) (r : W),
    s.clock < N → EPre L T nn ty b s I fs → VOK fs v → fs.vals[v]? = some (.app hd as) → fs.vals[hd]? = some (.const c ls) → (fs.ct c).kind = 6 →
    (fs.ct c).mi + 1 ≤ as.length → VOK fs major → NM.L2.iotaRule fs (fs.ct c) major = some (cj, lsj, margs, re) →
    (∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct → RuleRow C s'.mem I' nn r re) →
    i < fs.atoms.nin → i < 2 ^ 32 → cm < fs.atoms.nls → cm < 2 ^ 32 →
    wp (Fd C Nm.prog (nm [105, 111, 116, 97, 95, 99, 101, 114, 116, 115]) [I.V v, r, I.V major, nw i, nw cm]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun q fs' _ => Runs (fun j => Ce j re c cj i lsj cm (as.take ((fs.ct c).mi + 1)) margs) fs q fs' ∧ (x = 0 ↔ q = false)) s') X s

/-! ### Small functions -/

theorem head_of_wp (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_head_of C (I.V v)) (fun x s' => s' = s ∧ x = I.V (NM.L2.headArgs2 fs v).1) X s := by
  obtain ⟨hd, t, hh, -, ht, hw⟩ := h.headArgs hv
  rw [hh]
  dsimp only [Nm.l_head_of, Nm.s_head_of]
  refine wp_ev (a := t) (by exact ht) ?_
  rcases hw with ⟨q, hw⟩ | ⟨q, rfl⟩
  · exact wp_ite (fun _ => wp_ev (a := I.V hd) (by exact hw) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd q e
  · exact wp_ite (fun e => absurd e q) fun _ => wp_pure ⟨rfl, rfl⟩

theorem nargs_of_wp (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_nargs_of C (I.V v)) (fun x s' => s' = s ∧ x = BitVec.ofNat 64 (argsD fs v).length ∧ (argsD fs v).length < 2 ^ 32) X s := by
  obtain ⟨r, t, hr, ht, -, -, k11, -⟩ := h.tag hv
  dsimp only [Nm.l_nargs_of, Nm.s_nargs_of]
  unfold argsD
  rw [hr]
  refine wp_ev (a := t) (by exact ht) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  · have := k11.mp q
    cases r with
    | app hd as =>
      obtain ⟨w, w', -, w1, w2, -, -, w3⟩ := h.args hv.1 hr
      exact wp_ev (a := w') (by exact w1) (wp_pure ⟨rfl, w2, by show as.length < _; omega⟩)
    | _ => exact absurd this (by simp [VRec.kind])
  · cases r with
    | app hd as => exact absurd (k11.mpr rfl) q
    | _ => exact ⟨rfl, rfl, by show 0 < _; decide⟩

/-! ### The comparand levels -/

/-- The text of the comparand levels; `x`: fields, parameters, body, rule, constructor, … -/
noncomputable def iotaCmp (C : Ctx) (fire w v : W) (x : List W) : PM σ SR :=
  if fire = 0 then
    PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 4 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (94489280512 + y <<< (7 : Nat) + 12)) fun v23 =>
    PM.ev (fun s => ld32 C s.mem (91268055040 + v23 <<< (4 : Nat) + 4)) fun v24 =>
    if 148176367616 < v + (v24 + 2) <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
    PM.upd (fun m => st64 C m 68719477760 (v + (v24 + 2) <<< (2 : Nat))) (PM.popS (fun vs => vs.tail.tail.tail)
      ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x =>
        PM.ev (fun s => ld32 C s.mem (91268055040 + x.getD 2 0 <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (92341796864 + (y + x.getD 0 0) <<< (2 : Nat))) fun y =>
        (Nm.l_lv_mk C 4 y 0).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [w, x.getD 5 0]).call (fun w2 =>
          PM.upd (fun m => st32 C m (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat)) w2) (PM.pure (SR.norm (w :: x.set 0 (x.getD 0 0 + 1))))) PM.throw)) PM.throw)
        (0 :: v24 :: v23 :: 0 :: v :: w :: x)).seqS fun x =>
      ((Nm.l_ll_mk C (x.getD 4 0) (x.getD 1 0) 0).call (fun w => PM.pure (SR.norm (x.set 3 w))) PM.throw).seqS fun x =>
      PM.upd (fun m => st64 C m 68719477760 (x.getD 4 0)) (PM.pure (SR.norm x))))
  else PM.ev (fun s => ld32 C s.mem (104152956928 + x.getD 3 0 <<< (5 : Nat) + 16)) fun y =>
    (Fd C Nm.prog (nm [108, 115, 105, 110, 115, 116]) [y, w]).call (fun w2 => PM.pure (SR.norm (w2 :: v :: w :: x))) PM.throw

/-- **The comparand levels**: the constructor's parameters, or the levels of the rule, at the instance. -/
theorem iota_cmp_wp (hops : ops.OK) (hV : EnvN L) (hPar : ParAt L) (hLl : LlAt L) (hlp : io.lparams = lparOps ops) (hCr : CtorRd L T nn)
    {N : Nat} (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {i cj : Nat} (hi : i < fs.atoms.nin) (hcj : cj < 2 ^ 27) (hk5 : (fs.ct cj).kind = 5) {re : RuleEnt} {r : W}
    (hre : RuleRow C s.mem I nn r re) (hrl : re.fire ≠ 0 → re.lvls < fs.atoms.nls) {nf cnp body : W} {R : List W} :
    wp (iotaCmp C (nw re.fire) (nw i) b (nf :: cnp :: body :: r :: nw cj :: R)) (normQ fun vs s' => ∃ cm a' ty', vs = nw cm :: b :: nw i :: nf :: cnp :: body :: r :: nw cj :: R ∧
      s'.clock ≤ N ∧ (if re.fire = 0 then io.lparams fs.atoms (fs.ct cj).lps i else ops.lsinst fs.atoms re.lvls i) = .ok (cm, a') ∧ cm < a'.nls ∧ cm < 2 ^ 32 ∧
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  have hb := h.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have hX := (h.far.choose_spec.1.evc.hX)
  unfold iotaCmp
  refine wp_ite (fun q => ?_) fun q => ?_
  · have hf0 : re.fire = 0 := nw_inj (by have := hre.fireLt; omega) (by decide) q
    obtain ⟨p, -, -, hrow⟩ := hCr ty b s I fs cj h hcj hk5
    obtain ⟨⟨w, r1, -, -, r2⟩, off, -, r3, r4, -⟩ := hrow ty b s I fs h rfl
    refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw p) (by exact r2) (wp_ev (a := nw (fs.ct cj).lps.length) (by exact r3) (wp_ite (fun _ => wp_throw (hX _ _)) fun hcap => ?_)))
    generalize hps : (fs.ct cj).lps = ps at *
    have en : (nw ps.length).toNat = ps.length := nw_toNat (by omega)
    obtain ⟨b', hb'⟩ : ∃ b', b' = b + (nw ps.length + 2) <<< (2 : Nat) := ⟨_, rfl⟩
    rw [← hb'] at hcap
    have hbn : b'.toNat = b.toNat + 4 * (ps.length + 2) := by
      rw [hb']
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, en, show (2 : W).toNat = 2 from rfl]; omega
    have hcap : b'.toNat ≤ 148176367616 := by
      rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap; omega
    obtain ⟨u1, hm1⟩ := (EMid.refl h).room hV (b2 := b') ⟨by omega, by omega, by omega⟩ (by omega)
    refine wp_upd (m := upd1 s.mem GSS b') (by show st64 C s.mem GSS _ = _; rw [← hb']; exact u1) (wp_popS (wp_seqS ?_))
    refine lpar_wp (N := N) (c0 := 0) (R := nf :: cnp :: body :: r :: nw cj :: R) (ps := ps) (i := i) (p := p) (n := nw ps.length) (a0 := fs.atoms) hops hV hPar
      (fun ty' b2 s' I' fs' q1 q2 _ => by have := (hrow ty' b2 s' I' fs' q1 q2).2; rw [hps] at this; exact this) (by exact hN) hb (by omega) hi rfl rfl r4 hm1
      (fun _ _ => rfl) (fun _ => rfl) ?_
    intro s2 xs a1 ty2 g1 g2 g3 g4 g5 g6 hm2
    refine wp_seqS ?_
    obtain ⟨cells, hp2, -⟩ := hm2.pre.far
    refine wp_callC (N := N) g4 (fun _ => by
      show wp (Nm.l_ll_mk C b (nw ps.length) 0) _ _ _
      rw [← g2]
      exact hLl s2.dec a1 b xs hp2.evm.lvl hp2.evm.hint g6 g3 (by omega) hbl (by omega)) ?_
    rintro x s3 hc3 ⟨f1, j, a2, k1, rfl, k2, k3, k4, k5, k6⟩
    obtain ⟨ty3, st3⟩ := hm2.dec.pre.atoms' (s' := s3) hV f1 k3 k5 k6
    have hm3 := hm2.dec.step st3
    have hp3 := hm3.pop hV hb
    refine wp_pure (wp_upd (m := upd1 s3.mem GSS b) (by show st64 C s3.mem GSS b = _; rw [st64_upd1, ite_eq_left hm3.pre.ss.2]) (wp_pure ⟨j, a2, ty3, rfl, hc3, ?_, k4, k2, hp3⟩))
    rw [ite_eq_left hf0, hlp]
    unfold lparOps
    simp only [g1]
    rw [k1]
  · have hf0 : re.fire ≠ 0 := fun e => q (by rw [e]; rfl)
    refine wp_ev (a := nw re.lvls) (by exact hre.lvls) (wp_callC (N := N) hN (fun _ => lsinst_eng hops hV h.dec (hrl hf0) hi) ?_)
    rintro x s2 hc2 ⟨l', a', ty', e1, rfl, e2, e3, e4, e5⟩
    exact wp_pure ⟨l', a', ty', rfl, hc2, by rw [ite_eq_right hf0]; exact e1, e4, e2, e5⟩

/-! ### The family test, the certificates and the end -/

/-- The text of `iota` after the comparand levels. -/
noncomputable def iotaRest (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 12 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld8 C s.mem (94489280512 + v <<< (7 : Nat) + 1)) fun v =>
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 7 0 <<< (2 : Nat))) fun v23 => PM.ev (fun s => ld32 C s.mem (94489280512 + v23 <<< (7 : Nat) + 44)) fun v24 =>
  ((Fd C Nm.prog (nm [105, 111, 116, 97, 95, 99, 97, 115, 101, 51]) [v &&& 8, v24, x.getD 0 0]).call (fun w => if w = 0 then PM.pure (SR.norm x) else
    PM.popS List.tail ((Fd C Nm.prog (nm [105, 111, 116, 97, 95, 99, 101, 114, 116, 115]) [x.getD 14 0, x.getD 6 0, x.getD 9 0, x.getD 2 0, x.getD 0 0]).call
      (fun w2 => if w2 = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (w :: x))) PM.throw)) PM.throw).seqS fun x => iotaEnd C x

/-- What the tests on the major say. -/
theorem iotaRule_some {fs : NM.L2.State} {e : CEnt} {major cj lsj : Nat} {margs : List Nat} {re : RuleEnt} (h : NM.L2.iotaRule fs e major = some (cj, lsj, margs, re)) :
    rowD fs (NM.L2.headArgs2 fs major).1 = .const cj lsj ∧ e.rules.find? (fun re => re.ctor == cj) = some re ∧ (fs.ct cj).kind = 5 ∧
      margs = (NM.L2.headArgs2 fs major).2 ∧ margs.length = (fs.ct cj).cnp + re.nfields := by
  unfold NM.L2.iotaRule at h
  split at h
  · rename_i cj' lsj' hr
    split at h
    · rename_i re' hf
      split at h
      · rename_i q
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hr, hf, q.1, rfl, q.2⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- The arguments left are applied, if there is a reduct. -/
def TailOK (ops : AtomOps) (Sx : Nat → NM.L2.Steps) (q : Option (Nat × List Nat)) (fs1 : NM.L2.State) (o : Option Nat) (fs2 : NM.L2.State) : Prop :=
  match q with
  | none => o = none ∧ fs2 = fs1
  | some p => ∃ r, o = some r ∧ Runs (fun i => applyAll2 ops (Sx i.1) i.2 p.1 p.2) fs1 r fs2

theorem runs_iota_tail {k : Nat × Nat → K (Option (Nat × List Nat))} {q : Option (Nat × List Nat)} {fs fs1 fs2 : NM.L2.State} {o : Option Nat} (h : Runs k fs q fs1)
    (ht : TailOK ops Sx q fs1 o fs2) : Runs (fun i => k i >>= fun o => match o with
      | none => pure none
      | some p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) fs o fs2 := by
  cases q with
  | none => obtain ⟨rfl, rfl⟩ := ht; exact runs_iota_none h
  | some p => obtain ⟨r, rfl, h2⟩ := ht; exact runs_iota_some h h2

/-- What the model does after the comparand levels. -/
def RestOK (ops : AtomOps) (Sx : Nat → NM.L2.Steps) (O : Nat × Nat → Orc6) (Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool)
    (e : CEnt) (ej : CEnt) (re : RuleEnt) (c cj i lsj cm : Nat) (as margs : List Nat) (fs : NM.L2.State) (o : Option Nat) (fs' : NM.L2.State) : Prop :=
  ∃ c3 fs2 ok fs3 q fs4, Runs (fun i => (O i).case3 e.isk ej.induct cm) fs c3 fs2 ∧
    Runs (fun j => if c3 then Ce j re c cj i lsj cm (as.take (e.mi + 1)) margs else pure true) fs2 ok fs3 ∧
    Runs (fun j => iEnd ops j.1 e ej.cnp re i as margs ok) fs3 q fs4 ∧ TailOK ops Sx q fs4 o fs'

set_option maxHeartbeats 2000000 in
/-- **After the comparand levels.** -/
theorem iota_rest_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (h3 : Case3At L T O nn N) (h4 : CertsAt L T Ce nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs)
    {v hd c ls major cj lsj i cm p rlx pj : Nat} {as margs : List Nat} {re : RuleEnt} {rl r mh : W}
    (hv : VOK fs v) (hvr : fs.vals[v]? = some (.app hd as)) (hhr : fs.vals[hd]? = some (.const c ls)) (hk6 : (fs.ct c).kind = 6)
    (hmi : (fs.ct c).mi + 1 ≤ as.length) (hmj : VOK fs major) (hrule : NM.L2.iotaRule fs (fs.ct c) major = some (cj, lsj, margs, re))
    (b1 : (fs.ct c).mi < 2 ^ 32) (b2 : (fs.ct c).rp ≤ (fs.ct c).mi) (b3 : (fs.ct cj).cnp < 2 ^ 32) (b4 : (fs.ct cj).induct < 2 ^ 27)
    (hrow : ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct →
        RecRow C s'.mem I' nn fs'.atoms IP (fs.ct c) c p rl)
    (hrowj : ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct → CtorRow C s'.mem fs'.atoms (fs.ct cj) cj pj)
    (hre : ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct → RuleRow C s'.mem I' nn r re)
    (hi : i < fs.atoms.nin) (hi32 : i < 2 ^ 32) (hcm : cm < fs.atoms.nls) (hcm32 : cm < 2 ^ 32) :
    wp (iotaRest C [nw cm, b, nw i, nw re.nfields, nw (fs.ct cj).cnp, I.N re.body, r, nw cj, mh, I.V major, BitVec.ofNat 64 as.length, nw (fs.ct c).mi, nw c, I.V hd, I.V v])
      (retQ fun x s' => ERes L T nn ty b s.mem s.ffi I fs (fun o fs' I' => RestOK ops Sx O Ce (fs.ct c) (fs.ct cj) re c cj i lsj cm as margs fs o fs' ∧
        (∀ r, o = some r → VOK fs' r) ∧ x = optW I'.V o) s') X s := by
  obtain ⟨⟨w, r1, -, -, -, -, -, -, -, fl, r2, r3⟩, -, -⟩ := hrow ty b s I fs h rfl
  obtain ⟨⟨wj, t1, -, t2, -⟩, -⟩ := hrowj ty b s I fs h rfl
  have hrr := hre ty b s I fs h rfl
  obtain ⟨o1, -, -, o4, o5⟩ := iotaRule_some hrule
  have hma : fs.vals[major]? = some (.app (NM.L2.headArgs2 fs major).1 margs) ∨ (margs = [] ∧ ∃ c ls, fs.vals[major]? = some (.const c ls)) := by
    have hr : fs.vals[major]? = some (fs.vals[major]'hmj.2) := Array.getElem?_eq_getElem hmj.2
    generalize fs.vals[major]'hmj.2 = rm at hr
    unfold NM.L2.headArgs2 at o1 o4 ⊢
    rw [NM.L2.rowD_of hr] at o1 o4 ⊢
    cases rm with
    | app h' as' => left; rw [o4]; exact hr
    | const c' ls' => exact .inr ⟨o4, c', ls', hr⟩
    | _ => rw [NM.L2.rowD_of hr] at o1; exact nomatch o1
  unfold iotaRest
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := fl) (by exact r2) (wp_ev (a := wj) (by exact t1) (wp_ev (a := nw (fs.ct cj).induct) (by exact t2) (wp_seqS ?_))))
  refine wp_callC (N := N) hN (fun hlt => h3 _ _ _ _ _ (fl &&& 8) (fs.ct c).isk (fs.ct cj).induct cm hlt h.dec r3 b4 hcm hcm32) ?_
  rintro x s2 hc2 ⟨c3, fs2, I2, ty2, ⟨u1, u2⟩, u3⟩
  have u3 : EStep L T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 := u3
  have lift : ∀ {fsx : NM.L2.State} {Ix : IdMap} {tyx : Gh} {sx : St σ}, EStep L T nn ty b s.mem s.ffi I fs tyx sx Ix fsx →
      VOK fsx v ∧ VOK fsx major ∧ fsx.vals[v]? = some (.app hd as) ∧ fsx.vals[hd]? = some (.const c ls) ∧ Ix.V v = I.V v ∧ Ix.V major = I.V major ∧ Ix.V hd = I.V hd ∧
      Ix.N = I.N ∧ fsx.ct = fs.ct := fun {fsx Ix tyx sx} q =>
    ⟨⟨hv.1, Nat.lt_of_lt_of_le hv.2 q.grow.vals⟩, ⟨hmj.1, Nat.lt_of_lt_of_le hmj.2 q.grow.vals⟩, q.le.vals _ _ hvr, q.le.vals _ _ hhr, q.ext.V v hv.2, q.ext.V major hmj.2,
      q.ext.V hd (Array.getElem?_eq_some_iff.mp hhr).1, q.ext.N, q.le.ct⟩
  -- the end, from a state after the certificates
  have fin : ∀ (s3 : St σ) (fs3 : NM.L2.State) (I3 : IdMap) (ty3 : Gh) (ok : Bool), s3.clock ≤ N → EStep L T nn ty b s.mem s.ffi I fs ty3 s3 I3 fs3 →
      Runs (fun j => if c3 then Ce j re c cj i lsj cm (as.take ((fs.ct c).mi + 1)) margs else pure true) fs2 ok fs3 → ok = true →
      wp (iotaEnd C [nw cm, b, nw i, nw re.nfields, nw (fs.ct cj).cnp, I.N re.body, r, nw cj, mh, I.V major, BitVec.ofNat 64 as.length, nw (fs.ct c).mi, nw c, I.V hd, I.V v])
        (retQ fun x s' => ERes L T nn ty b s.mem s.ffi I fs (fun o fs' I' => RestOK ops Sx O Ce (fs.ct c) (fs.ct cj) re c cj i lsj cm as margs fs o fs' ∧
          (∀ r, o = some r → VOK fs' r) ∧ x = optW I'.V o) s') X s3 := by
    rintro s3 fs3 I3 ty3 ok hc3 st hr3 rfl
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := lift st
    obtain ⟨⟨w3, y1, -, -, -, -, -, -, y2, -⟩, -, -⟩ := hrow ty3 b s3 I3 fs3 st.pre g9
    rw [← g5, ← g6, ← g7, ← g8]
    refine (iota_end_wp (mh := (NM.L2.headArgs2 fs major).1) (margs := margs) hctx hops hV hE hW hc3 st.pre g1 g3 g2 ?_ (Nat.lt_of_lt_of_le hi st.le.atoms.nin) hi32 hrr.bodyLt y1 y2 (by omega) (by omega)
      hrr.nfLt b3 o5 hmi b1).imp (fun q s' hq => ?_) fun _ _ _ x => x
    · rcases hma with q | ⟨q, c', ls', q'⟩
      · exact .inl (st.le.vals _ _ q)
      · exact .inr ⟨q, c', ls', st.le.vals _ _ q'⟩
    · match q, hq with
      | .retv x, hq =>
        obtain ⟨z, fs4, I4, ty4, ⟨⟨f, fsa, r1', fsb, e1, e2, e3⟩, e4, rfl⟩, e5⟩ := hq
        exact ⟨some z, fs4, I4, ty4, ⟨⟨c3, fs2, true, fs3, _, fsb, u1, hr3, runs_end_some e1 e2, z, rfl, e3⟩, fun _ e => Option.some.inj e ▸ e4, rfl⟩, st.trans e5⟩
  refine wp_ite (fun q => wp_pure ?_) fun q => ?_
  · have q : c3 = false := u2.mp q
    exact fin s2 fs2 I2 ty2 true hc2 u3 ((Runs.pure true fs2).eq fun i => by rw [q]; rfl) rfl
  · have q : c3 = true := by
      cases c3 with
      | true => rfl
      | false => exact absurd (u2.mpr rfl) q
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := lift u3
    have hrule2 : NM.L2.iotaRule fs2 (fs2.ct c) major = some (cj, lsj, margs, re) := by
      have e1 : NM.L2.headArgs2 fs2 major = NM.L2.headArgs2 fs major := (headArgs_le u3.le hmj).1
      obtain ⟨mh', _, z1, z2, -⟩ := h.headArgs hmj
      have hmh : VOK fs (NM.L2.headArgs2 fs major).1 := by rw [z1]; exact z2
      rw [← hrule]
      unfold NM.L2.iotaRule
      rw [e1, g9, NM.L2.rowD_le u3.le hmh.2]
    refine wp_popS (wp_callC (N := N) hc2 (fun hlt => by
      show wp (Fd C Nm.prog _ [I.V v, r, I.V major, nw i, nw cm]) _ _ _
      rw [← g5, ← g6]
      exact h4 ty2 b s2.dec I2 fs2 v hd c ls major cj lsj i cm as margs re r hlt u3.pre.dec g1 g3 g4 (by rw [g9]; exact hk6) (by rw [g9]; exact hmi) g2 hrule2
        (fun ty' b' s' I' fs' q1 q2 => hre ty' b' s' I' fs' q1 (q2.trans g9)) (Nat.lt_of_lt_of_le hi u3.le.atoms.nin) hi32 (Nat.lt_of_lt_of_le hcm u3.le.atoms.nls) hcm32) ?_)
    rintro x2 s3 hc3 ⟨ok, fs3, I3, ty3, ⟨v1, v2⟩, v3⟩
    have v3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := v3
    have st := u3.trans v3
    rw [g9] at v1
    have hr3 : Runs (fun j => if c3 then Ce j re c cj i lsj cm (as.take ((fs.ct c).mi + 1)) margs else pure true) fs2 ok fs3 := v1.eq fun i => by rw [q]; rfl
    refine wp_ite (fun q2 => wp_pure ?_) fun q2 => wp_pure ?_
    · have q2 : ok = false := v2.mp q2
      subst q2
      exact ⟨none, fs3, I3, ty3, ⟨⟨c3, fs2, false, fs3, none, fs3, u1, hr3, runs_end_none, rfl, rfl⟩, (fun _ e => nomatch e), rfl⟩, st⟩
    · have q2 : ok = true := by
        cases ok with
        | true => rfl
        | false => exact absurd (v2.mpr rfl) q2
      exact fin s3 fs3 I3 ty3 ok hc3 st hr3 q2

set_option maxHeartbeats 4000000 in
/-- **`iota`** is the model's step at a recursor. -/
theorem iota_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSb : ∀ i : Nat × Nat, (Sb i.1).iota (whnfCore2 ops (Sx i.1) i.2 true) (whnf2 ops (Sx i.1) i.2) = NM.L2.iota2 ops io i.1 (O i) (Pm i) (Ce i))
    (hB : ProbeOk L T nn) (hCt : CtRd L T nn) (hRc : RecRd L T nn IP) (hCr : CtorRd L T nn) (hIn : InstAt L io IP) (hPar : ParAt L) (hLl : LlAt L)
    (hlp : io.lparams = lparOps ops) {N : Nat} (hW : WhAt L T Sx nn N) (h2 : PrepAt L T Pm nn N) (h3 : Case3At L T O nn N) (h4 : CertsAt L T Ce nn N) :
    IotaAt L T Sx Sb nn N := by
  intro ty b s I fs v hd c ls as hN h hv hvr hhr hk6
  have hN : s.clock ≤ N := Nat.le_of_lt hN
  have hX := (h.far.choose_spec.1.evc.hX)
  have hhd : VOK fs hd := by
    have := (h.wf.rows v _ hvr).1.1; exact ⟨this.1, Nat.lt_trans this.2 hv.2⟩
  have hrngh := (h.vtag hhd.1 hhr).2
  have hc : c < 2 ^ 27 := hrngh.1
  have hls : ls < fs.atoms.nls := h.wf.rows hd _ hhr
  -- the results without a reduct
  have none_ : ∀ {s' : St σ} {fs' : NM.L2.State} {I' : IdMap} {ty' : Gh}, EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      Runs (fun i => NM.L2.iota2 ops io i.1 (O i) (Pm i) (Ce i) c ls as) fs none fs' →
      OptRes L T nn ty b s I fs (fun i => (Sb i.1).iota (whnfCore2 ops (Sx i.1) i.2 true) (whnf2 ops (Sx i.1) i.2) c ls as >>= fun o => match o with
        | none => pure none
        | some p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) 0 s' := fun {s' fs' I' ty'} st hr =>
    ⟨none, fs', I', ty', ⟨(runs_iota_none (ops := ops) (Sx := Sx) hr).eq fun i => by rw [hSb]; rfl, (fun _ e => nomatch e), rfl⟩, st⟩
  obtain ⟨p, rl, b1, b2, b3, b4, b5, hrow⟩ := hRc ty b s I fs c h hc hk6
  dsimp only [Nm.l_iota, Nm.s_iota]
  refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hvr) (wp_ev (a := nw c) (by exact (h.vrow hhd.1 hhr rfl).1) ?_)
  have t7 := EStep.refl h
  have hc1 := hN
  obtain ⟨⟨w, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩, hip, hrules⟩ := hrow ty b s I fs t7.pre rfl
  obtain ⟨wa, wa', a1, a2, a3, a4, a5, a6⟩ := t7.pre.args hv.1 hvr
  have elen : (BitVec.ofNat 64 as.length).toNat = as.length := by rw [BitVec.toNat_ofNat]; omega
  have emi : (nw (fs.ct c).mi + 1).toNat = (fs.ct c).mi + 1 := by
    rw [BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs.ct c).mi) (by exact r2) (wp_ev (a := wa') (by exact a2) (wp_ite (fun q => wp_pure ?_) fun q => ?_)))
  · refine none_ t7 (runs_iota_early hk6 (.inr (.inr ?_)))
    rw [a3, BitVec.lt_def, elen, emi] at q; exact q
  have hmi : (fs.ct c).mi + 1 ≤ as.length := by rw [a3, BitVec.lt_def, elen, emi] at q; omega
  clear q
  have hls1 := hls
  obtain ⟨n1, n2⟩ := hCt.len ty b s I fs ls t7.pre hls1
  refine wp_ev (a := nw ls) (by exact (t7.pre.vrow hhd.1 hhr rfl).2.1) (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact n1) (wp_ev (a := w) (by exact r1)
    (wp_ev (a := nw (fs.ct c).nlps) (by exact r3) (wp_ite (fun q => wp_pure ?_) fun q => ?_))))
  · exact none_ t7 (runs_iota_early hk6 (.inl fun e => q (by rw [e])))
  have hl : (fs.atoms.lvls ls).length = (fs.ct c).nlps := nw_inj n2 b2 (Decidable.byContradiction q)
  clear q
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs.ct c).arity) (by exact r4) (wp_ite (fun q => wp_pure ?_) fun q => ?_))
  · refine none_ t7 (runs_iota_early hk6 (.inr (.inl ?_)))
    rw [BitVec.lt_def, nw_toNat (by omega), emi] at q; exact q
  have har : ¬ (fs.ct c).arity < (fs.ct c).mi + 1 := by rw [BitVec.lt_def, nw_toNat (by omega), emi] at q; exact q
  clear q
  have hcond : ¬ ((fs.atoms.lvls ls).length ≠ (fs.ct c).nlps ∨ (fs.ct c).arity < (fs.ct c).mi + 1) := fun q => q.elim (fun q => q hl) har
  obtain ⟨m0, hm0⟩ : ∃ m0, as[(fs.ct c).mi]? = some m0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hm0v : VOK fs m0 := by
    have := args_ok t7.pre.wf hv.2; unfold argsD at this; rw [hvr] at this
    exact this m0 (List.mem_of_getElem? hm0)
  refine wp_ev (a := wa) (by exact a1) (wp_ev (a := I.V m0) (by
    show ld32 C s.mem ((wa + nw (fs.ct c).mi) <<< (2 : Nat)) = _
    rw [shl_add]; exact a4.rd _ _ (by rw [List.getElem?_map, hm0]; rfl)) (wp_retS ?_))
  refine wp_callC (N := N) hc1 (fun hlt => h2 ty b s.dec I fs c m0 hlt t7.pre.dec hc hk6 hm0v) ?_
  rintro x s2 hc2 ⟨major, fs2, I2, ty2, ⟨u1, u2, rfl⟩, u3⟩
  have u3 : EStep L T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 := u3
  have st2 := t7.trans u3
  have ct2 : fs2.ct = fs.ct := st2.le.ct
  -- the head of the major
  obtain ⟨mh, -, hh, hmh, -, -⟩ := st2.pre.headArgs u2
  have hrm : fs2.vals[mh]? = some (fs2.vals[mh]'hmh.2) := Array.getElem?_eq_getElem hmh.2
  generalize fs2.vals[mh]'hmh.2 = rm at hrm
  obtain ⟨tm, rngm⟩ := st2.pre.vtag hmh.1 hrm
  have hD : rowD fs2 (NM.L2.headArgs2 fs2 major).1 = rm := by rw [hh]; exact NM.L2.rowD_of hrm
  have norule : ∀ {s' : St σ}, s'.mem = s2.mem → s'.ffi = s2.ffi → NM.L2.iotaRule fs2 (fs.ct c) major = none →
      OptRes L T nn ty b s I fs (fun i => (Sb i.1).iota (whnfCore2 ops (Sx i.1) i.2 true) (whnf2 ops (Sx i.1) i.2) c ls as >>= fun o => match o with
        | none => pure none
        | some p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) 0 s' := fun {s'} e1 e2 q =>
    none_ (s' := s') (fs' := fs2) (I' := I2) (ty' := ty2) ⟨by rw [e2]; exact st2.sf, st2.ext, st2.nodes, st2.grow, st2.le, st2.gh, st2.pre.at e1 e2, by rw [e1]; exact st2.keep⟩
      (runs_iota_go hk6 hcond hm0 u1 (runs_rule_none q))
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => head_of_wp st2.pre.dec u2) ?_)
  rintro x s3 hc3 ⟨rfl, rfl⟩
  have hp2 := st2.pre.dec
  rw [hh]
  refine wp_ev (a := tagW rm) (by exact tm) (wp_ite (fun q => wp_pure (norule rfl rfl ?_)) fun q => ?_)
  · unfold NM.L2.iotaRule; rw [hD]
    cases rm with
    | const c' ls' => exact absurd rfl q
    | _ => rfl
  obtain ⟨cj, lsj, rfl⟩ := tagW_const rngm (Decidable.byContradiction q)
  clear q
  have hcj : cj < 2 ^ 27 := rngm.1
  obtain ⟨wj, k1, k2, k3, -⟩ := hCt.row ty2 b s2.dec I2 fs2 cj hp2 hcj
  refine wp_ev (a := nw cj) (by exact (hp2.vrow hmh.1 hrm rfl).1) (wp_ev (a := wj) (by exact k1) (wp_ev (a := nw (fs2.ct cj).kind) (by exact k2)
    (wp_ite (fun q => wp_pure (norule rfl rfl ?_)) fun q => ?_)))
  · have hne : (fs2.ct cj).kind ≠ 5 := fun e => q (by rw [e]; rfl)
    unfold NM.L2.iotaRule; rw [hD]; dsimp only
    cases (fs.ct c).rules.find? (fun re => re.ctor == cj) with
    | none => rfl
    | some re => exact ite_eq_right fun z => hne z.1
  have hk5 : (fs2.ct cj).kind = 5 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  clear q
  obtain ⟨⟨w2, r1', -, -, -, r5', r6', -⟩, -, hrules2⟩ := hrow ty2 b s2.dec I2 fs2 hp2 ct2
  refine wp_ev (a := w2) (by exact r1') (wp_ev (a := rl) (by exact r5') (wp_ev (a := w2) (by exact r1') (wp_ev (a := nw (fs.ct c).rules.length) (by exact r6')
    (wp_popS (wp_seqS (wp_popS (wp_seqS ?_)))))))
  refine find_wp (I := I2) (nn := nn) (rs := (fs.ct c).rules) (r0 := rl) (cj := cj) hcj b5 rfl (fun j re hj => (hrules2 j re hj).1)
    (fun _ _ _ => rfl) (fun _ => rfl) ?_ ?_
  · intro hf q0 s4 e1 e2 _
    refine wp_ite (fun _ => wp_pure (norule e1 e2 ?_)) fun q => absurd rfl q
    unfold NM.L2.iotaRule; rw [hD]; dsimp only; rw [hf]
  intro j re hf hj s4 e1 e2 hc4
  have hc4 : s4.clock ≤ N := Nat.le_trans hc4 (Nat.le_trans (Nat.sub_le _ _) hc2)
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
  have hp4 : EPre L T nn ty2 b s4 I2 fs2 := st2.pre.at e1 e2
  have st4 : EStep L T nn ty b s.mem s.ffi I fs ty2 s4 I2 fs2 :=
    ⟨by rw [e2]; exact st2.sf, st2.ext, st2.nodes, st2.grow, st2.le, st2.gh, hp4, by rw [e1]; exact st2.keep⟩
  have hreA : ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs2.ct →
      RuleRow C s'.mem I' nn (rl + BitVec.ofNat 64 j) re ∧ (re.fire ≠ 0 → re.lvls < fs'.atoms.nls) := fun ty' b' s' I' fs' z1 z2 =>
    (hrow ty' b' s' I' fs' z1 (z2.trans ct2)).2.2 j re hj
  obtain ⟨hre4, -⟩ := hreA ty2 b s4 I2 fs2 hp4 rfl
  generalize hr' : rl + BitVec.ofNat 64 j = r' at hreA hre4
  obtain ⟨pj, d1, d2, hrowj⟩ := hCr ty2 b s4 I2 fs2 cj hp4 hcj hk5
  obtain ⟨⟨wj4, i1, i2, -, -⟩, -⟩ := hrowj ty2 b s4 I2 fs2 hp4 rfl
  refine wp_ev (a := I2.N re.body) (by exact hre4.body) (wp_ite (fun _ => wp_throw (hX _ _)) fun _ => wp_ev (a := wj4) (by exact i1) (wp_ev (a := nw (fs2.ct cj).cnp) (by exact i2)
    (wp_ev (a := nw re.nfields) (by exact hre4.nf) (wp_popS (wp_seqS (wp_callC (N := N) hc4 (fun _ => nargs_of_wp hp4.dec u2) ?_))))))
  rintro x s5 hc5 ⟨rfl, rfl, hal⟩
  have hma : (NM.L2.headArgs2 fs2 major).2 = argsD fs2 major := by rw [hh]
  have esum : (nw (fs2.ct cj).cnp + nw re.nfields).toNat = (fs2.ct cj).cnp + re.nfields := by
    have := hre4.nfLt
    rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega)]; omega
  have eal : (BitVec.ofNat 64 (argsD fs2 major).length).toNat = (argsD fs2 major).length := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ite (fun q => wp_pure (norule e1 e2 ?_)) fun q => wp_pure ?_
  · have hne : (argsD fs2 major).length ≠ (fs2.ct cj).cnp + re.nfields := fun e => q (BitVec.eq_of_toNat_eq (by rw [eal, esum]; exact e))
    unfold NM.L2.iotaRule; rw [hD]; dsimp only; rw [hf]
    exact ite_eq_right fun z => hne (by rw [← hma]; exact z.2)
  have hlen : (argsD fs2 major).length = (fs2.ct cj).cnp + re.nfields := by
    have q := congrArg BitVec.toNat (Decidable.byContradiction q); rw [eal, esum] at q; exact q
  clear q
  have hrule : NM.L2.iotaRule fs2 (fs.ct c) major = some (cj, lsj, argsD fs2 major, re) := by
    unfold NM.L2.iotaRule; rw [hD]; dsimp only; rw [hf]; dsimp only
    rw [ite_eq_left ⟨hk5, by rw [hma]; exact hlen⟩, hma]
  -- the instance
  have hp5 := hp4.dec
  have V2 : ∀ x, x < fs.vals.size → I2.V x = I.V x := st2.ext.V
  have hls2 : ls < fs2.atoms.nls := Nat.lt_of_lt_of_le hls st2.le.atoms.nls
  have hhr2 : fs2.vals[hd]? = some (.const c ls) := st2.le.vals _ _ hhr
  obtain ⟨⟨w5, y1, -, -, -, -, -, y2, -⟩, hip5, -⟩ := hrow ty2 b s4.dec I2 fs2 hp5 ct2
  have hls5 := (hp5.vrow hhd.1 hhr2 rfl).2.1
  rw [V2 hd hhd.2] at hls5
  refine wp_ev (a := w5) (by exact y1) (wp_ev (a := nw p) (by exact y2) (wp_ev (a := nw ls) (by exact hls5) ?_))
  refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hc4) (fun _ => inst_eng hio hV hIn hp5.dec hls2 (hip5 ls hls2 (by rw [st2.le.atoms.lvls ls hls]; exact hl.symm))) ?_
  rintro x s6 hc6 ⟨i, fs6, I6, ty6, ⟨rfl, rfl, z1, z2, a', z3, z4⟩, z5⟩
  have z5 : EStep L T nn ty2 b s4.mem s4.ffi I6 fs2 ty6 s6 I6 fs6 := z5
  have st6 := st4.trans z5
  have ct6 : fs6.ct = fs2.ct := z5.le.ct
  obtain ⟨hre6, hrl6⟩ := hreA ty6 b s6 I6 fs6 z5.pre ct6
  refine wp_ev (a := b) (by exact z5.pre.ss.1) (wp_ev (a := nw re.fire) (by exact hre6.fire) (wp_popS (wp_seqS ?_)))
  refine (iota_cmp_wp (re := re) (r := r') (cj := cj) (nf := nw re.nfields) (cnp := nw (fs2.ct cj).cnp) (body := I6.N re.body)
    (R := [I6.V mh, I6.V major, wa' >>> (16 : Nat), nw (fs.ct c).mi, nw c, I.V hd, I.V v]) hops hV hPar hLl hlp hCr hc6 z5.pre z2 hcj (by rw [ct6]; exact hk5) hre6 hrl6).imp ?_ fun _ _ _ x => x
  rintro (vs | vs | vs | x) s7 hq
  rotate_left
  · exact hq.elim
  · exact hq.elim
  · exact hq.elim
  obtain ⟨cm, a7, ty7, rfl, hc7, x1, x2, x3, x4⟩ := hq
  have st7 := st6.trans x4
  generalize hfs7 : ({ fs6 with atoms := a7 } : NM.L2.State) = fs7 at x4 st7
  have at7 : fs7.atoms = a7 := by rw [← hfs7]
  have ct7 : fs7.ct = fs.ct := st7.le.ct
  have ct72 : fs7.ct = fs2.ct := ct7.trans ct2.symm
  have st27 := z5.trans x4
  have vj7 : VOK fs7 major := ⟨u2.1, Nat.lt_of_lt_of_le u2.2 st27.grow.vals⟩
  have hrule7 : NM.L2.iotaRule fs7 (fs7.ct c) major = some (cj, lsj, argsD fs2 major, re) := by
    have e1 : NM.L2.headArgs2 fs7 major = NM.L2.headArgs2 fs2 major := (headArgs_le st27.le u2).1
    rw [← hrule]
    unfold NM.L2.iotaRule
    rw [e1, ct72, ← ct2, NM.L2.rowD_le st27.le (by rw [hh]; exact hmh.2)]
  have eV : I6.V v = I.V v := st7.ext.V v hv.2
  have eH : I6.V hd = I.V hd := st7.ext.V hd hhd.2
  show wp (iotaRest C [nw cm, b, nw i, nw re.nfields, nw (fs2.ct cj).cnp, I6.N re.body, r', nw cj, I6.V mh, I6.V major, wa' >>> (16 : Nat), nw (fs.ct c).mi, nw c, I.V hd, I.V v]) _ _ _
  rw [a3, ← eV, ← eH, ← ct72, ← ct7]
  refine (iota_rest_wp (Sx := Sx) (O := O) (Ce := Ce) (IP := IP) (rl := rl) (p := p) (pj := pj) (rlx := 0) (margs := argsD fs2 major) hctx hops hV hE hW h3 h4 hc7 x4.pre ⟨hv.1, Nat.lt_of_lt_of_le hv.2 st7.grow.vals⟩ (st7.le.vals _ _ hvr) (st7.le.vals _ _ hhr)
    (by rw [ct7]; exact hk6) (by rw [ct7]; exact hmi) vj7 hrule7 (by rw [ct7]; exact b1) (by rw [ct7]; exact b4) (by rw [ct72]; exact d1) (by rw [ct72]; exact d2)
    (fun ty' b' s' I' fs' z1 z2 => by rw [ct7]; exact hrow ty' b' s' I' fs' z1 (z2.trans ct7))
    (fun ty' b' s' I' fs' z1 z2 => by rw [ct72]; exact hrowj ty' b' s' I' fs' z1 (z2.trans ct72))
    (fun ty' b' s' I' fs' z1 z2 => (hreA ty' b' s' I' fs' z1 (z2.trans ct72)).1) (by rw [at7]; exact Nat.lt_of_lt_of_le z2 (by have := x4.le.atoms.nin; rw [at7] at this; exact this)) z1 (by rw [at7]; exact x2) x3).imp ?_ fun _ _ _ x => x
  rintro (vs | vs | vs | x) s8 hq
  · exact hq.elim
  · exact hq.elim
  · exact hq.elim
  obtain ⟨o, fs8, I8, ty8, ⟨⟨c3, fsa, ok, fsb, qq, fsc, m1, m2, m3, m4⟩, m5, m6⟩, m7⟩ := hq
  refine ⟨o, fs8, I8, ty8, ⟨?_, m5, m6⟩, st7.trans m7⟩
  have ec : fs7.ct c = fs.ct c := by rw [ct7]
  have ecj : fs7.ct cj = fs2.ct cj := by rw [ct72]
  rw [ec, ecj] at m1 m3
  rw [ec] at m2
  refine (runs_iota_tail (Sx := Sx) (runs_iota_go hk6 hcond hm0 u1 (runs_rule_some (O := O) (Ce := Ce) hrule z3 (cmpl := cm) (a2 := a7) ?_ (c3 := c3) (ok := ok) (o := qq) ?_ m2 m3)) m4).eq fun i => by rw [hSb]; rfl
  · rw [z4] at x1; exact x1
  · have : ({ fs2 with atoms := a7 } : NM.L2.State) = fs7 := by rw [← hfs7, z4]
    rw [this]; exact m1
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.head_of_wp
#print axioms ConPanqueque.Lift.Stores.nargs_of_wp
#print axioms ConPanqueque.Lift.Stores.iota_cmp_wp
#print axioms ConPanqueque.Lift.Stores.iota_rest_wp
#print axioms ConPanqueque.Lift.Stores.iota_wp
