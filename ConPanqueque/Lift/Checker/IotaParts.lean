import ConPanqueque.Lift.Checker.UnfoldKnot
import ConPanqueque.Lift.Checker.FrBuild

/-!
# the parts of `iota`

The level services, `fr_build` and `eval` in the engine's form; the search for the rule of a constructor; the copy of the arguments to the
scratch stack; the level list of a constructor's parameters at an instance.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW slot4_shift)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FCell AtomOps InstOps Atoms VRec NEnt K VOK rowD internF Sub CEnt RuleEnt)

variable {σ : Type}

/-! ### Two loops -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- `Copied`, and the words below are as they were. -/
structure CopiedL (C : Ctx) (m0 m : W → W) (d : W) (N : Nat) (out : List W) : Prop extends Copied C m0 m d N out where
  low : ∀ a : W, a.toNat % 4 = 0 → a.toNat < d.toNat → ld32 C m a = ld32 C m0 a

/-- **Words copied one by one**: the list `l` at `p` goes behind `out` at `d`. -/
theorem wp_copyK {s : St σ} {m0 : W → W} {p d d' nW : W} {out l : List W} {N : Nat} (hc : CopiedL C m0 s.mem d N out) (hl : ArgsAt C m0 p l)
    (hlo : ∀ x ∈ l, lo32 x = x) (hN : out.length + l.length ≤ N) (df : d.toNat + 4 * N < 2 ^ 64)
    (hd : ∀ j, j < N → C.dom (align8 (slot4 d j)) = true) (hap : p.toNat + 4 * l.length ≤ d.toNat)
    (hd' : d' = slot4 d out.length) (hn : nW.toNat = l.length)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → List W)
    (hcd : ∀ q s, cond (loc q) s = some (if q < nW then 1 else 0))
    (hb : ∀ q, body (loc q) = PM.ev (fun s => ld32 C s.mem (p + q <<< (2 : Nat))) fun v =>
      PM.upd (fun m => st32 C m (d' + q <<< (2 : Nat)) v) (PM.pure (.norm (loc (q + 1)))))
    {Q : SR → St σ → Prop} (hQ : ∀ s', s'.ffi = s.ffi → s'.clock ≤ s.clock → CopiedL C m0 s'.mem d N (out ++ l) → Q (.norm (loc nW)) s') :
    wp (PM.while cond body (loc 0)) Q X s := by
  have lf := hl.fits
  refine wp_while (fun vs s' => ∃ k, k ≤ l.length ∧ vs = loc (BitVec.ofNat 64 k) ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧ CopiedL C m0 s'.mem d N (out ++ l.take k)) ?_
    ⟨0, Nat.zero_le _, rfl, rfl, Nat.le_refl _, by rw [List.take_zero, List.append_nil]; exact hc⟩
  rintro vs s1 ⟨k, hk, rfl, hf, hck, hcm⟩
  have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have clt : (BitVec.ofNat 64 k < nW) ↔ k < l.length := by rw [BitVec.lt_def, ek, hn]
  refine ⟨_, hcd _ _, fun c => ?_, fun c => ?_⟩
  · have hk' : ¬ k < l.length := fun q => by rw [ite_eq_left (clt.mpr q)] at c; exact absurd c (by decide)
    obtain rfl : k = l.length := by omega
    have : BitVec.ofNat 64 l.length = nW := BitVec.eq_of_toNat_eq (by rw [ek, hn])
    rw [this]
    rw [List.take_length] at hcm
    exact hQ s1 hf hck hcm
  · have hk' : k < l.length := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (clt.mp e))
    obtain ⟨x, hx⟩ : ∃ x, l[k]? = some x := ⟨_, List.getElem?_eq_getElem hk'⟩
    have hol : (out ++ l.take k).length = out.length + k := by rw [List.length_append, List.length_take]; omega
    have r1 := hl.toNat (Nat.le_of_lt hk'); have al := hl.al
    have q8 := align8_toNat (slot4 p k)
    rw [hb, slot4_shift, slot4_shift, ek]
    have hrd : ld32 C s1.mem (slot4 p k) = some x := (hcm.low _ (by omega) (by omega)).trans (hl.rd k x hx)
    have ea : slot4 d' k = slot4 d (out ++ l.take k).length := by
      rw [hol, hd']; unfold slot4; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [ea]
    obtain ⟨m2, g1, g2, g3⟩ := snoc_at hcm.at_ (hlo x (List.mem_of_getElem? hx)) (by omega) (hd _ (by omega))
    have g4 : ∀ a : W, a.toNat % 4 = 0 → a.toNat < d.toNat → ld32 C m2 a = ld32 C s1.mem a := fun a a1 a2 => by
      have t := hcm.at_.toNat (Nat.le_refl _); have al := hcm.at_.al
      obtain ⟨m3, e1, -, e2, -⟩ := st32_frame (C := C) (m := s1.mem) x (a := slot4 d (out ++ l.take k).length) (by omega) (hd _ (by omega))
      obtain rfl : m2 = m3 := Option.some.inj (g1.symm.trans e1)
      exact e2 a a1 (ne_of_toNat (by omega))
    refine wp_ev (a := x) (by exact hrd) (wp_upd (m := m2) (by exact g1) (wp_pure ⟨k + 1, hk', ?_, hf, Nat.le_trans (Nat.sub_le _ _) hck, ?_⟩))
    · have : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ek, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
      rw [this]
    · have : out ++ l.take (k + 1) = out ++ l.take k ++ [x] := by
        rw [List.take_add_one, hx, List.append_assoc]; rfl
      rw [this]
      exact ⟨⟨g2, fun a ha => (g3 a (by omega)).trans (hcm.same a ha)⟩, fun a a1 a2 => (g4 a a1 a2).trans (hcm.low a a1 a2)⟩

/-- The words of a rule. -/
structure RuleRow (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (r : W) (re : RuleEnt) : Prop where
  ctor : ld32 C m (104152956928 + r <<< (5 : Nat)) = some (nw re.ctor)
  nf : ld32 C m (104152956928 + r <<< (5 : Nat) + 4) = some (nw re.nfields)
  body : ld32 C m (104152956928 + r <<< (5 : Nat) + 8) = some (I.N re.body)
  fire : ld32 C m (104152956928 + r <<< (5 : Nat) + 12) = some (nw re.fire)
  lvls : ld32 C m (104152956928 + r <<< (5 : Nat) + 16) = some (nw re.lvls)
  ctorLt : re.ctor < 2 ^ 27
  nfLt : re.nfields < 2 ^ 32
  bodyLt : re.body < nn
  fireLt : re.fire < 2 ^ 32
  pins : re.fire = 1 → ∃ off, ld32 C m (104152956928 + r <<< (5 : Nat) + 20) = some (nw off) ∧ ld32 C m (104152956928 + r <<< (5 : Nat) + 24) = some (nw re.pins.length) ∧
    off + re.pins.length < 2 ^ 28 ∧ ∀ (k : Nat) pn, re.pins[k]? = some pn → ld32 C m (103079215104 + nw (off + k) <<< (2 : Nat)) = some (I.N pn) ∧ pn < nn

/-- **The search for the rule of a constructor.** -/
theorem find_wp {s : St σ} {I : IdMap} {nn : Nat} {rs : List RuleEnt} {r0 e : W} {cj : Nat} (hc : cj < 2 ^ 27) (h0 : r0.toNat + rs.length < 2 ^ 32)
    (he : e = r0 + BitVec.ofNat 64 rs.length) (hr : ∀ j re, rs[j]? = some re → RuleRow C s.mem I nn (r0 + BitVec.ofNat 64 j) re) {R : List W}
    {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hcd : ∀ f q s, cond (f :: e :: q :: nw cj :: R) s = some (if q < e then 1 else 0))
    (hb : ∀ q, body (0 :: e :: q :: nw cj :: R) = PM.ev (fun s => ld32 C s.mem (104152956928 + q <<< (5 : Nat))) fun v =>
      (if v = nw cj then PM.pure (SR.brk (1 :: e :: q :: nw cj :: R)) else PM.pure (SR.norm (0 :: e :: q :: nw cj :: R))).seqS fun x =>
        PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))
    {Q : SR → St σ → Prop}
    (hno : rs.find? (fun re => re.ctor == cj) = none → ∀ q s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → Q (.norm (0 :: e :: q :: nw cj :: R)) s')
    (hyes : ∀ j re, rs.find? (fun re => re.ctor == cj) = some re → rs[j]? = some re → ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock →
      Q (.norm (1 :: e :: (r0 + BitVec.ofNat 64 j) :: nw cj :: R)) s') :
    wp (PM.while cond body (0 :: e :: r0 :: nw cj :: R)) Q X s := by
  have en : ∀ j, j ≤ rs.length → (r0 + BitVec.ofNat 64 j).toNat = r0.toNat + j := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine wp_while (fun vs s' => ∃ j, j ≤ rs.length ∧ vs = 0 :: e :: (r0 + BitVec.ofNat 64 j) :: nw cj :: R ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      s'.clock ≤ s.clock ∧ rs.find? (fun re => re.ctor == cj) = (rs.drop j).find? (fun re => re.ctor == cj)) ?_
    ⟨0, Nat.zero_le _, by rw [show r0 + BitVec.ofNat 64 0 = r0 from BitVec.add_zero r0], rfl, rfl, Nat.le_refl _, rfl⟩
  rintro vs s1 ⟨j, hj, rfl, hm, hf, hck, hfd⟩
  have clt : (r0 + BitVec.ofNat 64 j < e) ↔ j < rs.length := by rw [BitVec.lt_def, en j hj, he, en _ (Nat.le_refl _)]; omega
  refine ⟨_, hcd _ _ _, fun c => ?_, fun c => ?_⟩
  · have hj' : ¬ j < rs.length := fun q => by rw [ite_eq_left (clt.mpr q)] at c; exact absurd c (by decide)
    refine hno ?_ _ s1 hm hf hck
    rw [hfd, List.drop_eq_nil_of_le (by omega)]; rfl
  · have hj' : j < rs.length := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (clt.mp e))
    have hx : rs[j]? = some rs[j] := List.getElem?_eq_getElem hj'
    have hrow := hr j _ hx
    have hdr : rs.drop j = rs[j] :: rs.drop (j + 1) := List.drop_eq_getElem_cons hj'
    rw [hdr, List.find?_cons] at hfd
    rw [hb]
    refine wp_ev (a := nw rs[j].ctor) (by show ld32 C s1.mem _ = _; rw [hm]; exact hrow.ctor) (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure (wp_pure ?_)))
    · have ec : rs[j].ctor = cj := nw_inj (by have := hrow.ctorLt; omega) (by omega) q
      have : (rs[j].ctor == cj) = true := by rw [ec]; exact beq_self_eq_true _
      rw [this] at hfd
      exact hyes j _ hfd hx _ hm hf (Nat.le_trans (Nat.sub_le _ _) hck)
    · have ec : (rs[j].ctor == cj) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => q (by rw [h])
      rw [ec] at hfd
      refine ⟨j + 1, hj', ?_, hm, hf, Nat.le_trans (Nat.sub_le _ _) hck, hfd⟩
      have : r0 + BitVec.ofNat 64 j + 1 = r0 + BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, en j hj, en _ hj', show (1 : W).toNat = 1 from rfl]; omega
      show 0 :: e :: (r0 + BitVec.ofNat 64 j + 1) :: nw cj :: R = _
      rw [this]
end

/-! ### The services for the engine -/

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem EPre.at (h : EPre L T nn ty b s I fs) {s' : St σ} (hm : s'.mem = s.mem) (hf : s'.ffi = s.ffi) : EPre L T nn ty b s' I fs := by
  obtain ⟨⟨cells, h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨cells, ⟨by rw [hm, hf]; exact h1.evm, h1.evc, h1.top, h1.wf, h1.cok⟩, by rw [hm]; exact h2⟩, by rw [hm]; exact h3, by rw [hm, hf]; exact h4⟩

/-- **A step of the level store.** -/
theorem EPre.atoms (hV : EnvN L) (h : EPre L T nn ty b s I fs) {s' : St σ} {a' : Atoms} (e1 : SameF s.ffi s'.ffi) (hx : fs.atoms.Ext a')
    (hr : L.Rep s'.mem a') (hg : s'.mem GSS = b) (hk : Keep C b s.mem s'.mem)
    (ho : ∀ a, ¬ L.A a → ¬ AreaT a → a ≠ GSS → s'.mem a = s.mem a) :
    ∃ ty', EStep L T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' } := by
  obtain ⟨⟨cells, hq, hT⟩, hCo, hJ⟩ := h
  obtain ⟨g1, g2⟩ := hq.evm.lvlStep e1 hr hg hk ho
  obtain ⟨l1, l2⟩ := hq.wf.setAtoms hx
  obtain ⟨v, fs', I', ty', ⟨rfl, rfl⟩, q⟩ : ERes L T nn ty b s.mem s.ffi I fs (fun (_ : Nat) fs' I' => fs' = { fs with atoms := a' } ∧ I' = I) s' :=
    Res.eng hV hCo hJ hq.evc hq.top hq.evm.far hT ⟨e1, 0, { fs with atoms := a' }, I, ⟨rfl, rfl⟩, IdExt.refl _ _, rfl, Grow.of_eq rfl rfl, g1, g2⟩
      (by rintro v fs' I' ⟨rfl, -⟩; exact ⟨l1, l2, hq.cok.mono hq.wf l1 rfl, rfl⟩)
  exact ⟨ty', q⟩

/-- A step of the level store that writes only there. -/
theorem EPre.atoms' (hV : EnvN L) (h : EPre L T nn ty b s I fs) {s' : St σ} {a' : Atoms} (e1 : SameF s.ffi s'.ffi) (hx : fs.atoms.Ext a')
    (hr : L.Rep s'.mem a') (ho : ∀ a, ¬ L.A a → s'.mem a = s.mem a) :
    ∃ ty', EStep L T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' } := by
  have hG : ¬ L.A GSS := fun q => L.sep _ q (by simp)
  have hAT : ∀ q, AreaT q → ¬ L.A q := fun q hq c => L.sep _ c (by simp [hq])
  obtain ⟨cells, hq, -⟩ := h.far
  exact h.atoms hV e1 hx hr ((ho _ hG).trans hq.evm.ss) (Keep.of_out (by have := hq.top.hi; have hs2 : SSE = 148176367616 := rfl; omega) fun a ha => ho a (hAT a ha))
    fun a a1 _ _ => ho a a1

theorem linst_eng (hops : ops.OK) (hV : EnvN L) (h : EPre L T nn ty b s I fs) {l i : Nat} (hl : l < fs.atoms.nl) (hi : i < fs.atoms.nin) :
    wp (Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [nw l, nw i]) (fun x s' => ∃ l' a' ty', ops.linst fs.atoms l i = .ok (l', a') ∧ x = nw l' ∧
      l' < 2 ^ 32 ∧ fs.atoms.Ext a' ∧ l' < a'.nl ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  obtain ⟨cells, hq, -⟩ := h.far
  refine (L.linst s fs.atoms l i b hq.evm.lvl hl hi hq.evm.hint hq.top hq.evm.ss).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, l', a', e2, e3, e4, e5, e6, e7, e8⟩
  obtain ⟨x1, x2, -⟩ := hops.linst _ _ _ _ _ hl hi e2
  obtain ⟨ty', q⟩ := h.atoms hV e1 x1 e5 e6 e7 e8
  exact ⟨l', a', ty', e2, e3, e4, x1, x2, q⟩

theorem lsinst_eng (hops : ops.OK) (hV : EnvN L) (h : EPre L T nn ty b s I fs) {l i : Nat} (hl : l < fs.atoms.nls) (hi : i < fs.atoms.nin) :
    wp (Fd C Nm.prog (nm [108, 115, 105, 110, 115, 116]) [nw l, nw i]) (fun x s' => ∃ l' a' ty', ops.lsinst fs.atoms l i = .ok (l', a') ∧ x = nw l' ∧
      l' < 2 ^ 32 ∧ fs.atoms.Ext a' ∧ l' < a'.nls ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  obtain ⟨cells, hq, -⟩ := h.far
  refine (L.lsinst s fs.atoms l i b hq.evm.lvl hl hi hq.evm.hint hq.top hq.evm.ss).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, l', a', e2, e3, e4, e5, e6, e7, e8⟩
  obtain ⟨x1, x2, -⟩ := hops.lsinst _ _ _ _ _ hl hi e2
  obtain ⟨ty', q⟩ := h.atoms hV e1 x1 e5 e6 e7 e8
  exact ⟨l', a', ty', e2, e3, e4, x1, x2, q⟩

/-- **`eval`**, either copy, for the engine. -/
theorem evals_eng {wr : Bool} (hops : ops.OK) (hV : EnvN L) (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {n f : Nat} {fr : FRec} (hn : n < nn) (hf : fs.frames[f]? = some fr) :
    wp (lEval C wr (I.N n) (I.F f)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => (Evals ops wr n f fs v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  refine (hE wr cells ty _ s I fs b n f fr (Nat.lt_succ_self _) hp hn hf).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨⟨K, q1⟩, -⟩
    obtain ⟨c1, c2, c3, -, -, -, c7⟩ := NM.L2.eval_sim hops hp.wf hp.cok hf (q1 K (Nat.le_refl _))
    exact ⟨c1, c2, c3, c7.t⟩
  · rintro v fs' I' ⟨q1, q2⟩
    obtain ⟨-, -, -, c4, c5, -⟩ := q1.facts hops hp.wf hp.cok hf
    exact ⟨⟨q1, c4, c5⟩, q2⟩

/-- **`eval`** (the copy that writes no origin) for the engine. -/
theorem eval_eng (hops : ops.OK) (hV : EnvN L) (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {n f : Nat} {fr : FRec} (hn : n < nn) (hf : fs.frames[f]? = some fr) :
    wp (Nm.l_eval C (I.N n) (I.F f)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => (Evals ops false n f fs v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') X s :=
  evals_eng (wr := false) hops hV hE h hn hf

/-- **`fr_build`** for the engine. -/
theorem fr_build_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {i n : Nat} (hi : i < fs.atoms.nin) (hi32 : i < 2 ^ 32) (hn : n < nn) {vp : W} {P : List Nat}
    (hPv : ∀ x ∈ P, VOK fs x) (hPa : ArgsAt C s.mem vp (P.map I.V))
    (hPo : (6442450944 ≤ vp.toNat ∧ vp.toNat + 4 * P.length ≤ 2 ^ 34) ∨ (SSBn ≤ vp.toNat ∧ vp.toNat + 4 * P.length ≤ 148176371712)) :
    wp (Nm.l_fr_build C (nw i) vp (BitVec.ofNat 64 P.length) (I.N n)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun f fs' I' => (NM.L2.frBuild n i P fs = .ok (f, fs') ∧ ∃ fr, fs'.frames[f]? = some fr) ∧ x = I'.F f) s') X s := by
  obtain ⟨⟨cells, hq, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hq.evm.mach
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (hq.evm.nod.sz ▸ hn)⟩
  have hff : NM.L2.frBuild n i P fs = internF ⟨if e.lp then i else 0, NM.L2.trimGoI e.mask 0 P.reverse⟩ fs := by
    unfold NM.L2.frBuild; simp only [he]
  refine (fr_build_wp hV.reg hV.far hq.evc.hX hM hq.evm.far hT hq.evm.frc hq.evm.hint hq.evm.nod hi32 he (fun x hx => ⟨(hPv x hx).2, Nat.pos_iff_ne_zero.mp (hPv x hx).1⟩)
    hPa hPo).imp ?_ fun _ _ _ x => x
  intro x s' hg
  have hr := hq.evm.internGot hV.sep hq.top (fun r q => ⟨_, hff ▸ q⟩) hg
  have facts : ∀ f fs', NM.L2.frBuild n i P fs = .ok (f, fs') → fs.Le fs' ∧ fs'.WF ∧ fs'.COK ∧ fs'.c.t = fs.c.t ∧ ∃ fr, fs'.frames[f]? = some fr := fun f fs' q => by
    rw [hff] at q
    have hin : (if e.lp = true then i else 0) < fs.atoms.nin := by split; exact hi; exact hq.wf.atoms.nin
    obtain ⟨l1, l2, l3, -⟩ := NM.L2.internF_spec hq.wf hin (fun x hx => by
      rcases NM.L2.trimGoI_mem hx with rfl | hx
      · exact NM.L2.lt_of_get hq.wf.v0
      · exact (hPv x (List.mem_reverse.mp hx)).2) (NM.L2.trimGoI_noTrail _ _ _) q
    have n3 := NM.L2.internF_c q
    exact ⟨l1, l2, hq.cok.mono hq.wf l1 n3, by rw [n3], _, l3⟩
  refine (ResG.eng hCo hJ hq.evc hq.top hr ?_).imp ?_
  · rintro f fs' I' ⟨q, -⟩
    obtain ⟨c1, c2, c3, c4, -⟩ := facts f fs' q
    exact ⟨c1, c2, c3, c4⟩
  · rintro f fs' I' ⟨q, q2⟩
    exact ⟨⟨q, (facts f fs' q).2.2.2.2⟩, q2⟩
end

/-! ### The levels of a constructor's parameters at an instance -/

/-- The levels of the parameters `ps` at the instance `i`, one after the other. -/
noncomputable def lparGo (ops : AtomOps) (i : Nat) : List ConLeche.Name → Atoms → List Nat → Except NM.L2.Err (List Nat × Atoms)
  | [], a, acc => .ok (acc, a)
  | p :: ps, a, acc => match ops.linst (putLvl a (.param p)).2 (putLvl a (.param p)).1 i with
    | .ok (x, a2) => lparGo ops i ps a2 (acc ++ [x])
    | .error e => .error e

/-- **The service `lparams`** of `iota`. -/
noncomputable def lparOps (ops : AtomOps) (a : Atoms) (ps : List ConLeche.Name) (i : Nat) : Except NM.L2.Err (Nat × Atoms) :=
  match lparGo ops i ps a [] with
  | .ok (xs, a1) => .ok (putLvls a1 (xs.map a1.lvl))
  | .error e => .error e

/-- The words of a list of level parameters. -/
def LpRow (C : Ctx) (m : W → W) (a : Atoms) (p : Nat) (ps : List ConLeche.Name) : Prop :=
  ∃ off, ld32 C m (91268055040 + nw p <<< (4 : Nat)) = some off ∧ ld32 C m (91268055040 + nw p <<< (4 : Nat) + 4) = some (nw ps.length) ∧
    ps.length < 2 ^ 28 ∧ ∀ k q, ps[k]? = some q → ∃ y, y < 2 ^ 28 ∧ a.name y = q ∧ ld32 C m (92341796864 + (off + nw k) <<< (2 : Nat)) = some (nw y)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- `lv_mk` at a level parameter. -/
def ParAt (L : LvlSvc σ C ops X) : Prop :=
  ∀ (s : St σ) (a : Atoms) (y : Nat), L.Rep s.mem a → y < 2 ^ 28 → DropOk s.ffi relName →
    wp (Nm.l_lv_mk C 4 (nw y) 0) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ j a', putLvl a (.param (a.name y)) = (j, a') ∧ x = nw j ∧ a.Ext a' ∧ j < a'.nl ∧
      L.Rep s'.mem a' ∧ ∀ q, ¬ L.A q → s'.mem q = s.mem q) X s

/-- `ll_mk` at a list of levels on the scratch stack. -/
def LlAt (L : LvlSvc σ C ops X) : Prop :=
  ∀ (s : St σ) (a : Atoms) (p : W) (xs : List Nat), L.Rep s.mem a → DropOk s.ffi relName → ArgsAt C s.mem p (xs.map nw) → (∀ x ∈ xs, x < a.nl ∧ x < 2 ^ 32) →
    xs.length < 2 ^ 28 → SSBn ≤ p.toNat → p.toNat + 4 * xs.length ≤ 148176371712 →
    wp (Nm.l_ll_mk C p (nw xs.length) 0) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ j a', putLvls a (xs.map a.lvl) = (j, a') ∧ x = nw j ∧ j < 2 ^ 32 ∧ a.Ext a' ∧
      j < a'.nls ∧ L.Rep s'.mem a' ∧ ∀ q, ¬ L.A q → s'.mem q = s.mem q) X s

variable {b1 b2 : W} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh}

/-- **A write to the scratch stack** above the caller's part, and its top moved. -/
theorem EMid.scr (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) {m' : W → W} (ho : ∀ a, ¬ AreaT a → a ≠ GSS → m' a = s1.mem a)
    (hg : m' GSS = b2) (hb : TopOK b2) (hu : b.toNat ≤ b2.toNat) (hk : Keep C b s1.mem m') :
    EMid L T nn ty b b2 m φ I fs ty1 { s1 with mem := m' } I1 fs1 :=
  ⟨h.sf, h.ext, h.nodes, h.grow, h.le, h.gh, h.pre.scr hV ho hg hb, fun a a1 a2 a3 => (hk a a1 a2 a3).trans (h.keep a a1 a2 a3), hu⟩

theorem EMid.at (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) {s' : St σ} (hm : s'.mem = s1.mem) (hf : s'.ffi = s1.ffi) :
    EMid L T nn ty b b1 m φ I fs ty1 s' I1 fs1 :=
  ⟨by rw [hf]; exact h.sf, h.ext, h.nodes, h.grow, h.le, h.gh, h.pre.at hm hf, by rw [hm]; exact h.keep, h.up⟩

/-- Room on the scratch stack. -/
theorem EMid.room (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) (hb : TopOK b2) (hu : b.toNat ≤ b2.toNat) :
    st64 C s1.mem GSS b2 = some (upd1 s1.mem GSS b2) ∧ EMid L T nn ty b b2 m φ I fs ty1 { s1 with mem := upd1 s1.mem GSS b2 } I1 fs1 := by
  have e1 := GSS_nat
  refine ⟨by rw [st64_upd1, ite_eq_left h.pre.ss.2], h.scr hV (fun a _ a2 => upd1_ne _ _ a2) (upd1_self _ _ _) hb hu fun a a1 a2 _ => ?_⟩
  have q := align8_toNat a
  exact ld32_congr a2 (upd1_ne _ _ (ne_of_toNat (by unfold SSBn at a1; omega)))

/-- A list between the caller's part and the top survives a call. -/
theorem argsAt_keep {m m' : W → W} {p b1 : W} {l : List W} (h : ArgsAt C m p l) (hk : Keep C b1 m m') (h1 : SSBn ≤ p.toNat)
    (h2 : p.toNat + 4 * l.length ≤ b1.toNat) : ArgsAt C m' p l :=
  h.congr fun a a1 a2 a3 => hk a (by omega) a1 (by have := h.al; omega)

/-- One word more on the scratch stack below its top. -/
theorem EMid.put (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) {l : List W} (hl : ArgsAt C s1.mem b l) (hb : TopOK b)
    (hr : b.toNat + 4 * l.length + 4 ≤ b1.toNat) {x : W} (hx : lo32 x = x) :
    ∃ m', st32 C s1.mem (slot4 b l.length) x = some m' ∧ ArgsAt C m' b (l ++ [x]) ∧ EMid L T nn ty b b1 m φ I fs ty1 { s1 with mem := m' } I1 fs1 := by
  have e1 := GSS_nat
  have ht := h.pre.top.hi; have l1 := hb.lo; have al := hb.al
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hs := hl.toNat (Nat.le_refl _)
  have q8 := align8_toNat (slot4 b l.length)
  have hin : AreaT (align8 (slot4 b l.length)) := by
    have := h.pre.top.al
    have hs2 : SSE = 148176367616 := rfl
    unfold AreaT SSBn at *; omega
  obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := s1.mem) x (a := slot4 b l.length) (by omega) (hp.evc.dom _ (by omega) (by simp [hin]))
  refine ⟨m1, r0, ⟨al, by rw [List.length_append, List.length_singleton]; unfold SSE at ht; omega, fun j w hj => ?_⟩,
    h.scr hV (fun a a1 _ => r3 a fun e => a1 (e ▸ hin)) ?_ h.pre.top h.up fun a a1 a2 a3 => r2 a a2 (ne_of_toNat (by omega))⟩
  · by_cases q : j < l.length
    · rw [List.getElem?_append_left q] at hj
      have := hl.toNat (Nat.le_of_lt q)
      rw [r2 _ (by omega) (ne_of_toNat (by omega))]; exact hl.rd j w hj
    · have hj' := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_append, List.length_singleton] at hj'
      obtain rfl : j = l.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      rw [r1, hx]; exact hj
  · rw [r3 GSS (ne_of_toNat (by unfold AreaT SSBn at hin; omega))]; exact hp.evm.ss

theorem Ext_trans {a b c : Atoms} (h : a.Ext b) (h' : b.Ext c) : a.Ext c :=
  ⟨Nat.le_trans h.nl h'.nl, fun i hi => (h'.lvl i (Nat.lt_of_lt_of_le hi h.nl)).trans (h.lvl i hi), Nat.le_trans h.nls h'.nls,
    fun i hi => (h'.lvls i (Nat.lt_of_lt_of_le hi h.nls)).trans (h.lvls i hi), Nat.le_trans h.nin h'.nin,
    fun i hi => (h'.inst i (Nat.lt_of_lt_of_le hi h.nin)).trans (h.inst i hi), h'.name.trans h.name, fun k x q => ⟨(h'.lit k x (h.lit k x q).1).1, (h'.lit k x (h.lit k x q).1).2.trans (h.lit k x q).2⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The loop over a constructor's level parameters.** -/
theorem lpar_wp (hops : ops.OK) (hV : EnvN L) (hPar : ParAt L) {N : Nat} {p i : Nat} {ps : List ConLeche.Name} {a0 : Atoms} {n c0 : W} {R : List W}
    (hP : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs' : NM.L2.State), EPre L T nn ty b s I fs' → fs'.ct = fs1.ct → fs'.atoms.name = a0.name → LpRow C s.mem fs'.atoms p ps)
    (hN : s1.clock ≤ N) (hb : TopOK b) (hr : b.toNat + 4 * ps.length ≤ b1.toNat) (hi : i < a0.nin) (ha : fs1.atoms = a0) (hn : n = nw ps.length) (hlen : ps.length < 2 ^ 28)
    (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hcd : ∀ q s, cond (q :: n :: nw p :: c0 :: b :: nw i :: R) s = some (if q < n then 1 else 0))
    (hbd : ∀ q, body (q :: n :: nw p :: c0 :: b :: nw i :: R) = PM.ev (fun s => ld32 C s.mem (91268055040 + nw p <<< (4 : Nat))) fun y =>
      PM.ev (fun s => ld32 C s.mem (92341796864 + (y + q) <<< (2 : Nat))) fun y => (Nm.l_lv_mk C 4 y 0).call (fun w => PM.popS List.tail
        ((Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [w, nw i]).call (fun w2 => PM.upd (fun m => st32 C m (b + q <<< (2 : Nat)) w2)
          (PM.pure (SR.norm (w :: (q + 1) :: n :: nw p :: c0 :: b :: nw i :: R)))) PM.throw)) PM.throw)
    {Q : SR → St σ → Prop}
    (hQ : ∀ s' xs a' ty', lparGo ops i ps a0 [] = .ok (xs, a') → xs.length = ps.length → (∀ x ∈ xs, x < a'.nl ∧ x < 2 ^ 32) → s'.clock ≤ N → a0.Ext a' →
      ArgsAt C s'.mem b (xs.map nw) → EMid L T nn ty b b1 m φ I fs ty' s' I1 { fs1 with atoms := a' } → Q (.norm (n :: n :: nw p :: c0 :: b :: nw i :: R)) s') :
    wp (PM.while cond body (0 :: n :: nw p :: c0 :: b :: nw i :: R)) Q X s1 := by
  have hbl := hb.lo; have hba := hb.al; have hbh := hb.hi
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have en : n.toNat = ps.length := by rw [hn, nw_toNat (by omega)]
  refine wp_while (fun vs s' => ∃ k xs ak ty', k ≤ ps.length ∧ vs = nw k :: n :: nw p :: c0 :: b :: nw i :: R ∧ lparGo ops i ps a0 [] = lparGo ops i (ps.drop k) ak xs ∧
      xs.length = k ∧ (∀ x ∈ xs, x < ak.nl ∧ x < 2 ^ 32) ∧ s'.clock ≤ N ∧ a0.Ext ak ∧ ArgsAt C s'.mem b (xs.map nw) ∧
      EMid L T nn ty b b1 m φ I fs ty' s' I1 { fs1 with atoms := ak }) ?_
    ⟨0, [], a0, ty1, Nat.zero_le _, rfl, rfl, rfl, (fun _ hx => nomatch hx), hN, .refl _, ⟨hba, by show _ + 4 * 0 < _; omega, fun _ _ hx => nomatch hx⟩,
      by rw [← ha]; exact h⟩
  rintro vs s2 ⟨k, xs, ak, ty2, hk, rfl, hgo, hxl, hxs, hck, hx0, hat, hmid⟩
  have ek : (nw k).toNat = k := nw_toNat (by omega)
  have clt : (nw k < n) ↔ k < ps.length := by rw [BitVec.lt_def, ek, en]
  refine ⟨_, hcd _ _, fun c => ?_, fun c => ?_⟩
  · have hk' : ¬ k < ps.length := fun q => by rw [ite_eq_left (clt.mpr q)] at c; exact absurd c (by decide)
    obtain rfl : k = ps.length := by omega
    rw [← hn]
    rw [List.drop_length] at hgo
    exact hQ s2 xs ak ty2 hgo hxl hxs hck hx0 hat hmid
  have hk' : k < ps.length := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (clt.mp e))
  have hq : ps[k]? = some ps[k] := List.getElem?_eq_getElem hk'
  obtain ⟨off, w1, -, -, w2⟩ := hP ty2 b1 s2 I1 _ hmid.pre rfl hx0.name
  obtain ⟨y, y1, y2, y3⟩ := w2 k _ hq
  rw [hbd]
  refine wp_ev (a := off) (by exact w1) (wp_ev (a := nw y) (by exact y3) ?_)
  obtain ⟨cells, hpr, -⟩ := hmid.pre.far
  refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hck) (fun _ => hPar _ ak y hpr.evm.lvl y1 hpr.evm.hint) ?_
  rintro x s3 hc3 ⟨f1, j, a3, g1, rfl, g2, g3, g4, g5⟩
  obtain ⟨ty3, st3⟩ := hmid.dec.pre.dec.atoms' (s' := s3) hV f1 g2 g4 g5
  have hm3 := hmid.dec.dec.step st3
  have hi3 : i < a3.nin := Nat.lt_of_lt_of_le hi (Ext_trans hx0 g2).nin
  refine wp_popS (wp_callC (N := N) hc3 (fun _ => linst_eng hops hV hm3.pre.dec g3 hi3) ?_)
  rintro x s4 hc4 ⟨l', a4, ty4, h1, rfl, h2, h3, h4, h5⟩
  have hm4 := hm3.step (s2 := s4) h5
  have hlo : ∀ l : List W, l.length ≤ ps.length → b.toNat + 4 * l.length ≤ b1.toNat := fun l q => by omega
  have hl2 : (xs.map nw).length = k := by rw [List.length_map, hxl]
  have at4 : ArgsAt C s4.mem b (xs.map nw) := argsAt_keep (argsAt_keep hat st3.keep hbl (hlo _ (by omega))) h5.keep hbl (hlo _ (by omega))
  obtain ⟨m5, q1, q2, q3⟩ := hm4.put hV at4 hb (by omega) (x := nw l') (lo32_small (by rw [nw_toNat (by omega)]; exact h2))
  have hx4 : ak.Ext a4 := Ext_trans g2 h3
  refine wp_upd (m := m5) (by show st32 C s4.mem (b + nw k <<< (2 : Nat)) _ = _; rw [slot4_shift, ek, ← hl2]; exact q1) (wp_pure
    ⟨k + 1, xs ++ [l'], a4, ty4, hk', ?_, ?_, by rw [List.length_append, hxl]; rfl, fun x hx => ?_, hc4, Ext_trans hx0 hx4, by rw [List.map_append]; exact q2, q3⟩)
  · have : nw k + 1 = nw (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ek, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    show (nw k + 1) :: _ = _
    rw [this]
  · rw [hgo, List.drop_eq_getElem_cons hk', lparGo, ← y2]
    have g1 : putLvl ak (.param (ak.name y)) = (j, a3) := g1
    simp only [g1]
    have h1 : ops.linst a3 j i = .ok (l', a4) := h1
    rw [h1]
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨Nat.lt_of_lt_of_le (hxs x hx).1 hx4.nl, (hxs x hx).2⟩
    · obtain rfl := List.mem_singleton.mp hx; exact ⟨h4, h2⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.wp_copyK
#print axioms ConPanqueque.Lift.Stores.find_wp
#print axioms ConPanqueque.Lift.Stores.lsinst_eng
#print axioms ConPanqueque.Lift.Stores.eval_eng
#print axioms ConPanqueque.Lift.Stores.fr_build_eng
#print axioms ConPanqueque.Lift.Stores.lpar_wp
