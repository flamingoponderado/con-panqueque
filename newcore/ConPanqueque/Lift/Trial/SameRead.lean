import ConPanqueque.Lift.Trial.SameShape
import ConPanqueque.Lift.Trial.SipTab
import ConPanqueque.Lift.Trial.CvUnitR
import ConPanqueque.Lift.Trial.ValOrg

/-!
# Trial: `same_closure`, the pair of frames

* the text of `same_closure` in blocks: `scSides` (the two frames), `scTest` (their words), `scTail` (the entries);
* **`frames_test`**: the words of two frames agree exactly when `shapeOf` finds their slots;
* **`scSides_wp`**: the frames are those of the closures or of the origins, over the same node.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair relName ne_of_toNat align8_toNat addK optW pair_lo pair_hi pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell FRec VRec State K VOK rowD T2 Pend2 fPack slotsShape2 shapeOf closPair orgOf2 orgPair2 same2 loop2 sipGuard2 entriesEq2 setT vdOf fvdOf NoTrail)

variable {σ : Type}

/-! ### The text -/

/-- The two frames. -/
noncomputable def scSides (C : Ctx) (a b v : W) : PM σ SR :=
  if v = 11 then
    PM.ev (fun x => ld64 C x.mem (a <<< 4)) fun v_2 =>
    PM.ev (fun x => ld64 C x.mem (b <<< 4)) fun v_3 =>
    if v_2 = 0 then PM.pure (SR.retv 0) else
    if v_3 = 0 then PM.pure (SR.retv 0) else
    if v_2 &&& 4294967295 ≠ v_3 &&& 4294967295 then PM.pure (SR.retv 0) else
    PM.popS (fun vs => vs.tail.tail)
      (((Nm.l_ev_get C v_2).call (fun w => if w ≠ a then PM.pure (SR.retv 0) else PM.pure (SR.norm [v_3, v_2, v_3 >>> 32, v_2 >>> 32, v, a, b])) PM.throw).seqS fun x =>
        ((Nm.l_ev_get C (x.getD 0 0)).call (fun w => if w ≠ x.getD 6 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm x)) PM.throw).seqS fun x =>
          PM.ev (fun s => ld32 C s.mem (x.getD 5 0 <<< 5 + 12)) fun v =>
          PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< 3 + 4)) fun v_4 =>
          if v < v_4 then PM.pure (SR.retv 0) else
          PM.ev (fun s => ld32 C s.mem (x.getD 6 0 <<< 5 + 12)) fun y =>
          PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< 3 + 4)) fun y_1 =>
          if y < y_1 then PM.pure (SR.retv 0) else PM.pure (SR.norm x))
  else if v = 10 then PM.pure (SR.retv 0)
  else if (((if v ≠ 13 then (1 : W) else 0) &&& if v ≠ 8 then 1 else 0) &&& if v ≠ 9 then 1 else 0) = 0 then
    PM.ev (fun s => ld32 C s.mem (a <<< 5)) fun v_2 =>
    PM.ev (fun s => ld32 C s.mem (b <<< 5)) fun v_3 =>
    if v_2 ≠ v_3 then PM.pure (SR.retv 0) else
    PM.ev (fun x => ld32 C x.mem (a <<< 5 + 4)) fun v_4 =>
    PM.ev (fun x => ld32 C x.mem (b <<< 5 + 4)) fun v_5 =>
    PM.pure (SR.norm [v_5, v_4, v, a, b])
  else PM.pure (SR.retv 0)

/-- The words of the two frames are compared. -/
noncomputable def scTest (C : Ctx) (k : List W → PM σ SR) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< 3)) fun v =>
  PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< 3)) fun v_2 =>
  if v ≠ v_2 then PM.pure (SR.retv 0) else
  PM.ev (fun s => ld64 C s.mem (x.getD 1 0 <<< 3 + 8)) fun v =>
  PM.ev (fun s => ld64 C s.mem (x.getD 0 0 <<< 3 + 8)) fun v_3 =>
  if v ≠ v_3 then PM.pure (SR.retv 0) else
  PM.ev (fun s => ld64 C s.mem (x.getD 1 0 <<< 3 + 16)) fun v =>
  PM.ev (fun s => ld64 C s.mem (x.getD 0 0 <<< 3 + 16)) fun v_4 =>
  if v ≠ v_4 then PM.pure (SR.retv 0) else k x

/-! ### The words of two frames -/

theorem ld64_halves {C : Ctx} {m : W → W} {a x y : W} (h8 : a.toNat % 8 = 0) (h1 : ld32 C m a = some x) (h2 : ld32 C m (a + 4) = some y) :
    ∃ w, ld64 C m a = some w ∧ lo32 w = x ∧ hi32 w = y := by
  have a4 : (a + 4).toNat = a.toNat + 4 := addK a 4 (by have := a.isLt; omega)
  have e4 : align8 (a + 4) = a := by
    apply BitVec.eq_of_toNat_eq
    have := align8_toNat (a + 4); omega
  have e0 : align8 a = a := by
    apply BitVec.eq_of_toNat_eq
    have := align8_toNat a; omega
  rw [ld32_eq C m (by omega), e0, ite_eq_left h8] at h1
  rw [ld32_eq C m (by omega), e4] at h2; simp only [show ¬ (a + 4).toNat % 8 = 0 by omega, ite_false] at h2
  by_cases hd : C.dom a = true
  · rw [ite_eq_left hd] at h1 h2
    exact ⟨m a, by rw [ld64, ite_eq_left hd], Option.some.inj h1, Option.some.inj h2⟩
  · rw [ite_eq_right hd] at h1; exact nomatch h1

theorem halves_ext {w w' : W} (h1 : lo32 w = lo32 w') (h2 : hi32 w = hi32 w') : w = w' := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h1; have h2 := congrArg BitVec.toNat h2
  unfold lo32 at h1; unfold hi32 at h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1 h2
  have := w.isLt; have := w'.isLt
  omega

section
variable {C : Ctx} {ops : NM.L2.AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **The words of two frames** agree exactly when the frames have the same instance and shape. -/
theorem EPre.frames_test (h : EPre L T nn ty b s I fs) {f g : Nat} {x y : FRec} (hx : fs.frames[f]? = some x) (hy : fs.frames[g]? = some y) :
    ∃ i1 i2 m1 m2 c1 c2, ld32 C s.mem (I.F f <<< (3 : Nat)) = some i1 ∧ ld32 C s.mem (I.F g <<< (3 : Nat)) = some i2 ∧
      ld64 C s.mem (I.F f <<< (3 : Nat) + 8) = some m1 ∧ ld64 C s.mem (I.F g <<< (3 : Nat) + 8) = some m2 ∧
      ld64 C s.mem (I.F f <<< (3 : Nat) + 16) = some c1 ∧ ld64 C s.mem (I.F g <<< (3 : Nat) + 16) = some c2 ∧
      ((i1 = i2 ∧ m1 = m2 ∧ c1 = c2) ↔ (x.inst = y.inst ∧ slotsShape2 x.slots y.slots = true)) ∧
      ld32 C s.mem (I.F f <<< (3 : Nat) + 20) = some (nw (fPack x.slots).entries.length) ∧ (fPack x.slots).entries.length ≤ 64 ∧
      ArgsAt C s.mem (I.F f <<< (3 : Nat) + 36) ((fPack x.slots).entries.map I.V) ∧ ArgsAt C s.mem (I.F g <<< (3 : Nat) + 36) ((fPack y.slots).entries.map I.V) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨u, u1, u2⟩ := hM.row hx
  obtain ⟨w, w1, w2⟩ := hM.row hy
  have hc := hM.st.ff.csz
  have ox := hM.st.ff.ok f x hx; have oy := hM.st.ff.ok g y hy
  have key := shape_words hM.st.ff.far u1 w1 (h.wf.fcanon f x hx) (h.wf.fcanon g y hy)
  have lf := h.F32 (Array.getElem?_eq_some_iff.mp hx).1
  have lg := h.F32 (Array.getElem?_eq_some_iff.mp hy).1
  have hal : ∀ {i : W}, i.toNat < 2 ^ 32 → (rowF i + 16).toNat % 8 = 0 ∧ rowF i + 16 + 4 = rowF i + 20 := fun {i} hi => by
    have r0 := rowF_toNat (i := i) hi
    refine ⟨by rw [show (rowF i + 16).toNat = 8 * i.toNat + 16 from by rw [← r0]; exact addK _ 16 (by omega)]; omega, BitVec.add_assoc _ _ _⟩
  have ue : u.ents = (fPack x.slots).entries := u1.2.2.1
  have we : w.ents = (fPack y.slots).entries := w1.2.2.1
  have ulen := u2.len; have wlen := w2.len
  have el : ∀ v : NM.L2.FW, (fkey I v).ents.length = v.ents.length := fun v => List.length_map _
  rw [el] at ulen wlen
  have cu := u2.cnt; have cw := w2.cnt
  rw [el] at cu cw
  obtain ⟨c1, p1, p2, p3⟩ := ld64_halves (C := C) (m := s.mem) (hal lf).1 u2.far (by rw [(hal lf).2]; exact cu)
  obtain ⟨c2, q1, q2, q3⟩ := ld64_halves (C := C) (m := s.mem) (hal lg).1 w2.far (by rw [(hal lg).2]; exact cw)
  refine ⟨_, _, _, _, c1, c2, u2.inst, w2.inst, u2.fm, w2.fm, p1, q1, ?_, by rw [← ue]; exact cu, by rw [← ue]; exact ulen, by rw [← ue]; exact u2.ents, by rw [← we]; exact w2.ents⟩
  rw [← key]
  have mu := mask_lt u1; have mw := mask_lt w1
  have fu := Nat.lt_of_lt_of_le u1.2.2.2.1 hc; have fw := Nat.lt_of_lt_of_le w1.2.2.2.1 hc
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨nw_inj (by rw [u1.1]; exact ox.inst) (by rw [w1.1]; exact oy.inst) h1, ?_, ?_, ?_⟩
    · have h2 := congrArg BitVec.toNat h2
      rw [show (fkey I u).fm = BitVec.ofNat 64 u.mask from rfl, show (fkey I w).fm = BitVec.ofNat 64 w.mask from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mu, Nat.mod_eq_of_lt mw] at h2
      exact h2
    · exact nw_inj fu fw (p2.symm.trans ((congrArg lo32 h3).trans q2))
    · exact nw_inj (by omega) (by omega) (p3.symm.trans ((congrArg hi32 h3).trans q3))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by show nw u.inst = nw w.inst; rw [h1], by show BitVec.ofNat 64 u.mask = BitVec.ofNat 64 w.mask; rw [h2], halves_ext (p2.trans (Eq.trans ?_ q2.symm)) (p3.trans (Eq.trans ?_ q3.symm))⟩
    · show nw u.far = nw w.far; rw [h3]
    · rw [h4]
end

/-! ### The model's reads -/

section
variable {fs fs' : State} {a b : Nat} {In : Nat × Nat → Nat → K T2} {Pf : Nat × Nat → Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool}

/-- What `same_closure` finds: a pair of frames over the same node, from the closures or from the origins. -/
def SameAt (fs : State) (a b : Nat) (o : Option (List Nat × List Nat)) : Prop :=
  (closPair fs a b = o ∧ (NM.L2.isAppAt fs a = false ∨ o = none ∧ orgPair2 fs a b = none)) ∨ (closPair fs a b = none ∧ orgPair2 fs a b = o)

theorem orgPair_noapp (hc : fs.COK) (h : NM.L2.isAppAt fs a = false) : orgPair2 fs a b = none := by
  unfold orgPair2
  cases e : orgOf2 fs a with
  | none => rfl
  | some o => exact absurd (NM.L2.orgOf2_app hc e) (by rw [h]; decide)

theorem runs_same {o : Option (List Nat × List Nat)} {r : Bool} (hc : fs.COK) (hc' : fs'.COK) (hle : fs.Le fs') (hva : VOK fs a) (h : SameAt fs a b o)
    (hr : Runs (fun k => loop2 (In k) (Pf k) (Cu k) a b o) fs r fs') : Runs (fun k => same2 (In k) (Pf k) (Cu k) a b) fs r fs' := by
  have no : ∀ {f f' : State}, Runs (fun k => loop2 (In k) (Pf k) (Cu k) a b none) f r f' → r = false ∧ f' = f := fun q => (Runs.pure false _).det q |>.elim fun e1 e2 => ⟨e1.symm, e2.symm⟩
  unfold same2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have first : Runs (fun k => K.read (fun s => closPair s a b) >>= loop2 (In k) (Pf k) (Cu k) a b) fs r fs' := runs_rd (by rw [h1]; exact hr)
    refine first.bind (g := fun k sc => match sc with
      | true => pure true
      | false => K.read (fun s => orgPair2 s a b) >>= loop2 (In k) (Pf k) (Cu k) a b) ?_
    cases r with
    | true => exact .pure _ _
    | false =>
      refine runs_rd (g := fun s => orgPair2 s a b) (G := fun k => loop2 (In k) (Pf k) (Cu k) a b) ?_
      have : orgPair2 fs' a b = none := by
        rcases h2 with h2 | ⟨rfl, h2⟩
        · refine orgPair_noapp hc' ?_
          obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hva.2
          unfold NM.L2.isAppAt at h2 ⊢
          rw [hle.vals a rv hrv]; rw [hrv] at h2; exact h2
        · obtain ⟨-, rfl⟩ := no hr; exact h2
      rw [this]; exact .pure _ _
  · have first : Runs (fun k => K.read (fun s => closPair s a b) >>= loop2 (In k) (Pf k) (Cu k) a b) fs false fs := runs_rd (by rw [h1]; exact .pure _ _)
    refine first.bind (g := fun k sc => match sc with
      | true => pure true
      | false => K.read (fun s => orgPair2 s a b) >>= loop2 (In k) (Pf k) (Cu k) a b) ?_
    exact runs_rd (g := fun s => orgPair2 s a b) (G := fun k => loop2 (In k) (Pf k) (Cu k) a b) (by rw [h2]; exact hr)
end

/-! ### The two frames -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

theorem EPre.N_inj (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n m : Nat} (hn : n < nn) (hm : m < nn) (e : I.N n = I.N m) : n = m := by
  obtain ⟨cells, hp, -⟩ := h.far; obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact hM.idr.N_inj _ _ hn hm e

theorem EPre.org_ne (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {f n : Nat} (hf : f < fs.frames.size) (hn : n < nn) : pair (I.F f) (I.N n) ≠ 0 := fun e => by
  have e := congrArg (fun w : W => w >>> (32 : Nat)) e
  rw [pair_hi (h.F32 hf) (h.N32 hn)] at e
  exact h.F_ne (Array.getElem?_eq_getElem hf) (e.trans (by decide))

/-- The row of a closure or of a delayed term. -/
theorem EPre.closRd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) {r : VRec} (hr : fs.vals[v]? = some r) :
    (¬ (tagW r = 13 ∨ tagW r = 8 ∨ tagW r = 9) → NM.L2.closOf fs v = none) ∧ ((tagW r = 13 ∨ tagW r = 8 ∨ tagW r = 9) → ∃ k n f, NM.L2.closOf fs v = some (k, n, f) ∧ n < nn ∧ f < fs.frames.size ∧
      ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N n) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f) ∧
      ((k = 9 ∧ r = .thunk n f) ∨ (k = 5 ∧ r = .lam n f) ∨ (k = 6 ∧ r = .pi n f))) := by
  have hc : NM.L2.closOf fs v = match r with
      | .lam n f => some (5, n, f)
      | .pi n f => some (6, n, f)
      | .thunk n f => some (9, n, f)
      | _ => none := by unfold NM.L2.closOf; rw [NM.L2.rowD_of hr]; cases r <;> rfl
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  constructor
  · intro q
    rw [hc]
    cases r <;> first | rfl | exact absurd (.inl rfl) q | exact absurd (.inr (.inl rfl)) q | exact absurd (.inr (.inr rfl)) q
  · rintro (q | q | q)
    · obtain ⟨n, f, rfl⟩ := tagW_thunk g2 q
      obtain ⟨a1, a2, -⟩ := h.vrow hv.1 hr rfl
      exact ⟨9, n, f, hc, g2.1, g2.2, a1, a2, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨n, f, rfl⟩ := tagW_lam g2 q
      obtain ⟨a1, a2, -⟩ := h.vrow hv.1 hr rfl
      exact ⟨5, n, f, hc, g2.1, g2.2, a1, a2, .inr (.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨n, f, rfl⟩ := tagW_pi g2 q
      obtain ⟨a1, a2, -⟩ := h.vrow hv.1 hr rfl
      exact ⟨6, n, f, hc, g2.1, g2.2, a1, a2, .inr (.inr ⟨rfl, rfl⟩)⟩

theorem isApp_tag {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) {nv nf : Nat} (hg : Rng nv nf nn r) : NM.L2.isAppAt fs v = true ↔ tagW r = 11 := by
  unfold NM.L2.isAppAt; rw [hr]
  constructor
  · intro q
    cases r with
    | app hd as => rfl
    | _ => exact absurd q Bool.false_ne_true
  · intro q
    obtain ⟨hd, as, rfl⟩ := tagW_app hg q
    rfl

/-- `if 0 or 1`, three at once. -/
theorem three {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] : ((((if p then (1 : W) else 0) &&& if q then 1 else 0) &&& if r then 1 else 0) = 0) ↔ ¬ (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

set_option maxHeartbeats 1000000 in
/-- **The two frames**: of the closures, or of the origins, over the same node. -/
theorem scSides_wp {N : Nat} (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {ru rv : VRec} (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv)
    (ht : tagW ru = tagW rv) {Q : SR → St σ → Prop} (h0 : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → SameAt fs u v none → Q (.retv 0) s') :
    wp (scSides C (I.V u) (I.V v) (tagW ru)) (midQ (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ ∃ f g x y, fs.frames[f]? = some x ∧ fs.frames[g]? = some y ∧
      vs = [I.F g, I.F f, tagW ru, I.V u, I.V v] ∧ SameAt fs u v (shapeOf fs f g) ∧ (x = y → u = v)) Q) X s := by
  obtain ⟨-, gu⟩ := h.vtag hu.1 hru
  obtain ⟨-, gv⟩ := h.vtag hv.1 hrv
  have au := isApp_tag hru gu; have av := isApp_tag hrv gv
  obtain ⟨cu0, cu⟩ := h.closRd hu hru
  obtain ⟨cv0, cv⟩ := h.closRd hv hrv
  unfold scSides
  refine wp_ite (fun q => ?_) fun q => wp_ite (fun q10 => absurd q10 (tagW_ne10 gu)) fun _ => ?_
  · -- origins
    have cn : closPair fs u v = none := by
      unfold closPair; rw [cu0 (by rw [q]; decide)]
    obtain ⟨o1, o2⟩ := h.origin hu
    obtain ⟨p1, p2⟩ := h.origin hv
    have eu := orgOf2_eq h.cok u; have ev := orgOf2_eq h.cok v
    have no : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → orgPair2 fs u v = none → Q (.retv 0) s' := fun s' e1 e2 e3 => h0 s' e1 e2 (.inr ⟨cn, e3⟩)
    refine wp_ev (a := _) (by exact o1) (wp_ev (a := _) (by exact p1) ?_)
    cases ea : NM.assoc u fs.c.org with
    | none =>
      rw [ea] at eu
      exact wp_ite (fun _ => wp_pure (no s rfl rfl (by unfold orgPair2; rw [eu]))) fun q => absurd rfl q
    | some o =>
      obtain ⟨f, n⟩ := o
      rw [ea] at eu
      obtain ⟨f1, f2, f3, -⟩ := o2 f n ea
      refine wp_ite (fun q => absurd q (h.org_ne f1 f2)) fun _ => ?_
      cases eb : NM.assoc v fs.c.org with
      | none =>
        rw [eb] at ev
        exact wp_ite (fun _ => wp_pure (no s rfl rfl (by unfold orgPair2; rw [ev]; cases orgOf2 fs u <;> rfl))) fun q => absurd rfl q
      | some o =>
        obtain ⟨g, m⟩ := o
        rw [eb] at ev
        obtain ⟨g1, g2, g3, -⟩ := p2 g m eb
        refine wp_ite (fun q => absurd q (h.org_ne g1 g2)) fun _ => ?_
        have lF := h.F32 f1; have lN := h.N32 f2; have lG := h.F32 g1; have lM := h.N32 g2
        have lo1 : orgE I (some (f, n)) &&& 4294967295 = I.N n := pair_lo lF lN
        have lo2 : orgE I (some (g, m)) &&& 4294967295 = I.N m := pair_lo lG lM
        have hi1 : orgE I (some (f, n)) >>> (32 : Nat) = I.F f := pair_hi lF lN
        have hi2 : orgE I (some (g, m)) >>> (32 : Nat) = I.F g := pair_hi lG lM
        refine wp_ite (fun q => wp_pure (no s rfl rfl ?_)) fun q => ?_
        · have hne : ¬ n = m := fun e => q (by rw [lo1, lo2, e])
          unfold orgPair2; rw [eu, ev]; dsimp only
          split
          · rename_i a1 a2 b1 b2 c1 c2
            split at c1
            · split at c2
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj c1); obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj c2)
                exact ite_eq_right hne
              · exact nomatch c2
            · exact nomatch c1
          · rfl
        obtain rfl : n = m := h.N_inj f2 g2 (by rw [← lo1, ← lo2]; exact Decidable.byContradiction q)
        obtain ⟨cells, hp, -⟩ := h.far
        obtain ⟨SS, F, hM⟩ := hp.evm.mach
        have org : ∀ {w o' : _} {z : Nat}, (match some (z, n) with
            | some o => if fvdOf fs o.1 ≤ vdOf fs w then some o else none
            | none => none) = o' → o' = if fvdOf fs z ≤ vdOf fs w then some (z, n) else none := fun q => q.symm
        have eu := org eu.symm; have ev := org ev.symm
        refine wp_popS (wp_seqI (fun vs s' => vs = [orgE I (some (g, n)), orgE I (some (f, n)), I.F g, I.F f, tagW ru, I.V u, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N)
          (wp_callC (N := N) (Q' := fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = I.V u) hN
            (fun _ => (ev_get_mach (s := s.dec) hM f1 f2).imp (fun w s1 ⟨m1, m2, e⟩ => ⟨m1, m2, by rw [e, f3]; rfl⟩) fun _ _ _ x => x.elim) ?_) ?_)
        · rintro w s1 k1 ⟨m1, m2, rfl⟩
          exact wp_ite (fun q => absurd rfl q) fun _ => wp_pure ⟨by show [_, _, orgE I (some (g, n)) >>> (32 : Nat), orgE I (some (f, n)) >>> (32 : Nat), _, _, _] = _; rw [hi1, hi2], m1, m2, k1⟩
        rintro _ s1 ⟨rfl, m1, m2, k1⟩
        refine wp_seqI (fun vs s' => vs = [orgE I (some (g, n)), orgE I (some (f, n)), I.F g, I.F f, tagW ru, I.V u, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N)
          (wp_callC (N := N) (Q' := fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = I.V v) k1
            (fun _ => (ev_get_mach (s := s1.dec) (C := C) (by show Mach C s1.mem _ _ _ _ _ _ _; rw [m1]; exact hM) g1 g2).imp
              (fun w s2 ⟨n1, n2, e⟩ => ⟨n1.trans m1, n2.trans m2, by rw [e, g3]; rfl⟩) fun _ _ _ x => x.elim) ?_) ?_
        · rintro w s2 k2 ⟨m1, m2, rfl⟩
          exact wp_ite (fun q => absurd rfl q) fun _ => wp_pure ⟨rfl, m1, m2, k2⟩
        rintro _ s2 ⟨rfl, m1, m2, k2⟩
        obtain ⟨d1, d2⟩ := h.vdep hu; obtain ⟨d3, d4⟩ := h.vdep hv
        obtain ⟨d5, d6⟩ := h.fdep f1; obtain ⟨d7, d8⟩ := h.fdep g1
        have hsz := h.nvals28
        refine wp_ev (a := nw (vdOf fs u)) (by show ld32 C s2.mem _ = _; rw [m1]; exact d1) (wp_ev (a := nw (fvdOf fs f)) (by show ld32 C s2.mem _ = _; rw [m1]; exact d5) (wp_ite (fun q => wp_pure (no s2 m1 m2 ?_)) fun q => ?_))
        · rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
          unfold orgPair2; rw [eu, ite_eq_right (by omega)]
        refine wp_ev (a := nw (vdOf fs v)) (by show ld32 C s2.mem _ = _; rw [m1]; exact d3) (wp_ev (a := nw (fvdOf fs g)) (by show ld32 C s2.mem _ = _; rw [m1]; exact d7) (wp_ite (fun q => wp_pure (no s2 m1 m2 ?_)) fun q' => ?_))
        · rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
          unfold orgPair2; rw [ev, ite_eq_right (by omega)]; cases orgOf2 fs u <;> rfl
        rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q q'
        obtain ⟨x, hx⟩ := NM.L2.get_of_lt f1; obtain ⟨y, hy⟩ := NM.L2.get_of_lt g1
        refine wp_pure ⟨m1, m2, k2, f, g, x, y, hx, hy, rfl, .inr ⟨cn, ?_⟩, ?_⟩
        · unfold orgPair2; rw [eu, ev, ite_eq_left (by omega), ite_eq_left (by omega)]; exact ite_eq_left rfl
        · rintro rfl
          obtain rfl := h.wf.fnodup f g x hx hy
          exact Option.some.inj (f3.symm.trans g3)
  · -- closures
    have hna : NM.L2.isAppAt fs u = false := by
      cases z : NM.L2.isAppAt fs u with
      | false => rfl
      | true => exact absurd (au.mp z) q
    have on := orgPair_noapp (b := v) h.cok hna
    refine wp_ite (fun q => ?_) fun q => wp_pure (h0 s rfl rfl (.inr ⟨?_, on⟩))
    case refine_2 =>
      unfold closPair
      rw [cu0 fun c => q (three.mpr fun d => by rcases c with c | c | c <;> simp only [c] at d <;> exact absurd rfl (by first | exact d.1 | exact d.2.1 | exact d.2.2))]
    have q := three.mp q
    have hk : tagW ru = 13 ∨ tagW ru = 8 ∨ tagW ru = 9 := by
      by_cases a1 : tagW ru = 13
      · exact .inl a1
      by_cases a2 : tagW ru = 8
      · exact .inr (.inl a2)
      by_cases a3 : tagW ru = 9
      · exact .inr (.inr a3)
      exact absurd ⟨a1, a2, a3⟩ q
    obtain ⟨k, n, f, c1, c2, c3, c4, c5, c6⟩ := cu hk
    obtain ⟨k', m, g, e1, e2, e3, e4, e5, e6⟩ := cv (by rw [← ht]; exact hk)
    have hkk : k = k' := by
      rcases c6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd ht (by simp only [tagW]; decide)
    subst hkk
    have cp : closPair fs u v = if n = m then shapeOf fs f g else none := by
      unfold closPair; rw [c1, e1]; dsimp only
      by_cases e : n = m
      · rw [ite_eq_left ⟨rfl, e⟩, ite_eq_left e]
      · rw [ite_eq_right fun z => e z.2, ite_eq_right e]
    refine wp_ev (a := I.N n) (by exact c4) (wp_ev (a := I.N m) (by exact e4) (wp_ite (fun q => wp_pure (h0 s rfl rfl (.inr ⟨by rw [cp, ite_eq_right fun e => q (by rw [e])], on⟩))) fun q => ?_))
    obtain rfl : n = m := h.N_inj c2 e2 (Decidable.byContradiction q)
    rw [ite_eq_left rfl] at cp
    obtain ⟨x, hx⟩ := NM.L2.get_of_lt c3; obtain ⟨y, hy⟩ := NM.L2.get_of_lt e3
    refine wp_ev (a := I.F f) (by exact c5) (wp_ev (a := I.F g) (by exact e5) (wp_pure ⟨rfl, rfl, hN, f, g, x, y, hx, hy, rfl, .inl ⟨cp, .inl hna⟩, ?_⟩))
    rintro rfl
    obtain rfl := h.wf.fnodup f g x hx hy
    have : ru = rv := by
      rcases c6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e6 with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> first | rfl | exact absurd e (by decide)
    subst this
    exact h.wf.vnodup u v ru hru hrv
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.frames_test
#print axioms ConPanqueque.Lift.Stores.runs_same
#print axioms ConPanqueque.Lift.Stores.scSides_wp
