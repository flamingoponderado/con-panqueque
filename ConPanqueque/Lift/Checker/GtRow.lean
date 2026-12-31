import ConPanqueque.Lift.Checker.GtVal
import ConPanqueque.Lift.Checker.QrOdd

/-!
# the second reading of a record with a gated name

**`gate_row`**: the reading of a definition or an opaque constant whose name has a gate.  What `GateOk` asks beyond it are the inductive blocks (`gateOk_of`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open ConLeche.Model (defnC)
open NM (hintRank)
open NM.L2 (State Snap absN hintReg Oth2)

variable {σ : Type}

/-- The gated kinds of constants, with their declarations. -/
def GdOf (kd rk fl : W) (mk : ConstantVal → Expr → ConstantInfo) (mkD : ConstantVal → Expr → Declaration) : Prop :=
  (kd = 7 ∧ mk = (fun cv _ => .axiomInfo cv) ∧ mkD = fun cv v => .opaqueDecl cv v) ∨
    ∃ hint, kd = 2 ∧ mk = (fun cv v => defnC cv v hint) ∧ mkD = (fun cv v => .defnDecl cv v hint) ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false)

/-- A theorem has no gate. -/
theorem declOf_thmG {st : StateD} {D : Declaration} {cv : CVRec} {v : Nat} (h : declOf st.lk (.thm cv v) = .ok (.inl D)) : ¬ GateD D := by
  cases e1 : cvOfF st.name st.level st.expr cv with
  | error x =>
    have h : declOfF st.name st.level st.expr (.thm cv v) = .ok (.inl D) := h
    unfold declOfF at h; (try dsimp only at h); rw [e1] at h; cases h
  | ok c =>
    cases e2 : st.expr v with
    | error x =>
      have h : declOfF st.name st.level st.expr (.thm cv v) = .ok (.inl D) := h
      unfold declOfF at h; (try dsimp only at h); rw [e1] at h; simp only [e2] at h; cases h
    | ok e => rw [declOf_thm h e1 e2]; exact id

/-- An axiom has no gate. -/
theorem declOf_axG {st : StateD} {D : Declaration} {cv : CVRec} {u : Bool} (h : declOf st.lk (.ax cv u) = .ok (.inl D)) : ¬ GateD D := by
  cases u with
  | true => exact (declOf_axu h).elim
  | false =>
    cases e1 : cvOfF st.name st.level st.expr cv with
    | error x =>
      have h : declOfF st.name st.level st.expr (.ax cv false) = .ok (.inl D) := h
      unfold declOfF at h; (try dsimp only at h); rw [e1] at h; cases h
    | ok c => rw [declOf_ax h e1]; exact id

/-- A block has no gate. -/
theorem declOf_quG {st : StateD} {D : Declaration} {cv : CVRec} {y : String} (h : declOf st.lk (.quot cv y) = .ok (.inl D)) : ¬ GateD D := by
  have h : declOfF st.name st.level st.expr (.quot cv y) = .ok (.inl D) := h
  unfold declOfF at h; dsimp only at h
  cases e1 : cvOfF st.name st.level st.expr cv with
  | error x => rw [e1] at h; cases h
  | ok c =>
    rw [e1] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact id)

universe w
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s : St σ} {b e : Nat} {V : Type w} [ConLeche.SetTheory V]
  {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}

/-- A gated name has a special meaning. -/
theorem GateD.grd {D : Declaration} (h : GateD D) : NM.L2.Grd env D := by
  intro cv value e h1 h2
  rcases e with rfl | ⟨_, rfl⟩ | rfl
  · exact h.elim
  · have h : natOpName cv.name = true := h
    simp [NM.L2.special, h] at h1
  · exact absurd h h2

set_option maxRecDepth 8000 in
/-- **A record with a value**, at a name with a gate. -/
theorem val3g_wp {Q : W → St σ → Prop} (h : Iv3 R env g s) (h0 : P3 s.mem b e) {kd uns rk fl : W} {cv : CVRec} {v : Nat} {nmf : Nat → M Name} {lvf : Nat → M Level} {exf : Nat → M Expr} {mk : ConstantVal → Expr → ConstantInfo} {mkD : ConstantVal → Expr → Declaration}
    (ha : ArgsAt C s.mem 133143986176 (cv.levelParams.map nw)) (hlt : ∀ u ∈ cv.levelParams, u < 1073741824) (hlen : cv.levelParams.length < 16777216) (hn : cv.name < 100000000000000)
    (hN : ∀ u ∈ cv.name :: cv.levelParams, ∀ w, ld32 C s.mem (114890375168 + nw u <<< (2 : Nat)) = some w → ∃ c, c < R.nnm ∧ w = nw c ∧ nmf u = .ok (R.f c))
    (hP : ∀ i ∈ [cv.type, v], ∀ w, XpB s.mem b e i w → ∃ n, n < R.nn ∧ w = R.N n ∧ exf i = .ok (R.ab n))
    (hg : ∀ cvp value, uns = 0 → cvOfF nmf lvf exf cv = .ok cvp → exf v = .ok value → GateD (mkD cvp value))
    (hfl : fl.toNat < 256 ∧ fl &&& 16 = 0 ∧ fl &&& 8 = 0) (hk : GdOf kd rk fl mk mkD)
    (hQ : ∀ s' cvp value env' g', uns = 0 → cvOfF nmf lvf exf cv = .ok cvp → exf v = .ok value → Stp Rr (Oth2 V) Tr pins env g (mkD cvp value) env' g' →
      Iv3 R env' g' s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_fe_decl C kd uns (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) rk fl) Q X s := by
  refine fe_decl3_wp R.hctx R.hA R.hE h0 ha hlt hlen hn fun s1 cw ws tyw vlw hu dn ht hv ha1 hf1 o1 => ?_
  obtain ⟨c, c1, rfl, c3⟩ := hN _ (List.mem_cons_self ..) _ dn.nm
  obtain ⟨xs, rfl, x2, x3⟩ := tabl_ids dn.ps fun u hu w e _ => hN u (List.mem_cons_of_mem _ hu) w e
  obtain ⟨tn, t1, rfl, t3⟩ := hP _ (List.mem_cons_self ..) _ ht
  obtain ⟨vn, v1, rfl, v3⟩ := hP _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ hv
  have h1 : Iv3 R env g s1 := h.scr (by rw [hf1]; exact .refl _) fun q hq => o1 q fun x => hq (.inr (.inl x))
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b1, I, fs, l, c0, i1, i2, i3, i4, i5, io, ix, i6⟩ := h1
  have ln : cv.levelParams.length = xs.length := by have := dn.ps.len; rw [List.length_map] at this; exact this.symm
  have nb := i6.nam.bd
  have ab := i4
  have hL : LpA C s1.mem 133143986176 (nw xs.length) (xs.map nw) := by
    refine ⟨⟨by rw [List.length_map, show (133143986176 : W).toNat = 133143986176 from rfl]; omega, fun i hi => ?_⟩, by rw [List.length_map]; exact nw_toNat (by omega), by decide, by decide, by rw [List.length_map, show (133143986176 : W).toNat = 133143986176 from rfl]; omega⟩
    have := ha1.rd i _ (List.getElem?_eq_getElem hi)
    rw [← slot4_shl] at this; exact this
  have e0 : cvOfF nmf lvf exf cv = .ok ⟨R.f c, xs.map R.f, R.ab tn⟩ := by unfold cvOfF; rw [c3, t3, x3]; rfl
  rw [ln, ← i2 tn t1, ← i2 vn v1]
  have hGD := hg _ _ hu e0 v3
  refine (pk_gated_wp (V := V) (hctx := R.hctx) (hA := R.hA) R.hE R.hPr R.hcmp R.hz i6 c1 (fun q => dn.ne (by rw [q]; rfl)) (Nat.lt_of_lt_of_le t1 i1) (Nat.lt_of_lt_of_le v1 i1) hL x2 (Nat.le_refl _) (by rw [show (133143986176 : W).toNat = 133143986176 from rfl]; omega) i5 io
    (by
      rw [i3]
      rcases hk with ⟨k1, -, rfl⟩ | ⟨hint, k1, -, rfl, -⟩
      · exact .inr ⟨k1, hGD⟩
      · exact .inl ⟨k1, hGD⟩)
    hfl.1 hfl.2.1 hfl.2.2 (cv := ⟨R.f c, xs.map R.f, R.ab tn⟩) (value := R.ab vn) (D := mkD ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn)) (ci := mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn)) (by rw [i3, ab tn t1]) (ab vn v1).symm
    (fun gt gt0 hr => by
      rw [i3] at hr
      rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨hint, rfl, rfl, rfl, k2, k3, k4⟩
      · rcases hr with ⟨x, -⟩ | ⟨-, ⟨x, -, y⟩ | ⟨x, -⟩⟩
        · exact absurd x gt0
        · exact .red rfl x y
        · exact absurd x (by decide)
      · rcases hr with ⟨x, -⟩ | ⟨-, ⟨-, x, -⟩ | ⟨-, x⟩⟩
        · exact absurd x gt0
        · exact absurd x (by decide)
        · refine .defn hint rfl gt0 ?_ x hGD k2 k3 k4
          rcases x with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)).imp (fun _ s' h' => ?_) fun _ _ _ x => x
  obtain ⟨hfr, g', L, ho, f', k', Q', j1, j2, j3, j4, j5, j6⟩ := h'
  refine hQ s' _ _ _ g' hu e0 v3 ⟨_, .oth ho (GateD.grd hGD)⟩ ⟨Q'.slot, Q'.B, Q'.Rl, Q'.nn, Q'.S, Q'.Lp, Q'.ty, Q'.b, Q'.I, Q'.fs, Q'.l, Q'.c, Nat.le_trans i1 j1, fun n hn => (j2 n (Nat.lt_of_lt_of_le hn i1)).trans (i2 n hn), j3.trans i3,
    fun n hn => (j4 n (Nat.lt_of_lt_of_le hn i1)).trans (ab n hn), j5, j6, ?_, Q'.inv⟩ (by rw [← hf1]; exact f') fun q hq => ?_
  · refine (ix.cons (ci := mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn)) ?_ ?_).keep R.hA fun q hq => k' q (by unfold ExW at hq; unfold AreaG; omega) (fun x => by have := x.num; unfold ExW at hq; omega) (fun x => ?_) (by unfold ExW at hq; unfold GtWr; omega) (by unfold ExW at hq; unfold InW; omega)
    · rcases hk with ⟨-, rfl, -⟩ | ⟨_, -, rfl, -⟩ <;> exact hfr
    · rcases hk with ⟨-, rfl, -⟩ | ⟨_, -, rfl, -⟩ <;> exact fun _ _ c => nomatch c
    · unfold ExW at hq
      rcases x with ⟨x, y⟩ | x | x | x | x
      · unfold NW at x; omega
      · have := x.num'; omega
      · omega
      · omega
      · omega
  obtain ⟨z1, z2⟩ := kp3_q hq
  refine (k' q ?_ (fun x => ?_) z1 ?_ z2).trans (o1 q ?_)
  · unfold Kp3 at hq; unfold AreaG; omega
  · have := x.num; unfold Kp3 at hq; omega
  · unfold Kp3 at hq; unfold GtWr; omega
  · unfold Kp3 at hq; unfold D3; omega
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration} {V : Type w} [ConLeche.SetTheory V]
  {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}

set_option maxRecDepth 8000 in
/-- **The second reading of a record whose name has a gate.** -/
theorem gate_row {Q : W → St σ → Prop} (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) {kd : W} (hng : GateD D) (ni : ∀ tys cts rcs, d ≠ .ind tys cts rcs)
    (hQ : ∀ s' env' g', Stp Rr (Oth2 V) Tr pins env g D env' g' → Iv3 R env' g' s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → Q (nw a + nw (l.length + 1)) s') :
    wp (Nm.l_fe_rread C (nw a) kd) Q X s := by
  have kp : ∀ {s1 : St σ}, FF RcS s.dec s1 → ∀ q, Kp3 q → s1.mem q = s.mem q := fun f q hq => f.same q fun c => by have := c.num; unfold Kp3 at hq; omega
  have iv : ∀ {s1 : St σ}, FF RcS s.dec s1 → Iv3 R env g s1 := fun f => h.scr (by rw [f.ffi]; exact .refl _) fun q hq => f.same q fun c => hq (.inl c)
  have k0 : (114890375168 : W).toNat = 114890375168 := rfl
  have tb : ∀ {s1 : St σ}, FF RcS s.dec s1 → ∀ u, u < 268435456 → ld32 C s1.mem (114890375168 + nw u <<< (2 : Nat)) = ld32 C s.mem (114890375168 + nw u <<< (2 : Nat)) := fun f u hu => tab_ff f (by omega) (by omega) (by omega)
  have cp := hw.cap
  have nm3 : ∀ {s1 : St σ}, FF RcS s.dec s1 → ∀ cv, cvD d = some cv → ∀ u ∈ cv.name :: cv.levelParams, ∀ w, ld32 C s1.mem (114890375168 + nw u <<< (2 : Nat)) = some w → ∃ c, c < R.nnm ∧ w = nw c ∧ st.name u = .ok (R.f c) :=
    fun f cv hc u hu w e => (hw.nms cv hc u hu).2 w ((tb f u (hw.nms cv hc u hu).1).symm.trans e)
  have nd : ∀ {s1 : St σ}, FF RcS s.dec s1 → ∀ i ∈ dcEs d, ∀ w, XpB s1.mem k (k + (dcEs d).length) i w → ∃ n, n < R.nn ∧ w = R.N n ∧ st.expr i = .ok (R.ab n) := fun f i hi w x => hw.node h.n32 hi (XpB.ff (s := s.dec) x (by omega) f)
  have p3 : ∀ {s1 : St σ}, FF RcS s.dec s1 → P3 s1.mem k (k + (dcEs d).length) := fun f => P3.ff (s := s.dec) h0 f
  have fin : ∀ {s1 s2 : St σ} {env' g'}, FF RcS s.dec s1 → Stp Rr (Oth2 V) Tr pins env g D env' g' → Iv3 R env' g' s2 → SameF s1.ffi s2.ffi → (∀ q, Kp3 q → s2.mem q = s1.mem q) → Q (nw a + nw (l.length + 1)) s2 :=
    fun f a1 a2 a3 a4 => hQ _ _ _ a1 a2 (by rw [show s.ffi = _ from f.ffi.symm]; exact a3) fun q hq => (a4 q hq).trans (kp f q hq)
  refine rread3_wp R.hctx (hw.rcC R.hE) R.hE h0 hw.ln (fun _ => Rw3.no_ind (s := s.dec) hw h0 ni) (fun cv v s1 e1 D1 hv => absurd hng (declOf_thmG (e1 ▸ hw.dc))) (fun cv v hh y r f s1 e1 D1 hv hr => ?_) (fun cv v u s1 e1 D1 hv => ?_) (fun cv c ws ty s1 e1 => absurd hng (declOf_axG (e1 ▸ hw.dc)))
    fun cv y u c ws ty s1 e1 => absurd hng (declOf_quG (e1 ▸ hw.dc))
  · have ec : cvD d = some cv := by rw [e1]; rfl
    have ed : dcEs d = [cv.type, v] := by rw [e1]; rfl
    obtain ⟨f1, f2, f3, f4⟩ := hint_ok hr
    have safe : (if y = "safe" then (0 : W) else 1) = 0 → y = "safe" := fun hu => by
      by_cases c : y = "safe"
      · exact c
      · rw [ite_eq_right c] at hu; exact absurd hu (by decide)
    refine val3g_wp (V := V) (Rr := Rr) (Tr := Tr) (pins := pins) (iv D1.ff) (p3 D1.ff) (nmf := st.name) (lvf := st.level) (exf := st.expr) (mk := fun cv v => defnC cv v (hintOf hh)) (mkD := fun cv v => .defnDecl cv v (hintOf hh)) D1.args D1.lt D1.len D1.hn (nm3 D1.ff cv ec)
      (fun i hi => nd D1.ff i (by rw [ed]; exact hi)) (fun cvp value hu e2 e3 => by
        obtain rfl := safe hu
        obtain rfl := declOf_defn (e1 ▸ hw.dc) e2 e3
        exact hng) f1 (.inr ⟨hintOf hh, rfl, rfl, rfl, f2, f3, f4⟩) fun s2 cvp value env' g' hu e2 e3 hs iv2 f2 kp2 => ?_
    obtain rfl := safe hu
    obtain rfl := declOf_defn (e1 ▸ hw.dc) e2 e3
    exact fin D1.ff hs iv2 f2 kp2
  · have ec : cvD d = some cv := by rw [e1]; rfl
    have ed : dcEs d = [cv.type, v] := by rw [e1]; rfl
    have hy : (if u = true then (1 : W) else 0) = 0 → u = false := fun hu => by cases u; rfl; exact absurd hu (by decide)
    refine val3g_wp (V := V) (Rr := Rr) (Tr := Tr) (pins := pins) (iv D1.ff) (p3 D1.ff) (nmf := st.name) (lvf := st.level) (exf := st.expr) (mk := fun cv _ => .axiomInfo cv) (mkD := fun cv v => .opaqueDecl cv v) D1.args D1.lt D1.len D1.hn (nm3 D1.ff cv ec)
      (fun i hi => nd D1.ff i (by rw [ed]; exact hi)) (fun cvp value hu e2 e3 => by
        have hy : u = false := by cases u; rfl; exact absurd hu (by decide)
        subst hy
        obtain rfl := declOf_opaq (e1 ▸ hw.dc) e2 e3
        exact hng) ⟨by decide, by decide, by decide⟩ (.inl ⟨rfl, rfl, rfl⟩) fun s2 cvp value env' g' hu e2 e3 hs iv2 f2 kp2 => ?_
    have hy : u = false := by cases u; rfl; exact absurd hu (by decide)
    subst hy
    obtain rfl := declOf_opaq (e1 ▸ hw.dc) e2 e3
    exact fin D1.ff hs iv2 f2 kp2

/-- **What is left to show of a record**: the inductive blocks. -/
def IbOk (V : Type w) [ConLeche.SetTheory V] (pins : List NatOpPinSet) (R : Tb3 σ C X) : Prop :=
  ∀ r (t : RowD) env g s1 kd, MdAt V env g → Iv3 R env g s1 → Rw3 R s1.mem r t.D t.a t.k t.l t.d t.st → P3 s1.mem t.k (t.k + (dcEs t.d).length) → (∃ fl, ld32 C s1.mem (rkrA r + 28) = some fl ∧ kd = fl &&& 255) →
    (∃ tys cts rcs, t.d = .ind tys cts rcs) → (s1.mem 68719484768 ≠ 0 → StoOk env t.D) →
    wp (Nm.l_fe_rread C (nw t.a) kd) (fun _ s2 => ∃ env' g', StpM V (RecS R.cmp) (Oth2 V) (TyS R.cmp) pins (s1.mem 68719484768 = 0) env g t.D env' g' ∧ Iv3 R env' g' s2 ∧
      SameF s1.ffi s2.ffi ∧ ∀ q, Kp3 q → s2.mem q = s1.mem q) X s1

theorem gateOk_of (h : IbOk V pins R) : GateOk V pins R := fun r t env g s1 kd h0 h1 h2 h3 h5 o hS => by
  by_cases c : ∃ tys cts rcs, t.d = .ind tys cts rcs
  · exact h r t env g s1 kd h0 h1 h2 h3 h5 c hS
  · rcases o with o | o
    · exact gate_row h1 h2 h3 o (fun x y z e => c ⟨x, y, z, e⟩) fun s' env' g' a1 a2 a3 a4 => ⟨env', g', a1.m, a2, a3, a4⟩
    · exact absurd o c
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gateOk_of
