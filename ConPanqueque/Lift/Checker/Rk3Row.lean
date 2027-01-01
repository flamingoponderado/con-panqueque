import ConPanqueque.Lift.Checker.DcMono
import ConPanqueque.NM.Pool
import ConPanqueque.Lift.Checker.Rk3Val
import ConPanqueque.Lift.Checker.Rk3Rd
import ConPanqueque.Lift.Checker.RcSv

/-!
# the third phase, a saved record is a step of the model's run

**`Rw3`**: a saved record as the third phase finds it: its text, what con-leche makes of it, and its nodes among those that the reading fixed.
**`Stp`**: one declaration more in front of a run of the model.
**`rec3_val`**: the second reading of a theorem's, a definition's or an opaque constant's record, at a name that con-leche does not treat specially, is such a step.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open ConLeche.Model (thmC defnC)
open NM.L2 (State Bnd Rec2 Ty2 Run2 Snap)

universe w

variable {σ : Type}

/-- One declaration that is checked. -/
def Stp (Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop) (Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop) (Tr : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet)
    (env : Env) (g : State) (D : Declaration) (env' : Env) (g' : State) : Prop :=
  ∃ L, NM.L2.Step2 Rr Qr Tr pins env g D env' g' L

/-- One declaration whose constant is only stored: another process checks it. -/
def StoD (V : Type w) [ConLeche.SetTheory V] (env : Env) (g : State) (D : Declaration) (env' : Env) (g' : State) : Prop := (∃ L P, NM.L2.QP2 V env g g' L P) ∧ NM.L2.SynAt env D env'

/-- A record of one of several processes. -/
def StpK (V : Type w) [ConLeche.SetTheory V] (Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop) (Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop) (Tr : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet)
    (env : Env) (g : State) (D : Declaration) (env' : Env) (g' : State) : Prop :=
  ∃ L, NM.L2.StepK V Rr Qr Tr pins env g D env' g' L

section
variable {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}
  {env env' : Env} {g g' : State} {D : Declaration} {V : Type w} [ConLeche.SetTheory V]
theorem Stp.k (h : Stp Rr Qr Tr pins env g D env' g') : StpK V Rr Qr Tr pins env g D env' g' := h.imp fun _ => .inl
theorem StoD.k (h : StoD V env g D env' g') : StpK V Rr Qr Tr pins env g D env' g' := by obtain ⟨⟨L, h1⟩, h2⟩ := h; exact ⟨L, .inr ⟨h1, h2⟩⟩
end

/-- A record that is checked if it is `own`, and checked or only stored if it is not. -/
def StpM (V : Type w) [ConLeche.SetTheory V] (Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop) (Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop) (Tr : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet) (own : Prop)
    (env : Env) (g : State) (D : Declaration) (env' : Env) (g' : State) : Prop :=
  StpK V Rr Qr Tr pins env g D env' g' ∧ (own → Stp Rr Qr Tr pins env g D env' g')

theorem Stp.m {V : Type w} [ConLeche.SetTheory V] {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet} {own : Prop}
    {env env' : Env} {g g' : State} {D : Declaration} (h : Stp Rr Qr Tr pins env g D env' g') : StpM V Rr Qr Tr pins own env g D env' g' := ⟨h.k, fun _ => h⟩

/-- **What is known of a record that another process checks**: its constant can be stored. -/
def StoOk (env : Env) (D : Declaration) : Prop := NM.L2.Grd env D ∧ NM.L2.SynAt env D (env.pushDelta (ConLeche.declConstants D) (ConLeche.declTables D)) ∧ EnvWF (env.pushDelta (ConLeche.declConstants D) (ConLeche.declTables D))

/-- The names and the type of a declaration with one constant. -/
def cvD : DeclRec → Option CVRec
  | .ax cv _ => some cv
  | .quot cv _ => some cv
  | .thm cv _ => some cv
  | .defn cv _ _ _ => some cv
  | .opaq cv _ _ => some cv
  | .ind _ _ _ => none

/-- **A saved record in the third phase.** -/
structure Rw3 {C : Ctx} {X : MlS → W → St σ → Prop} (R : Tb3 σ C X) (m : W → W) (r : Nat) (D : Declaration) (a k : Nat) (l : List UInt8) (d : DeclRec) (st : StateD) : Prop where
  fl : ∃ fl, ld32 C m (rkrA r + 28) = some fl
  adr : m (rkrA r) = nw a
  lo : 313264177152 ≤ a
  hi : a + l.length + 80 ≤ 335007449088
  ln : LnAt m (nw a) l (.decl d)
  z : Bt m (nw a) (l.length + 1) = 0
  dc : declOf st.lk d = .ok (.inl D)
  nms : ∀ cv, cvD d = some cv → ∀ u ∈ cv.name :: cv.levelParams, u < 268435456 ∧ ∀ w, ld32 C m (114890375168 + nw u <<< (2 : Nat)) = some w → ∃ c, c < R.nnm ∧ w = nw c ∧ st.name u = .ok (R.f c)
  x0 : ld32 C m (rkxoA r) = some (nw k)
  x1 : ld32 C m (rkxoA (r + 1)) = some (nw (k + (dcEs d).length))
  cap : k + (dcEs d).length ≤ 33554416
  idx : ∀ i ∈ dcEs d, i < 1000000000
  prs : ∀ j (h : j < (dcEs d).length), ∃ n, n < R.nn ∧ m (pxA (k + j)) = pairW (dcEs d)[j] (R.N n) ∧ st.expr (dcEs d)[j] = .ok (R.ab n)
  nmb : ∀ u w, u < 268435456 → ld32 C m (114890375168 + nw u <<< (2 : Nat)) = some w → w.toNat < 134217728
  /-- every row of the names' table has a name -/
  nmu : ∀ u w, u < 268435456 → ld32 C m (114890375168 + nw u <<< (2 : Nat)) = some w → w.toNat < R.nnm
  /-- at a block: a name that it mentions and the record's state knows is the one of its row -/
  nmk : ∀ tys cts rcs, d = .ind tys cts rcs → ∃ P : Nat → Prop, MnP P tys cts rcs ∧ ∀ u n w, P u → st.name u = .ok n → u < 268435456 → ld32 C m (114890375168 + nw u <<< (2 : Nat)) = some w → n = R.f w.toNat
  fv : ∀ i ∈ dcEs d, ∀ e, st.expr i = .ok e → e.hasFvar = false

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration}

/-- A pair with the index of one of the record's expressions gives its node. -/
theorem Rw3.node (h : Rw3 R s.mem r D a k l d st) (hN : ∀ n, n < R.nn → (R.N n).toNat < 2 ^ 32) {i : Nat} (hi : i ∈ dcEs d) {w : W} (hw : XpB s.mem k (k + (dcEs d).length) i w) :
    ∃ n, n < R.nn ∧ w = R.N n ∧ st.expr i = .ok (R.ab n) := by
  obtain ⟨j, j1, j2, j3, j4⟩ := hw
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le j1
  have hj : j < (dcEs d).length := by omega
  obtain ⟨n, n1, n2, n3⟩ := h.prs j hj
  have i1 := h.idx _ hi
  have i2 := h.idx _ (List.getElem_mem hj)
  obtain ⟨p1, p2⟩ := pairW_out (i := (dcEs d)[j]) (w := R.N n) (by omega) (hN n n1)
  rw [n2, p1] at j3
  rw [n2, p2] at j4
  have e : (dcEs d)[j] = i := nw_inj' (by omega) (by omega) j3
  exact ⟨n, n1, j4, e ▸ n3⟩

/-- The nodes are 32-bit words. -/
theorem Iv3.n32 (h : Iv3 R env g s) : ∀ n, n < R.nn → (R.N n).toNat < 2 ^ 32 := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, h1, h2, -, -, -, -, -, h6⟩ := h
  intro n hn
  have := h6.hi n (by omega); have := h6.bB
  rw [← h2 n hn]; omega

/-- The reader's bounds at a saved record. -/
theorem Rw3.rcC (h : Rw3 R s.mem r D a k l d st) (hP : ∀ v s, X (nm [69, 114, 114]) v s) : RcC C X RcS (nw a) (l.length + 65) (l.length + 1) s where
  A := R.hA
  P := hP 15
  cap := hP 11
  dec := hP 17
  ok := by
    have an : (nw a).toNat = a := nw64 (by have := h.hi; omega)
    have h1 := h.hi; have h2 := h.lo
    refine ⟨by rw [an]; omega, fun j hj => R.hA _ ?_ ?_ ?_⟩ <;>
    · have e := off_nat (p := nw a) (k := j) (by omega)
      have := align8_toNat (nw a + nw j); omega
  dis := fun q hq c => by
    have an : (nw a).toNat = a := nw64 (by have := h.hi; omega)
    have h1 := h.hi; have h2 := h.lo
    have := c.num; unfold InR at hq; omega
  zn := by omega
  z0 := h.z
  q := .inl rfl

theorem declOf_thm {cv : CVRec} {v : Nat} {c : ConstantVal} {e : Expr} (h : declOf st.lk (.thm cv v) = .ok (.inl D)) (h1 : cvOfF st.name st.level st.expr cv = .ok c) (h2 : st.expr v = .ok e) : D = .thmDecl c e := by
  have : declOf st.lk (.thm cv v) = .ok (.inl (.thmDecl c e)) := by
    show declOfF st.name st.level st.expr _ = _
    unfold declOfF; rw [h1]; simp only [h2]; rfl
  rw [h] at this
  exact Sum.inl.inj (Except.ok.inj this)

theorem declOf_opaq {cv : CVRec} {v : Nat} {c : ConstantVal} {e : Expr} (h : declOf st.lk (.opaq cv v false) = .ok (.inl D)) (h1 : cvOfF st.name st.level st.expr cv = .ok c) (h2 : st.expr v = .ok e) : D = .opaqueDecl c e := by
  have : declOf st.lk (.opaq cv v false) = .ok (.inl (.opaqueDecl c e)) := by
    show declOfF st.name st.level st.expr _ = _
    unfold declOfF; rw [h1]; simp only [h2]; rfl
  rw [h] at this
  exact Sum.inl.inj (Except.ok.inj this)

theorem declOf_defn {cv : CVRec} {v : Nat} {hh : HintsRec} {c : ConstantVal} {e : Expr} (h : declOf st.lk (.defn cv v hh "safe") = .ok (.inl D)) (h1 : cvOfF st.name st.level st.expr cv = .ok c) (h2 : st.expr v = .ok e) :
    D = .defnDecl c e (hintOf hh) := by
  have : declOf st.lk (.defn cv v hh "safe") = .ok (.inl (.defnDecl c e (hintOf hh))) := by
    show declOfF st.name st.level st.expr _ = _
    unfold declOfF; dsimp only; rw [h1]; simp only [h2]; cases hh <;> rfl
  rw [h] at this
  exact Sum.inl.inj (Except.ok.inj this)

/-- **The declarations that a gate of its own checks**: a definition of an operation, a compiler-trust opaque. -/
def GateD : Declaration → Prop
  | .defnDecl cv _ _ => natOpName cv.name = true
  | .opaqueDecl cv _ => cv.name ∈ reduceOpNames
  | _ => False

variable {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}

set_option maxRecDepth 8000 in
/-- **The second reading of a record with a value**, at a name without a gate; the other kinds are asked for. -/
theorem rec3_val {V : Type w} [ConLeche.SetTheory V] {Q : W → St σ → Prop} (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) {kd : W} (hS : s.mem 68719484768 ≠ 0 → StoOk env D)
    (hng : ¬ GateD D) (hO : ∀ {e s d e' s' L}, NM.L2.Oth2 V e s d e' s' L → Qr e s d e' s' L)
    (hI : kd = 6 → wp (Nm.l_fe_r_ind C (nw a)) Q X s.dec) (hAx : ∀ cv u, d ≠ .ax cv u) (hQt : ∀ cv y, d ≠ .quot cv y)
    (hQ : ∀ s' env' g', StpM V (RecS R.cmp) Qr Tr pins (s.mem 68719484768 = 0) env g D env' g' → Iv3 R env' g' s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → Q (nw a + nw (l.length + 1)) s') :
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
  have rk0 : ∀ {s1 : St σ}, FF RcS s.dec s1 → s1.mem 68719484768 ≠ 0 → s.mem 68719484768 ≠ 0 := fun f c => by rwa [kp f _ (by unfold Kp3; decide)] at c
  have fin : ∀ {s1 s2 : St σ} {env' g'}, FF RcS s.dec s1 → StpM V (RecS R.cmp) Qr Tr pins (s.mem 68719484768 = 0) env g D env' g' → Iv3 R env' g' s2 → SameF s1.ffi s2.ffi → (∀ q, Kp3 q → s2.mem q = s1.mem q) → Q (nw a + nw (l.length + 1)) s2 :=
    fun f a1 a2 a3 a4 => hQ _ _ _ a1 a2 (by rw [show s.ffi = _ from f.ffi.symm]; exact a3) fun q hq => (a4 q hq).trans (kp f q hq)
  refine rread3_wp R.hctx (hw.rcC R.hE) R.hE h0 hw.ln hI (fun cv v s1 e1 D1 hv => ?_) (fun cv v hh y r f s1 e1 D1 hv hr => ?_) (fun cv v u s1 e1 D1 hv => ?_) (fun cv c ws ty s1 e1 => absurd e1 (hAx _ _)) fun cv y u c ws ty s1 e1 => absurd e1 (hQt _ _)
  · have ec : cvD d = some cv := by rw [e1]; rfl
    have ed : dcEs d = [cv.type, v] := by rw [e1]; rfl
    refine val3_wp V (iv D1.ff) (p3 D1.ff) (nmf := st.name) (lvf := st.level) (exf := st.expr) (mk := fun cv _ => thmC cv) D1.args D1.lt D1.len D1.hn (nm3 D1.ff cv ec) (fun i hi => nd D1.ff i (by rw [ed]; exact hi)) (fun _ _ _ _ _ => ⟨fun c => absurd c (by decide), fun c => absurd c (by decide)⟩) (fun c cvp value _ e2 e3 => by
        obtain rfl := declOf_thm (e1 ▸ hw.dc) e2 e3
        exact (hS (rk0 D1.ff c)).1 _ _ (.inl rfl)) ⟨by decide, by decide, by decide⟩ (.inl ⟨rfl, rfl⟩)
      (fun s2 cvp value g' _ e2 e3 hG gv vq iv2 f2 kp2 _ => ?_) fun s2 cvp value c _ e2 e3 iv2 f2 kp2 => ?_
    rotate_left
    · obtain rfl := declOf_thm (e1 ▸ hw.dc) e2 e3
      exact fin D1.ff ⟨StoD.k ⟨⟨[], _, .nil (P := fun _ => True) fun _ => trivial⟩, (hS (rk0 D1.ff c)).2.1⟩, fun z => absurd z (rk0 D1.ff c)⟩ iv2 f2 kp2
    obtain rfl := declOf_thm (e1 ▸ hw.dc) e2 e3
    exact fin D1.ff (Stp.m ((vq.thm hG).imp fun _ q => .oth (hO q) (.of ⟨hG, gv⟩ (.inl rfl)))) iv2 f2 kp2
  · have ec : cvD d = some cv := by rw [e1]; rfl
    have ed : dcEs d = [cv.type, v] := by rw [e1]; rfl
    obtain ⟨f1, f2, f3, f4⟩ := hint_ok hr
    have safe : (if y = "safe" then (0 : W) else 1) = 0 → y = "safe" := fun hu => by
      by_cases c : y = "safe"
      · exact c
      · rw [ite_eq_right c] at hu; exact absurd hu (by decide)
    refine val3_wp V (iv D1.ff) (p3 D1.ff) (nmf := st.name) (lvf := st.level) (exf := st.expr) (mk := fun cv v => defnC cv v (hintOf hh)) D1.args D1.lt D1.len D1.hn (nm3 D1.ff cv ec) (fun i hi => nd D1.ff i (by rw [ed]; exact hi)) (fun cvp value hu e2 e3 => ⟨fun _ => by
        obtain rfl := safe hu
        obtain rfl := declOf_defn (e1 ▸ hw.dc) e2 e3
        exact Bool.eq_false_iff.mpr hng, fun c => absurd c (by decide)⟩) (fun c cvp value hu e2 e3 => by
        obtain rfl := safe hu
        obtain rfl := declOf_defn (e1 ▸ hw.dc) e2 e3
        exact (hS (rk0 D1.ff c)).1 _ _ (.inr (.inl ⟨_, rfl⟩))) f1
      (.inr (.inr ⟨hintOf hh, rfl, rfl, f2, f3, f4⟩)) (fun s2 cvp value g' hu e2 e3 hG gv vq iv2 f2 kp2 _ => ?_) fun s2 cvp value c hu e2 e3 iv2 f2 kp2 => ?_
    rotate_left
    · obtain rfl := safe hu
      obtain rfl := declOf_defn (e1 ▸ hw.dc) e2 e3
      exact fin D1.ff ⟨StoD.k ⟨⟨[], _, .nil (P := fun _ => True) fun _ => trivial⟩, (hS (rk0 D1.ff c)).2.1⟩, fun z => absurd z (rk0 D1.ff c)⟩ iv2 f2 kp2
    obtain rfl := safe hu
    obtain rfl := declOf_defn (e1 ▸ hw.dc) e2 e3
    exact fin D1.ff (Stp.m ((vq.defn hG gv).imp fun _ q => .oth (hO q) (.of ⟨hG, gv⟩ (.inr (.inl ⟨_, rfl⟩))))) iv2 f2 kp2
  · have ec : cvD d = some cv := by rw [e1]; rfl
    have ed : dcEs d = [cv.type, v] := by rw [e1]; rfl
    refine val3_wp V (iv D1.ff) (p3 D1.ff) (nmf := st.name) (lvf := st.level) (exf := st.expr) (mk := fun cv _ => .axiomInfo cv) D1.args D1.lt D1.len D1.hn (nm3 D1.ff cv ec) (fun i hi => nd D1.ff i (by rw [ed]; exact hi)) (fun cvp value hu e2 e3 => ⟨fun c => absurd c (by decide), fun _ => by
        have hy : u = false := by cases u; rfl; exact absurd hu (by decide)
        subst hy
        obtain rfl := declOf_opaq (e1 ▸ hw.dc) e2 e3
        exact hng⟩) (fun c cvp value hu e2 e3 => by
        have hy : u = false := by cases u; rfl; exact absurd hu (by decide)
        subst hy
        obtain rfl := declOf_opaq (e1 ▸ hw.dc) e2 e3
        exact (hS (rk0 D1.ff c)).1 _ _ (.inr (.inr rfl))) ⟨by decide, by decide, by decide⟩ (.inr (.inl ⟨rfl, rfl⟩))
      (fun s2 cvp value g' hu e2 e3 hG gv vq iv2 f2 kp2 nw => ?_) fun s2 cvp value c hu e2 e3 iv2 f2 kp2 => ?_
    rotate_left
    · have hy : u = false := by cases u; rfl; exact absurd hu (by decide)
      subst hy
      obtain rfl := declOf_opaq (e1 ▸ hw.dc) e2 e3
      exact fin D1.ff ⟨StoD.k ⟨⟨[], _, .nil (P := fun _ => True) fun _ => trivial⟩, (hS (rk0 D1.ff c)).2.1⟩, fun z => absurd z (rk0 D1.ff c)⟩ iv2 f2 kp2
    have hy : u = false := by cases u; rfl; exact absurd hu (by decide)
    subst hy
    obtain rfl := declOf_opaq (e1 ▸ hw.dc) e2 e3
    exact fin D1.ff (Stp.m ((vq.opq hG gv nw).imp fun _ q => .oth (hO q) (.of ⟨hG, gv⟩ (.inr (.inr rfl))))) iv2 f2 kp2
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rec3_val
