import ConPanqueque.Lift.Trial.FyPut

/-!
# Trial: the verdict memo of `check_lam`

**`ChRep`**: the table `T_CHKM` holds the model's memo `chk`: under (λ-type, reduced type) a word that is not 0 and whose bit 0 is the verdict.
**`ChIn`**: a service that holds it and lets it change.  **`chk_get_wp`**, **`chk_put_wp`**.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open NM.L2 (FCell AtomOps InstOps LvlCmp State VOK VRec T2 Pend2 TKey Tabs setT nodeRow)

variable {σ : Type}

/-- The entries of `chk`. -/
abbrev CEnt := ((Nat × Nat) × Nat) × Bool

def ChOwn (q : W) : Prop := T64.Own nCHKM.d nCHKM.p 26 q

theorem ChOwn.num {q : W} (h : ChOwn q) : (68719481664 ≤ q.toNat ∧ q.toNat < 68719481728) ∨ (214482026496 ≤ q.toNat ∧ q.toNat < 216629510144) := by
  have e1 : nCHKM.d.toNat = 68719481664 := rfl
  have e2 : nCHKM.p.toNat = 214482026496 := rfl
  unfold ChOwn T64.Own at h; omega

theorem ChOwn.sep {q : W} (h : ChOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ ¬ MemoA q ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q ∧ ¬ SubOwn q ∧ ¬ LspOwn q ∧ ¬ FyOwn q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, ?_, fun c => by unfold AreaCt at c; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega,
    fun c => by have := c.num; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega⟩
  · rintro (c | c | c | c | c | c | c | rfl | rfl)
    · have := c.cases; omega
    · unfold AreaC at c; omega
    · unfold AreaN at c; omega
    · unfold AreaFC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT SSBn at c; omega
    · omega
    · omega
  · have := c.imp LvA.num Lit.LtA.num; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; omega
  · rintro (c | c | rfl) <;> omega

theorem ChOwn.out {q : W} (h : ChOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL :=
  ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, fun e => h.sep.2.2.2.1 (.inr (.inr e))⟩

theorem layCHKM {C : Ctx} (hD : DomL C) : T64.Lay C nCHKM.d nCHKM.p 26 := lay16 hD.reg (by decide)

/-- The key of a verdict. -/
def ckW (I : IdMap) (k : (Nat × Nat) × Nat) : W := pair (I.T k.1.1 k.1.2) (I.V k.2)

/-- The word `w` holds the verdict `r`. -/
def VerW (w : W) (r : Bool) : Prop := w ≠ 0 ∧ w &&& 1 = if r then 1 else 0

structure ChRep (C : Ctx) (m : W → W) (I : IdMap) (fs : State) : Prop where
  kok : ∀ p ∈ fs.c.t.chk, I.T p.1.1.1 p.1.1.2 ≠ 0 ∧ VOK fs p.1.2
  map : ∃ h, T64.Map64 C m nCHKM.d nCHKM.p 26 h ∧ (∀ x, h x ≠ 0 → ∃ k r, NM.assoc k fs.c.t.chk = some r ∧ x = ckW I k) ∧
    ∀ k r, NM.assoc k fs.c.t.chk = some r → VerW (h (ckW I k)) r

theorem ChRep.keep {C : Ctx} (hD : DomL C) {m m' : W → W} {I I' : IdMap} {fs fs' : State} (h : ChRep C m I fs) (hx : IdExt I I' fs) (hle : fs.Le fs') (e1 : fs'.c.t.chk = fs.c.t.chk)
    (hm : ∀ q, ChOwn q → m' q = m q) : ChRep C m' I' fs' := by
  have hk : ∀ {k r}, NM.assoc k fs.c.t.chk = some r → ckW I' k = ckW I k := fun q => by
    obtain ⟨a, b⟩ := h.kok _ (NM.assoc_mem q)
    unfold ckW; rw [hx.T _ _ a, hx.V _ b.2]
  obtain ⟨M, h1, h2, h3⟩ := h.map
  refine ⟨fun p hp => ?_, M, h1.frame (layCHKM hD) hm, fun x hx' => ?_, fun k r q => ?_⟩
  · rw [e1] at hp
    obtain ⟨a, b⟩ := h.kok p hp
    exact ⟨by rw [hx.T _ _ a]; exact a, vokUp hle b⟩
  · obtain ⟨k, r, a, b⟩ := h2 x hx'
    exact ⟨k, r, by rw [e1]; exact a, b.trans (hk a).symm⟩
  · rw [e1] at q; rw [hk q]; exact h3 k r q

/-- The model's memo is `l`. -/
def setCh (l : List CEnt) (t : Tabs) : Tabs := { t with chk := l }

/-! ### The service -/

structure ChStep (m m' : W → W) (fs fs' : State) : Prop where
  le : fs.Le fs'
  tab : ∃ l, fs' = setT (setCh l) fs
  out : ∀ q, ¬ ChOwn q → m' q = m q

structure ChIn (C : Ctx) (T : RestSvc σ AtA) : Prop where
  get : ∀ {g m φ I fs}, T.J g m φ I fs → ChRep C m I fs
  put : ∀ {g m m' φ φ' I fs fs'}, T.J g m φ I fs → SameF φ φ' → ChStep m m' fs fs' → ChRep C m' I fs' → T.J g m' φ' I fs'

def ChFree (T : RestSvc σ AtA) : Prop := ∀ {g m m' φ φ' I fs fs'}, T.J g m φ I fs → SameF φ φ' → ChStep m m' fs fs' → T.J g m' φ' I fs'

theorem rest_chk {fs fs' : State} (h : restT fs'.c.t = restT fs.c.t) : fs'.c.t.chk = fs.c.t.chk := show (restT _).chk = (restT _).chk from by rw [h]

def _root_.ConPanqueque.Lift.Stores.RestSvc.withCh (T : RestSvc σ AtA) (C : Ctx) (hD : DomL C) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ ChRep C m I fs
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep hD h2 h3 (rest_chk h5) fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

theorem chIn_withCh {C : Ctx} {hD : DomL C} {T : RestSvc σ AtA} (h : ChFree T) : ChIn C (T.withCh C hD) := ⟨fun h => h.2, fun hj h1 h2 h3 => ⟨h hj.1 h1 h2, h3⟩⟩

theorem chFree_tyBase {C : Ctx} (hD : DomL C) (ch : W) : ChFree (tyBase (σ := σ) C hD ch) := fun hj _ h2 => by
  obtain ⟨l, rfl⟩ := h2.tab
  exact TyRep.keep hD hj (IdExt.refl _ _) h2.le rfl rfl rfl (fun _ => rfl) fun q hq => h2.out q fun c => c.sep.2.2.2.2.2.2.1 hq

/-! ### The layers below -/

section
variable {C : Ctx} {hD : DomL C} {e : List Ent}

theorem ChFree.withFy {T : RestSvc σ AtA} (h : ChFree T) : ChFree (T.withFy C hD e) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by
  obtain ⟨l, rfl⟩ := h2.tab
  exact hj.2.keep hD (IdExt.refl _ _) h2.le rfl rfl (fun _ => rfl) rfl fun q hq => h2.out q fun c => c.sep.2.2.2.2.2.2.2.2.2 hq⟩

theorem LeqFree.withCh {T : RestSvc σ AtA} (h : LeqFree T) : LeqFree (T.withCh C hD) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl fun q hq => h2 q hq.sep.2.2.2.2.2.1⟩

theorem ClsFree.withCh {T : RestSvc σ AtA} (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withCh C hD) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl fun q hq => hm q hq.sep.2.2.2.1⟩
  c {g m m' φ I fs w x} hj hw hs := by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
    obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ ha (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    exact ⟨h.c hj.1 hw hs, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl fun q hq => h2 q fun e => hq.sep.2.2.2.2.1 (e ▸ ha)⟩

theorem LspFree.withCh {T : RestSvc σ AtA} (h : LspFree T) : LspFree (T.withCh C hD) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl fun q hq => h2 q hq.sep.2.2.2.2.2.2.2.2.1⟩

theorem SubFree.withCh {T : RestSvc σ AtA} (h : SubFree T) : SubFree (T.withCh C hD) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl fun q hq => h2 q hq.sep.2.2.2.2.2.2.2.1⟩

theorem TyIn.withCh {T : W → RestSvc σ AtA} (h : TyIn C T) : TyIn C fun ch => (T ch).withCh C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep hD (IdExt.refl _ _) h2.le (by have q := congrArg Tabs.chk h2.rest; exact q)
    fun q hq => h2.out q hq.sep.2.2.2.1 hq.sep.2.2.2.2.2.2.1⟩⟩

theorem FyIn.withCh {T : List Ent → RestSvc σ AtA} (h : FyIn C T) : FyIn C fun e => (T e).withCh C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    have hle := h2.le
    have ho := h2.out
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.keep hD (IdExt.refl _ _) hle rfl fun q hq => ho q (fun c => hq.sep.1 (.inl c)) hq.sep.2.2.2.2.2.2.2.2.2⟩⟩
end

/-! ### The layers above -/

section
variable {C : Ctx} {T : RestSvc σ AtA}

theorem ChIn.withLeq (h : ChIn C T) (hD : DomL C) : ChIn C (T.withLeq C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.frame hD (.refl _) fun q hq => h2.out q fun c => c.sep.2.2.2.2.2.1 hq⟩⟩

theorem ChIn.withCt (h : ChIn C T) {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} : ChIn C (T.withCt C S Lp Rl nn) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.keep rfl (.refl _) fun q hq => h2.out q fun c => c.sep.2.2.2.2.1 hq⟩⟩

theorem ChIn.withCls (h : ChIn C T) {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} : ChIn C (T.withCls C ops io cmp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep ⟨h2.le, by obtain ⟨l, rfl⟩ := h2.tab; rfl⟩ (fun _ => rfl) fun q hq => h2.out q fun c => c.sep.2.2.2.2.1 hq⟩⟩

theorem ChIn.withCfg {F : W → W} (h : ChIn C T) : ChIn C (T.withCfg C F) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.keep h1 (.refl _) fun q hq => h2.out q fun c => by have := c.num; unfold Lit.AreaG at hq; omega⟩⟩

theorem ChIn.withLsp (h : ChIn C T) {c : Lsp} : ChIn C (T.withLsp c) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.frame fun q hq => h2.out q fun c => c.sep.2.2.2.2.2.2.2.2.1 hq⟩⟩

theorem ChIn.withSub (h : ChIn C T) (hD : DomL C) : ChIn C (T.withSub C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.frame hD fun q hq => h2.out q fun c => c.sep.2.2.2.2.2.2.2.1 hq⟩⟩
end

/-! ### In the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- λ-type rows are different words. -/
theorem EPre.T_inj (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f n' f' : Nat} (h0 : I.T n f ≠ 0) (h0' : I.T n' f' ≠ 0) (e : I.T n f = I.T n' f') : n = n' ∧ f = f' := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  obtain ⟨-, ⟨a1, a2⟩, a3⟩ := hM.st.vf.tys n f h0
  obtain ⟨-, ⟨b1, b2⟩, b3⟩ := hM.st.vf.tys n' f' h0'
  rw [e, b3] at a3
  injection a3 with _ c1 c2 _
  exact ⟨hM.idr.N_inj _ _ a1 b1 c1.symm, hM.idr.F_inj _ _ a2 b2 c2.symm⟩

theorem EPre.ck_inj (hT : ChIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {k k' : (Nat × Nat) × Nat} (h1 : I.T k.1.1 k.1.2 ≠ 0 ∧ VOK fs k.2) (h2 : I.T k'.1.1 k'.1.2 ≠ 0 ∧ VOK fs k'.2)
    (e : ckW I k = ckW I k') : k = k' := by
  obtain ⟨e1, e2⟩ := pair_inj (h.tlt h1.1) (h.vlt h1.2) (h.tlt h2.1) (h.vlt h2.2) e
  obtain ⟨q1, q2⟩ := h.T_inj h1.1 h2.1 e1
  exact Prod.ext (Prod.ext q1 q2) (h.V_inj h1.2 h2.2 e2)

theorem EPre.ck_ne (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {k : (Nat × Nat) × Nat} (h1 : I.T k.1.1 k.1.2 ≠ 0 ∧ VOK fs k.2) : ckW I k ≠ 0 := fun q => by
  have q := congrArg BitVec.toNat q
  rw [ckW, pair_toNat (h.tlt h1.1) (h.vlt h1.2), show (0 : W).toNat = 0 from rfl] at q
  exact h.V_ne h1.2 (BitVec.eq_of_toNat_eq (by rw [show (0 : W).toNat = 0 from rfl]; omega))

/-- **The memo is read.** -/
theorem chk_get_wp (hT : ChIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f w : Nat} (h0 : I.T n f ≠ 0) (hw : VOK fs w) :
    wp (Nm.l_tab_get C 68719481664 (pair (I.T n f) (I.V w))) (fun x s' => (match NM.assoc ((n, f), w) fs.c.t.chk with | none => x = 0 | some r => VerW x r) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  have hR := hT.get h.tab
  obtain ⟨M, h1, h2, h3⟩ := hR.map
  refine (T64.tab_get_wp (d := nCHKM.d) (p := nCHKM.p) (cap := 26) (k := ckW I ((n, f), w)) (layCHKM hD) h1 (h.ck_ne ⟨h0, hw⟩)).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨rfl, e1, e2⟩
  refine ⟨?_, e1, e2⟩
  cases a : NM.assoc ((n, f), w) fs.c.t.chk with
  | some r => exact h3 _ r a
  | none =>
    show M _ = 0
    refine Decidable.byContradiction fun q => ?_
    obtain ⟨k, r, b1, b2⟩ := h2 _ q
    obtain rfl := h.ck_inj hT ⟨h0, hw⟩ (hR.kok _ (NM.assoc_mem b1)) b2
    rw [a] at b1; cases b1

/-- A service that holds nothing. -/
def svcTrue (A : W → Prop) : RestSvc σ A := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ _ _ _ _ => trivial, fun _ => trivial⟩

/-- **An entry is written.** -/
theorem chk_put_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : ChIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f w : Nat} (h0 : I.T n f ≠ 0) (hw : VOK fs w) {x : W} {r : Bool}
    (hx : VerW (lo32 x) r) : wp (Nm.l_tab_put C 68719481664 (pair (I.T n f) (I.V w)) x) (fun _ s' =>
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I (setT (setCh ((((n, f), w), r) :: fs.c.t.chk)) fs)) X s := by
  have hR := hT.get h.tab
  obtain ⟨M, h1, h2, h3⟩ := hR.map
  have hk : I.T n f ≠ 0 ∧ VOK fs w := ⟨h0, hw⟩
  have hd : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  refine (T64.tab_put_wp (d := nCHKM.d) (p := nCHKM.p) (cap := 26) (k := ckW I ((n, f), w)) (fun s => h.evc.hX _ s) (layCHKM hD) h1 (h.ck_ne hk) hd).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨p1, p2, p3⟩
  have hle : fs.Le (setT (setCh ((((n, f), w), r) :: fs.c.t.chk)) fs) := (NM.L2.setT_spec h.wf h.cok _).1
  have hN : ChRep C s'.mem I (setT (setCh ((((n, f), w), r) :: fs.c.t.chk)) fs) := by
    refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun e => by rw [e]; exact ⟨hk.1, vokUp hle hk.2⟩) fun hp => ⟨(hR.kok p hp).1, vokUp hle (hR.kok p hp).2⟩, _, p2, fun y hy => ?_, fun k r' q => ?_⟩
    · by_cases q : y = ckW I ((n, f), w)
      · exact ⟨((n, f), w), r, by show NM.assoc _ (_ :: _) = _; rw [NM.assoc, ite_eq_left rfl], q⟩
      · unfold T64.fset at hy; rw [ite_eq_right q] at hy
        obtain ⟨k, r', a1, a2⟩ := h2 y hy
        exact ⟨k, r', by show NM.assoc _ (_ :: _) = _; rw [NM.assoc, ite_eq_right fun e => q (by rw [a2, e])]; exact a1, a2⟩
    · have q : NM.assoc k ((((n, f), w), r) :: fs.c.t.chk) = some r' := q
      rw [NM.assoc] at q
      unfold T64.fset
      by_cases e : ((n, f), w) = k
      · subst e
        rw [ite_eq_left rfl] at q ⊢
        cases q; exact hx
      · rw [ite_eq_right e] at q
        rw [ite_eq_right fun c => e (h.ck_inj hT (hR.kok _ (NM.assoc_mem q)) hk c).symm]
        exact h3 k r' q
  have st1 := h.own (T' := svcTrue _) (s' := s') hV p1 (O := ChOwn) (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.out.2.2⟩) p3 trivial
  have hc := st1.pre.cols
  have st2 := (st1.pre.tyw (s' := s') (ty' := ty) (T' := T) hV (setCh ((((n, f), w), r) :: fs.c.t.chk)) (SameF.refl _) (fun _ _ _ q => q) (fun _ _ _ => rfl) ⟨rfl, rfl⟩ rfl rfl rfl
    (hc.tyw rfl rfl rfl rfl rfl rfl (fun v hv => hc.zero 3 v hv) (fun _ _ _ => rfl) rfl) (hT.put h.tab p1 ⟨hle, ⟨_, rfl⟩, p3⟩ hN)).2
  exact st1.trans' st2
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.chk_get_wp
#print axioms ConPanqueque.Lift.Stores.chk_put_wp
