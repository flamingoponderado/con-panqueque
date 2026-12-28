import ConPanqueque.Lift.Trial.FyTab

/-!
# Trial: the tables of full inference as a service

**`FyIn C Tf`**: the services `Tf e` hold `FyRep` with the pending entries `e` and let it change; the layers of the engine's tables keep this.
**`EPre.fyw`**: a step of the engine that writes these tables.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open NM.L2 (FCell AtomOps InstOps LvlCmp State VOK VRec T2 Pend2 TKey Tabs setT)

variable {σ : Type}

/-- The entries of `tyf`. -/
abbrev Ent := TKey × (T2 × Pend2)

/-- The model's memo is `l`. -/
def setTf (l : List Ent) (t : Tabs) : Tabs := { t with tyf := l }

theorem rest_tyf {fs fs' : State} (h : restT fs'.c.t = restT fs.c.t) : fs'.c.t.tyf = fs.c.t.tyf := show (restT _).tyf = (restT _).tyf from by rw [h]

theorem Gh.put_ne (g : Gh) {c c' : Nat} (v u : Nat) (w : W) (h : c' ≠ c) : (g.put c v w).col c' u = g.col c' u := ite_eq_right fun e => h e.1

/-- What a step on these tables changes: the types of the nodes, the column 5, the model's memo. -/
structure FyStep (g g' : Gh) (m m' : W → W) (fs fs' : State) : Prop where
  le : fs.Le fs'
  tab : ∃ l, fs' = setT (setTf l) fs
  col : ∀ c v, c ≠ 5 → g'.col c v = g.col c v
  out : ∀ q, ¬ AreaS q → ¬ FyOwn q → m' q = m q

/-- **The services `T e` hold the tables** with the pending entries `e`. -/
structure FyIn (C : Ctx) (T : List Ent → RestSvc σ AtA) : Prop where
  get : ∀ {e g m φ I fs}, (T e).J g m φ I fs → FyRep C g m I fs e
  put : ∀ {e e' g g' m m' φ φ' I fs fs'}, (T e).J g m φ I fs → SameF φ φ' → FyStep g g' m m' fs fs' → FyRep C g' m' I fs' e' → (T e').J g' m' φ' I fs'

/-- Tables that such a step does not touch. -/
def FyFree (T : RestSvc σ AtA) : Prop :=
  ∀ {g g' m m' φ φ' I fs fs'}, T.J g m φ I fs → SameF φ φ' → FyStep g g' m m' fs fs' → T.J g' m' φ' I fs'

/-- **The tables `T` and those of full inference.** -/
def _root_.ConPanqueque.Lift.Stores.RestSvc.withFy (T : RestSvc σ AtA) (C : Ctx) (hD : DomL C) (e : List Ent) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ FyRep C g m I fs e
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep hD h2 h3 h4 (rest_tyf h5)
    (fun v => h6.col 5 v (by decide) (by decide) (by decide) (by decide)) h6.ty fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, { h.2 with }⟩

theorem fyIn_withFy {C : Ctx} {hD : DomL C} {T : RestSvc σ AtA} (h : FyFree T) : FyIn C (T.withFy C hD) :=
  ⟨fun h => h.2, fun hj h1 h2 h3 => ⟨h hj.1 h1 h2, h3⟩⟩

theorem fyFree_tyBase {C : Ctx} (hD : DomL C) (ch : W) : FyFree (tyBase (σ := σ) C hD ch) := fun {g g' m m' φ φ' I fs fs'} hj _ h2 => by
  obtain ⟨l, rfl⟩ := h2.tab
  exact TyRep.keep hD hj (IdExt.refl _ _) h2.le rfl rfl rfl (fun v => h2.col 3 v (by decide)) fun q hq => h2.out q (fun c => hq.sep.1 (.inl c)) fun c => c.sep.2.2.2.2.2.2.1 hq

/-! ### The other layers below -/

section
variable {C : Ctx} {hD : DomL C} {e : List Ent}

theorem LeqFree.withFy {T : RestSvc σ AtA} (h : LeqFree T) : LeqFree (T.withFy C hD e) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun _ => rfl) rfl fun q hq => h2 q hq.sep.2.2.2.2.2.1⟩

theorem ClsFree.withFy {T : RestSvc σ AtA} (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withFy C hD e) where
  v {g m m' φ I fs v w} hj hv hw hm := ⟨h.v hj.1 hv hw hm, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun u => by
    show (if 6 ≤ 5 ∧ u = v then (g.col 6 v ||| w) else g.col 5 u) = _
    exact ite_eq_right fun q => absurd q.1 (by decide)) rfl fun q hq => hm q hq.sep.2.2.2.1⟩
  c {g m m' φ I fs w x} hj hw hs := by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
    obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ ha (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    exact ⟨h.c hj.1 hw hs, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun _ => rfl) rfl fun q hq => h2 q fun e => hq.sep.2.2.2.2.1 (e ▸ ha)⟩

theorem LspFree.withFy {T : RestSvc σ AtA} (h : LspFree T) : LspFree (T.withFy C hD e) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun _ => rfl) rfl fun q hq => h2 q hq.sep.2.2.2.2.2.2.2.2⟩

theorem SubFree.withFy {T : RestSvc σ AtA} (h : SubFree T) : SubFree (T.withFy C hD e) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun _ => rfl) rfl fun q hq => h2 q hq.sep.2.2.2.2.2.2.2.1⟩

theorem SubIn.withFy {T : RestSvc σ AtA} (h : SubIn C T) : SubIn C (T.withFy C hD e) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun _ => rfl) rfl fun q hq => h3 q hq.sep.2.2.2.2.2.2.2.1⟩⟩

theorem TyIn.withFy {T : W → RestSvc σ AtA} (h : TyIn C T) : TyIn C fun ch => (T ch).withFy C hD e :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep hD (IdExt.refl _ _) h2.le h2.nodes (by have q := congrArg Tabs.tyf h2.rest; exact q)
    (fun v => h2.col 5 v (by decide)) h2.ty fun q hq => h2.out q hq.sep.2.2.2.1 hq.sep.2.2.2.2.2.2.1⟩⟩
end

/-! ### The layers above -/

section
variable {C : Ctx} {T : List Ent → RestSvc σ AtA}

theorem FyIn.withLeq (h : FyIn C T) (hD : DomL C) : FyIn C fun e => (T e).withLeq C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.frame hD (.refl _) fun q hq => h2.out q (fun c => (leqOwn_sep hq).1 (.inl c)) fun c => c.sep.2.2.2.2.2.1 hq⟩⟩

theorem FyIn.withCt (h : FyIn C T) {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} : FyIn C fun e => (T e).withCt C S Lp Rl nn :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.keep rfl (.refl _) fun q hq => h2.out q (fun c => hq.sep.1 (.inl c)) fun c => c.sep.2.2.2.2.1 hq⟩⟩

theorem FyIn.withCls (h : FyIn C T) {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} : FyIn C fun e => (T e).withCls C ops io cmp :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep ⟨h2.le, by obtain ⟨l, rfl⟩ := h2.tab; rfl⟩ (fun v => h2.col 6 v (by decide))
    fun q hq => h2.out q (fun c => hq.sep.1 (.inl c)) fun c => c.sep.2.2.2.2.1 hq⟩⟩

theorem FyIn.withCfg {F : W → W} (h : FyIn C T) : FyIn C fun e => (T e).withCfg C F :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    obtain ⟨l, rfl⟩ := h2.tab
    exact hj.2.keep h1 (.refl _) fun q hq => h2.out q (fun c => by have := c.cases; unfold Lit.AreaG at hq; omega) fun c => by have := c.num; unfold Lit.AreaG at hq; omega⟩⟩

theorem FyIn.withLsp (h : FyIn C T) {c : Lsp} : FyIn C fun e => (T e).withLsp c :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.frame fun q hq => h2.out q (fun c => hq.sep.1 (.inl c)) fun c => c.sep.2.2.2.2.2.2.2.2 hq⟩⟩

theorem FyIn.withSub (h : FyIn C T) (hD : DomL C) : FyIn C fun e => (T e).withSub C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.frame hD fun q hq => h2.out q (fun c => hq.sep.1 (.inl c)) fun c => c.sep.2.2.2.2.2.2.2.1 hq⟩⟩
end

/-! ### The step of the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- The columns of weak-head reduction do not see these writes. -/
theorem Cols.fyw {g g' : Gh} {m m' : W → W} {I : IdMap} {fs : State} (h : Cols C g m I fs) (l : List Ent)
    (hz : ∀ v, fs.vals.size ≤ v → g'.col 5 v = 0) (hg : ∀ c v, c ≠ 5 → g'.col c v = g.col c v) (hm : m' GFUEL = m GFUEL) (gl : g'.lcol = g.lcol) : Cols C g' m' I (setT (setTf l) fs) where
  zero c v hv := by
    by_cases q : c = 5
    · subst q; exact hz v hv
    · rw [hg c v q]; exact h.zero c v hv
  wcc v r v0 a c := by rw [hg 1 v (by decide)]; exact h.wcc v r v0 a c
  w v r v0 a c := by rw [hg 2 v (by decide)]; exact h.w v r v0 a c
  red v a := by rw [hg 4 v (by decide)]; exact h.red v a
  unf v a := by rw [hg 0 v (by decide)]; exact h.unf v a
  rwcc := h.rwcc
  rw := h.rw
  rred := h.rred
  runf := h.runf
  fixC k r := h.fixC k r
  fixW k r := h.fixW k r
  dom v n f' a := by rw [hg 1 v (by decide)]; exact h.dom v n f' a
  rdom := h.rdom
  ldom n f' := by rw [gl]; exact h.ldom n f'
  rlam := h.rlam
  burn := by show ld64 C m' GFUEL = _; rw [ld64, hm, ← ld64]; exact h.burn
  burnLt := h.burnLt

/-- **The engine writes the tables of full inference.**  (`Sv`, `F`, `cells`: the stores as they are before.) -/
theorem EPre.fyw (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) {e e' : List Ent} {ty ty' : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State} (l : List Ent)
    (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {Sv : ValSt} {F : FrSt} {cells : Array FCell} (hp : Pre (lvlSvc hctx hD hX slot S) cells nn ty b s I fs) (hF : FarTab C s.mem I cells)
    (hφ : SameF s.ffi s'.ffi) (hMa : Mach C s.mem I Sv F cells nn fs ty) (hM : Mach C s'.mem I Sv F cells nn fs ty') (hm : ∀ a, ¬ AreaS a → ¬ FyOwn a → s'.mem a = s.mem a)
    (gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool) (gl : ty'.lcol = ty.lcol) (gc : ∀ c v, c ≠ 5 → ty'.col c v = ty.col c v)
    (hR : FyRep C ty' s'.mem I (setT (setTf l) fs) e') :
    EStep (lvlSvc hctx hD hX slot S) (T e') nn ty b s.mem s.ffi I fs ty' s' I (setT (setTf l) fs) := by
  obtain ⟨-, hCo, hJ⟩ := h
  obtain ⟨hle, hwf, hcok⟩ := NM.L2.setT_spec hp.wf hp.cok (setTf l)
  have hg : Grow fs (setT (setTf l) fs) := ⟨fun _ _ q => q, Nat.le_refl _⟩
  have e1 := GSS_nat; have e2 := GEP_nat
  have e3 : nFAR.d.toNat = 68719481856 := rfl
  have e4 : nFAR.p.toNat = 220924477440 := rfl
  have e5 : GFC.toNat = 68719477792 := rfl
  have e6 : GFUEL.toNat = 68719477800 := rfl
  have o : ∀ a, (AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → s'.mem a = s.mem a := fun a ha => by
    refine hm a (fun q => ?_) fun q => q.sep.1 (.inr ha)
    have q := q.cases
    unfold AreaC AreaN AreaFC AreaL AreaK AreaT SSBn at ha
    rcases ha with p | p | p | p | p | p | p | p <;> first | omega | (rw [p] at q; omega)
  have hL : ∀ a, AtA a → s'.mem a = s.mem a := fun a ha => hm a (fun q => (lvlSvc hctx hD hX slot S).sep a ha (.inl q)) fun q => q.sep.2.1 ha
  have hfu : s'.mem GFUEL = s.mem GFUEL := hm _ (fun q => by have := q.cases; omega) fun q => q.out.2.2 rfl
  refine ⟨hφ, IdExt.refl _ _, rfl, hg, hle, gh, ⟨⟨cells, ⟨⟨⟨Sv, F, hM.setT _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.evm.hint.same hφ⟩,
    hp.evc, hp.top, hwf, hcok⟩, ?_⟩, hCo.fyw l hR.vz gc hfu gl, hT.put hJ hφ ⟨hle, ⟨l, rfl⟩, gc, hm⟩ hR⟩, fun a a1 a2 a3 => ?_⟩
  · exact hp.evm.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha])
  · exact hp.evm.frc.frame (IdExt.refl _ _) hg fun a ha => o a (by simp [ha])
  · exact hp.evm.nod.frame (fun n hn => hMa.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha])
  · exact (lvlSvc hctx hD hX slot S).frame _ _ _ hL hp.evm.lvl
  · exact (o _ (by simp)).trans hp.evm.ss
  · refine hF.frame hV.reg hp.evm.far (fun _ _ => rfl) fun q hq => hm q (fun c => ?_) fun c => c.sep.2.2.1 (.inr hq)
    have c := c.cases
    rcases hq with hq | hq
    · rw [hq] at c; omega
    · unfold T64.Own at hq; omega
  · have := hp.top.hi
    have q := align8_toNat a
    refine ld32_congr a2 (o _ (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold AreaT SSBn SSE at *; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.fyw
#print axioms ConPanqueque.Lift.Stores.FyIn.withCfg
#print axioms ConPanqueque.Lift.Stores.fyFree_tyBase
