import ConPanqueque.Lift.Trial.LamTy
import ConPanqueque.Lift.Trial.SubstEv

/-!
# Trial: the memo of the substitution

`T_SUB` is one table for all calls of `substm`: the key is the generation of the call (`G_SUBGEN`) and the value.  **`SubRep`**: between the calls no
key is of a later generation.  **`SubM`**: during the call of generation `g` the keys of this generation are the model's memo, and the pairs of the
substitution are in memory.  **`RestSvc.subM`**: the tables `T` during a call.  **`SubIn`**: a service that holds the idle table.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State VOK VRec NEnt Memo SigOK)

variable {σ : Type}

/-- The word of the generation. -/
def SUBG : W := 68719477896
theorem SUBG_nat : SUBG.toNat = 68719477896 := rfl

/-- The words of the memo. -/
def SubOwn (q : W) : Prop := T64.Own nSUB.d nSUB.p 26 q ∨ q = SUBG

theorem SubOwn.num {q : W} (h : SubOwn q) : (68719481920 ≤ q.toNat ∧ q.toNat < 68719481984) ∨ (221998219264 ≤ q.toNat ∧ q.toNat < 224145702912) ∨
    q.toNat = 68719477896 := by
  have e1 : nSUB.d.toNat = 68719481920 := rfl
  have e2 : nSUB.p.toNat = 221998219264 := rfl
  rcases h with h | h
  · unfold T64.Own at h; omega
  · rw [h]; exact .inr (.inr rfl)

/-- The words of the scratch pairs. -/
def LspA (q : W) : Prop := 152471339008 ≤ q.toNat ∧ q.toNat < 153545080832

/-- Words that the engine, the level store and the literals do not use. -/
theorem out_num {q : W} (n : (68719481920 ≤ q.toNat ∧ q.toNat < 68719481984) ∨ (221998219264 ≤ q.toNat ∧ q.toNat < 224145702912) ∨
    q.toNat = 68719477896 ∨ (152471339008 ≤ q.toNat ∧ q.toNat < 153545080832)) :
    ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ q ≠ GFUEL ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q := by
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, fun c => by subst c; omega, fun c => by unfold AreaCt at c; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega⟩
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

theorem out_E {q : W} (h1 : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP)) (h2 : ¬ AtA q) : ¬ AreaE AtA q := by
  rintro (c | c | c | c | c | c | c)
  all_goals first | exact h2 c | exact h1 (by simp [c])

theorem SubOwn.sep {q : W} (h : SubOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ q ≠ GFUEL ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q := out_num (by have := h.num; omega)
theorem LspA.sep {q : W} (h : LspA q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ q ≠ GFUEL ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q := out_num (by unfold LspA at h; omega)
theorem SubOwn.out {q : W} (h : SubOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL := ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, h.sep.2.2.2.1⟩
theorem LspA.out {q : W} (h : LspA q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL := ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, h.sep.2.2.2.1⟩
theorem LspA.sub {q : W} (h : LspA q) : ¬ SubOwn q := fun c => by have := c.num; unfold LspA at h; omega

theorem laySUB {C : Ctx} (hD : DomL C) : T64.Lay C nSUB.d nSUB.p 26 := lay16 hD.reg (by decide)
theorem subg_dom {C : Ctx} (hD : DomL C) : C.dom SUBG = true := hD.reg.glob _ (by decide) (by decide) (by decide)

/-- **The memo between the calls**: no key is of a later generation. -/
def SubRep (C : Ctx) (m : W → W) : Prop :=
  ∃ h g, T64.Map64 C m nSUB.d nSUB.p 26 h ∧ m SUBG = nw g ∧ g < 2 ^ 32 - 1 ∧ ∀ k, h k ≠ 0 → k.toNat / 2 ^ 32 ≤ g

theorem SubRep.frame {C : Ctx} (hD : DomL C) {m m' : W → W} (h : SubRep C m) (hm : ∀ q, SubOwn q → m' q = m q) : SubRep C m' := by
  obtain ⟨f, g, h1, h2, h3⟩ := h
  exact ⟨f, g, h1.frame (laySUB hD) fun q hq => hm q (.inl hq), (hm _ (.inr rfl)).trans h2, h3⟩

/-- **The pairs of a substitution in memory.** -/
structure PairsAt (C : Ctx) (m : W → W) (V : Nat → W) (ps : W) (τ : List (Nat × Nat)) : Prop where
  al : ps.toNat % 8 = 0
  lo : 152471339008 ≤ ps.toNat
  hi : ps.toNat + 8 * τ.length ≤ 153545080832
  lv : ∀ p ∈ τ, p.1 < 2 ^ 32
  rd : ∀ (i : Nat) p, τ[i]? = some p → ld32 C m (ps + BitVec.ofNat 64 (8 * i)) = some (nw p.1) ∧ ld32 C m (ps + BitVec.ofNat 64 (8 * i) + 4) = some (V p.2)

theorem PairsAt.nat {C : Ctx} {m : W → W} {V : Nat → W} {ps : W} {τ : List (Nat × Nat)} (h : PairsAt C m V ps τ) {i : Nat} (hi : i ≤ τ.length) :
    (ps + BitVec.ofNat 64 (8 * i)).toNat = ps.toNat + 8 * i := by
  have := h.hi; have := h.lo
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem PairsAt.frame {C : Ctx} {m m' : W → W} {V V' : Nat → W} {ps : W} {τ : List (Nat × Nat)} (h : PairsAt C m V ps τ) (hV : ∀ p ∈ τ, V' p.2 = V p.2)
    (hm : ∀ q, LspA q → m' q = m q) : PairsAt C m' V' ps τ := by
  refine ⟨h.al, h.lo, h.hi, h.lv, fun i p hp => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hp).1
  have a0 := h.nat (Nat.le_of_lt hi)
  have h1 := h.al; have h2 := h.lo; have h3 := h.hi
  have a4 : (ps + BitVec.ofNat 64 (8 * i) + 4).toNat = ps.toNat + 8 * i + 4 := by rw [← a0]; exact addK _ 4 (by omega)
  have b0 := align8_toNat (ps + BitVec.ofNat 64 (8 * i))
  have b4 := align8_toNat (ps + BitVec.ofNat 64 (8 * i) + 4)
  obtain ⟨r1, r2⟩ := h.rd i p hp
  exact ⟨(ld32_congr (by omega) (hm _ (by unfold LspA; omega))).trans r1,
    (ld32_congr (by omega) (hm _ (by unfold LspA; omega))).trans (r2.trans (congrArg some (hV p (List.mem_of_getElem? hp)).symm))⟩

def subKey (I : IdMap) (g v : Nat) : W := pair (nw g) (I.V v)

/-- **The memo during the call of generation `g`**: `mm` is the model's memo, `τ` the substitution. -/
structure SubM (C : Ctx) (g : Nat) (mm : Memo) (ps : W) (τ : List (Nat × Nat)) (m : W → W) (I : IdMap) (fs : State) : Prop where
  gen : m SUBG = nw g
  pos : 0 < g
  lt : g < 2 ^ 32 - 1
  sig : SigOK fs τ
  mok : ∀ p ∈ mm, VOK fs p.1 ∧ VOK fs p.2
  map : ∃ h, T64.Map64 C m nSUB.d nSUB.p 26 h ∧ (∀ k, h k ≠ 0 → k.toNat / 2 ^ 32 < g ∨ ∃ v r, NM.assoc v mm = some r ∧ k = subKey I g v) ∧
    ∀ v r, NM.assoc v mm = some r → h (subKey I g v) = I.V r
  prs : PairsAt C m I.V ps τ

section
variable {C : Ctx} {g : Nat} {mm : Memo} {ps : W} {τ : List (Nat × Nat)} {m m' : W → W} {I I' : IdMap} {fs fs' : State}

theorem assoc_inM {k r : Nat} {l : Memo} (h : NM.assoc k l = some r) : (k, r) ∈ l := NM.assoc_mem h

theorem SubM.keep (hD : DomL C) (h : SubM C g mm ps τ m I fs) (hx : IdExt I I' fs) (hle : fs.Le fs') (h1 : ∀ q, SubOwn q → m' q = m q)
    (h2 : ∀ q, LspA q → m' q = m q) : SubM C g mm ps τ m' I' fs' := by
  have hk : ∀ {v r}, NM.assoc v mm = some r → subKey I' g v = subKey I g v := fun {v r} q => by
    unfold subKey; rw [hx.V _ (h.mok _ (assoc_inM q)).1.2]
  obtain ⟨f, f1, f2, f3⟩ := h.map
  refine ⟨(h1 _ (.inr rfl)).trans h.gen, h.pos, h.lt, h.sig.mono hle, fun p hp => ⟨vokUp hle (h.mok p hp).1, vokUp hle (h.mok p hp).2⟩,
    ⟨f, f1.frame (laySUB hD) fun q hq => h1 q (.inl hq), fun k hk0 => (f2 k hk0).imp_right ?_, fun v r q => ?_⟩, h.prs.frame (fun p hp => hx.V _ (h.sig p hp).2) h2⟩
  · rintro ⟨v, r, q1, q2⟩; exact ⟨v, r, q1, by rw [hk q1]; exact q2⟩
  · rw [hk q, hx.V _ (h.mok _ (assoc_inM q)).2.2]; exact f3 v r q

/-- The call leaves an idle memo. -/
theorem SubM.rep (h : SubM C g mm ps τ m I fs) (hV : ∀ v, VOK fs v → (I.V v).toNat < 2 ^ 32) : SubRep C m := by
  obtain ⟨f, f1, f2, -⟩ := h.map
  refine ⟨f, g, f1, h.gen, h.lt, fun k hk => ?_⟩
  rcases f2 k hk with q | ⟨v, r, q1, rfl⟩
  · exact Nat.le_of_lt q
  · have a := hV v (h.mok _ (assoc_inM q1)).1
    have hg := h.lt
    have e : (nw g).toNat = g := nw_toNat (by omega)
    unfold subKey
    rw [pair_toNat (by omega) a, e]; omega

theorem subKey_hi {v : Nat} (hg : g < 2 ^ 32 - 1) (hV : (I.V v).toNat < 2 ^ 32) : (subKey I g v).toNat / 2 ^ 32 = g := by
  have e : (nw g).toNat = g := nw_toNat (by omega)
  unfold subKey
  rw [pair_toNat (by omega) hV, e]; omega

theorem subKey_inj {u v : Nat} (hg : g < 2 ^ 32 - 1) (hu : (I.V u).toNat < 2 ^ 32) (hv : (I.V v).toNat < 2 ^ 32) (h : subKey I g u = subKey I g v) : I.V u = I.V v := by
  have e : (nw g).toNat = g := nw_toNat (by omega)
  exact (pair_inj (by omega) hu (by omega) hv h).2

theorem subKey_ne {v : Nat} (h : SubM C g mm ps τ m I fs) (hV : (I.V v).toNat < 2 ^ 32) : subKey I g v ≠ 0 := fun e => by
  have := subKey_hi (I := I) (v := v) h.lt hV
  rw [e] at this
  have := h.pos
  simp at *; omega

/-- A new entry. -/
theorem SubM.add (h : SubM C g mm ps τ m I fs) (hV : ∀ v, VOK fs v → (I.V v).toNat < 2 ^ 32)
    (hj : ∀ u v, VOK fs u → VOK fs v → I.V u = I.V v → u = v) {v r : Nat} (hv : VOK fs v) (hr : VOK fs r) {f : W → W}
    (h1 : ∀ k, f k ≠ 0 → k.toNat / 2 ^ 32 < g ∨ ∃ v r, NM.assoc v mm = some r ∧ k = subKey I g v)
    (h2 : ∀ v r, NM.assoc v mm = some r → f (subKey I g v) = I.V r) {m' : W → W} (h3 : T64.Map64 C m' nSUB.d nSUB.p 26 (T64.fset f (subKey I g v) (I.V r)))
    (h4 : ∀ q, ¬ T64.Own nSUB.d nSUB.p 26 q → m' q = m q) : SubM C g ((v, r) :: mm) ps τ m' I fs := by
  have hS : ¬ T64.Own nSUB.d nSUB.p 26 SUBG := by unfold T64.Own; decide
  refine ⟨(h4 _ hS).trans h.gen, h.pos, h.lt, h.sig, fun p hp => ?_, ⟨_, h3, fun k hk => ?_, fun u w hu => ?_⟩, h.prs.frame (fun _ _ => rfl) fun q hq => h4 q fun c => hq.sub (.inl c)⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hv, hr⟩
    · exact h.mok p hp
  · by_cases e : k = subKey I g v
    · exact .inr ⟨v, r, by rw [NM.assoc, ite_eq_left rfl], e⟩
    · have hk : f k ≠ 0 := by unfold T64.fset at hk; rw [ite_eq_right e] at hk; exact hk
      refine (h1 k hk).imp_right ?_
      rintro ⟨u, w, q1, q2⟩
      refine ⟨u, w, ?_, q2⟩
      rw [NM.assoc, ite_eq_right fun c : v = u => e (by rw [q2, c])]; exact q1
  · rw [NM.assoc] at hu
    unfold T64.fset
    by_cases e : v = u
    · subst e
      rw [ite_eq_left rfl] at hu ⊢
      rw [Option.some.inj hu]
    · rw [ite_eq_right e] at hu
      have hu1 := (h.mok _ (assoc_inM hu)).1
      rw [ite_eq_right fun c => e (hj v u hv hu1 (subKey_inj h.lt (hV u hu1) (hV v hv) c).symm)]
      exact h2 u w hu
end

/-! ### The services -/

/-- **The service holds the idle memo**, and lets it change. -/
structure SubIn (C : Ctx) (T : RestSvc σ AtA) : Prop where
  get : ∀ {g m φ I fs}, T.J g m φ I fs → SubRep C m
  put : ∀ {g m m' φ φ' I fs}, T.J g m φ I fs → SameF φ φ' → SubRep C m' → (∀ q, ¬ SubOwn q → m' q = m q) → T.J g m' φ' I fs

/-- Tables that the substitution does not touch. -/
def SubFree (T : RestSvc σ AtA) : Prop :=
  ∀ {g m m' φ φ' I fs}, T.J g m φ I fs → SameF φ φ' → (∀ q, ¬ SubOwn q → m' q = m q) → T.J g m' φ' I fs

def _root_.ConPanqueque.Lift.Stores.RestSvc.withSub (T : RestSvc σ AtA) (C : Ctx) (hD : DomL C) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ SubRep C m
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.frame hD fun q hq =>
    have ⟨a, b, c⟩ := hq.out
    h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

theorem subIn_withSub {C : Ctx} {hD : DomL C} {T : RestSvc σ AtA} (h : SubFree T) : SubIn C (T.withSub C hD) :=
  ⟨fun h => h.2, fun hj h1 h2 h3 => ⟨h hj.1 h1 h3, h2⟩⟩

/-- **The tables `T` during a call of the substitution.** -/
def _root_.ConPanqueque.Lift.Stores.RestSvc.subM (T : RestSvc σ AtA) (C : Ctx) (hD : DomL C) (g : Nat) (ps : W) (τ : List (Nat × Nat)) (mm : Memo) : RestSvc σ AtA where
  J gh m φ I fs := T.J gh m φ I fs ∧ SubM C g mm ps τ m I fs
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep hD h2 h3
    (fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c) fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

/-! ### The step of the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T T' : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- **Words outside the engine are written**: the tables `T` become `T'`. -/
theorem EPre.own (hV : EnvN (lvlSvc hctx hD hX slot S)) {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hφ : SameF s.ffi s'.ffi) {O : W → Prop}
    (hO : ∀ q, O q → ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL)
    (hm : ∀ q, ¬ O q → s'.mem q = s.mem q) (hJ : T'.J ty s'.mem s'.ffi I fs) :
    EStep (lvlSvc hctx hD hX slot S) T' nn ty b s.mem s.ffi I fs ty s' I fs := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, -⟩ := h
  have hv := hp.evm
  obtain ⟨Sv, F, hM⟩ := hv.mach
  have o : ∀ q, (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) → s'.mem q = s.mem q :=
    fun q hq => hm q fun c => (hO q c).1 hq
  have hfu : s'.mem GFUEL = s.mem GFUEL := hm _ fun c => (hO _ c).2.2.2 rfl
  have hev : EvM (lvlSvc hctx hD hX slot S) cells nn ty b s'.mem s'.ffi I fs :=
    ⟨⟨Sv, F, hM.own_same fun a ha => o a (ha.elim .inl fun q => by simp [q])⟩,
      hv.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha]),
      hv.frc.frame (IdExt.refl _ _) (Grow.refl _) fun a ha => o a (by simp [ha]),
      hv.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha]),
      hv.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha]),
      hv.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha]),
      (lvlSvc hctx hD hX slot S).frame _ _ _ (fun a ha => hm a fun c => (hO a c).2.1 ha) hv.lvl, (o _ (by simp)).trans hv.ss, hv.hint.same hφ⟩
  refine ⟨hφ, IdExt.refl _ _, rfl, Grow.refl _, .refl _, ⟨rfl, rfl⟩, ⟨⟨cells, ⟨hev, hp.evc, hp.top, hp.wf, hp.cok⟩, ?_⟩, ?_, hJ⟩, ?_⟩
  · exact hT.frame hV.reg hv.far (fun _ _ => rfl) fun q hq => hm q fun c => (hO q c).2.2.1 (.inr hq)
  · exact hCo.keep (IdExt.refl _ _) (.refl _) (Nat.le_refl _) rfl hfu
  · exact Keep.of_out (by have := hp.top.hi; have hs2 : SSE = 148176367616 := rfl; omega) fun a ha => o a (by simp [ha])

theorem EPre.V_lt (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : (I.V v).toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  exact hMa.V_lt hv.1 hv.2

/-- Only the tables change. -/
theorem EPre.svc {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hJ : T'.J ty s.mem s.ffi I fs) :
    EPre (lvlSvc hctx hD hX slot S) T' nn ty b s I fs := ⟨h.far, h.cols, hJ⟩

/-- **The memo is read.** -/
theorem sub_get_wp {g : Nat} {ps : W} {τ : List (Nat × Nat)} {mm : Memo} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
    (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_tab_get C nSUB.d (subKey I g v)) (fun x s' => x = optW I.V (NM.assoc v mm) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨f, f1, f2, f3⟩ := h.tab.2.map
  have hl := h.V_lt hv
  refine (T64.tab_get_wp (laySUB hD) f1 (subKey_ne h.tab.2 hl)).imp ?_ fun _ _ _ q => q
  rintro x s' ⟨rfl, h2, h3⟩
  refine ⟨?_, h2, h3⟩
  cases q : NM.assoc v mm with
  | some r => exact f3 v r q
  | none =>
    refine Decidable.byContradiction fun c => ?_
    rcases f2 _ c with e | ⟨u, r, e1, e2⟩
    · rw [subKey_hi h.tab.2.lt hl] at e; omega
    · have hu := (h.tab.2.mok _ (assoc_inM e1)).1
      obtain rfl := h.V_inj hv hu (subKey_inj h.tab.2.lt hl (h.V_lt hu) e2)
      rw [q] at e1; exact nomatch e1

/-- **An entry is written.** -/
theorem sub_put_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) {g : Nat} {ps : W} {τ : List (Nat × Nat)} {mm : Memo} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
    (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) {v r : Nat} (hv : VOK fs v) (hr : VOK fs r) :
    wp (Nm.l_tab_put C nSUB.d (subKey I g v) (I.V r)) (fun _ s' => EStep (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ ((v, r) :: mm)) nn ty b s.mem s.ffi I fs ty s' I fs) X s := by
  obtain ⟨f, f1, f2, f3⟩ := h.tab.2.map
  have hl := h.V_lt hv
  have hh : DropOk s.ffi relName := by obtain ⟨_, hq, -⟩ := h.far; exact hq.evm.hint
  refine (T64.tab_put_wp hX (laySUB hD) f1 (subKey_ne h.tab.2 hl) hh).imp ?_ fun _ _ _ q => q
  rintro _ s' ⟨h1, h2, h3⟩
  rw [lo32_small (h.V_lt hr)] at h2
  have hM := h.tab.2.add (fun v => h.V_lt) (fun u v hu hv => h.V_inj hu hv) hv hr f2 f3 h2 h3
  have ho : ∀ q, ¬ SubOwn q → s'.mem q = s.mem q := fun q hq => h3 q fun c => hq (.inl c)
  exact h.own hV h1 (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.sep.2.2.2.1⟩) ho ⟨hS.put h.tab.1 h1 (hM.rep fun v => h.V_lt) ho, hM⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.sub_put_wp
#print axioms ConPanqueque.Lift.Stores.sub_get_wp
