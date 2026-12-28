import ConPanqueque.Lift.Trial.PairStoreF

/-!
# Trial: the tables of pairs in the engine

**`PrRep.keep`**: a step that makes values, frames and memo entries of other tables leaves the pairs as they are.  **`PrIn`**: a service that holds the pairs and lets
them change.  **`pr_put_wp`**: `pair_store` is a step of the engine.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open NM (assoc2All)
open NM.L2 (FCell State VOK VRec Tabs setT)

variable {σ : Type}

theorem PrOwn.sep {q : W} (h : PrOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ ¬ MemoA q ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q ∧ ¬ SubOwn q ∧ ¬ LspOwn q ∧ ¬ FyOwn q ∧ ¬ ChOwn q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, ?_, fun c => by unfold AreaCt at c; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega,
    fun c => by have := c.num; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega⟩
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

theorem PrOwn.out {q : W} (h : PrOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL :=
  ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, fun e => h.sep.2.2.2.1 (.inr (.inr e))⟩

/-- **The pairs stay**, whatever values are made. -/
theorem PrRep.keep {C : Ctx} (hD : DomL C) {m m' : W → W} {I I' : IdMap} {fs fs' : State} (h : PrRep C m I fs) (hx : IdExt I I' fs) (hle : fs.Le fs') (e : ∀ neg, prL neg fs'.c.t = prL neg fs.c.t)
    (hm : ∀ q, PrOwn q → m' q = m q) : PrRep C m' I' fs' := by
  obtain ⟨H, hx1, d, m1, m2, m3, d1, d2, c1, c3, c4, c5⟩ := h.map
  refine ⟨fun neg p hp => ?_, H, hx1, d, fun neg => (m1 neg).frame (layPr hD neg) fun a ha => hm a (by cases neg <;> first | exact .inl ha | exact .inr (.inl ha)), m2.frame (layPX hD) fun a ha => hm a (.inr (.inr (.inl ha))),
    by unfold ld64 at m3 ⊢; rw [hm PDN (.inr (.inr (.inr (.inr rfl))))]; exact m3, d1, d2, fun neg k u u0 u31 => ?_, c3, c4, c5⟩
  · rw [e] at hp; obtain ⟨a, b, c⟩ := h.ok neg p hp; exact ⟨vokUp hle a, vokUp hle b, fun t q => vokUp hle (c t q)⟩
  · rw [e, wordsOf_congr fun p hp => by obtain ⟨a, b, c⟩ := h.ok neg p hp; exact ⟨hx.V _ a.2, hx.V _ b.2, fun t q => hx.V _ (c t q).2⟩, ← c1 neg k u u0 u31]
    exact hitW_congr fun g => ⟨pdW_congr (fun a a1 a2 => hm a (.inr (.inr (.inr (.inl ⟨a1, a2⟩))))) (by have := c3 neg k g; omega), rfl⟩

/-! ### The service -/

structure PrStep (m m' : W → W) (fs fs' : State) : Prop where
  le : fs.Le fs'
  tab : ∃ neg l, fs' = setT (setPr neg l) fs
  out : ∀ q, ¬ PrOwn q → m' q = m q

structure PrIn (C : Ctx) (T : RestSvc σ AtA) : Prop where
  get : ∀ {g m φ I fs}, T.J g m φ I fs → PrRep C m I fs
  put : ∀ {g m m' φ φ' I fs fs'}, T.J g m φ I fs → SameF φ φ' → PrStep m m' fs fs' → PrRep C m' I fs' → T.J g m' φ' I fs'

def PrFree (T : RestSvc σ AtA) : Prop := ∀ {g m m' φ φ' I fs fs'}, T.J g m φ I fs → SameF φ φ' → PrStep m m' fs fs' → T.J g m' φ' I fs'

theorem rest_prL {fs fs' : State} (h : restT fs'.c.t = restT fs.c.t) (neg : Bool) : prL neg fs'.c.t = prL neg fs.c.t := by
  cases neg
  · exact show (restT _).pos = (restT _).pos from by rw [h]
  · exact show (restT _).neg = (restT _).neg from by rw [h]

def _root_.ConPanqueque.Lift.Stores.RestSvc.withPr (T : RestSvc σ AtA) (C : Ctx) (hD : DomL C) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ PrRep C m I fs
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep hD h2 h3 (rest_prL h5) fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

theorem prIn_withPr {C : Ctx} {hD : DomL C} {T : RestSvc σ AtA} (h : PrFree T) : PrIn C (T.withPr C hD) := ⟨fun h => h.2, fun hj h1 h2 h3 => ⟨h hj.1 h1 h2, h3⟩⟩

/-- **An entry is written**, in the engine. -/
theorem pr_put_wp {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s}
    {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : PrIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {neg : Bool} {x y : Nat} {A : Option Nat} (hx : VOK fs x) (hy : VOK fs y) (hA : ∀ t, A = some t → VOK fs t) :
    wp (Nm.l_pair_store C (prT neg).d (if neg then 1 else 0) (pkW I x y) (tyA I A)) (fun _ s' => EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs)) X s := by
  have hd : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  refine (pair_store_wp h (hT.get h.tab) hd hx hy hA).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨p1, p3, hN⟩
  have st1 := h.own (T' := svcTrue _) (s' := s') hV p1 (O := PrOwn) (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.out.2.2⟩) p3 trivial
  have hc := st1.pre.cols
  have hle : fs.Le (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) := setPr_le h.wf h.cok
  have hJ := hT.put h.tab p1 ⟨hle, ⟨neg, _, rfl⟩, p3⟩ hN
  cases neg <;>
  · have st2 := (st1.pre.tyw (s' := s') (ty' := ty) (T' := T) hV (setPr _ _) (SameF.refl _) (fun _ _ _ q => q) (fun _ _ _ => rfl) ⟨rfl, rfl⟩ rfl rfl rfl
      (hc.tyw rfl rfl rfl rfl rfl rfl (fun v hv => hc.zero 3 v hv) (fun _ _ _ => rfl) rfl) hJ).2
    exact st1.trans' st2
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.PrRep.keep
#print axioms ConPanqueque.Lift.Stores.pr_put_wp
