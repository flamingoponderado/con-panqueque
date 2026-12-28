import ConPanqueque.Lift.Trial.PairIn
import ConPanqueque.Lift.Trial.LspTab

/-!
# Trial: the stack of the pairs in progress

`SIPB[0 .. G_SIPN)` holds the pairs of values whose entries are being compared.  `RestSvc.withSip l`: the tables, and the stack is `l`.  A function that is correct with
`withSip l` for every `l` leaves the stack as it found it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VOK setT Tabs)

variable {σ : Type}

def SIPN : W := 68719477928
def SIPB : W := 149258502144

/-- The words of the stack. -/
def SipOwn (q : W) : Prop := (149258502144 ≤ q.toNat ∧ q.toNat < 149266890752) ∨ q = SIPN

theorem SipOwn.num {q : W} (h : SipOwn q) : (149258502144 ≤ q.toNat ∧ q.toNat < 149266890752) ∨ q.toNat = 68719477928 := by
  rcases h with h | h
  · exact .inl h
  · rw [h]; exact .inr rfl

theorem SipOwn.sep {q : W} (h : SipOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ q ≠ GFUEL ∧ ¬ LspOwn q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, fun c => by subst c; omega, fun c => by have := c.num; omega⟩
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

theorem SipOwn.out {q : W} (h : SipOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL := ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, h.sep.2.2.2.1⟩

/-- The stack with the pairs `l`, the newest first. -/
def setSip (l : List (Nat × Nat)) (t : Tabs) : Tabs := { t with sip := l }

/-- **The stack in memory.** -/
structure SipRep (m : W → W) (I : IdMap) (fs : State) (l : List (Nat × Nat)) : Prop where
  eq : fs.c.t.sip = l
  ok : ∀ p ∈ l, VOK fs p.1 ∧ VOK fs p.2
  cnt : m SIPN = nw l.length
  lt : l.length ≤ 1048576
  prs : ∀ i p, l.reverse[i]? = some p → m (s8 SIPB i) = pair (I.V p.1) (I.V p.2)

theorem sip_nat {i : Nat} (h : i < 1048576) : (s8 SIPB i).toNat = 149258502144 + 8 * i := by
  rw [s8_nat (by show 149258502144 + 8 * i < _; omega)]; rfl

theorem sip_own {i : Nat} (h : i < 1048576) : SipOwn (s8 SIPB i) := .inl (by rw [sip_nat h]; omega)

theorem SipRep.keep {m m' : W → W} {I I' : IdMap} {fs fs' : State} {l : List (Nat × Nat)} (h : SipRep m I fs l) (hx : IdExt I I' fs) (hle : fs.Le fs') (hs : fs'.c.t.sip = fs.c.t.sip)
    (hm : ∀ q, SipOwn q → m' q = m q) : SipRep m' I' fs' l where
  eq := hs.trans h.eq
  ok p hp := ⟨vokUp hle (h.ok p hp).1, vokUp hle (h.ok p hp).2⟩
  cnt := (hm _ (.inr rfl)).trans h.cnt
  lt := h.lt
  prs i p hp := by
    have hi : i < l.length := by have := (List.getElem?_eq_some_iff.mp hp).1; rwa [List.length_reverse] at this
    have hk := h.ok p (List.mem_reverse.mp (List.mem_of_getElem? hp))
    rw [hm _ (sip_own (by have := h.lt; omega)), h.prs i p hp, hx.V _ hk.1.2, hx.V _ hk.2.2]

/-- **The tables `T`, and the pairs in progress are `l`.** -/
def RestSvc.withSip (T : RestSvc σ AtA) (l : List (Nat × Nat)) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ SipRep m I fs l
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep h2 h3 (show (restT _).sip = (restT _).sip from by rw [h5]) fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

/-- Tables that do not depend on the stack. -/
def SipFree (T : RestSvc σ AtA) : Prop :=
  ∀ {g m m' φ φ' I fs} {l : List (Nat × Nat)}, T.J g m φ I fs → SameF φ φ' → fs.Le (setT (setSip l) fs) → (∀ q, ¬ SipOwn q → m' q = m q) → T.J g m' φ' I (setT (setSip l) fs)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State} {l l' : List (Nat × Nat)} {c : Lsp}

theorem sipn_dom {C : Ctx} (hD : DomL C) : C.dom SIPN = true := hD.reg.glob _ (by decide) (by decide) (by decide)
theorem sip_dom {C : Ctx} (hD : DomL C) {i : Nat} (h : i < 1048576) : C.dom (s8 SIPB i) = true :=
  hD.reg.misc _ (by rw [sip_nat h]; omega) (by rw [sip_nat h]; omega) (by rw [sip_nat h]; omega)

/-- **The stack changes**, in the engine. -/
theorem EPre.sip (hV : EnvN (lvlSvc hctx hD hX slot S)) (hF : SipFree T) (h : EPre (lvlSvc hctx hD hX slot S) ((T.withSip l).withLsp c) nn ty b s I fs) (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ SipOwn q → s'.mem q = s.mem q) (hr : SipRep s'.mem I (setT (setSip l') fs) l') :
    EStep (lvlSvc hctx hD hX slot S) ((T.withSip l').withLsp c) nn ty b s.mem s.ffi I fs ty s' I (setT (setSip l') fs) := by
  have st1 := h.own (T' := svcTrue _) (s' := s') hV hφ (O := SipOwn) (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.sep.2.2.2.1⟩) hm trivial
  have hc := st1.pre.cols
  have hle : fs.Le (setT (setSip l') fs) := (NM.L2.setT_spec h.wf h.cok (setSip l')).1
  have hJ : ((T.withSip l').withLsp c).J ty s'.mem s'.ffi I (setT (setSip l') fs) :=
    ⟨⟨hF h.tab.1.1 hφ hle hm, hr⟩, h.tab.2.frame fun q hq => hm q fun e => e.sep.2.2.2.2 hq⟩
  have st2 := (st1.pre.tyw (s' := s') (ty' := ty) (T' := (T.withSip l').withLsp c) hV (setSip l') (SameF.refl _) (fun _ _ _ q => q) (fun _ _ _ => rfl) ⟨rfl, rfl⟩ rfl rfl rfl
    (hc.tyw rfl rfl rfl rfl rfl rfl (fun v hv => hc.zero 3 v hv) (fun _ _ _ => rfl) rfl) hJ).2
  exact st1.trans' st2
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.sip
