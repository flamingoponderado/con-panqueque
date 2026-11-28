import ConPanqueque.T.Ind.IndTele

/-! # A name handle's prefix

`namePrefixOf(h)`: view the name handle `h`; hang unless it is a string node; return its prefix handle.
The store is only read. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExG ConPanqueque.T.ExPre
open ConPanqueque.T.ExA ConPanqueque.T.ExSP

set_option autoImplicit false

def fNmPre := ofString "namePrefixOf"

def nmpreBody : ProgHOL 64 :=
  prologue gaaLocals
    (.seq (.assign .local lFl (vv lFln)) (.seq (.assign .local lDh (vv pH)) (.seq nViewP
      (.ite (.cmp .notEqual (vv lDg) (.const 1)) hang
        (.seq (.assign .local lX (.load .one (vv lRp))) (.return (vv lX)))))))

section
variable {σ : Type}

/-- The post: the store unchanged in meaning; the handle views as a string node whose prefix is answered. -/
def PostNPre (C : Ctx) (h : NIdx) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st ∧ ∃ p nm, s'.store.ns.view h = some (.str p nm) ∧ w = Enc.idxW p

theorem nmpre_spec (C : Ctx) (s : AState) (h : NIdx) :
    SpecR (Pre (σ := σ) C s [(pH, Enc.idxW h)]) nmpreBody s (pure ()) (PostNPre C h) := by
  refine specR_prologue (fun _ _ _ _ _ ⟨H', hp, hs, hv⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, hv⟩)
    (params_none1 _ _) ?_
  refine specR_assignI lFl (vv lFln) C.FLn (by decide) (by simp +decide [ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [ctxEnv]) ?_
  refine specR_nviewPI h (by simp +decide) (by simp +decide <;> rfl) (by simp +decide [ctxEnv] <;> rfl)
    (by decide) (fun v P hv _ _ => ?_)
  rcases v with _ | ⟨p, nm⟩ | ⟨p, n⟩
  · refine specR_ifI _ 1 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      ConRon.Arena.NNodeView.tagN]) (fun _ => specR_hangI) (fun h0 => absurd h0 (by decide))
  · refine specR_ifI _ 0 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      ConRon.Arena.NNodeView.tagN]) (fun h0 => absurd rfl h0) (fun _ => ?_)
    refine specR_loadI' lX (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW p) (by decide) (by simp +decide)
      (by simp) (by simpa [encNView, Enc.encStr] using wordsAt_mem0 P (Enc.idxW p) (Enc.strW nm) []) ?_
    exact specR_returnI (vv lX) (Enc.idxW p) (by simp +decide) (fun t ht' => ⟨C.H, List.prefix_refl _,
      sr_of_eq ht'.sr rfl rfl rfl rfl, p, nm, hv, rfl⟩)
  · refine specR_ifI _ 1 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      ConRon.Arena.NNodeView.tagN]) (fun _ => specR_hangI) (fun h0 => absurd h0 (by decide))

theorem specR_nmpreI {α : Type} (C : Ctx) (hcode : C.code.lookup fNmPre = some ([(pH, .one)], nmpreBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64}
    (x y : MlS) (h : NIdx) (hx : x ∈ D) (hy : Γ.get y = some (Enc.idxW h))
    (hk : ∀ (H' : List (BitVec 64)) (p : NIdx) (nm : String), C.H <+: H' → s.store.ns.view h = some (.str p nm) →
      SpecR (Inv (ctxH C H') s ((x, Enc.idxW p) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fNmPre [vv y]) rest) s m R := by
  refine specR_ghost (x := (pure () : AM Unit)) (k := fun _ => m)
    (fun a s1 hr => (ConRon.Bridge.AM.pure_ok hr).2) ?_ (fun _ _ => rfl)
  refine specR_callNIH x fNmPre [pH] [vv y] nmpreBody [Enc.idxW h] (by decide) rfl hx hcode
    ⟨by simp only [sev_vv]; exact hy, trivial⟩
    (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ PostNPre C h a w s' st)
    (fun _ w s' _ => s' = s ∧ ∃ p nm, s'.store.ns.view h = some (.str p nm) ∧ w = Enc.idxW p)
    (fun _ w s' st ⟨hr, H', hp, hs, hv⟩ => ⟨H', hp, ⟨(ConRon.Bridge.AM.pure_ok hr).2, hv⟩, hs⟩)
    (fun u hu _ hlk t ht => by
      subst ht; exact specR_withRun (nmpre_spec C s h) t (pre_of_lookups hu [pH] _ rfl hlk))
    (fun _ w s' H' hp ⟨hs', p, nm, hv, hw⟩ => by subst hs'; subst hw; exact hk H' p nm hp hv)

end

end ConPanqueque.T.Ind
