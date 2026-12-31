import ConPanqueque.Lift.Trial.FeStart

/-!
# Trial: the last tables of the start: `xo_init`, `pin_tabs`
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def nXO : NT := ⟨68719482176, 224145702912, 24, 4⟩
def nXAB : NT := ⟨68719482240, 224682573824, 24, 4⟩
def nXRB : NT := ⟨68719482304, 225219444736, 24, 4⟩
def nXSC : NT := ⟨68719482368, 225756315648, 22, 4⟩
def nXSB : NT := ⟨68719482432, 225890533376, 24, 4⟩
def xoNT : List NT := [nXSB, nXSC, nXRB, nXAB, nXO]

def nTPN : NT := ⟨68719483712, 226427404288, 22, 4⟩
def nTIX : NT := ⟨68719482496, 226561622016, 24, 4⟩
def nIMEM : NT := ⟨68719482560, 227098492928, 22, 4⟩
def nIX2 : NT := ⟨68719482624, 227232710656, 24, 4⟩
def nIALL : NT := ⟨68719482688, 227769581568, 22, 4⟩
def pnNT : List NT := [nIALL, nIX2, nIMEM, nTIX, nTPN]

theorem xo_init_wp (hA : DomAll C) {s : St σ} (hv : Virgin s.mem 224145702912) {Q : W → St σ → Prop}
    (hK : ∀ s', Made C (upd1 (upd1 s.mem 68719478272 283467841536) 68719478280 0) s.ffi 226427404288 xoNT s' → Q 0 s') : wp (Nm.l_xo_init C) Q X s := by
  have hC := DomAll.reg hA
  dsimp only [Nm.l_xo_init, Nm.s_xo_init]
  have h0 : Made C s.mem s.ffi nXO.p [] s := ⟨SameF.refl _, hv, (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  refine wp_retS ?_
  refine h0.new hC nXO 8 nXAB.p (by decide) fun s1 h1 => ?_
  refine h1.new hC nXAB 8 nXRB.p (by decide) fun s2 h2 => ?_
  refine h2.new hC nXRB 8 nXSC.p (by decide) fun s3 h3 => ?_
  refine h3.new hC nXSC 8 nXSB.p (by decide) fun s4 h4 => ?_
  refine h4.new hC nXSB 8 226427404288 (by decide) fun s5 h5 => ?_
  refine wp_st64 (hC.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hC.glob _ (by decide) (by decide) (by decide)) (wp_pure (hK _ ?_)))
  exact (h5.upd hC (a := 68719478272) (w := 283467841536) (by decide) (by decide) (by decide) (by decide)).upd hC (a := 68719478280) (w := 0) (by decide) (by decide) (by decide) (by decide)

theorem pin_tabs_wp (hA : DomAll C) {s : St σ} (hv : Virgin s.mem 226427404288) {Q : W → St σ → Prop}
    (hK : ∀ s', Made C s.mem s.ffi 227903799296 pnNT s' → Q 0 s') : wp (Nm.l_pin_tabs C) Q X s := by
  have hC := DomAll.reg hA
  dsimp only [Nm.l_pin_tabs, Nm.s_pin_tabs]
  have h0 : Made C s.mem s.ffi nTPN.p [] s := ⟨SameF.refl _, hv, (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  refine wp_retS ?_
  refine h0.new hC nTPN 8 nTIX.p (by decide) fun s1 h1 => ?_
  refine T64.seq_call ?_
  dsimp only [Nm.l_ind_tabs, Nm.s_ind_tabs]
  refine wp_retS ?_
  have h1 : Made C s.mem s.ffi nTIX.p [nTPN] s1.dec := ⟨h1.same, h1.virgin, h1.fresh, h1.out, h1.base⟩
  refine h1.new hC nTIX 8 nIMEM.p (by decide) fun s2 h2 => ?_
  refine h2.new hC nIMEM 8 nIX2.p (by decide) fun s3 h3 => ?_
  refine h3.new hC nIX2 8 nIALL.p (by decide) fun s4 h4 => ?_
  refine h4.new hC nIALL 8 227903799296 (by decide) fun s5 h5 => ?_
  exact wp_pure (wp_pure (hK _ h5))

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.xo_init_wp
#print axioms ConPanqueque.Lift.Front.pin_tabs_wp
