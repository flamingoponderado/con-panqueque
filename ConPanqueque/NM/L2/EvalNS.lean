import ConPanqueque.NM.L2.Tel
import ConPanqueque.NM.L2.Binder

/-!
# NM/L2/EvalNS: `eval_n` as a step of the simulation

`sim_evalN` (`eval_n`), `sim_evalNw` (`evalw_n`, which records origins).
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

/-! ## `evalN` as a step -/

theorem evalN_rcov {ops : AtomOps} (hops : ops.OK) {wr : Bool} {src : Nat} {P : List Nat} : ∀ {k n v : Nat} {s s' : State}
    {fr0 : FRec} (_ : s.WF) (_ : s.COK) (_ : RCov s) (_ : s.frames[src]? = some fr0) (_ : ∀ x ∈ P, x < s.vals.size)
    (_ : Covers (absN s.atoms s.nodes n) (absFP s src P).slots) (_ : evalN ops wr k n src P s = .ok (v, s')), RCov s'
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by unfold evalN at h; exact nomatch h
  | k + 1, n, v, s, s', fr0, hwf, hc, hcov, hfr, hP, hcf, h => by
    unfold evalN at h
    by_cases hP0 : P = []
    · rw [ite_eq_left hP0] at h
      subst hP0
      exact eval_rcov hops hwf hc hcov hfr hcf h
    rw [ite_eq_right hP0] at h
    split at h
    · exact nomatch h
    rename_i e he
    have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e he) he
    have leaf : (∀ i, (absN s.atoms s.nodes n).hasLooseBVar i = false) → eval ops wr (k + 1) n src s = .ok (v, s') → RCov s' := fun hl h =>
      eval_rcov hops hwf hc hcov hfr (fun i hi => by rw [hl i] at hi; exact nomatch hi) h
    have big : (do let (f, s1) ← frMake src n P s; eval ops wr (k + 1) n f s1) = .ok (v, s') → RCov s' := fun h => by
      obtain ⟨⟨f, s1⟩, h1, h2⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frMake_spec hwf he hfr hP h1
      refine eval_rcov hops hwf1 (hc.mono hwf hle1 (frMake_c h1)) (hcov.plain hwf hle1 (Plain.of_vals hv1)) hf' ?_ h2
      show Covers _ _
      rw [absN_le hwf hle1 (lt_of_get he), hF]
      exact trimFor_covers hcf
    split at h <;> rename_i hrow
    · dsimp only at h
      generalize (if _ < P.length then _ else _ : Nat) = w at h
      by_cases hw : w = 0
      · rw [ite_eq_left hw] at h; exact nomatch h
      · rw [ite_eq_right hw] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hcov
    · exact leaf (fun i => by rw [hE, hrow]; rfl) h
    · exact leaf (fun i => by rw [hE, hrow]; rfl) h
    · exact leaf (fun i => by rw [hE, hrow]; rfl) h
    · rename_i sn i e'
      obtain ⟨⟨v1, s1⟩, h1, h2⟩ := ebind_ok.mp h
      have hcf' : Covers (absN s.atoms s.nodes e') (absFP s src P).slots := by
        rw [hE, hrow] at hcf; exact Covers.proj hcf
      obtain ⟨-, hwf1, -⟩ := evalN_sim hops hwf hc hfr hP h1
      exact (evalN_rcov hops hwf hc hcov hfr hP hcf' h1).plain hwf1 (internV_le h2) (internV_plain rfl h2)
    · exact big h

/-- The non-writing `eval_n` of a node whose L1 value is known. -/
theorem sim_evalN {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n fe : Nat} {e : Expr} {fr : Frame} {X : Val} {as : List Nat} {As : List Val}
    (hcv : Covers e (As.reverse ++ fr.slots)) (hX : NM.eval e ⟨fr.inst, As.reverse ++ fr.slots⟩ = some X) :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr ∧ VRs s as As) (K.lift (evalN ops false k n fe as)) (Pure.pure X : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hs hm => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hf, hfe⟩, has, hAs⟩ := hs
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  have hP : ∀ x ∈ as, x < s.vals.size := fun x hx => (has x hx).2
  have hF : absFP s fe as = ⟨fr.inst, As.reverse ++ fr.slots⟩ := by unfold absFP; rw [hfe, hAs]
  obtain ⟨hle, hwf, hc, h0, hv, hev, hfr⟩ := evalN_sim hops hI.wf hI.cok hfr0 hP hm
  obtain ⟨more, e1, e2, -⟩ := hfr.org
  refine ⟨hle, hwf, hc, hfr.inj hk hI.inj, hfr.t, by rw [e1, e2 rfl]; rfl,
    evalN_rcov hops hI.wf hI.cok hI.cov hfr0 hP (by rw [hne, hF]; exact hcv) hm, ⟨h0, hv⟩, ?_⟩
  rw [hne, hF, hX] at hev
  exact (Option.some.inj hev).symm

/-- The origins of a node depend on its frame through the trimming only. -/
theorem orgsOf_trim : ∀ (e : Expr) (F : Frame), orgsOf e (trimFor e F) = orgsOf e F
  | .bvar _, _ => rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .proj s i e, F => by
    simp only [orgsOf]
    rw [← orgsOf_trim e (trimFor (.proj s i e) F), trimFor_sub (fun i h => keep_proj h) (fun h => h), orgsOf_trim e F]
  | .lam ty b, F => (eval_big (e := .lam ty b) trivial F).2
  | .forallE ty b, F => (eval_big (e := .forallE ty b) trivial F).2
  | .letE ty v b, F => (eval_big (e := .letE ty v b) trivial F).2
  | .app f a, F => (eval_big (e := .app f a) trivial F).2

theorem absFP_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {f : Nat} {P : List Nat} (hf : f < s.frames.size) (hP : ∀ x ∈ P, x < s.vals.size) :
    absFP s' f P = absFP s f P := by
  unfold absFP
  rw [absF_le' hwf hle hf, List.map_congr_left fun x hx => absV_le' hwf hle (hP x hx)]

/-- **`evalw_n`**: the writing evaluation records the origins of the node under the extended frame. -/
theorem sim_evalNw {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n fe : Nat} {P : List Nat} {s0 : State} {X : Val} {L : List OrgE}
    (hn : n < s0.nodes.size) (hf : fe < s0.frames.size) (hP : ∀ x ∈ P, x < s0.vals.size)
    (hcv : Covers (absN s0.atoms s0.nodes n) (absFP s0 fe P).slots) (hX : NM.eval (absN s0.atoms s0.nodes n) (absFP s0 fe P) = some X)
    (hL : orgsOf (absN s0.atoms s0.nodes n) (absFP s0 fe P) = L) :
    Sim env tr (fun s => s = s0) (K.hook (evalN ops true k n fe P)) (putOrgs (Policy.trace tr) L) fun s v _ => VR s v X := by
  refine sim_hook hk (wr := true) fun s v s' hI hs hm => ?_
  subst hs
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf, hc, h0, hv, hev, hfr⟩ := evalN_sim hops hI.wf hI.cok hfr0 hP hm
  rw [hX] at hev
  rw [hL] at hfr
  exact ⟨hwf, hc, evalN_rcov hops hI.wf hI.cok hI.cov hfr0 hP hcv hm, hfr, ⟨h0, hv⟩, (Option.some.inj hev).symm⟩

/-- The overflow bit of a node (`NMOVF`). -/
def ovfN (s : State) (n : Nat) : Bool := match s.nodes[n]? with | some e => e.mask.ovf | none => true

theorem ovfN_eq {s : State} (hwf : s.WF) {n : Nat} (h : ovfN s n = false) : n < s.nodes.size ∧ (nmask (absN s.atoms s.nodes n)).ovf = false := by
  unfold ovfN at h
  split at h
  · rename_i e he
    exact ⟨lt_of_get he, by rw [← hwf.nodes.mask n e he]; exact h⟩
  · exact nomatch h

end NM.L2
#print axioms NM.L2.sim_evalNw
