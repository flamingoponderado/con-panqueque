import ConPanqueque.NM.L2.Binder

/-!
# NM/L2/FrBuild: frames built for a node

`frMake` over several values (`sim_frMakeN`), and `fr_build` (`10_store.pk`): the frame of a node under explicit bindings (`frBuild`, `sim_frBuild`).
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

/-- `fr_build`: the frame of a node under a frame extended with values, interned. -/
theorem sim_frMakeN {fe n : Nat} {xs : List Nat} {e : Expr} {fr : Frame} {Xs : List Val} :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr ∧ VRs s xs Xs) (K.lift (frMake fe n xs))
      (Pure.pure (trimFor e ⟨fr.inst, Xs.reverse ++ fr.slots⟩) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hf, hfe⟩, hx, hxe⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frMake_spec hI.wf hen hfr0
    (fun y hy => (hx y hy).2) h
  have hc := frMake_c h
  refine ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, frMake_atoms h ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv1), lt_of_get hf', ?_⟩
  rw [hF, hne, hfe, hxe]

/-! ## `fr_build` -/

/-- **`fr_build(inst, vs, len, n)`**: the frame of the instance `i` (dropped when the node has
no level parameter) over the bindings `vs` (outermost first), trimmed for the node `n`. -/
def frBuild (n i : Nat) (vs : List Nat) : M Nat := fun s =>
  match s.nodes[n]? with
  | some e => internF ⟨if e.lp then i else 0, trimGoI e.mask 0 vs.reverse⟩ s
  | none => .error .internal

theorem sim_frBuild {n i : Nat} {vs : List Nat} {e : Expr} {I : Inst} {Vs : List Val} :
    Sim env tr (fun s => NR s n e ∧ (i < s.atoms.nin ∧ s.atoms.inst i = I) ∧ VRs s vs Vs)
      (K.lift (frBuild n i vs)) (Pure.pure (trimFor e ⟨I, Vs.reverse⟩) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hi, hiI⟩, hvs, hvse⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  unfold frBuild at h
  simp only [hen] at h
  have h0 : 0 < s.vals.size := lt_of_get hI.wf.v0
  have hin : (if en.lp = true then i else 0) < s.atoms.nin := by
    split
    · exact hi
    · exact hI.wf.atoms.nin
  have hall : ∀ x ∈ vs.reverse, x < s.vals.size := fun x hx =>
    (hvs x (List.mem_reverse.mp hx)).2
  obtain ⟨hle, hwf1, hf, hat, -, hv⟩ := internF_spec hI.wf hin (fun x hx => by
    rcases trimGoI_mem hx with rfl | hx
    · exact h0
    · exact hall x hx) (trimGoI_noTrail _ _ _) h
  have hc : s1.c = s.c := internF_c h
  refine ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv), lt_of_get hf, ?_⟩
  have hmap : (trimGoI en.mask 0 vs.reverse).map (absV s1) =
      trimGo en.mask 0 (vs.reverse.map (absV s)) := by
    rw [trimGoI_map hwf1.absV_zero _ 0 fun x hx hx0 =>
      hwf1.absV_ne_dummy (Nat.pos_of_ne_zero hx0) (hle.vlt (hall x hx))]
    rw [List.map_congr_left fun x hx => absV_le' hI.wf hle (hall x hx)]
  rw [absF_of hf, hat]
  unfold trimFor
  simp only [hmap, List.map_reverse]
  rw [← hne, ← hI.wf.nodes.mask n en hen, ← hI.wf.nodes.lp n en hen, hvse]
  cases en.lp <;> simp [hI.wf.atoms.inst0, hiI]

end NM.L2

#print axioms NM.L2.sim_frBuild
