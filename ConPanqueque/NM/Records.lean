import ConPanqueque.NM.Pool
import ConLeche.Verify.Driver.Reach
import ConLeche.Model.IsModelBridge

/-!
# NM/Records: a good stream has a model in con-leche's sense

**`good_isModel`**: the records of a good stream have a model (`IsModel`, con-leche's own statement): each constant is a member of what its type denotes, each definition is what its value denotes, and each recursor computes by its rules.
-/

namespace NM.L2
open NM ConLeche ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V] {ds : List Declaration}

/-- What a longer stream finds. -/
theorem find_take (h : ((streamEnv ds).consts.map (·.name)).Nodup) {k : Nat} {n : Name} {c : ConstantInfo} (hf : (streamEnv (ds.take k)).find? n = some c) : (streamEnv ds).find? n = some c := by
  have hn := ConLeche.Env.find?_name hf
  rcases (Driver.mem_streamEnv_consts _ _).1 (ConLeche.Env.find?_mem hf) with ⟨d, hd, hc⟩ | h'
  · rw [← hn]
    exact Driver.find?_of_nodup h ((Driver.mem_streamEnv_consts _ _).2 (.inl ⟨d, List.mem_of_mem_take hd, hc⟩))
  · simp [Env.empty] at h'

/-- **A good stream stores its records**, and its recursors read. -/
theorem good_records (h : AllG V ds) : RecordsStored (· ∈ constantsOf ds) (streamEnv ds) := by
  have hnd := h.hist.names
  intro c hc
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hg := (h i _ (List.getElem?_eq_getElem hi)).syn.rd
  obtain ⟨ci, hci, hst⟩ := records_stored (fun block nP e => (hg block nP e).1) c hc
  have hmem : ci ∈ (streamEnv ds).consts := (Driver.mem_streamEnv_consts ds _).2 (.inl ⟨_, hd, hci⟩)
  have hn : c.name = ci.name := by
    show c.toConstantVal.name = ci.toConstantVal.name
    rw [hst.1]
  refine ⟨ci, hn ▸ Driver.find?_of_nodup hnd hmem, hst, fun _ _ _ _ _ _ => ?_⟩
  have e1 : ds.take i ++ [ds[i]] = ds.take (i + 1) := by rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  rw [e1] at hg
  generalize ds[i] = d at hg hci
  cases d with
  | indDecl block nP => exact .inl (RecReads.mono (fun n c h => find_take hnd h) ((hg block nP rfl).2 ci hci))
  | quotDecl k cv =>
    simp only [declConstants, List.mem_singleton] at hci
    exact .inr ⟨k, cv, hci⟩
  | axiomDecl cv =>
    left; intro _ _ _ _ _ hcr
    simp only [declConstants] at hci
    split at hci
    · rw [List.mem_singleton] at hci; subst hci
      unfold quotAt at hcr
      generalize quotLifted QuotKind.sound _ = b at hcr
      cases b <;> exact nomatch hcr
    · split at hci
      · exact nomatch hci
      · rw [List.mem_singleton] at hci; subst hci; exact nomatch hcr
  | defnDecl | thmDecl | opaqueDecl =>
    left; intro _ _ _ _ _ hcr
    simp only [declConstants, List.mem_singleton] at hci
    subst hci; exact nomatch hcr

/-- **The records of a good stream have a model.** -/
theorem good_isModel (h : AllG V ds) : ∃ model, IsModel V model (· ∈ constantsOf ds) := by
  obtain ⟨⟨m, -⟩, -, -⟩ := h.hist
  exact isModel_of_envModelS' m (good_records h)
end NM.L2
#print axioms NM.L2.good_isModel
