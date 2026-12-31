import ConPanqueque.NM.Blk.SemOps
import ConPanqueque.NM.Sem
import ConLeche.Model.Inductives.GenOpenRun
import ConLeche.Model.Inductives.GenWalkDerRun
import ConLeche.Model.Inductives.BlockRunFacts

/-!
# NM/Blk/Step: an inductive block, from a run of con-leche's block check over the true answers

**`blockStepSem`**: if con-leche's `checkBlock` accepts a block over `semOps` (`BlockRun`, `BlockLanes`), the
block has its step.  **`SemStep.ofBlock`**: as a record of the fold, with what is known without a model.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Semantics (BlockRun)

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo} {nP : Nat} {p₀ : BlockShape}

/-- **What is known of a block without a model**: it is read, takes no reserved name, and is new. -/
structure BlkHdr (env : Env) (block : List ConstantInfo) (nP : Nat) (p₀ : BlockShape) (env₂ : Env) : Prop where
  read : ConLeche.readBlock nP block = .ok p₀
  names : ∀ c ∈ block, reservedBasisNames.contains c.name = false
  fresh : ∀ c ∈ declConstants (.indDecl block nP), env.find? c.name = none
  nodup : ((declConstants (.indDecl block nP)).map (·.name)).Nodup
  tables : ∀ t ∈ declTables (.indDecl block nP), ∃ c ∈ declConstants (.indDecl block nP), c.name = t.structName
  push : env₂ = env.pushDelta (declConstants (.indDecl block nP)) (declTables (.indDecl block nP))
  nat : NatFacts env → NatFacts env₂
  rd : BlkReads (.indDecl block nP) env₂

/-- **What the queries of a block establish at a model**: con-leche's block check accepts over the true
answers, and the certificates of the string literal hold if `String` is in the block. -/
def BlkSem (V : Type w) [SetTheory V] (env : Env) (block : List ConstantInfo) (nP : Nat) (p₀ : BlockShape) (env₂ : Env)
    (m : EnvModel V env) : Prop :=
  (∃ s : Level, BlockRun (semOps V env m.M s) env block p₀ env₂ ∧ BlockLanes (semOps V env m.M s) env block p₀) ∧
    (declStoresString (.indDecl block nP) = true → StrCertRows m.M env ∧ strGateOk env₂ = true)

theorem blockStepSem (h : BlkHdr env block nP p₀ env₂) (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hN : NatFacts env) (hP : BlkSem V env block nP p₀ env₂ m) : StepS V env m.M env₂ := by
  obtain ⟨⟨s, hrun, hl⟩, hstr⟩ := hP
  have hwf₂ : EnvWF env₂ := ConLeche.Semantics.blockRun_envWF m.wf hrun
  obtain ⟨m', hag, hcov', -⟩ := blockInstallS_of (ops := semOps V env m.M s) genNodeListOpen m hoff hcov hN h.read h.names hrun hl hwf₂
    (strLawS_step m hstr h.push h.fresh)
  refine ⟨m', hag, hcov', newProofs_noStmt fun n ci hf hn => stmtKind_of_ind (nP := nP) (block := block) ?_⟩
  rw [h.push] at hf
  have hm := ConLeche.Env.find?_mem hf
  simp only [ConLeche.Env.pushDelta, List.mem_append, List.mem_reverse] at hm
  rcases hm with hm | hm
  · exact hm
  · have : (env.find? ci.name).isSome = true := by
      unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, hm, by simp⟩
    rw [ConLeche.Env.find?_name hf, hn] at this; exact nomatch this

/-- **The record of an inductive block.** -/
theorem _root_.NM.SemStep.ofBlock (h : BlkHdr env block nP p₀ env₂) :
    SemStep V env (.indDecl block nP) env₂ (BlkSem V env block nP p₀ env₂) where
  step m hoff hcov hN hP := blockStepSem h m hoff hcov hN hP
  nat := h.nat
  fresh := h.fresh
  nodup := h.nodup
  tables := h.tables
  push := h.push
  rd := h.rd

#print axioms NM.SemStep.ofBlock
end NM.Blk
