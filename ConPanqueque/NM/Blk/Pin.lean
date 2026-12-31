import ConPanqueque.NM.Blk.Step
import ConPanqueque.NM.Blk.PinWF

/-!
# NM/Blk/Pin: the pinned blocks (`Nat`, `Empty`, `False`, `Eq`)

Their model is con-leche's own (`basisS_at_natK`, …), so nothing is asked of a run: the block is the pin
up to its level names, and it is new.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Semantics (BasisInstallRun)

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo} {nP : Nat} {p₀ : BlockShape} {kind : BasisKind}

/-- **What is known of a pinned block**: it is read, is the pin, is new, and pushes what it declares. -/
structure PinHdr (env : Env) (block : List ConstantInfo) (nP : Nat) (p₀ : BlockShape) (kind : BasisKind) (env₂ : Env) : Prop where
  read : ConLeche.readBlock nP block = .ok p₀
  hit : basisNameHit block = some kind
  ok : pinListOk block kind.decls = true
  fresh : ∀ c ∈ declConstants (.indDecl block nP), env.find? c.name = none
  push : env₂ = env.pushDelta (declConstants (.indDecl block nP)) (declTables (.indDecl block nP))
  rd : BlkReads (.indDecl block nP) env₂

section
variable (h : PinHdr env block nP p₀ kind env₂)
include h

theorem PinHdr.ne : kind ≠ .quotK := by
  rintro rfl
  have hm := List.mem_of_find?_eq_some h.hit
  simp at hm

theorem PinHdr.consts : declConstants (.indDecl block nP) = kind.storedAt block := by
  simp only [declConstants, h.read]; exact (blockInstall_pinned h.hit h.ok h.read).1

theorem PinHdr.tabs : declTables (.indDecl block nP) = [] := by
  simp only [declTables, h.read, (blockInstall_pinned h.hit h.ok h.read).2, Option.getD_some]

theorem PinHdr.nodup : ((declConstants (.indDecl block nP)).map (·.name)).Nodup := by
  rw [h.consts]
  have hn : kind.decls.map (·.name) = block.map (·.name) := by
    have := List.find?_some h.hit
    simpa using this
  have hlen : kind.installed.length = block.length := by
    have := congrArg List.length hn
    simp only [List.length_map] at this
    rw [← this]
    cases kind <;> rfl
  rw [show (kind.storedAt block).map (·.name) = kind.installed.map (·.name) from storedAt_names kind.installed block hlen]
  have hq := h.ne
  cases kind <;> first | exact absurd rfl hq | decide

theorem PinHdr.inst : BasisInstallRun env (kind.storedAt block) env₂ := by
  have p := h.push
  rw [h.consts, h.tabs] at p
  subst p
  refine basisInstallRun_of_push (h.consts ▸ h.nodup) fun n hn => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
  exact h.fresh c (by rw [h.consts]; exact hc)

theorem pinStep (m : EnvModel V env) (hcov : LfpCover m []) : StepS V env m.M env₂ := by
  have hnoS : ∀ {M' : Name → List Nat → V}, ProofLeavesOn (fun n => env.find? n = none) env₂ M' :=
    newProofs_noStmt fun n ci hf hn => stmtKind_of_ind (nP := nP) (block := block) (by
      rw [h.push] at hf
      have hm := ConLeche.Env.find?_mem hf
      simp only [ConLeche.Env.pushDelta, List.mem_append, List.mem_reverse] at hm
      rcases hm with hm | hm
      · exact hm
      · have : (env.find? ci.name).isSome = true := by
          unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, hm, by simp⟩
        rw [ConLeche.Env.find?_name hf, hn] at this; exact nomatch this)
  have hwf₂ := pin_wf m.wf h.ne h.ok h.inst
  have hinst := h.inst
  have hnq := h.ne
  have hok := h.ok
  have hlist := h.ok
  simp only [ConLeche.pinListOk, Bool.and_eq_true] at hlist
  obtain ⟨hlist, hlinks⟩ := hlist
  cases kind with
  | quotK => exact absurd rfl hnq
  | natK =>
    obtain ⟨m', hag, hL⟩ := basisS_at_natK consTransport m hlist hinst hwf₂
    exact ⟨m', hag, indTier.basis_cover m m' _ hcov hnq hok hinst hwf₂ hag hL rfl, hnoS⟩
  | emptyK =>
    obtain ⟨m', hag, hL⟩ := basisS_at_emptyK consTransport m hlist hinst hwf₂
    exact ⟨m', hag, indTier.basis_cover m m' _ hcov hnq hok hinst hwf₂ hag hL rfl, hnoS⟩
  | falseK =>
    obtain ⟨m', hag, hL⟩ := basisS_at_falseK consTransport m hlist hinst hwf₂
    exact ⟨m', hag, indTier.basis_cover m m' _ hcov hnq hok hinst hwf₂ hag hL rfl, hnoS⟩
  | eqK =>
    obtain ⟨m', hag, p, hL⟩ := basisS_at_eqK consTransport m hlist hlinks hinst hwf₂
    exact ⟨m', hag, indTier.basis_cover m m' _ hcov hnq hok hinst hwf₂ hag hL ⟨p, rfl⟩, hnoS⟩

/-- **The record of a pinned block.** -/
theorem _root_.NM.SemStep.pinned : SemStep V env (.indDecl block nP) env₂ fun _ => True where
  step m _ hcov _ _ := pinStep h m hcov
  nat hN := natFacts_basis hN h.hit h.inst
  fresh := h.fresh
  nodup := h.nodup
  tables t ht := by rw [h.tabs] at ht; exact nomatch ht
  push := h.push
  rd := h.rd
end

#print axioms NM.SemStep.pinned
end NM.Blk
