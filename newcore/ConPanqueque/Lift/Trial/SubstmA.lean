import ConPanqueque.Lift.Trial.FrIntern
import ConPanqueque.Lift.Trial.InferProj

/-!
# Trial: parts of the substitution

`SubAt`: what `substm_go` does.  The facts of a derivation (`Go.memo`, `Gos.facts`, `Gos.clo`).  **`EPre.frow`**: the words of a frame;
**`EPre.farD`**: the depth word of a far cell.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FW FCell FRep FarOK farL internF AtomOps State VOK VRec Memo SigOK MemoOK NoTrail vdOf fvdOf RCov CovF)

variable {σ : Type}

/-! ### Facts of the model -/

section
variable {τ : List (Nat × Nat)} {lm : Nat}

theorem Go.memo (hlm : ∀ p ∈ τ, lm ≤ p.1) {v r : Nat} {mm m1 : Memo} {s s1 : State} (h : Go τ lm v mm s r m1 s1) (hwf : s.WF) (hσ : SigOK s τ) (hv : VOK s v)
    (hm : MemoOK s τ mm) : MemoOK s1 τ m1 := by
  obtain ⟨K, h⟩ := h
  exact ((NM.L2.go_gos_sim hlm K).1 v mm m1 s s1 r hwf hσ hv hm (h K (Nat.le_refl _))).2.2.2.2.1

theorem Gos.facts (hlm : ∀ p ∈ τ, lm ≤ p.1) {xs ys : List Nat} {mm m1 : Memo} {s s1 : State} (h : Gos τ lm xs mm s ys m1 s1) (hwf : s.WF) (hσ : SigOK s τ)
    (hx : ∀ x ∈ xs, x < s.vals.size) (hm : MemoOK s τ mm) : MemoOK s1 τ m1 ∧ s.Le s1 ∧ s1.WF ∧ ∀ y ∈ ys, y < s1.vals.size := by
  obtain ⟨K, h⟩ := h.ok
  obtain ⟨a, b, -, c, -, d, -⟩ := (NM.L2.go_gos_sim hlm K).2 xs ys mm m1 s s1 hwf hσ hx hm (h K (Nat.le_refl _))
  exact ⟨d, a, b, c⟩

/-- The frame of a substituted closure covers the node. -/
theorem Gos.clo (hlm : ∀ p ∈ τ, lm ≤ p.1) {s s1 s2 : State} {n f f2 : Nat} {fr : FRec} {xs : List Nat} {mm m1 : Memo} (h : Gos τ lm fr.slots mm s xs m1 s1)
    (hwf : s.WF) (hσ : SigOK s τ) (hn : n < s.nodes.size) (hfr : s.frames[f]? = some fr) (hm : MemoOK s τ mm) (hcov : RCov s) (hcf : CovF s n f)
    (h2 : internF ⟨fr.inst, xs⟩ s1 = .ok (f2, s2)) : s2.WF ∧ s1.Le s2 ∧ RCov s2 ∧ f2 < s2.frames.size ∧ ∀ s3, s2.Le s3 → CovF s3 n f2 := by
  obtain ⟨K, h⟩ := h.ok
  have h1 := h K (Nat.le_refl _)
  have hxs := (hwf.frames f fr hfr).2
  obtain ⟨hle1, hwf1, -, hlt, hpos, -, habs⟩ := (NM.L2.go_gos_sim hlm K).2 fr.slots xs mm m1 s s1 hwf hσ hxs hm h1
  obtain ⟨hcov1, hat1⟩ := (NM.L2.go_gos_cov hlm K).2 fr.slots xs mm m1 s s1 hwf hσ hxs hm hcov h1
  obtain ⟨hle2, hwf2, hf2, hat, -, hvals⟩ := NM.L2.internF_spec hwf1 (fr := ⟨fr.inst, xs⟩) (Nat.lt_of_lt_of_le (hwf.frames f fr hfr).1 hle1.atoms.nin) hlt
    (hpos.2.2 (hwf.fcanon f fr hfr)) h2
  refine ⟨hwf2, hle2, hcov1.plain hwf1 hle2 (NM.L2.Plain.of_vals hvals), NM.L2.lt_of_get hf2, fun s3 hle3 => ?_⟩
  refine NM.L2.CovF.mono hwf2 hle3 ((hle1.trans hle2).nlt hn) hf2 ?_
  show NM.Covers (NM.L2.absN s2.atoms s2.nodes n) (NM.L2.absF s2 f2).slots
  rw [NM.L2.absN_le hwf (hle1.trans hle2) hn]
  have hF : (NM.L2.absF s2 f2).slots = NM.substVss (NM.L2.absσ s τ) (fr.slots.map (NM.L2.absV s)) := by
    rw [NM.L2.absF_of hf2, NM.substVss_eq_map, ← habs]
    exact List.map_congr_left fun x hx => NM.L2.absV_le' hwf1 hle2 (hlt x hx)
  rw [hF]
  have hcf' : NM.Covers (NM.L2.absN s.atoms s.nodes n) (fr.slots.map (NM.L2.absV s)) := by
    have h0 : NM.Covers _ (NM.L2.absF s f).slots := hcf
    rw [NM.L2.absF_of hfr] at h0; exact h0
  refine hcf'.substVss fun x hx' hd => NM.L2.substVs_nd (NM.L2.absσ_nd hwf hσ) x ?_ hd
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx'
  exact hcov.wf hwf y

theorem vdOf_le {s s1 : State} (hwf : s.WF) (hle : s.Le s1) {v : Nat} (hv : v < s.vals.size) : vdOf s1 v = vdOf s v := by
  unfold vdOf; rw [NM.L2.absV_le' hwf hle hv]
end

/-- The word `j` of a list is changed. -/
theorem argsAt_set {C : Ctx} {m m' : W → W} {p x : W} {l : List W} (h : ArgsAt C m p l) {j : Nat} (hj : j < l.length) (h1 : ld32 C m' (slot4 p j) = some x)
    (h2 : ∀ q : W, q.toNat % 4 = 0 → q ≠ slot4 p j → ld32 C m' q = ld32 C m q) : ArgsAt C m' p (l.set j x) := by
  refine ⟨h.al, by rw [List.length_set]; exact h.fits, fun i w hw => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  rw [List.length_set] at hi
  have ti := h.toNat (Nat.le_of_lt hi); have tj := h.toNat (Nat.le_of_lt hj); have al := h.al
  by_cases e : i = j
  · subst e
    rw [List.getElem?_set_self hj] at hw
    rw [h1]; exact hw
  · rw [List.getElem?_set_ne (fun q => e q.symm)] at hw
    exact (h2 _ (by omega) (ne_of_toNat (by omega))).trans (h.rd i w hw)

/-! ### The engine -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T T1 : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b b1 : W} {s : St σ} {I : IdMap} {fs : State}

/-- A step after the middle of a call; the tables may be others. -/
theorem EMid.step' {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I1 I2 : IdMap} {fs1 fs2 : State} {ty1 ty2 : Gh}
    (h : EMid L T1 nn ty b b1 m φ I fs ty1 s1 I1 fs1) (h' : EStep L T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    EMid L T nn ty b b1 m φ I fs ty2 s2 I2 fs2 :=
  ⟨h.sf.trans h'.sf, h.ext.trans h'.ext h.grow, h'.nodes.trans h.nodes, h.grow.trans h'.grow, h.le.trans h'.le,
    ⟨h'.gh.1.trans h.gh.1, h'.gh.2.trans h.gh.2⟩, h'.pre, fun a a1 a2 a3 => (h'.keep a a1 a2 (by have := h.up; omega)).trans (h.keep a a1 a2 a3), h.up⟩

/-- The words of a frame. -/
theorem EPre.frow (h : EPre L T nn ty b s I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) :
    ∃ cells w, FRep cells w fr ∧ FRow C s.mem (I.F f) (fkey I w) ∧ FarRep C s.mem I fs.vals.size cells ∧ FarOK cells ∧
      ∀ c, 0 < c → c < cells.size → ld32 C s.mem (rowC c + 16) = some (nw (depL (vdOf fs) (farL cells c))) ∧ depL (vdOf fs) (farL cells c) < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨w, h1, h2⟩ := hM.row hf
  refine ⟨cells, w, h1, h2, hp.evm.far, hM.st.ff.far, fun c c0 c1 => ?_⟩
  obtain ⟨dv, df, d1, d2⟩ := hM.dep
  have e := (d1.eq h.wf).1
  have hs : ∀ {l : List Nat}, (∀ x ∈ l, x < fs.vals.size) → depL dv l = depL (vdOf fs) l := fun {l} => by
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro hl
      have q := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      rw [depL, depL, q, e x (hl x List.mem_cons_self)]
  refine ⟨by rw [← hs (d2.lt c c1)]; exact d2.rd c c0 c1, ?_⟩
  have hb : ∀ x ∈ farL cells c, vdOf fs x ≤ fs.vals.size := fun x hx => by
    rw [← e x (d2.lt c c1 x hx)]; exact Nat.le_trans (d1.le x (d2.lt c c1 x hx)) (Nat.le_of_lt (d2.lt c c1 x hx))
  have := depL_le (dv := vdOf fs) (l := farL cells c) hb
  have := h.nvals
  omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.Gos.clo
#print axioms ConPanqueque.Lift.Stores.EPre.frow
