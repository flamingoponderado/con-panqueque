import ConPanqueque.NM.L2.Beta

/-!
# NM/L2/Zeta: the ζ step on the flat stores

`zeta2`: the first case of `core_step` (`nm-pancake/src/12_red.pk:41-47`): a thunk over a
`let`.  The writing copy of the evaluator on the value, one frame cell, the writing copy on the
body.  `zeta2_sim`: it is L1's `zetaStep`, and the origins it writes are among `orgsCore`.
-/

namespace NM.L2
open ConLeche

/-- ζ at the thunk `v` over a `let` node. -/
def zeta2 (ops : AtomOps) (k v : Nat) : M Nat := fun s =>
  match s.vals[v]? with
  | some (.thunk n f) =>
    match s.nodes[n]? with
    | some e =>
      match e.row with
      | .letE _ x b => do
        let (xv, s1) ← eval ops true k x f s
        let (fid, s2) ← frMake f b [xv] s1
        eval ops true k b fid s2
      | _ => .error .internal
    | none => .error .internal
  | _ => .error .internal

/-- **ζ on the flat stores is L1's `zetaStep`**, with the origins of L1's hook at the step. -/
theorem zeta2_sim {ops : AtomOps} (hops : ops.OK) {k v n f ty x b r : Nat} {e : NEnt}
    {s s' : State} (hwf : s.WF) (hc : s.COK) (hv : s.vals[v]? = some (.thunk n f))
    (he : s.nodes[n]? = some e) (hrow : e.row = .letE ty x b)
    (h : zeta2 ops k v s = .ok (r, s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (0 < r ∧ r < s'.vals.size) ∧
      ∃ ty' x' b' inst slots, absV s v = .thunk (.letE ty' x' b') inst slots ∧
        zetaStep x' b' ⟨inst, slots⟩ = some (absV s' r) ∧
        Fr ops true s s' (orgsCore (absV s v)) := by
  obtain ⟨-, fr0, hfr, -⟩ := hwf.rows v _ hv
  have hkids := hwf.nodes.kids n e he
  have hN : absN s.atoms s.nodes n = .letE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes x)
      (absN s.atoms s.nodes b) := by
    rw [absN_eq hkids he, hrow]; rfl
  have hbn : b < s.nodes.size :=
    Nat.lt_trans (hkids b (by rw [hrow]; simp [NRec.kids])) (lt_of_get he)
  unfold zeta2 at h
  simp only [hv, he, hrow] at h
  obtain ⟨⟨xv, s1⟩, h1, h⟩ := ebind_ok.mp h
  obtain ⟨⟨fid, s2⟩, h2, h⟩ := ebind_ok.mp h
  dsimp only at h
  obtain ⟨hle1, hwf1, hc1, hx0, hxv, hev1, hfr1⟩ := eval_sim hops hwf hc hfr h1
  obtain ⟨eb, heb⟩ := get_of_lt hbn
  obtain ⟨hle2, hwf2, ⟨fr', hf'⟩, -, hF⟩ := frMake_spec hwf1 (hle1.nodes b eb heb)
    (hle1.frames f fr0 hfr) (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact hxv) h2
  obtain ⟨hle3, hwf3, hc3, hr0, hr, hev3, hfr3⟩ :=
    eval_sim hops hwf2 (hc1.mono hwf1 hle2 (frMake_c h2)) hf' h
  rw [absN_le hwf1 hle2 (lt_of_get (hle1.nodes b eb heb)), absN_le hwf hle1 hbn, hF,
    absN_le hwf hle1 hbn, absF_le hwf hle1 hfr] at hev3 hfr3
  have hA : absV s v = .thunk (.letE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes x)
      (absN s.atoms s.nodes b)) (absF s f).inst (absF s f).slots := by
    rw [hwf.absV_eq hv]
    simp only [absRow, hN, absEnv_of hfr, absF_of hfr]
  refine ⟨hle1.trans (hle2.trans hle3), hwf3, hc3, ⟨hr0, hr⟩, _, _, _, _, _, hA, ?_, ?_⟩
  · unfold zetaStep
    show (match NM.eval (absN s.atoms s.nodes x) (absF s f) with
      | some X => NM.eval (absN s.atoms s.nodes b)
          (trimFor (absN s.atoms s.nodes b) ⟨(absF s f).inst, X :: (absF s f).slots⟩)
      | none => none) = _
    rw [hev1]
    exact hev3
  · rw [hA]
    unfold orgsCore
    show Fr ops true s s' (match NM.eval (absN s.atoms s.nodes x) (absF s f) with
      | some xv => orgsOf (absN s.atoms s.nodes x) (absF s f) ++
          orgsOf (absN s.atoms s.nodes b)
            (trimFor (absN s.atoms s.nodes b) ⟨(absF s f).inst, xv :: (absF s f).slots⟩)
      | none => [])
    rw [hev1]
    exact hfr1.trans ((Fr.of_c hle2 (frMake_atoms h2) (frMake_c h2)).trans0 hfr3)

end NM.L2

#print axioms NM.L2.zeta2_sim
