import ConPanqueque.NM.L2.Guard
import ConPanqueque.NM.L2.EvalNS

/-!
# NM/L2/TelWalk: `tel_apply`

`walkGo`: the type of a spine, the binders of one telescope taken together (`13_tc.pk`, `tel_apply`).
**`sim_walkGo`**: it is L1's walk, which takes one binder at a time.
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

/-! ## Telescopes -/

/-- `c` is `b` under `j` more binders, no body on the way overflowing. -/
inductive Tel : Expr → Nat → Expr → Prop
  | nil (b : Expr) : Tel b 0 b
  | cons {ty b c : Expr} {j : Nat} : (nmask b).ovf = false → Tel b j c → Tel (.forallE ty b) (j + 1) c

/-- **The binders taken together**: from the `∀` node `pn` at most `m` of them, while the next body does not overflow. -/
def telGo (s : State) : Nat → Nat → Nat × Nat
  | 0, pn => (pn, 0)
  | m + 1, pn =>
    match nodeRow s pn with
    | some (.pi _ b) => if ovfN s b = true then (pn, 0) else ((telGo s m b).1, (telGo s m b).2 + 1)
    | _ => (pn, 0)

/-- `tel_apply` at the `∀` row `w` with `m` arguments left. -/
def telN (s : State) (w m : Nat) : Nat × Nat :=
  match rowD s w with
  | .pi pn _ => if ovfN s pn = true then (pn, 0) else telGo s m pn
  | _ => (0, 0)

theorem telGo_spec {s : State} (hwf : s.WF) : ∀ (m pn : Nat), pn < s.nodes.size →
    (telGo s m pn).1 < s.nodes.size ∧ (telGo s m pn).2 ≤ m ∧ Tel (absN s.atoms s.nodes pn) (telGo s m pn).2 (absN s.atoms s.nodes (telGo s m pn).1)
  | 0, pn, h => ⟨h, Nat.le_refl _, .nil _⟩
  | m + 1, pn, h => by
    rw [telGo]
    split
    · rename_i a b hr
      split
      · exact ⟨h, Nat.zero_le _, .nil _⟩
      · rename_i ho
        obtain ⟨o1, o2⟩ := ovfN_eq hwf (by simpa using ho)
        obtain ⟨t1, t2, t3⟩ := telGo_spec hwf m b o1
        refine ⟨t1, Nat.succ_le_succ t2, ?_⟩
        obtain ⟨e, he, hrow⟩ : ∃ e, s.nodes[pn]? = some e ∧ e.row = .pi a b := by
          unfold nodeRow at hr
          cases hg : s.nodes[pn]? with
          | none => rw [hg] at hr; exact nomatch hr
          | some e => rw [hg] at hr; exact ⟨e, rfl, Option.some.inj hr⟩
        rw [absN_eq (a := s.atoms) (hwf.nodes.kids pn e he) he, hrow]
        exact .cons o2 t3
    · exact ⟨h, Nat.zero_le _, .nil _⟩

/-- `j` policy points, then `f`. -/
def snapsThen {α : Type} : Nat → K α → K α
  | 0, f => f
  | j + 1, f => K.snap >>= fun _ => snapsThen j f

/-- **L1's walk over the inner binders of a telescope.** -/
theorem sim_tel {whS : Val → NM.M St Val} {f2 : K Nat} {rest : List Val} {b c : Expr} {j : Nat} (ht : Tel b j c) :
    ∀ (As : List Val) (F : Frame) (C : Val) (s0 : State), As.length = j → (∀ X ∈ As, X.isDummy = false) → Covers b F.slots → b.hasFvar = false →
      NM.eval b (trimFor b F) = some C →
      (∀ V s1, Inv s1 → s0.Le s1 → NM.eval c ⟨F.inst, As.reverse ++ F.slots⟩ = some V →
        Sim env tr (fun s => s = s1) f2 (walkIOS (rcS (Policy.trace tr)) whS V rest) VR) →
      Inv s0 → Sim env tr (fun s => s = s0) (snapsThen j f2) (walkIOS (rcS (Policy.trace tr)) whS C (As ++ rest)) VR := by
  induction ht with
  | nil b =>
    intro As F C s0 hl _ _ _ hC h hI
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact h C s0 hI (.refl _) (by rw [← hC, eval_trim]; rfl)
  | @cons ty b c j ho ht ih =>
    intro As F C s0 hl hd hcv hfv hC h hI
    obtain ⟨X, As, rfl⟩ : ∃ X As', As = X :: As' := by cases As with | nil => exact nomatch hl | cons X As => exact ⟨X, As, rfl⟩
    have hXd := hd X List.mem_cons_self
    simp only [NM.eval, trimFor_idem, Option.some.injEq] at hC
    subst hC
    have hFb : b.hasFvar = false := by simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv; exact hfv.2
    have hcb : Covers b (X :: F.slots) := Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcv hXd
    obtain ⟨C', hC'⟩ := eval_total (fr := trimFor b ⟨F.inst, X :: F.slots⟩) (trimFor_covers hcb) hFb
    rw [List.cons_append, walkIOS, snapsThen]
    refine Sim.eqS (mS' := rcS (Policy.trace tr) b (trimFor b ⟨F.inst, X :: F.slots⟩) >>= fun _ => walkIOS (rcS (Policy.trace tr)) whS C' (As ++ rest)) ?_ ?_
    · show (match NM.eval b (trimFor b ⟨(trimFor (.forallE ty b) F).inst, X :: (trimFor (.forallE ty b) F).slots⟩) with
        | some t' => rcS (Policy.trace tr) b (trimFor b ⟨(trimFor (.forallE ty b) F).inst, X :: (trimFor (.forallE ty b) F).slots⟩) >>= fun _ =>
            walkIOS (rcS (Policy.trace tr)) whS t' (As ++ rest)
        | none => NM.M.fail) = _
      rw [trim_next X ho, hC']
    refine Sim.bindF (sim_snap (L := orgsOf b (trimFor b ⟨F.inst, X :: F.slots⟩))) fun _ _ s1 hI1 hle1 _ => ?_
    refine ih As ⟨F.inst, X :: F.slots⟩ C' s1 (Nat.succ.inj hl) (fun Y hY => hd Y (List.mem_cons_of_mem _ hY)) hcb hFb hC' (fun V s2 hI2 hle2 hV => ?_) hI1
    refine h V s2 hI2 (hle1.trans hle2) ?_
    rw [List.reverse_cons, List.append_assoc]; exact hV

/-! ## The walk -/

/-- **`tel_apply`** (`13_tc.pk`): `ensure_pi`, then the binders of the telescope reached taken together, one alone where a mask overflows. -/
def walkGo (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) : Nat → Nat → List Nat → K Nat
  | 0, t, _ => pure t
  | _ + 1, t, [] => pure t
  | m + 1, t, a :: as =>
    K.read (fun s => (rowD s t).kind) >>= fun kd =>
      (if kd = 6 then pure t else wh2 t) >>= fun w =>
        K.read (fun s => (piKids s w, telN s w (as.length + 1))) >>= fun q =>
          match q.1 with
          | some (_, pb, pf) =>
            if q.2.2 = 0 then piCod2 ops k pb pf a >>= fun t' => K.snap >>= fun _ => walkGo ops k wh2 m t' as
            else K.lift (evalN ops false k q.2.1 pf ((a :: as).take q.2.2)) >>= fun t' =>
              snapsThen q.2.2 (walkGo ops k wh2 m t' ((a :: as).drop q.2.2))
          | none => K.fail .internal

theorem piOfS_ne {wh : Val → NM.M St Val} {T : Val} (hk : kindV T ≠ 6) (hnp : T.neverPi = true) : piOfS wh T = wh T := by
  unfold piOfS
  split
  · exact absurd rfl hk
  · rw [ite_eq_left hnp]

/-- **`tel_apply` is L1's walk.** -/
theorem sim_walkGo {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) :
    ∀ (m : Nat) (as : List Nat) (t : Nat) (T : Val) (As : List Val), as.length ≤ m →
      Sim env tr (fun s => VR s t T ∧ VRs s as As) (walkGo ops k wh2 m t as) (walkIOS (rcS (Policy.trace tr)) whS T As) VR := by
  have nil : ∀ (m t : Nat) (T : Val) (As : List Val),
      Sim env tr (fun s => VR s t T ∧ VRs s [] As) (walkGo ops k wh2 m t []) (walkIOS (rcS (Policy.trace tr)) whS T As) VR := fun m t T As => by
    refine Sim.fix fun s0 hI0 ⟨ht, ha⟩ => ?_
    obtain rfl := ha.nil
    rw [walkIOS, show walkGo ops k wh2 m t [] = pure t by cases m <;> rfl]
    exact Sim.pure (by rintro s - rfl; exact ht)
  intro m
  induction m with
  | zero =>
    intro as t T As hm
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hm)
    exact nil _ _ _ _
  | succ m ih =>
    intro as t T As hm
    cases as with
    | nil => exact nil _ _ _ _
    | cons a as =>
    refine Sim.fix fun s0 hI0 ⟨ht, ha⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    have hal : as.length ≤ m := Nat.le_of_succ_le_succ hm
    rw [walkGo, walkIOS]
    refine Sim.readL fun s0' _ hs => ?_
    subst hs
    refine Sim.bindF (R := VR) (mS := piOfS whS T) ?_ fun w W s1 hI1 hle1 hw => ?_
    · by_cases hk6 : (rowD s0' t).kind = 6
      · rw [ite_eq_left hk6]
        have hT : piOfS whS T = pure T := by
          rcases piKids_spec hI0 ht with ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, hne⟩
          · rfl
          · exact absurd (by rw [VR.kind hI0 ht]; exact hk6) hne
        rw [hT]
        exact Sim.pure (by rintro s - rfl; exact ht)
      · rw [ite_eq_right hk6]
        rw [piOfS_ne (wh := whS) (by rw [VR.kind hI0 ht]; exact hk6)
          (by rw [VR.neverPi hI0 ht]; simpa using hk6)]
        exact (hwh t T).pre (by rintro s - rfl; exact ht)
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    dsimp only
    rcases piKids_spec hI1 hw with h1 | ⟨hkn, -⟩
    case inr => rw [hkn]; exact Sim.fail
    obtain ⟨pd, pb, pf, ty, bd, fr, hkids, rfl, hcp, hnd, hnb, hf⟩ := h1
    rw [hkids]
    dsimp only
    have hx1 := hx.mono hI0.wf hle1
    have has1 := has.mono hI0.wf hle1
    obtain ⟨-, -, hbody⟩ := pi_evals hI1 hnd hnb hcp
    have hXd : X.isDummy = false := by rw [← hx1.2]; exact hI1.wf.absV_ne_dummy hx1.1.1 hx1.1.2
    obtain ⟨hcb, cod, hcod⟩ := hbody X hXd
    rw [hcod]
    dsimp only
    by_cases h0 : (telN s1' w (as.length + 1)).2 = 0
    · rw [ite_eq_left h0]
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl; exact ⟨hnb, hf, hx1⟩)) fun t' s2 hI2 hle2 ht' => ?_
      refine Sim.bindF (sim_snap (L := orgsOf bd (trimFor bd ⟨fr.inst, X :: fr.slots⟩)))
        fun _ _ s3 hI3 hle3 _ => ?_
      exact (ih as t' cod As' hal).pre (by
        rintro s - rfl
        exact ⟨ht'.mono hI2.wf hle3, has1.mono hI1.wf (hle2.trans hle3)⟩)
    rw [ite_eq_right h0]
    -- the telescope
    obtain ⟨j, hj, c, hc1, hc2, hj2, hT⟩ : ∃ j, (telN s1' w (as.length + 1)).2 = j + 1 ∧ ∃ c, (telN s1' w (as.length + 1)).1 = c ∧ c < s1'.nodes.size ∧ j ≤ as.length ∧
        Tel bd j (absN s1'.atoms s1'.nodes c) := by
      unfold telN at h0 ⊢
      split at h0
      · rename_i pn pf' hrw
        split at h0
        · exact absurd rfl h0
        · rename_i ho
          rw [ite_eq_right ho]
          obtain ⟨o1, -⟩ := ovfN_eq hI1.wf (by simpa using ho)
          have hk0 : piKids s1' w = some (pd, pb, pf) := hkids
          unfold piKids at hk0
          rw [hrw] at hk0
          dsimp only at hk0
          rw [telGo] at h0 ⊢
          split at h0
          · rename_i a' b' hnr
            rw [hnr] at hk0
            obtain ⟨-, rfl, rfl⟩ : a' = pd ∧ b' = pb ∧ pf' = pf := by simpa using hk0
            split at h0
            · exact absurd rfl h0
            · rename_i ho'
              rw [ite_eq_right ho']
              obtain ⟨t1, t2, t3⟩ := telGo_spec hI1.wf as.length b' hnb.1
              exact ⟨_, rfl, _, rfl, t1, t2, hnb.2 ▸ t3⟩
          · exact absurd rfl h0
      · exact absurd rfl h0
    rw [hc1, hj]
    have hlen : as.length = As'.length := by rw [← has.2, List.length_map]
    have hnd' : ∀ Y ∈ As', Y.isDummy = false := fun Y hY => by
      rw [← has1.2] at hY
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hY
      exact hI1.wf.absV_ne_dummy (has1.1 y hy).1 (has1.1 y hy).2
    have hFb : bd.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI1.wf.nodes pb
    -- the value of the last body
    have hcov : ∀ {b c : Expr} {j : Nat}, Tel b j c → ∀ (Ys : List Val) (sl : List Val), Ys.length = j → (∀ Y ∈ Ys, Y.isDummy = false) → Covers b sl → b.hasFvar = false →
        Covers c (Ys.reverse ++ sl) ∧ c.hasFvar = false := fun ht => by
      induction ht with
      | nil b => intro Ys sl hl _ h1 h2; obtain rfl := List.eq_nil_of_length_eq_zero hl; exact ⟨h1, h2⟩
      | @cons ty b c j _ _ ih =>
        intro Ys sl hl hd h1 h2
        obtain ⟨Y, Ys, rfl⟩ : ∃ Y Ys', Ys = Y :: Ys' := by cases Ys with | nil => exact nomatch hl | cons Y Ys => exact ⟨Y, Ys, rfl⟩
        have hFb : b.hasFvar = false := by simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h2; exact h2.2
        have hcb : Covers b (Y :: sl) := Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) h1 (hd Y List.mem_cons_self)
        rw [List.reverse_cons, List.append_assoc]
        exact ih Ys (Y :: sl) (Nat.succ.inj hl) (fun Z hZ => hd Z (List.mem_cons_of_mem _ hZ)) hcb hFb
    have hlt : (As'.take j).length = j := by rw [List.length_take]; omega
    obtain ⟨cv, cf⟩ := hcov hT (As'.take j) (X :: fr.slots) hlt (fun Y hY => hnd' Y (List.mem_of_mem_take hY)) hcb hFb
    obtain ⟨V, hV⟩ := eval_total (fr := ⟨fr.inst, (As'.take j).reverse ++ X :: fr.slots⟩) cv cf
    have e1 : ((X :: As').take (j + 1)).reverse ++ fr.slots = (As'.take j).reverse ++ X :: fr.slots := by
      rw [List.take_succ_cons, List.reverse_cons, List.append_assoc]; rfl
    refine Sim.bindLF (b := V) (R := VR) ((sim_evalN (fr := fr) (As := (X :: As').take (j + 1)) hops hk (by rw [e1]; exact cv) (by rw [e1]; exact hV)).pre (by
      rintro s - rfl
      exact ⟨⟨hc2, rfl⟩, hf, VRs.take ⟨fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx1.1
        · exact has1.1 v hv, by rw [List.map_cons, hx1.2, has1.2]⟩ _⟩)) fun t' s2 hI2 hle2 ht' => ?_
    rw [snapsThen, List.drop_succ_cons]
    refine Sim.bindF (sim_snap (L := orgsOf bd (trimFor bd ⟨fr.inst, X :: fr.slots⟩))) fun _ _ s3 hI3 hle3 _ => ?_
    rw [← List.take_append_drop j As']
    refine sim_tel hT (As'.take j) ⟨fr.inst, X :: fr.slots⟩ cod s3 hlt (fun Y hY => hnd' Y (List.mem_of_mem_take hY)) hcb hFb hcod (fun V' s4 hI4 hle4 hV' => ?_) hI3
    obtain rfl : V = V' := Option.some.inj (hV.symm.trans hV')
    refine (ih (as.drop j) t' V (As'.drop j) (by rw [List.length_drop]; omega)).pre ?_
    rintro s - rfl
    exact ⟨ht'.mono hI2.wf (hle3.trans hle4), (has1.drop j).mono hI1.wf (hle2.trans (hle3.trans hle4))⟩

end NM.L2
#print axioms NM.L2.sim_walkGo
