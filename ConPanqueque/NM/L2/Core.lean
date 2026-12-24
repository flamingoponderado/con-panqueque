import ConPanqueque.NM.L2.Env
import ConPanqueque.NM.L2.Zeta

/-!
# NM/L2/Core: the steps of the knot on the flat stores

* `evalHA` (`force_app`/`force_appw`, `11_eval.pk`): head and arguments of an application node
  under the thunk's frame, no strictness test.  `evalHA_sim`: it is L1's `evalHeadArgs`, with
  the origins `orgsHA`.
* `projCtor2` (`reduce_proj_core`, constructor case, `12_red.pk`): by the projection table of
  the structure's row.  `projCtor2_spec`: it is L1's `projStep`.
* `core2` (`core_step`): ζ (`zeta2`), the force of a thunk over an application, a
  λ/thunk/projection head, the projection value; the recursor head calls ι.
* `Sub`: the steps that are still parameters (ι, the literal projections, the literal
  reductions), with their statements `Sub.OK`.
* `steps`, `steps_ok`: `Steps.OK` from `Sub.OK`; `knot_sim'`.
-/

namespace NM.L2
open ConLeche

/-! ## `force_app` -/

/-- **`force_app`**: the head and the arguments of an application node (the head is
EVALUATED, whatever it is), left to right. -/
def evalHA (ops : AtomOps) (wr : Bool) : Nat → Nat → Nat → M (Nat × List Nat)
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, n, fr => fun s =>
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .app f x _ => do
        let (p, s1) ← evalHA ops wr k f fr s
        let (v, s2) ← eval ops wr k x fr s1
        pure ((p.1, p.2 ++ [v]), s2)
      | _ => do
        let (v, s1) ← eval ops wr k n fr s
        pure ((v, []), s1)

theorem evalHeadArgs_of_head (e : Expr) (fr : Frame) (h : ∀ F A, e ≠ .app F A) :
    evalHeadArgs e fr = (NM.eval e fr).map (·, []) := by
  cases e <;> first | rfl | exact absurd rfl (h _ _)

theorem orgsHA_of_head (e : Expr) (fr : Frame) (h : ∀ F A, e ≠ .app F A) :
    orgsHA e fr = orgsOf e fr := by
  cases e <;> first | exact absurd rfl (h _ _) | simp [orgsHA, orgsOf]

/-- **`force_app` is L1's `evalHeadArgs`.** -/
theorem evalHA_sim {ops : AtomOps} (hops : ops.OK) : ∀ (k : Nat) (wr : Bool) (n fr : Nat)
    (s s' : State) (p : Nat × List Nat) (fr0 : FRec), s.WF → s.COK →
    s.frames[fr]? = some fr0 → evalHA ops wr k n fr s = .ok (p, s') →
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (0 < p.1 ∧ p.1 < s'.vals.size) ∧
      (∀ x ∈ p.2, 0 < x ∧ x < s'.vals.size) ∧
      evalHeadArgs (absN s.atoms s.nodes n) (absF s fr) =
        some (absV s' p.1, p.2.map (absV s')) ∧
      Fr ops wr s s' (orgsHA (absN s.atoms s.nodes n) (absF s fr))
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [evalHA] at h
  | k + 1, wr, n, fr, s, s', p, fr0, hwf, hcok, hfr, h => by
    rw [evalHA] at h
    cases hn : s.nodes[n]? with
    | none => simp [hn] at h
    | some e =>
      have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
      cases hrow : e.row with
      | app f x hd =>
        simp only [hn, hrow] at h
        obtain ⟨⟨p1, s1⟩, h1, h⟩ := ebind_ok.mp h
        obtain ⟨⟨v, s2⟩, h2, h⟩ := ebind_ok.mp h
        dsimp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        rw [hrow] at hE
        have hxn : x < n := hwf.nodes.kids n e hn x (by rw [hrow]; simp [NRec.kids])
        have hnn := lt_of_get hn
        obtain ⟨hle1, hwf1, hc1, hp1, hargs1, hsp, hfr1⟩ :=
          evalHA_sim hops k wr f fr s s1 p1 fr0 hwf hcok hfr h1
        obtain ⟨hle2, hwf2, hc2, hv0, hv, hev, hfr2⟩ :=
          eval_sim hops hwf1 hc1 (hle1.frames fr fr0 hfr) h2
        rw [absN_le hwf hle1 (Nat.lt_trans hxn hnn), absF_le hwf hle1 hfr] at hev hfr2
        refine ⟨hle1.trans hle2, hwf2, hc2, ⟨hp1.1, hle2.vlt hp1.2⟩, fun y hy => ?_, ?_, by
          rw [hE]; simp only [absNRow, orgsHA]; exact hfr1.trans hfr2⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact ⟨(hargs1 y hy).1, hle2.vlt (hargs1 y hy).2⟩
          · rw [List.mem_singleton.mp hy]; exact ⟨hv0, hv⟩
        · rw [hE]
          simp only [absNRow, evalHeadArgs, hsp, hev, List.map_append, List.map_cons,
            List.map_nil]
          rw [absV_le' hwf1 hle2 hp1.2,
            List.map_congr_left fun y hy => absV_le' hwf1 hle2 (hargs1 y hy).2]
      | _ =>
        have hna : ∀ f x hd, e.row ≠ .app f x hd := by
          rw [hrow]; intro _ _ _ hh; exact nomatch hh
        simp only [hn, hrow] at h
        obtain ⟨⟨h1, s1⟩, hev, h⟩ := ebind_ok.mp h
        dsimp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        obtain ⟨hle, hwf', hc', hv0, hv, hev, hfr1⟩ := eval_sim hops hwf hcok hfr hev
        have hnapp : ∀ F A, absN s.atoms s.nodes n ≠ .app F A := by
          rw [hE]; exact absNRow_not_app hna
        refine ⟨hle, hwf', hc', ⟨hv0, hv⟩, fun y hy => by simp at hy, ?_, by
          rw [orgsHA_of_head _ _ hnapp]; exact hfr1⟩
        rw [evalHeadArgs_of_head _ _ hnapp, hev]
        rfl

/-! ## The projection step at a constructor application -/

/-- `reduce_proj_core` after the literal tests, on the row of the subject's head. -/
def projRow (s : State) (sn i : Nat) (args : List Nat) : VRec → Option Nat
  | .const k ls =>
    match (s.ct sn).tbl with
    | some (tc, np, nf, nl) =>
      if k = tc ∧ i < nf ∧ args.length = np + nf ∧ (s.atoms.lvls ls).length = nl ∧
          (s.ct tc).kind = 5 ∧ args.length ≤ (s.ct tc).arity then args[np + i]?
      else none
    | none => none
  | _ => none

/-- **`reduce_proj_core`, constructor case**: field `i` of structure `sn` at the reduced
subject `c`. -/
def projCtor2 (s : State) (sn i c : Nat) : Option Nat :=
  projRow s sn i (headArgs2 s c).2 (rowD s (headArgs2 s c).1)

theorem projRow_of_kind {s : State} {sn i : Nat} {args : List Nat} {r : VRec} (h : r.kind ≠ 3) :
    projRow s sn i args r = none := by
  cases r <;> first | rfl | exact absurd rfl h

theorem kindOf_eq_five {o : Option ConstantInfo} :
    kindOf o = 5 ↔ ∃ cv np nf ind, o = some (.ctorInfo cv np nf ind) := by
  constructor
  · intro h
    cases o with
    | none => exact nomatch h
    | some ci => cases ci <;> first | exact ⟨_, _, _, _, rfl⟩ | exact nomatch h
  · rintro ⟨cv, np, nf, ind, rfl⟩; rfl

theorem projStep_not_const {env : Env} {N : Name} {i : Nat} {C : Val}
    (h : kindV C.headArgs.1 ≠ 3) : projStep env N i C = none := by
  unfold projStep
  obtain ⟨hd, args, hha⟩ : ∃ hd args, C.headArgs = (hd, args) := ⟨_, _, rfl⟩
  rw [hha] at h ⊢
  cases hd <;> first | rfl | exact absurd rfl h

/-- **The constructor case of `reduce_proj_core` is L1's `projStep`.** -/
theorem projCtor2_spec {env : Env} {s : State} (hI : Inv s) (hct : CtOK env s) {c : Nat}
    {C : Val} (hc : VR s c C) (sn i : Nat) :
    projStep env (s.atoms.name sn) i C = (projCtor2 s sn i c).map (absV s) ∧
      ∀ r, projCtor2 s sn i c = some r → VOK s r := by
  obtain ⟨hha, hh, hargs⟩ := headArgs2_spec hI hc
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold projCtor2
  rw [rowD_of hr]
  by_cases hk3 : r.kind = 3
  · obtain ⟨k, ls, rfl⟩ := row_const_of_kind hk3
    have hcst := absV_const hI.wf hr
    have hok : ∀ r', (projRow s sn i (headArgs2 s c).2 (.const k ls)) = some r' → VOK s r' := by
      intro r' h'
      simp only [projRow] at h'
      split at h'
      · split at h'
        · exact hargs r' (List.mem_of_getElem? h')
        · exact nomatch h'
      · exact nomatch h'
    refine ⟨?_, hok⟩
    unfold projStep Env.findProj?
    rw [hha, hcst]
    have ht := hct.tbl sn
    simp only [projRow]
    cases htb : (s.ct sn).tbl with
    | none =>
      cases hft : env.findTable? (s.atoms.name sn) with
      | none => rfl
      | some t => rw [htb, hft] at ht; exact ht.elim
    | some q =>
      obtain ⟨tc, np, nf, nl⟩ := q
      cases hft : env.findTable? (s.atoms.name sn) with
      | none => rw [htb, hft] at ht; exact ht.elim
      | some t =>
        rw [htb, hft] at ht
        obtain ⟨h1, rfl, rfl, rfl⟩ := ht
        dsimp only
        by_cases hi : i < t.numFields
        · simp only [hi, ↓reduceIte, true_and]
          have hkk := hct.kind tc
          rw [h1] at hkk
          show (match env.find? t.ctor with
            | some (.ctorInfo cvC _ _ _) =>
              if s.atoms.name k = t.ctor ∧ i < t.numFields ∧
                  ((headArgs2 s c).2.map (absV s)).length = t.numParams + t.numFields ∧
                  (s.atoms.lvls ls).length = t.levelParams.length ∧
                  (Expr.peelPis ((headArgs2 s c).2.map (absV s)).length cvC.type).isSome = true
              then ((headArgs2 s c).2.map (absV s))[t.numParams + i]?
              else none
            | _ => none) = _
          rw [List.length_map]
          by_cases hk5 : (s.ct tc).kind = 5
          · obtain ⟨cv, np', nf', ind, hfd⟩ := kindOf_eq_five.mp (hkk ▸ hk5)
            rw [hfd]
            dsimp only
            have hctor := hct.ctor tc cv np' nf' ind (by rw [h1]; exact hfd)
            have hname : s.atoms.name k = t.ctor ↔ k = tc := by
              rw [← h1]
              exact ⟨fun h => hI.inj.name _ _ h, fun h => by rw [h]⟩
            by_cases hcond : k = tc ∧ (headArgs2 s c).2.length = t.numParams + t.numFields ∧
                (s.atoms.lvls ls).length = t.levelParams.length ∧
                (headArgs2 s c).2.length ≤ (s.ct tc).arity
            · obtain ⟨c1, c2, c3, c4⟩ := hcond
              rw [ite_cond_eq_true _ _ (eq_true ⟨hname.mpr c1, hi, c2, c3, (hctor _).mp c4⟩),
                ite_cond_eq_true _ _ (eq_true ⟨c1, c2, c3, hk5, c4⟩), List.getElem?_map]
            · rw [ite_cond_eq_false _ _ (eq_false fun h =>
                  hcond ⟨hname.mp h.1, h.2.2.1, h.2.2.2.1, (hctor _).mpr h.2.2.2.2⟩),
                ite_cond_eq_false _ _ (eq_false fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)]
              rfl
          · rw [ite_cond_eq_false _ _ (eq_false fun h => hk5 h.2.2.2.1)]
            have hne : ∀ cv np' nf' ind, env.find? t.ctor ≠ some (.ctorInfo cv np' nf' ind) :=
              fun cv np' nf' ind hfd => hk5 (hkk ▸ kindOf_eq_five.mpr ⟨_, _, _, _, hfd⟩)
            cases hfd : env.find? t.ctor with
            | none => rfl
            | some ci => cases ci <;> first | rfl | exact absurd hfd (hne _ _ _ _)
        · simp only [hi, ↓reduceIte, false_and, and_false, Option.map_none]
  · rw [projRow_of_kind hk3]
    refine ⟨?_, fun _ h => nomatch h⟩
    rw [projStep_not_const (by rw [hha, hkd]; exact hk3)]
    rfl

end NM.L2
