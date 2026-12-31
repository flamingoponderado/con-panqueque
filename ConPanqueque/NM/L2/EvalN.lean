import ConPanqueque.NM.L2.Beta

/-!
# NM/L2/EvalN: evaluation under pending bindings

`evalN n src P`: the value of node `n` under the frame `src` extended with the bindings `P` (outermost first, 0 for none),
without making the extended frame where the node does not need it (`eval_n`, `evalw_n` of `11_eval.pk`).
**`evalN_sim`**: it is L1's `eval` under the extended frame.
-/

namespace NM.L2
open ConLeche

/-- **`eval_n`** / `evalw_n`. -/
def evalN (ops : AtomOps) (wr : Bool) : Nat → Nat → Nat → List Nat → M Nat
  | 0, _, _, _ => fun _ => .error .fuel
  | k + 1, n, src, P => fun s =>
    if P = [] then eval ops wr (k + 1) n src s else
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .bvar i =>
        let v := if i < P.length then P.reverse.getD i 0 else frLookup s src (i - P.length)
        if v = 0 then .error .loose else .ok (v, s)
      | .sort _ => eval ops wr (k + 1) n src s
      | .const _ _ => eval ops wr (k + 1) n src s
      | .lit _ _ => eval ops wr (k + 1) n src s
      | .proj sn i e' => do
        let (v, s1) ← evalN ops wr k e' src P s
        internV (.proj sn i v) s1
      | _ => do
        let (f, s1) ← frMake src n P s
        eval ops wr (k + 1) n f s1

/-- The frame `src` with the bindings `P`, read as L1's. -/
def absFP (s : State) (src : Nat) (P : List Nat) : Frame :=
  ⟨(absF s src).inst, (P.map (absV s)).reverse ++ (absF s src).slots⟩

/-- A binder, a `let` or an application reads its frame through the trimming only. -/
def Big : Expr → Prop
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .app _ _ => True
  | _ => False

theorem eval_big {e : Expr} (h : Big e) (F : Frame) :
    NM.eval e (trimFor e F) = NM.eval e F ∧ orgsOf e (trimFor e F) = orgsOf e F := by
  cases e with
  | lam ty b => simp only [NM.eval, orgsOf, trimFor_idem, and_self]
  | forallE ty b => simp only [NM.eval, orgsOf, trimFor_idem, and_self]
  | letE ty v b => simp only [NM.eval, orgsOf, trimFor_idem, and_self]
  | app f a => simp only [NM.eval, orgsOf, trimFor_idem, and_self]
  | _ => exact h.elim

theorem lookup_ext {s : State} (hwf : s.WF) {src : Nat} {fr : FRec} (hfr : s.frames[src]? = some fr) {P : List Nat}
    (hP : ∀ x ∈ P, x < s.vals.size) (i : Nat) : (absFP s src P).lookup i =
      let v := if i < P.length then P.reverse.getD i 0 else frLookup s src (i - P.length)
      if v = 0 then none else some (absV s v) := by
  dsimp only
  by_cases hi : i < P.length
  · rw [ite_eq_left hi]
    have hl : i < P.reverse.length := by rw [List.length_reverse]; exact hi
    have hg : P.reverse[i]? = some P.reverse[i] := List.getElem?_eq_getElem hl
    have hgd : P.reverse.getD i 0 = P.reverse[i] := by rw [List.getD_eq_getElem?_getD, hg]; rfl
    have hm : P.reverse[i] < s.vals.size := hP _ (List.mem_reverse.mp (List.getElem_mem hl))
    rw [hgd]
    generalize P.reverse[i] = x at hg hm
    have hs : (absFP s src P).slots[i]? = some (absV s x) := by
      show ((P.map (absV s)).reverse ++ _)[i]? = _
      rw [← List.map_reverse, List.getElem?_append_left (by rw [List.length_map]; exact hl), List.getElem?_map, hg]; rfl
    unfold Frame.lookup
    rw [hs]
    by_cases hx : x = 0
    · subst hx; simp [hwf.absV_zero, Val.isDummy]
    · have := hwf.absV_ne_dummy (Nat.pos_of_ne_zero hx) hm
      simp [hx, this]
  · rw [ite_eq_right hi, ← lookup_sim hwf hfr]
    have hs : (absFP s src P).slots[i]? = (absF s src).slots[i - P.length]? := by
      show ((P.map (absV s)).reverse ++ _)[i]? = _
      rw [List.getElem?_append_right (by rw [List.length_reverse, List.length_map]; omega), List.length_reverse, List.length_map]
    unfold Frame.lookup
    rw [hs]

/-- **`evalN` is L1's `eval` under the extended frame.** -/
theorem evalN_sim {ops : AtomOps} (hops : ops.OK) {wr : Bool} {src : Nat} {P : List Nat} : ∀ {k n v : Nat} {s s' : State}
    {fr0 : FRec} (_ : s.WF) (_ : s.COK) (_ : s.frames[src]? = some fr0) (_ : ∀ x ∈ P, x < s.vals.size)
    (_ : evalN ops wr k n src P s = .ok (v, s')),
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ 0 < v ∧ v < s'.vals.size ∧
      NM.eval (absN s.atoms s.nodes n) (absFP s src P) = some (absV s' v) ∧
      Fr ops wr s s' (orgsOf (absN s.atoms s.nodes n) (absFP s src P))
  | 0, _, _, _, _, _, _, _, _, _, h => by unfold evalN at h; exact nomatch h
  | k + 1, n, v, s, s', fr0, hwf, hc, hfr, hP, h => by
    unfold evalN at h
    by_cases hP0 : P = []
    · rw [ite_eq_left hP0] at h
      subst hP0
      exact eval_sim hops hwf hc hfr h
    rw [ite_eq_right hP0] at h
    split at h
    · exact nomatch h
    rename_i e he
    have hkids := hwf.nodes.kids n e he
    have hE := absN_eq (a := s.atoms) hkids he
    -- the nodes evaluated under `src` itself
    have leaf : (∀ F G : Frame, F.inst = G.inst → NM.eval (absN s.atoms s.nodes n) F = NM.eval (absN s.atoms s.nodes n) G ∧
        orgsOf (absN s.atoms s.nodes n) F = orgsOf (absN s.atoms s.nodes n) G) → eval ops wr (k + 1) n src s = .ok (v, s') →
        s.Le s' ∧ s'.WF ∧ s'.COK ∧ 0 < v ∧ v < s'.vals.size ∧ NM.eval (absN s.atoms s.nodes n) (absFP s src P) = some (absV s' v) ∧
          Fr ops wr s s' (orgsOf (absN s.atoms s.nodes n) (absFP s src P)) := fun hl h => by
      rw [(hl (absFP s src P) (absF s src) rfl).1, (hl (absFP s src P) (absF s src) rfl).2]
      exact eval_sim hops hwf hc hfr h
    -- the nodes evaluated under the extended frame
    have big : Big (absN s.atoms s.nodes n) → (do let (f, s1) ← frMake src n P s; eval ops wr (k + 1) n f s1) = .ok (v, s') →
        s.Le s' ∧ s'.WF ∧ s'.COK ∧ 0 < v ∧ v < s'.vals.size ∧ NM.eval (absN s.atoms s.nodes n) (absFP s src P) = some (absV s' v) ∧
          Fr ops wr s s' (orgsOf (absN s.atoms s.nodes n) (absFP s src P)) := fun hb h => by
      obtain ⟨⟨f, s1⟩, h1, h2⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, -, hF⟩ := frMake_spec hwf he hfr hP h1
      obtain ⟨hle2, hwf2, hc2, hv0, hv, hev, hfr2⟩ := eval_sim hops hwf1 (hc.mono hwf hle1 (frMake_c h1)) hf' h2
      rw [absN_le hwf hle1 (lt_of_get he), hF] at hev hfr2
      obtain ⟨b1, b2⟩ := eval_big hb (absFP s src P)
      exact ⟨hle1.trans hle2, hwf2, hc2, hv0, hv, b1.symm.trans hev,
        (Fr.of_c hle1 (frMake_atoms h1) (frMake_c h1)).trans0 (b2 ▸ hfr2)⟩
    split at h <;> rename_i hrow
    · -- a variable
      rename_i i
      have hE' : absN s.atoms s.nodes n = .bvar i := by rw [hE, hrow]; rfl
      have hl := lookup_ext hwf hfr hP i
      have hw : (if i < P.length then P.reverse.getD i 0 else frLookup s src (i - P.length)) < s.vals.size := by
        split
        · rename_i hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hi)]
          exact hP _ (List.mem_reverse.mp (List.getElem_mem _))
        · exact frLookup_lt hwf hfr _
      dsimp only at h hl
      generalize (if i < P.length then P.reverse.getD i 0 else frLookup s src (i - P.length)) = w at h hl hw
      by_cases hv0 : w = 0
      · rw [ite_eq_left hv0] at h; exact nomatch h
      · rw [ite_eq_right hv0] at h hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨.refl _, hwf, hc, Nat.pos_of_ne_zero hv0, hw, by rw [hE', NM.eval, hl], Fr.refl _⟩
    · exact leaf (fun F G hFG => by rw [hE, hrow]; simp only [absNRow, NM.eval, orgsOf, hFG, and_self]) h
    · exact leaf (fun F G hFG => by rw [hE, hrow]; simp only [absNRow, NM.eval, orgsOf, hFG, and_self]) h
    · exact leaf (fun F G hFG => by rw [hE, hrow]; simp only [absNRow, NM.eval, orgsOf, and_self]) h
    · -- a projection
      rename_i sn i e'
      obtain ⟨⟨v1, s1⟩, h1, h2⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, hc1, hv10, hv1, hev1, hfr1⟩ := evalN_sim hops hwf hc hfr hP h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .proj sn i v1) ⟨hv10, hv1⟩ (fun q => nomatch q) h2
      refine ⟨hle1.trans hle2, hwf2, hc1.mono hwf1 hle2 (internV_c h2), hv0, hv, ?_, ?_⟩
      · rw [hE, hrow]
        simp only [absNRow, NM.eval, hev1, habs, absRow, hle1.atoms.name, Option.map_some]
      · rw [hE, hrow]; simp only [absNRow, orgsOf]; exact hfr1.trans1 (Fr.internV hle2 h2)
    · refine big ?_ h
      rw [hE]
      cases hr : e.row <;> first | trivial | (exfalso; simp_all)

end NM.L2
#print axioms NM.L2.evalN_sim
