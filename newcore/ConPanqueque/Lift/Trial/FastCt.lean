import ConPanqueque.Lift.Trial.RecReset
import ConPanqueque.NM.L2.Install

/-!
# Trial: the class readers after a constant is stored

A cached class that says something keeps its meaning when the table of constants grows (`VCls.inst`): a reader that meets an unknown constant says nothing.  The cached class
of a constant, which may also say "nothing", keeps its meaning because its type mentions stored constants only (`CCls.inst`).
-/

namespace ConPanqueque.Lift.Stores
open ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State Atoms AtomOps InstOps LvlCmp CTab LitCfg M setCt mbind atomM atomM_ok mbind_ok zcl2 headTC2 varTC2 leafTC2 typeNode2 constTC2 famTC2 bodyTC2 projTC2 mleafTC2 atc2 termNode2 fast2
  resAt typeLeaf2 termLeaf2 stripPi stripApp nodeRow sortOf peelSort finst frLookup rowD isAppN)

/-- The table grew. -/
structure CtUp (ct ct' : CTab) : Prop where
  old : ∀ c, (ct c).kind ≠ 0 → ct' c = ct c
  tbl : ∀ c, (ct c).kind = 0 → (ct c).tbl = none

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {ct ct' : CTab} {cfg' : LitCfg} {s : State}

/-- An answer that says something is given again. -/
def UpR (ct' : CTab) (cfg' : LitCfg) (f : M (Option Bool)) (s : State) : Prop :=
  ∀ b s', f s = .ok (some b, s') → f (setCt ct' cfg' s) = .ok (some b, setCt ct' cfg' s')

/-- Any answer is given again. -/
def UpA {α : Type} (ct' : CTab) (cfg' : LitCfg) (f : M α) (s : State) : Prop :=
  ∀ r s', f s = .ok (r, s') → f (setCt ct' cfg' s) = .ok (r, setCt ct' cfg' s')

theorem UpA.r {f : M (Option Bool)} (h : UpA ct' cfg' f s) : UpR ct' cfg' f s := fun _b s' e => h _ s' e

theorem UpA.atom {α : Type} [Inhabited α] {g : Atoms → Except NM.L2.Err (Nat × Atoms)} : UpA ct' cfg' (atomM g) s := fun r s' e => by
  obtain ⟨a', h1, rfl⟩ := atomM_ok e
  unfold atomM
  show (match g s.atoms with | .ok (l, a') => _ | .error e => _) = _
  rw [h1]; rfl

theorem zcl2_ct (u i : Nat) : UpA ct' cfg' (zcl2 ops cmp u i) s := fun r s' e => by
  obtain ⟨l, s1, h1, h2⟩ := mbind_ok e
  obtain ⟨a', h3, rfl⟩ := atomM_ok h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
  unfold zcl2 mbind
  rw [UpA.atom (α := Nat) _ _ h1]
  rfl

theorem peelSort_ct (n k : Nat) : peelSort (setCt ct' cfg' s) n k = peelSort s n k := by
  have h : (setCt ct' cfg' s).nodes = s.nodes := rfl
  unfold NM.L2.peelSort
  rw [peelN_nodes h]
  cases NM.L2.peelN s n k with
  | none => rfl
  | some t => show sortOf _ t = _; unfold NM.L2.sortOf; rw [nodeRow_nodes h]

theorem headTC2_ct (hu : CtUp s.ct ct') {c : Nat} (hk : (s.ct c).kind ≠ 0) (ls n : Nat) : UpA ct' cfg' (headTC2 ops io cmp c ls n) s := fun r s' e => by
  have ec : (setCt ct' cfg' s).ct c = s.ct c := hu.old c hk
  have er : resAt (setCt ct' cfg' s) c n = resAt s c n := by unfold NM.L2.resAt; rw [ec, peelSort_ct]
  unfold NM.L2.headTC2 at e ⊢
  rw [ec, er]
  rw [ite_eq_right hk] at e ⊢
  show (if (s.atoms.lvls ls).length = _ then _ else _) = _
  split at e
  · rename_i h1; rw [ite_eq_left h1]
    split at e
    · rename_i h2; rw [ite_eq_left h2]
      split at e
      · rename_i h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
      · rename_i u h3
        obtain ⟨l, s1, q1, q2⟩ := mbind_ok e
        unfold mbind
        rw [UpA.atom (α := Nat) _ _ q1]
        exact zcl2_ct _ _ _ _ q2
    · rename_i h2; rw [ite_eq_right h2]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
  · rename_i h1; rw [ite_eq_right h1]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl

theorem headTC2_some {c ls n : Nat} {b : Bool} {s' : State} (e : headTC2 ops io cmp c ls n s = .ok (some b, s')) : (s.ct c).kind ≠ 0 := fun h => by
  unfold NM.L2.headTC2 at e; rw [ite_eq_left h] at e; cases e

theorem varTC2_ct (ty n : Nat) : UpA ct' cfg' (varTC2 ops cmp ty n) s := fun r s' e => by
  unfold NM.L2.varTC2 at e ⊢
  show (match rowD s ty with | .sort l => _ | .pi nd f => _ | _ => _) = _
  split at e
  · rename_i l h; rw [h]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
  · rename_i nd f h; rw [h]; dsimp only; rw [peelSort_ct]
    split at e
    · exact zcl2_ct _ _ _ _ e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
  · rename_i h1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    split
    · rename_i l h; exact absurd h (h1 l)
    · rename_i nd f h; exact absurd h (h2 nd f)
    · rfl

/-- The leaves that are stored. -/
def TOk (ct : CTab) : NM.L2.TLeaf2 → Prop
  | .const c _ _ => (ct c).kind ≠ 0
  | _ => True

theorem leafTC2_ct (hu : CtUp s.ct ct') {l : NM.L2.TLeaf2} (hl : TOk s.ct l) (i : Nat) : UpA ct' cfg' (leafTC2 ops io cmp i l) s := fun r s' e => by
  cases l with
  | never => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
  | const c ls n =>
    obtain ⟨l, s1, q1, q2⟩ := mbind_ok e
    obtain ⟨a', -, rfl⟩ := atomM_ok q1
    show mbind _ _ _ = _
    unfold mbind
    rw [UpA.atom (α := Nat) _ _ q1]
    exact headTC2_ct (s := { s with atoms := a' }) hu hl _ _ _ _ q2
  | bound dm n =>
    show (match peelSort (setCt ct' cfg' s) n dm with | some u => _ | none => _) = _
    rw [peelSort_ct]
    dsimp only [NM.L2.leafTC2] at e
    split at e
    · rename_i u h1; rw [h1]; exact zcl2_ct _ _ _ _ e
    · rename_i h1; rw [h1]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
  | slot j n => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl
  | unk => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl

theorem leafTC2_some {l : NM.L2.TLeaf2} {i : Nat} {b : Bool} {s' : State} (e : leafTC2 ops io cmp i l s = .ok (some b, s')) : TOk s.ct l := by
  cases l with
  | const c ls n =>
    obtain ⟨l, s1, q1, q2⟩ := mbind_ok e
    obtain ⟨a', -, rfl⟩ := atomM_ok q1
    exact headTC2_some (s := { s with atoms := a' }) q2
  | _ => trivial

theorem termLeaf_nodes {s t : State} (h : t.nodes = s.nodes) : ∀ k n d, termLeaf2 t k n d = termLeaf2 s k n d
  | 0, _, _ => rfl
  | k + 1, n, d => by
    rw [NM.L2.termLeaf2, NM.L2.termLeaf2, nodeRow_nodes h]
    split
    · exact termLeaf_nodes h k _ _
    · exact termLeaf_nodes h k _ _
    · exact termLeaf_nodes h k _ _
    all_goals rfl

theorem typeNode2_ctA (hu : CtUp s.ct ct') {f g : Nat → Nat → M (Option Bool)} {t i : Nat} (hl : TOk s.ct (typeLeaf2 s t)) (hf : ∀ j n r s', f j n s = .ok (r, s') → g j n (setCt ct' cfg' s) = .ok (r, setCt ct' cfg' s'))
    {r : Option Bool} {s' : State} (e : typeNode2 ops io cmp f t i s = .ok (r, s')) : typeNode2 ops io cmp g t i (setCt ct' cfg' s) = .ok (r, setCt ct' cfg' s') := by
  unfold NM.L2.typeNode2 at e ⊢
  rw [typeLeaf_nodes (s := s) (t := setCt ct' cfg' s) rfl]
  cases h : typeLeaf2 s t with
  | slot j n => rw [h] at e; exact hf j n _ _ e
  | _ => rw [h] at e hl; exact leafTC2_ct hu hl _ _ _ e

theorem typeNode2_ct (hu : CtUp s.ct ct') {f g : Nat → Nat → M (Option Bool)} {t i : Nat} (hf : ∀ j n b s', f j n s = .ok (some b, s') → g j n (setCt ct' cfg' s) = .ok (some b, setCt ct' cfg' s'))
    {b : Bool} {s' : State} (e : typeNode2 ops io cmp f t i s = .ok (some b, s')) : typeNode2 ops io cmp g t i (setCt ct' cfg' s) = .ok (some b, setCt ct' cfg' s') := by
  unfold NM.L2.typeNode2 at e ⊢
  rw [typeLeaf_nodes (s := s) (t := setCt ct' cfg' s) rfl]
  cases h : typeLeaf2 s t with
  | slot j n => rw [h] at e; exact hf j n _ _ e
  | _ => rw [h] at e; exact leafTC2_ct hu (leafTC2_some e) _ _ _ e

theorem constTC2_some {c ls : Nat} {b : Bool} {s' : State} (e : constTC2 ops io cmp c ls s = .ok (some b, s')) : (s.ct c).kind ≠ 0 := fun h => by
  unfold NM.L2.constTC2 at e; rw [ite_eq_left h] at e; cases e

/-- The class of a stored constant, whose type names stored constants at its head. -/
theorem constTC2_ctA (hu : CtUp s.ct ct') {c : Nat} (hk : (s.ct c).kind ≠ 0) (hl : TOk s.ct (typeLeaf2 s (s.ct c).ty)) (ls : Nat) : UpA ct' cfg' (constTC2 ops io cmp c ls) s := fun r s' e => by
  have ec : (setCt ct' cfg' s).ct c = s.ct c := hu.old c hk
  unfold NM.L2.constTC2 at e ⊢
  rw [ec]
  rw [ite_eq_right hk] at e ⊢
  show (if (s.atoms.lvls ls).length = _ then _ else _) = _
  split at e
  · rename_i h1; rw [ite_eq_left h1]
    obtain ⟨l, s1, q1, q2⟩ := mbind_ok e
    obtain ⟨a', -, rfl⟩ := atomM_ok q1
    unfold mbind
    rw [UpA.atom (α := Nat) _ _ q1]
    refine typeNode2_ctA (s := { s with atoms := a' }) hu ?_ (fun _ _ r s' q => ?_) q2
    · rw [typeLeaf_nodes (s := s) (t := { s with atoms := a' }) rfl]; exact hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj q); rfl
  · rename_i h1; rw [ite_eq_right h1]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e); rfl

theorem constTC2_ct (hu : CtUp s.ct ct') (c ls : Nat) : UpR ct' cfg' (constTC2 ops io cmp c ls) s := fun b s' e => by
  have hk := constTC2_some e
  have ec : (setCt ct' cfg' s).ct c = s.ct c := hu.old c hk
  unfold NM.L2.constTC2 at e ⊢
  rw [ec]
  rw [ite_eq_right hk] at e ⊢
  show (if (s.atoms.lvls ls).length = _ then _ else _) = _
  split at e
  · rename_i h1; rw [ite_eq_left h1]
    obtain ⟨l, s1, q1, q2⟩ := mbind_ok e
    obtain ⟨a', -, rfl⟩ := atomM_ok q1
    unfold mbind
    rw [UpA.atom (α := Nat) _ _ q1]
    exact typeNode2_ct (s := { s with atoms := a' }) hu (fun _ _ b s' q => by cases q) q2
  · cases e

theorem famTC2_ct (hu : CtUp s.ct ct') {c n : Nat} {b : Bool} (e : famTC2 cmp s c n = some b) : famTC2 cmp (setCt ct' cfg' s) c n = some b := by
  have hk : (s.ct c).kind ≠ 0 := fun h => by unfold NM.L2.famTC2 at e; rw [ite_eq_left h] at e; cases e
  have ec : (setCt ct' cfg' s).ct c = s.ct c := hu.old c hk
  unfold NM.L2.famTC2 at e ⊢
  rw [ec]; exact e

theorem bodyTC2_ct (hu : CtUp s.ct ct') {n : Nat} {b : Bool} (e : bodyTC2 cmp s n = some b) : bodyTC2 cmp (setCt ct' cfg' s) n = some b := by
  have hn : (setCt ct' cfg' s).nodes = s.nodes := rfl
  unfold NM.L2.bodyTC2 NM.L2.sortOf at e ⊢
  rw [nodeRow_nodes hn, stripApp_nodes hn, nodeRow_nodes hn]
  split at e
  · exact e
  · split at e
    · exact famTC2_ct hu e
    · cases e

theorem projTC2_ct (hu : CtUp s.ct ct') {c i : Nat} {b : Bool} (e : projTC2 cmp s c i = some b) : projTC2 cmp (setCt ct' cfg' s) c i = some b := by
  have hk : (s.ct c).kind ≠ 0 := fun h => by unfold NM.L2.projTC2 at e; rw [hu.tbl c h] at e; cases e
  have ec : (setCt ct' cfg' s).ct c = s.ct c := hu.old c hk
  unfold NM.L2.projTC2 at e ⊢
  rw [ec]
  split at e
  · cases e
  · split at e
    · rename_i h1; rw [ite_eq_left h1]
      split at e
      · cases e
      · rw [stripPi_nodes (s := s) (t := setCt ct' cfg' s) rfl]; exact bodyTC2_ct hu e
    · cases e

theorem ok_some {o : Option Bool} {b : Bool} {s s' : State} (e : (Except.ok (o, s) : Except NM.L2.Err _) = .ok (some b, s')) : o = some b ∧ s = s' := Prod.mk.inj (Except.ok.inj e)

theorem mleafTC2_ct (hu : CtUp s.ct ct') (l : NM.L2.MLeaf2) (i : Nat) : UpR ct' cfg' (mleafTC2 ops io cmp i l) s := fun b s' e => by
  cases l with
  | slot j => cases e
  | unk => cases e
  | never => obtain ⟨h, rfl⟩ := ok_some e; cases h; rfl
  | proj S j => obtain ⟨h, rfl⟩ := ok_some e; exact congrArg (fun x => Except.ok (x, _)) (projTC2_ct hu h)
  | const c ls =>
    obtain ⟨l, s1, q1, q2⟩ := mbind_ok e
    obtain ⟨a', -, rfl⟩ := atomM_ok q1
    show mbind _ _ _ = _
    unfold mbind
    rw [UpA.atom (α := Nat) _ _ q1]
    exact constTC2_ct (s := { s with atoms := a' }) hu _ _ _ _ q2

theorem headTC2_ctR (hu : CtUp s.ct ct') (c ls n : Nat) : UpR ct' cfg' (headTC2 ops io cmp c ls n) s := fun _ _ e => headTC2_ct hu (headTC2_some e) _ _ _ _ e

theorem slot_ct {F G : Nat → M (Option Bool)} (hF : ∀ v b s', F v s = .ok (some b, s') → G v (setCt ct' cfg' s) = .ok (some b, setCt ct' cfg' s')) (f j : Nat) {b : Bool} {s' : State}
    (e : (if frLookup s f j = 0 then .ok (none, s) else F (frLookup s f j) s) = .ok (some b, s')) :
    (if frLookup (setCt ct' cfg' s) f j = 0 then .ok (none, setCt ct' cfg' s) else G (frLookup (setCt ct' cfg' s) f j) (setCt ct' cfg' s)) = .ok (some b, setCt ct' cfg' s') := by
  show (if frLookup s f j = 0 then _ else G (frLookup s f j) _) = _
  split at e
  · cases e
  · rename_i h; rw [ite_eq_right h]; exact hF _ _ _ e

theorem atc2_ct (hu : CtUp s.ct ct') : ∀ k v n, UpR ct' cfg' (atc2 ops io cmp k v n) s
  | 0, _, _ => fun _ _ e => nomatch e
  | k + 1, v, n => fun b s' e => by
    rw [NM.L2.atc2] at e ⊢
    have er : ∀ w, rowD (setCt ct' cfg' s) w = rowD s w := fun _ => rfl
    have ei : ∀ w, isAppN (setCt ct' cfg' s) w = isAppN s w := fun w => by unfold NM.L2.isAppN; rw [nodeRow_nodes (s := s) (t := setCt ct' cfg' s) rfl]
    simp only [er, ei]
    cases h : rowD s v with
    | const c ls => simp only [h] at e ⊢; exact headTC2_ctR hu _ _ _ _ _ e
    | app hd args =>
      simp only [h] at e ⊢
      cases h1 : rowD s hd with
      | const c ls => simp only [h1] at e ⊢; exact headTC2_ctR hu _ _ _ _ _ e
      | var l ty => simp only [h1] at e ⊢; exact varTC2_ct _ _ _ _ e
      | _ => simp only [h1] at e; cases e
    | var l ty => simp only [h] at e ⊢; exact varTC2_ct _ _ _ _ e
    | sort l =>
      simp only [h] at e ⊢
      obtain ⟨q, rfl⟩ := ok_some e; rw [q]
    | pi nd f =>
      simp only [h] at e ⊢
      split at e
      · rename_i h2; rw [ite_eq_left h2]
        exact typeNode2_ct hu (fun j m b s' q => slot_ct (F := fun v => atc2 ops io cmp k v m) (G := fun v => atc2 ops io cmp k v m) (fun v b s' q => atc2_ct hu k v m b s' q) f j q) e
      · cases e
    | thunk nd f =>
      simp only [h] at e ⊢
      split at e
      · rename_i h2; rw [ite_eq_left h2]
        exact typeNode2_ct hu (fun j m b s' q => slot_ct (F := fun v => atc2 ops io cmp k v m) (G := fun v => atc2 ops io cmp k v m) (fun v b s' q => atc2_ct hu k v m b s' q) f j q) e
      · cases e
    | _ => simp only [h] at e; cases e

theorem termNode2_ct (hu : CtUp s.ct ct') {F : Nat → M (Option Bool)} (hF : ∀ v, UpR ct' cfg' (F v) s) (nd f : Nat) : UpR ct' cfg' (termNode2 ops io cmp F nd f) s := fun b s' e => by
  unfold NM.L2.termNode2 at e ⊢
  rw [termLeaf_nodes (s := s) (t := setCt ct' cfg' s) rfl]
  cases h : termLeaf2 s (nd + 1) nd 0 with
  | slot j => rw [h] at e; exact slot_ct (F := F) (G := F) (fun v b s' q => hF v b s' q) f j e
  | _ => rw [h] at e; exact mleafTC2_ct hu _ _ _ _ e

/-- **An answer of `fast_class` that says something is given again when the table has grown.** -/
theorem fast2_ct (hu : CtUp s.ct ct') : ∀ k v, UpR ct' cfg' (fast2 ops io cmp k v) s
  | 0, _ => fun _ _ e => nomatch e
  | k + 1, v => fun b s' e => by
    rw [NM.L2.fast2] at e ⊢
    have er : ∀ w, rowD (setCt ct' cfg' s) w = rowD s w := fun _ => rfl
    simp only [er]
    cases h : rowD s v with
    | const c ls => simp only [h] at e ⊢; exact constTC2_ct hu _ _ _ _ e
    | app hd args => simp only [h] at e ⊢; exact fast2_ct hu k _ _ _ e
    | var l ty => simp only [h] at e ⊢; exact atc2_ct hu _ _ _ _ _ e
    | proj S i w => simp only [h] at e ⊢; obtain ⟨q, rfl⟩ := ok_some e; rw [projTC2_ct hu q]
    | lam nd f => simp only [h] at e ⊢; exact termNode2_ct hu (fast2_ct hu k) _ _ _ _ e
    | thunk nd f => simp only [h] at e ⊢; exact termNode2_ct hu (fast2_ct hu k) _ _ _ _ e
    | _ => simp only [h] at e ⊢; obtain ⟨q, rfl⟩ := ok_some e; cases q; rfl

theorem UpS.unCt {t : State} (h : UpS (setCt ct' cfg' s) t) : UpS s (setCt s.ct s.cfg t) :=
  ⟨⟨h.le.atoms, h.le.nodes, h.le.vals, h.le.frames, rfl, rfl, h.le.wcc, h.le.w⟩, h.nodes⟩

/-- **The class kept with a value stays its class when the table grows.** -/
theorem VCls.inst (hu : CtUp s.ct ct') {v : Nat} {b : Bool} (h : VCls ops io cmp s v (some b)) : VCls ops io cmp (setCt ct' cfg' s) v (some b) := fun t ht hc k hk => by
  have e : setCt ct' cfg' (setCt s.ct s.cfg t) = t := by
    have h1 : t.ct = ct' := ht.le.ct
    have h2 : t.cfg = cfg' := ht.le.cfg
    cases t; cases h1; cases h2; rfl
  have q := fast2_ct (ct' := ct') (cfg' := cfg') (s := setCt s.ct s.cfg t) hu k v b _ (h _ ht.unCt hc k hk)
  rwa [e] at q

/-- **The class kept with a constant stays its class when the table grows.** -/
theorem CCls.inst (hu : CtUp s.ct ct') {c : Nat} {r : Option Bool} (hk : (s.ct c).kind ≠ 0) (hl : TOk s.ct (typeLeaf2 s (s.ct c).ty)) (h : CCls ops io cmp s c r) : CCls ops io cmp (setCt ct' cfg' s) c r :=
  fun t ht hc ls h1 h2 => by
  have e : setCt ct' cfg' (setCt s.ct s.cfg t) = t := by
    have h1 : t.ct = ct' := ht.le.ct
    have h2 : t.cfg = cfg' := ht.le.cfg
    cases t; cases h1; cases h2; rfl
  have hl' : TOk s.ct (typeLeaf2 (setCt s.ct s.cfg t) (s.ct c).ty) := by rw [typeLeaf_nodes (s := s) (t := setCt s.ct s.cfg t) ht.nodes]; exact hl
  have q := constTC2_ctA (ct' := ct') (cfg' := cfg') (s := setCt s.ct s.cfg t) hu hk hl' ls r _ (h _ ht.unCt hc ls h1 h2)
  rwa [e] at q

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.VCls.inst
#print axioms ConPanqueque.Lift.Stores.CCls.inst
