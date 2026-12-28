import ConPanqueque.Lift.Trial.IotaKnot
import ConPanqueque.NM.L2.FastClass

/-!
# Trial: the class readers can be read again

`Stb m s`: if the reader `m` answers at `s`, it only stores levels, and in every later state it gives the same answer and changes nothing.
**`fast2_stb`**: so does `fast_class`.  The program keeps the answers in the rows (`VF_CLASS`, `CPD`), and this is why it may.
-/

namespace ConPanqueque.Lift.Stores
open ConPanqueque.Lift ConPanqueque.Lift.Lvl
open ConLeche (Level)
open NM.L2 (AtomOps InstOps LvlCmp Atoms State M NRec VRec NEnt FRec nodeRow rowD frLookup kidsF peelN sortOf peelSort stripPi stripApp domAt headLeaf2 typeLeaf2 termLeaf2
  mbind atomM zcl2 headTC2 varTC2 leafTC2 typeNode2 constTC2 famTC2 bodyTC2 projTC2 mleafTC2 termNode2 atc2 fast2 finst resAt isAppN get_of_lt lt_of_get rowD_of)

/-! ### The states -/

/-- The atoms are stored once. -/
structure HC (a : Atoms) : Prop where
  lv : LvOK a
  lvls : ∀ i j, i < a.nls → j < a.nls → a.lvls i = a.lvls j → i = j
  inst : ∀ i j, i < a.nin → j < a.nin → a.inst i = a.inst j → i = j
  pos : 0 < a.nin
  id : a.inst 0 = NM.Inst.id

/-- Later states with the same nodes. -/
structure UpS (s t : State) : Prop where
  le : s.Le t
  nodes : t.nodes = s.nodes

theorem UpS.refl (s : State) : UpS s s := ⟨.refl _, rfl⟩
theorem UpS.trans {a b c : State} (h : UpS a b) (h' : UpS b c) : UpS a c := ⟨h.le.trans h'.le, h'.nodes.trans h.nodes⟩

theorem UpS.atoms {s : State} {a' : Atoms} (h : s.atoms.Ext a') : UpS s { s with atoms := a' } :=
  ⟨⟨h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩

/-- The ids in the rows are in range. -/
structure Vd (s : State) : Prop where
  wf : s.WF
  nc : ∀ (n : Nat) (e : NEnt) (c ls : Nat), s.nodes[n]? = some e → e.row = .const c ls → c < 2 ^ 27
  vc : ∀ (v c ls : Nat), s.vals[v]? = some (.const c ls) → c < 2 ^ 27
  ct : ∀ c, c < 2 ^ 27 → (s.ct c).kind ≠ 0 → ∀ rs, (s.ct c).res = some rs → rs < s.atoms.nl

theorem Vd.atoms {s : State} (h : Vd s) {a' : Atoms} (hx : s.atoms.Ext a') : Vd { s with atoms := a' } :=
  ⟨(h.wf.setAtoms hx).2, h.nc, h.vc, fun c h1 h2 rs h3 => Nat.lt_of_lt_of_le (h.ct c h1 h2 rs h3) hx.nl⟩

/-- **The answer can be read again.** -/
def Stb {α : Type} (m : M α) (s : State) : Prop :=
  ∀ r s', m s = .ok (r, s') → (∃ a', s' = { s with atoms := a' } ∧ s.atoms.Ext a') ∧ ∀ t, UpS s' t → HC t.atoms → m t = .ok (r, t)

section
variable {α β : Type}

theorem Stb.read {g : State → α} {s : State} (h : ∀ t, UpS s t → g t = g s) : Stb (fun s => .ok (g s, s)) s := fun r s' e => by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  exact ⟨⟨s.atoms, rfl, .refl _⟩, fun t ht _ => by show Except.ok (g t, t) = _; rw [h t ht]⟩

theorem Stb.const {s : State} (a : α) : Stb (fun s => .ok (a, s)) s := Stb.read (g := fun _ => a) fun _ _ => rfl

theorem Stb.err {s : State} {e : NM.L2.Err} : Stb (α := α) (fun _ => .error e) s := fun _ _ h => nomatch h

/-- The reader is another one here and later. -/
theorem Stb.at {F G : M α} {s : State} (h : Stb G s) (e : ∀ t, UpS s t → F t = G t) : Stb F s := fun r s' q => by
  rw [e s (.refl _)] at q
  obtain ⟨⟨a', rfl, hx⟩, h2⟩ := h r s' q
  exact ⟨⟨a', rfl, hx⟩, fun t ht hc => (e t ((UpS.atoms hx).trans ht)).trans (h2 t ht hc)⟩

theorem Stb.bind {m : M α} {f : α → M β} {s : State} (h : Stb m s) (h' : ∀ a a', m s = .ok (a, { s with atoms := a' }) → s.atoms.Ext a' → Stb (f a) { s with atoms := a' }) :
    Stb (mbind m f) s := fun r s' q => by
  obtain ⟨a, s1, q1, q2⟩ := NM.L2.mbind_ok q
  obtain ⟨⟨a1, rfl, hx1⟩, k1⟩ := h a s1 q1
  obtain ⟨⟨a2, rfl, hx2⟩, k2⟩ := h' a a1 q1 hx1 r s' q2
  refine ⟨⟨a2, rfl, hx1.trans hx2⟩, fun t ht hc => ?_⟩
  unfold mbind
  rw [k1 t ((UpS.atoms (s := { s with atoms := a1 }) hx2).trans ht) hc]
  exact k2 t ht hc
end

/-! ### The level services -/

/-- What was stored is found again. -/
structure OpsStb (ops : AtomOps) (io : InstOps) : Prop where
  linst : ∀ (a a' : Atoms) (l i l' : Nat), l < a.nl → i < a.nin → ops.linst a l i = .ok (l', a') → ∀ b, a'.Ext b → HC b → ops.linst b l i = .ok (l', b)
  lsinst : ∀ (a a' : Atoms) (l i l' : Nat), l < a.nls → i < a.nin → ops.lsinst a l i = .ok (l', a') → ∀ b, a'.Ext b → HC b → ops.lsinst b l i = .ok (l', b)
  instMk : ∀ (a a' : Atoms) (ps : List ConLeche.Name) (l i : Nat), l < a.nls → io.instMk a ps l = .ok (i, a') → ∀ b, a'.Ext b → HC b → io.instMk b ps l = .ok (i, b)

theorem lvlOps_stb (slot : Nat → Nat → Nat) : OpsStb (lvlOps slot) (lvlInst slot) where
  linst a a' l i l' hl hi h b hb hc := by
    obtain ⟨h1, h2, h3⟩ := (lvlOps_ok slot).linst a a' l i l' hl hi h
    have hx := h1.trans hb
    show (open Classical in if LvOK b then Except.ok (addLvl (atI b i (b.lvl l)) b) else _) = _
    rw [ite_eq_left hc.lv]
    refine congrArg _ (addLvl_stored _ hc.lv l' (Nat.lt_of_lt_of_le h2 hb.nl) ?_)
    rw [hb.lvl _ h2, h3]; unfold atI; rw [hx.inst i hi, hx.lvl l hl]
  lsinst a a' l i l' hl hi h b hb hc := by
    obtain ⟨h1, h2, h3⟩ := (lvlOps_ok slot).lsinst a a' l i l' hl hi h
    have hx := h1.trans hb
    have ev : (b.lvls l).map (atI b i) = b.lvls l' := by
      rw [hb.lvls _ h2, h3, hx.lvls l hl]; unfold atI; rw [hx.inst i hi]
    have hsto : ∃ xs : List Nat, (∀ x ∈ xs, x < a'.nl) ∧ a'.lvls l' = xs.map a'.lvl ∨ l' = l := by
      dsimp only [lvlOps] at h
      split at h
      · rename_i hk
        have h := Except.ok.inj h
        unfold addLs at h
        split at h
        · exact ⟨[], .inr (Prod.mk.inj h).1.symm⟩
        obtain ⟨-, -, g3, g4⟩ := addLvlL_spec ((a.lvls l).map (atI a i)) hk
        obtain ⟨-, -, g7, g8, g9⟩ := putLvls_spec (addLvlL ((a.lvls l).map (atI a i)) a).2 ((a.lvls l).map (atI a i))
        rw [h] at g7 g8 g9
        dsimp only at g7 g8 g9
        exact ⟨_, .inl ⟨fun x hx => by rw [g8]; exact g3 x hx, by rw [g7, g9]; exact g4.symm⟩⟩
      · exact nomatch h
    show (open Classical in if LvOK b then Except.ok (addLs b l ((b.lvls l).map (atI b i))) else _) = _
    rw [ite_eq_left hc.lv, ev]
    unfold addLs
    have hl'b := Nat.lt_of_lt_of_le h2 hb.nls
    split
    · rename_i e
      rw [hc.lvls l' l hl'b (Nat.lt_of_lt_of_le hl hx.nls) e]
    · rename_i ne
      obtain ⟨xs, ⟨g1, g2⟩ | rfl⟩ := hsto
      · have e : b.lvls l' = xs.map b.lvl := by
          rw [hb.lvls _ h2, g2]; exact List.map_congr_left fun x hx => (hb.lvl x (g1 x hx)).symm
        rw [e, addLvlL_stored xs hc.lv fun x hx => Nat.lt_of_lt_of_le (g1 x hx) hb.nl]
        exact congrArg _ (putLvls_stored hc.lvls hl'b e)
      · exact absurd rfl ne
  instMk a a' ps l i hl h b hb hc := by
    obtain ⟨h1, h2, h3, -⟩ := (lvlInst_ok slot).instMk a a' ps l i hl h
    have hx := h1.trans hb
    show (open Classical in if 0 < b.nin ∧ b.inst 0 = NM.Inst.id then Except.ok (addInst b ps l) else _) = _
    rw [ite_eq_left ⟨hc.pos, hc.id⟩]
    refine congrArg _ ?_
    unfold addInst
    have hib := Nat.lt_of_lt_of_le h2 hb.nin
    split
    · rename_i e
      subst e
      rw [hc.inst i 0 hib hc.pos (by rw [hb.inst _ h2, h3, hc.id]; rfl)]
    · rename_i ne
      refine putInst_stored hc.inst hib ?_
      rw [hb.inst _ h2, h3, hx.lvls l hl]
      cases ps with
      | nil => exact absurd rfl ne
      | cons p ps => rfl

/-! ### The reads -/

section
variable {s t : State}

theorem UpS.nodeRow (h : UpS s t) (n : Nat) : nodeRow t n = nodeRow s n := by unfold NM.L2.nodeRow; rw [h.nodes]

theorem UpS.stripPi (h : UpS s t) : ∀ k n d, stripPi t k n d = stripPi s k n d
  | 0, _, _ => rfl
  | k + 1, n, d => by
    rw [NM.L2.stripPi, NM.L2.stripPi, h.nodeRow]
    split
    · exact h.stripPi k _ _
    · rfl

theorem UpS.stripApp (h : UpS s t) : ∀ k n d, stripApp t k n d = stripApp s k n d
  | 0, _, _ => rfl
  | k + 1, n, d => by
    rw [NM.L2.stripApp, NM.L2.stripApp, h.nodeRow]
    split
    · exact h.stripApp k _ _
    · rfl

theorem UpS.domAt (h : UpS s t) : ∀ k n, domAt t k n = domAt s k n
  | 0, n => by rw [NM.L2.domAt, NM.L2.domAt, h.nodeRow]
  | k + 1, n => by
    rw [NM.L2.domAt, NM.L2.domAt, h.nodeRow]
    split
    · exact h.domAt k _
    · rfl

theorem UpS.peelN (h : UpS s t) : ∀ k n, peelN t k n = peelN s k n
  | 0, _ => rfl
  | k + 1, n => by
    rw [NM.L2.peelN, NM.L2.peelN, h.nodeRow]
    split
    · exact h.peelN k _
    · rfl

theorem UpS.sortOf (h : UpS s t) (n : Nat) : sortOf t n = sortOf s n := by unfold NM.L2.sortOf; rw [h.nodeRow]
theorem UpS.peelSort (h : UpS s t) (n k : Nat) : peelSort t n k = peelSort s n k := by
  unfold NM.L2.peelSort; rw [h.peelN]
  split
  · exact h.sortOf _
  · rfl

theorem UpS.typeLeaf (h : UpS s t) (n : Nat) : typeLeaf2 t n = typeLeaf2 s n := by
  unfold typeLeaf2 headLeaf2
  rw [h.stripPi, h.sortOf]
  simp only [h.stripApp, h.nodeRow, h.domAt]

theorem UpS.termLeaf (h : UpS s t) : ∀ k n d, termLeaf2 t k n d = termLeaf2 s k n d
  | 0, _, _ => rfl
  | k + 1, n, d => by
    rw [termLeaf2, termLeaf2, h.nodeRow]
    split <;> first | exact h.termLeaf k _ _ | rfl

theorem UpS.isAppN (h : UpS s t) (n : Nat) : isAppN t n = isAppN s n := by unfold NM.L2.isAppN; rw [h.nodeRow]

theorem UpS.rowD (h : UpS s t) {v : Nat} (hv : v < s.vals.size) : rowD t v = rowD s v := NM.L2.rowD_le h.le hv

theorem UpS.frLookup (h : UpS s t) {f : Nat} {fr : FRec} (hf : s.frames[f]? = some fr) (j : Nat) : frLookup t f j = frLookup s f j := by
  unfold NM.L2.frLookup; rw [NM.L2.kidsF_of hf, NM.L2.kidsF_of (h.le.frames f fr hf)]

theorem UpS.finst (h : UpS s t) {f : Nat} {fr : FRec} (hf : s.frames[f]? = some fr) : finst t f = finst s f := by
  rw [NM.L2.finst_of hf, NM.L2.finst_of (h.le.frames f fr hf)]

theorem sortOf_lt (h : Vd s) {n u : Nat} (e : sortOf s n = some u) : u < s.atoms.nl := by
  unfold NM.L2.sortOf NM.L2.nodeRow at e
  cases hn : s.nodes[n]? with
  | none => rw [hn] at e; exact nomatch e
  | some r =>
    rw [hn] at e
    have ha := h.wf.nodes.atoms n r hn
    simp only [Option.map_some] at e
    split at e
    · rename_i q
      injection q with q
      rw [q] at ha; injection e with e; rw [← e]; exact ha
    · exact nomatch e

theorem peelSort_lt (h : Vd s) {n k u : Nat} (e : peelSort s n k = some u) : u < s.atoms.nl := by
  unfold NM.L2.peelSort at e
  split at e
  · exact sortOf_lt h e
  · exact nomatch e

theorem nodeRow_const (h : Vd s) {n c ls : Nat} (e : nodeRow s n = some (.const c ls)) : c < 2 ^ 27 ∧ ls < s.atoms.nls := by
  unfold NM.L2.nodeRow at e
  cases hn : s.nodes[n]? with
  | none => rw [hn] at e; exact nomatch e
  | some r =>
    rw [hn] at e
    have e : r.row = .const c ls := Option.some.inj e
    have ha := h.wf.nodes.atoms n r hn
    rw [e] at ha
    exact ⟨h.nc n r c ls hn e, ha⟩

theorem typeLeaf_const (h : Vd s) {n c ls m : Nat} (e : typeLeaf2 s n = .const c ls m) : c < 2 ^ 27 ∧ ls < s.atoms.nls := by
  unfold typeLeaf2 at e
  split at e
  · exact nomatch e
  unfold headLeaf2 at e
  split at e
  · rename_i q; injection e with e1 e2 _; subst e1 e2; exact nodeRow_const h q
  · split at e
    · split at e <;> exact nomatch e
    · exact nomatch e
  · exact nomatch e

theorem termLeaf_const (h : Vd s) {c ls : Nat} : ∀ k n d, termLeaf2 s k n d = .const c ls → c < 2 ^ 27 ∧ ls < s.atoms.nls
  | 0, _, _, e => nomatch e
  | k + 1, n, d, e => by
    rw [termLeaf2] at e
    split at e
    · exact termLeaf_const h k _ _ e
    · exact termLeaf_const h k _ _ e
    · exact termLeaf_const h k _ _ e
    · rename_i q; injection e with e1 e2; subst e1 e2; exact nodeRow_const h q
    · split at e <;> exact nomatch e
    all_goals exact nomatch e
end

/-! ### The readers -/

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {s : State}

theorem zcl2_stb (hops : ops.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) {u i : Nat} (hu : u < s.atoms.nl) (hi : i < s.atoms.nin) : Stb (zcl2 ops cmp u i) s := by
  refine Stb.bind (fun r s' e => ?_) fun l a' e _ => Stb.read (g := fun s => some (cmp.zero s.atoms l)) fun t ht => ?_
  · obtain ⟨a', e1, rfl⟩ := NM.L2.atomM_ok e
    replace e := e1
    refine ⟨⟨a', rfl, (hops.linst _ _ _ _ _ hu hi e).1⟩, fun t ht hc => ?_⟩
    unfold atomM
    dsimp only
    rw [ho.linst _ _ _ _ _ hu hi e t.atoms ht.le.atoms hc]
  · obtain ⟨a2, e, q⟩ := NM.L2.atomM_ok e
    obtain rfl : a' = a2 := congrArg State.atoms q
    have hl := (hops.linst _ _ _ _ _ hu hi e).2.1
    show some (cmp.zero t.atoms l) = some (cmp.zero a' l)
    rw [hcmp.zero _ _ hl, hcmp.zero _ _ (Nat.lt_of_lt_of_le hl ht.le.atoms.nl), ht.le.atoms.lvl l hl]

theorem instMk_stb (hio : io.OK) (ho : OpsStb ops io) {ps : List ConLeche.Name} {ls : Nat} (hl : ls < s.atoms.nls) : Stb (atomM fun a => io.instMk a ps ls) s := fun r s' e => by
  obtain ⟨a', e1, rfl⟩ := NM.L2.atomM_ok e
  replace e := e1
  refine ⟨⟨a', rfl, (hio.instMk _ _ _ _ _ hl e).1⟩, fun t ht hc => ?_⟩
  unfold atomM
  dsimp only
  rw [ho.instMk _ _ _ _ _ hl e t.atoms ht.le.atoms hc]

theorem lsinst_stb (hops : ops.OK) (ho : OpsStb ops io) {ls i : Nat} (hl : ls < s.atoms.nls) (hi : i < s.atoms.nin) : Stb (atomM fun a => ops.lsinst a ls i) s := fun r s' e => by
  obtain ⟨a', e1, rfl⟩ := NM.L2.atomM_ok e
  replace e := e1
  refine ⟨⟨a', rfl, (hops.lsinst _ _ _ _ _ hl hi e).1⟩, fun t ht hc => ?_⟩
  unfold atomM
  dsimp only
  rw [ho.lsinst _ _ _ _ _ hl hi e t.atoms ht.le.atoms hc]

theorem headTC2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {c ls n : Nat} (hc : c < 2 ^ 27) (hl : ls < s.atoms.nls) :
    Stb (headTC2 ops io cmp c ls n) s := by
  have ec : ∀ t, UpS s t → t.ct = s.ct := fun t ht => ht.le.ct
  have el : ∀ t, UpS s t → t.atoms.lvls ls = s.atoms.lvls ls := fun t ht => ht.le.atoms.lvls ls hl
  have er : ∀ t, UpS s t → resAt t c n = resAt s c n := fun t ht => by unfold resAt; rw [ec t ht, ht.peelSort]
  by_cases k0 : (s.ct c).kind = 0
  · exact (Stb.const none).at fun t ht => by unfold headTC2; rw [ec t ht, ite_eq_left k0]
  by_cases k1 : (s.atoms.lvls ls).length = (s.ct c).nlps
  case neg => exact (Stb.const none).at fun t ht => by unfold headTC2; rw [ec t ht, el t ht, ite_eq_right k0, ite_eq_right k1]
  by_cases k2 : n ≤ (s.ct c).arity
  case neg => exact (Stb.const none).at fun t ht => by unfold headTC2; rw [ec t ht, el t ht, ite_eq_right k0, ite_eq_left k1, ite_eq_right k2]
  cases k3 : resAt s c n with
  | none => exact (Stb.const none).at fun t ht => by unfold headTC2; rw [ec t ht, el t ht, ite_eq_right k0, ite_eq_left k1, ite_eq_left k2, er t ht, k3]
  | some u =>
    have hu : u < s.atoms.nl := by
      unfold resAt at k3
      split at k3
      · exact hs.ct c hc k0 u k3
      · exact peelSort_lt hs k3
    refine Stb.at (G := mbind (atomM fun a => io.instMk a (s.ct c).lps ls) fun inst => zcl2 ops cmp u inst) ((instMk_stb hio ho hl).bind fun i a' e hx => ?_) fun t ht => by
      unfold headTC2; rw [ec t ht, el t ht, ite_eq_right k0, ite_eq_left k1, ite_eq_left k2, er t ht, k3]
    obtain ⟨a2, e, q⟩ := NM.L2.atomM_ok e
    obtain rfl : a' = a2 := congrArg State.atoms q
    exact zcl2_stb hops ho hcmp (Nat.lt_of_lt_of_le hu hx.nl) (hio.instMk _ _ _ _ _ hl e).2.1

theorem varTC2_stb (hops : ops.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {ty n : Nat} (hv : ty < s.vals.size) : Stb (varTC2 ops cmp ty n) s := by
  obtain ⟨r, hr⟩ := get_of_lt hv
  have hok := hs.wf.rows ty r hr
  have e : ∀ t, UpS s t → rowD t ty = r := fun t ht => (ht.rowD hv).trans (rowD_of hr)
  cases r with
  | sort l =>
    refine (Stb.read (g := fun s => if n = 0 then some (cmp.zero s.atoms l) else none) fun t ht => ?_).at fun t ht => by unfold varTC2; rw [e t ht]
    have hl : l < s.atoms.nl := hok
    show (if n = 0 then some (cmp.zero t.atoms l) else none) = if n = 0 then some (cmp.zero s.atoms l) else none
    rw [hcmp.zero _ _ hl, hcmp.zero _ _ (Nat.lt_of_lt_of_le hl ht.le.atoms.nl), ht.le.atoms.lvl l hl]
  | pi nd f =>
    obtain ⟨-, fr, hf, -⟩ := hok
    cases k : peelSort s n nd with
    | none => exact (Stb.const none).at fun t ht => by unfold varTC2; rw [e t ht]; dsimp only; rw [ht.peelSort, k]
    | some u =>
      refine (zcl2_stb (i := finst s f) hops ho hcmp (peelSort_lt hs k) (by rw [NM.L2.finst_of hf]; exact (hs.wf.frames f fr hf).1)).at fun t ht => ?_
      unfold varTC2; rw [e t ht]; dsimp only; rw [ht.peelSort, k, ht.finst hf]
  | _ => exact (Stb.const none).at fun t ht => by unfold varTC2; rw [e t ht]

theorem leafTC2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {i : Nat} (hi : i < s.atoms.nin) {l : NM.L2.TLeaf2}
    (hl : ∀ c ls m, l = .const c ls m → c < 2 ^ 27 ∧ ls < s.atoms.nls) : Stb (leafTC2 ops io cmp i l) s := by
  cases l with
  | never => exact Stb.const _
  | slot j n => exact Stb.const _
  | unk => exact Stb.const _
  | const c ls n =>
    obtain ⟨h1, h2⟩ := hl c ls n rfl
    refine (lsinst_stb hops ho h2 hi).bind fun l' a' e hx => ?_
    obtain ⟨a2, e, q⟩ := NM.L2.atomM_ok e
    obtain rfl : a' = a2 := congrArg State.atoms q
    exact headTC2_stb hops hio ho hcmp (hs.atoms hx) h1 (hops.lsinst _ _ _ _ _ h2 hi e).2.1
  | bound dm n =>
    cases k : peelSort s n dm with
    | none => exact (Stb.const none).at fun t ht => by unfold leafTC2; dsimp only; rw [ht.peelSort, k]
    | some u => exact (zcl2_stb (i := i) hops ho hcmp (peelSort_lt hs k) hi).at fun t ht => by unfold leafTC2; dsimp only; rw [ht.peelSort, k]

theorem typeNode2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {t i : Nat} (hi : i < s.atoms.nin)
    {sl : Nat → Nat → M (Option Bool)} (hsl : ∀ j n, Stb (sl j n) s) : Stb (typeNode2 ops io cmp sl t i) s := by
  cases k : typeLeaf2 s t with
  | slot j n => exact (hsl j n).at fun u hu => by unfold typeNode2; rw [hu.typeLeaf, k]
  | const c ls n =>
    refine (leafTC2_stb (l := .const c ls n) hops hio ho hcmp hs hi fun c' ls' m e => ?_).at fun u hu => by unfold typeNode2; rw [hu.typeLeaf, k]
    injection e with e1 e2 _; subst e1 e2; exact typeLeaf_const hs k
  | never => exact (leafTC2_stb (l := .never) hops hio ho hcmp hs hi fun c' ls' m e => nomatch e).at fun u hu => by unfold typeNode2; rw [hu.typeLeaf, k]
  | bound dm n => exact (leafTC2_stb (l := .bound dm n) hops hio ho hcmp hs hi fun c' ls' m e => nomatch e).at fun u hu => by unfold typeNode2; rw [hu.typeLeaf, k]
  | unk => exact (leafTC2_stb (l := .unk) hops hio ho hcmp hs hi fun c' ls' m e => nomatch e).at fun u hu => by unfold typeNode2; rw [hu.typeLeaf, k]

theorem constTC2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {c ls : Nat} (hl : ls < s.atoms.nls) :
    Stb (constTC2 ops io cmp c ls) s := by
  have ec : ∀ t, UpS s t → t.ct = s.ct := fun t ht => ht.le.ct
  have el : ∀ t, UpS s t → t.atoms.lvls ls = s.atoms.lvls ls := fun t ht => ht.le.atoms.lvls ls hl
  by_cases k0 : (s.ct c).kind = 0
  · exact (Stb.const none).at fun t ht => by unfold constTC2; rw [ec t ht, ite_eq_left k0]
  by_cases k1 : (s.atoms.lvls ls).length = (s.ct c).nlps
  case neg => exact (Stb.const none).at fun t ht => by unfold constTC2; rw [ec t ht, el t ht, ite_eq_right k0, ite_eq_right k1]
  refine Stb.at (G := mbind (atomM fun a => io.instMk a (s.ct c).lps ls) fun inst => typeNode2 ops io cmp (fun _ _ s1 => .ok (none, s1)) (s.ct c).ty inst)
    ((instMk_stb hio ho hl).bind fun i a' e hx => ?_) fun t ht => by unfold constTC2; rw [ec t ht, el t ht, ite_eq_right k0, ite_eq_left k1]
  obtain ⟨a2, e, q⟩ := NM.L2.atomM_ok e
  obtain rfl : a' = a2 := congrArg State.atoms q
  exact typeNode2_stb hops hio ho hcmp (hs.atoms hx) (hio.instMk _ _ _ _ _ hl e).2.1 fun _ _ => Stb.const _

theorem projTC2_up (hcmp : cmp.OK) (hs : Vd s) {t : State} (ht : UpS s t) (S i : Nat) : projTC2 cmp t S i = projTC2 cmp s S i := by
  have ec := ht.le.ct
  unfold projTC2
  rw [ec]
  split
  · rfl
  split
  · split
    · rfl
    rw [ht.stripPi]
    unfold bodyTC2
    rw [ht.sortOf, ht.stripApp, ht.nodeRow]
    split
    · rfl
    split
    · rename_i q
      have hc := (nodeRow_const hs q).1
      unfold famTC2
      rw [ec]
      split
      · rfl
      rename_i k0
      split
      · split
        · rename_i rs e
          have hl := hs.ct _ hc k0 rs e
          rw [hcmp.never _ _ hl, hcmp.never _ _ (Nat.lt_of_lt_of_le hl ht.le.atoms.nl), ht.le.atoms.lvl rs hl]
        · rfl
      · rfl
    · rfl
  · rfl

theorem mleafTC2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {i : Nat} (hi : i < s.atoms.nin) {l : NM.L2.MLeaf2}
    (hl : ∀ c ls, l = .const c ls → ls < s.atoms.nls) : Stb (mleafTC2 ops io cmp i l) s := by
  cases l with
  | slot j => exact Stb.const _
  | never => exact Stb.const _
  | unk => exact Stb.const _
  | proj S j => exact Stb.read (g := fun s => projTC2 cmp s S j) fun t ht => projTC2_up hcmp hs ht S j
  | const c ls =>
    have h2 := hl c ls rfl
    refine (lsinst_stb hops ho h2 hi).bind fun l' a' e hx => ?_
    obtain ⟨a2, e, q⟩ := NM.L2.atomM_ok e
    obtain rfl : a' = a2 := congrArg State.atoms q
    exact constTC2_stb hops hio ho hcmp (hs.atoms hx) (hops.lsinst _ _ _ _ _ h2 hi e).2.1

/-- The reader at a slot of the frame. -/
theorem slot_stb {f : Nat} {fr : FRec} (hf : s.frames[f]? = some fr) (hs : Vd s) {F : Nat → M (Option Bool)} (hF : ∀ v, v < s.vals.size → Stb (F v) s) (j : Nat) :
    Stb (fun s1 => if frLookup s1 f j = 0 then .ok (none, s1) else F (frLookup s1 f j) s1) s := by
  by_cases h0 : frLookup s f j = 0
  · exact (Stb.const none).at fun t ht => by rw [ht.frLookup hf, ite_eq_left h0]
  · exact (hF _ (NM.L2.frLookup_lt hs.wf hf j)).at fun t ht => by rw [ht.frLookup hf, ite_eq_right h0]

theorem atc2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) : ∀ k v n, v < s.vals.size → Stb (atc2 ops io cmp k v n) s
  | 0, _, _, _ => by unfold atc2; exact Stb.err
  | k + 1, v, n, hv => by
    obtain ⟨r, hr⟩ := get_of_lt hv
    have hok := hs.wf.rows v r hr
    have e : ∀ t, UpS s t → rowD t v = r := fun t ht => (ht.rowD hv).trans (rowD_of hr)
    have node : ∀ nd f, NM.L2.FrOK s v f → Stb (typeNode2 ops io cmp (fun j m s1 =>
        if frLookup s1 f j = 0 then .ok (none, s1) else atc2 ops io cmp k (frLookup s1 f j) m s1) nd (finst s f)) s := fun nd f ⟨fr, hf, _⟩ =>
      typeNode2_stb hops hio ho hcmp hs (by rw [NM.L2.finst_of hf]; exact (hs.wf.frames f fr hf).1) fun j m =>
        slot_stb (F := fun v => atc2 ops io cmp k v m) hf hs (fun v hv => atc2_stb hops hio ho hcmp hs k v m hv) j
    cases r with
    | const c ls => exact (headTC2_stb hops hio ho hcmp hs (hs.vc v c ls hr) hok).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]
    | app h as =>
      obtain ⟨⟨⟨-, h2⟩, -⟩, -, rh, h3, -⟩ := hok
      have e' : ∀ t, UpS s t → rowD t h = rh := fun t ht => (ht.rowD (lt_of_get h3)).trans (rowD_of h3)
      have hok' := hs.wf.rows h rh h3
      cases rh with
      | const c ls => exact (headTC2_stb hops hio ho hcmp hs (hs.vc h c ls h3) hok').at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [e' t ht]
      | var l ty => exact (varTC2_stb hops ho hcmp hs (Nat.lt_trans hok'.2 (lt_of_get h3))).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [e' t ht]
      | _ => exact (Stb.const none).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [e' t ht]
    | var l ty => exact (varTC2_stb hops ho hcmp hs (Nat.lt_trans hok.2 hv)).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]
    | sort l => exact (Stb.const (if n = 0 then some false else none)).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]
    | pi nd f =>
      by_cases h0 : n = 0
      · obtain ⟨fr, hf, hh⟩ := hok.2
        exact (node nd f hok.2).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [ite_eq_left h0, ht.finst hf]
      · exact (Stb.const none).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [ite_eq_right h0]
    | thunk nd f =>
      by_cases h0 : n = 0 ∧ isAppN s nd = true
      · obtain ⟨fr, hf, hh⟩ := hok.2
        exact (node nd f hok.2).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [ht.isAppN, ite_eq_left h0, ht.finst hf]
      · exact (Stb.const none).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]; dsimp only; rw [ht.isAppN, ite_eq_right h0]
    | _ => exact (Stb.const none).at fun t ht => by rw [atc2]; dsimp only; rw [e t ht]

theorem termNode2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) {f : Nat} {fr : FRec} (hf : s.frames[f]? = some fr)
    {F : Nat → M (Option Bool)} (hF : ∀ v, v < s.vals.size → Stb (F v) s) (nd : Nat) : Stb (termNode2 ops io cmp F nd f) s := by
  have leaf : ∀ l, (∀ c ls, l = .const c ls → ls < s.atoms.nls) → Stb (mleafTC2 ops io cmp (finst s f) l) s := fun l hl =>
    mleafTC2_stb hops hio ho hcmp hs (by rw [NM.L2.finst_of hf]; exact (hs.wf.frames f fr hf).1) hl
  cases k : termLeaf2 s (nd + 1) nd 0 with
  | slot j => exact (slot_stb hf hs hF j).at fun t ht => by unfold termNode2; rw [ht.termLeaf, k]
  | const c ls => exact (leaf (.const c ls) fun c' ls' e => by injection e with e1 e2; subst e1 e2; exact (termLeaf_const hs _ _ _ k).2).at fun t ht => by unfold termNode2; rw [ht.termLeaf, k, ht.finst hf]
  | proj S i => exact (leaf (.proj S i) fun _ _ e => nomatch e).at fun t ht => by unfold termNode2; rw [ht.termLeaf, k, ht.finst hf]
  | never => exact (leaf .never fun _ _ e => nomatch e).at fun t ht => by unfold termNode2; rw [ht.termLeaf, k, ht.finst hf]
  | unk => exact (leaf .unk fun _ _ e => nomatch e).at fun t ht => by unfold termNode2; rw [ht.termLeaf, k, ht.finst hf]

/-- **`fast_class` can be read again.** -/
theorem fast2_stb (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hs : Vd s) : ∀ k v, v < s.vals.size → Stb (fast2 ops io cmp k v) s
  | 0, _, _ => by unfold fast2; exact Stb.err
  | k + 1, v, hv => by
    obtain ⟨r, hr⟩ := get_of_lt hv
    have hok := hs.wf.rows v r hr
    have e : ∀ t, UpS s t → rowD t v = r := fun t ht => (ht.rowD hv).trans (rowD_of hr)
    cases r with
    | const c ls => exact (constTC2_stb hops hio ho hcmp hs hok).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
    | app h as =>
      obtain ⟨⟨⟨-, h2⟩, -⟩, -⟩ := hok
      exact (fast2_stb hops hio ho hcmp hs k h (Nat.lt_trans h2 hv)).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
    | var l ty => exact (atc2_stb hops hio ho hcmp hs k ty 0 (Nat.lt_trans hok.2 hv)).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
    | proj S i u => exact (Stb.read (g := fun s => projTC2 cmp s S i) fun t ht => projTC2_up hcmp hs ht S i).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
    | lam nd f =>
      obtain ⟨fr, hf, -⟩ := hok.2
      exact (termNode2_stb hops hio ho hcmp hs hf (fun v hv => fast2_stb hops hio ho hcmp hs k v hv) nd).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
    | thunk nd f =>
      obtain ⟨fr, hf, -⟩ := hok.2
      exact (termNode2_stb hops hio ho hcmp hs hf (fun v hv => fast2_stb hops hio ho hcmp hs k v hv) nd).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
    | _ => exact (Stb.const (some false)).at fun t ht => by rw [fast2]; dsimp only; rw [e t ht]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lvlOps_stb
#print axioms ConPanqueque.Lift.Stores.fast2_stb
