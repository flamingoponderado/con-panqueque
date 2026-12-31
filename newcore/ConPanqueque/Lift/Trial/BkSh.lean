import ConPanqueque.Lift.Trial.BkTb

/-!
# Trial: the shape of a block

What con-leche's `readBlock` reads from the block `B`, as functions of places: members and constructors are given by their numbers.  **`BlE.read`**: `readBlock` of the block is `B.shp ns` when the counts are `ns` and the declarations agree.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

instance : Inhabited TyE := ⟨⟨.anonymous, [], .bvar 0, none⟩⟩
instance : Inhabited CtE := ⟨⟨.anonymous, [], .bvar 0, 0, 0, .anonymous⟩⟩

def TyE.cv (t : TyE) : ConstantVal := ⟨t.nm, t.lps, t.ty⟩
def CtE.cv (c : CtE) : ConstantVal × Nat := (⟨c.nm, c.lps, c.ty⟩, c.nf)
def RcE.tp (r : RcE) : ConstantVal × Nat × Nat × Bool × List RecRule := (⟨r.nm, r.lps, r.ty⟩, r.mi, r.rp, r.k, r.rules)

namespace BlE

def names (B : BlE) : List Name := B.tys.map (·.nm)
def tv (B : BlE) (i : Nat) : ConstantVal := (B.tys.getD i default).cv
def ctv (B : BlE) (j : Nat) : ConstantVal × Nat := (B.cts.getD j default).cv
def lps (B : BlE) : List Name := (B.tv 0).levelParams
/-- The member of a recursor. -/
def tgt (B : BlE) (r : RcE) : Nat := recTargetOf B.names r.mi r.ty
/-- The member of a constructor. -/
def cm (B : BlE) (j : Nat) : Option Nat := ctorMember? B.names B.lps B.np (B.ctv j)
/-- The constructors of the member `m`. -/
def grp (B : BlE) (m : Nat) : List Nat := (List.range B.cts.length).filter fun j => B.tys.length == 1 || B.cm j == some m
/-- The sort as read. -/
def srt (B : BlE) (ns : List Nat) : Level := match (B.tv 0).type.stripPis (B.np + ns.headD 0) with
  | some (_, .sort s) => s
  | _ => .zero
def elim (B : BlE) : Option Name := match B.rcs with
  | [] => none
  | r :: _ => match r.lps with
    | e :: relps => if relps == B.lps && !B.lps.contains e then some e else none
    | [] => none

def shp (B : BlE) (ns : List Nat) : BlockShape where
  members := (List.range B.tys.length).map fun i => ⟨B.tv i, B.tv i, ns.getD i 0, (B.grp i).map B.ctv⟩
  recs := B.rcs.map fun r => ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩
  nP := B.np
  elim := B.elim.getD .anonymous
  resSort := B.srt ns
  large := B.elim.isSome
  isProp := Level.isEquiv (B.srt ns) .zero
  flags := blockFlagsOf B.block

/-- The first recursor of the member `m`. -/
def rcOf (B : BlE) (m : Nat) : Option RcE := B.rcs.find? fun r => B.tgt r == m

/-- The counts of the member `m`. -/
def cnt (B : BlE) (m : Nat) : Except CheckError (Nat × Nat) :=
  blockCounts B.np B.tys.length B.cts.length B.rcs.length (B.tv m) ((B.rcOf m).map fun r => (r.nm, r.mi, r.rp))

theorem splitRecs (l : List RcE) : blockSplitRecs (l.map (·.ci)) = some (l.map (·.tp)) := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.map_cons]; show (blockSplitRecs (l.map (·.ci))).map _ = _; rw [ih]; rfl

theorem splitCtors (l : List CtE) (l' : List RcE) : blockSplitCtors (l.map (·.ci) ++ l'.map (·.ci)) = some (l.map fun c => (c.cv.1, c.np, c.nf), l'.map (·.tp)) := by
  induction l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons r l' =>
      show (blockSplitRecs ((r :: l').map (·.ci))).map _ = _
      rw [splitRecs]; rfl
  | cons c l ih => show (blockSplitCtors (l.map (·.ci) ++ l'.map (·.ci))).map _ = _; rw [ih]; rfl

theorem split (B : BlE) : blockSplit B.block = some (B.tys.map (·.cv), B.cts.map (fun c => (c.cv.1, c.np, c.nf)), B.rcs.map (·.tp)) := by
  unfold block
  rw [List.append_assoc]
  induction B.tys with
  | nil =>
    have h : ∀ l, (∀ cv caps r, l ≠ .indInfo cv caps :: r) → blockSplit l = (blockSplitCtors l).map fun q => ([], q.1, q.2) := fun l hl => by
      unfold blockSplit
      split
      · exact absurd rfl (hl _ _ _)
      · rfl
    rw [List.map_nil, List.nil_append, h, splitCtors]
    · rfl
    · intro cv caps r e
      cases hc : B.cts with
      | cons c l => rw [hc] at e; exact nomatch (List.cons.inj e).1
      | nil =>
        rw [hc] at e
        cases hr : B.rcs with
        | cons c l => rw [hr] at e; exact nomatch (List.cons.inj e).1
        | nil => rw [hr] at e; exact nomatch e
  | cons t l ih => show (blockSplit (l.map (·.ci) ++ (B.cts.map (·.ci) ++ B.rcs.map (·.ci)))).map _ = _; rw [ih]; rfl

theorem getD_map {α β : Type} [Inhabited α] (f : α → β) (l : List α) : l.map f = (List.range l.length).map fun i => f (l.getD i default) :=
  List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]) fun i h1 h2 => by
    rw [List.length_map] at h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

theorem groups (B : BlE) (_h0 : B.tys ≠ []) : blockGroups B.names B.lps B.np B.tys.length (B.cts.map (·.cv)) = (List.range B.tys.length).map fun m => (B.grp m).map B.ctv := by
  have e : B.cts.map (·.cv) = (List.range B.cts.length).map B.ctv := getD_map _ _
  unfold blockGroups grp
  by_cases h1 : B.tys.length = 1
  · rw [h1]
    show [_] = [List.map B.ctv (List.filter (fun j => true || _) _)]
    rw [e]
    exact congrArg (fun l => [List.map B.ctv l]) (List.filter_eq_self.2 fun _ _ => rfl).symm
  · have h2 : (B.tys.length == 1) = false := beq_eq_false_iff_ne.2 h1
    rw [h2, e]
    show List.map _ _ = _
    refine List.map_congr_left fun m _ => ?_
    rw [List.filter_map]
    simp only [Bool.false_or]
    rfl

theorem counts_ok {np k nC : Nat} {names : List Name} {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)} : ∀ (ts : List ConstantVal) (m : Nat) (ns : List Nat), ns.length = ts.length →
    (∀ i (h : i < ts.length) (h' : i < ns.length), ∃ c, blockCounts np k nC rs.length ts[i] ((rs.find? fun q => recTargetOf names q.2.1 q.1.type == m + i).map fun q => (q.1.name, q.2.1, q.2.2.1)) = .ok (c, ns[i])) →
    blockMemberCounts np k nC names rs m ts = .ok ns
  | [], m, ns, h, _ => by rw [List.length_eq_zero_iff.1 h]; rfl
  | t :: ts, m, n :: ns, h, hc => by
    obtain ⟨c, h0⟩ := hc 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have ih := counts_ok ts (m + 1) ns (Nat.succ.inj h) fun i h1 h2 => by
      have := hc (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      rw [show m + (i + 1) = m + 1 + i by omega] at this
      exact this
    unfold blockMemberCounts
    rw [Nat.add_zero] at h0
    have h0 : blockCounts np k nC rs.length t ((rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map fun q => (q.1.name, q.2.1, q.2.2.1)) = .ok (c, n) := h0
    simp only [h0, ih]
    rfl

/-- **The block is read.** -/
theorem read (B : BlE) (ns : List Nat) (h0 : B.tys ≠ []) (h1 : B.rcs ≠ []) (hl : ns.length = B.tys.length) (hn : ∀ i, i < B.tys.length → ∃ c, B.cnt i = .ok (c, ns.getD i 0)) (ht : ∀ t ∈ B.tys, t.lps = B.lps) (hc : ∀ c ∈ B.cts, c.np = B.np)
    (hc2 : ∀ c ∈ B.cts, c.lps = B.lps) : readBlock B.np B.block = .ok (B.shp ns) := by
  have hr : readBlockShape B.np B.block = .ok { B.shp ns with flags := none } := by
    have hcnt : blockMemberCounts B.np B.tys.length B.cts.length B.names (B.rcs.map (·.tp)) 0 (B.tys.map (·.cv)) = .ok ns := by
      refine counts_ok _ _ _ (by rw [List.length_map, hl]) fun i h h' => ?_
      rw [List.length_map] at h
      obtain ⟨c, e⟩ := hn i h
      refine ⟨c, ?_⟩
      unfold cnt rcOf tv at e
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some, Option.getD_some] at e
      rw [List.getElem_map, List.length_map, List.find?_map, Option.map_map, Nat.zero_add]
      exact e
    unfold readBlockShape
    rw [split]
    obtain ⟨t0, tl, et⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨r0, rl, er⟩ := List.exists_cons_of_ne_nil h1
    have f1 : (B.tys.map (·.cv)).find? (fun c => c.levelParams != B.lps) = none := by
      rw [List.find?_eq_none]
      intro c hc'
      obtain ⟨t, ht', rfl⟩ := List.mem_map.1 hc'
      have : t.cv.levelParams = B.lps := ht t ht'
      rw [this]; simp
    have f2 : (B.cts.map fun c => (c.cv.1, c.np, c.nf)).find? (fun c => c.2.1 != B.np) = none := by
      rw [List.find?_eq_none]
      intro c hc'
      obtain ⟨t, ht', rfl⟩ := List.mem_map.1 hc'
      show ¬ (t.np != B.np) = true
      rw [hc t ht']; simp
    have f3 : (B.cts.map fun c => (c.cv.1, c.np, c.nf)).find? (fun c => c.1.levelParams != B.lps) = none := by
      rw [List.find?_eq_none]
      intro c hc'
      obtain ⟨t, ht', rfl⟩ := List.mem_map.1 hc'
      show ¬ (t.lps != B.lps) = true
      rw [hc2 t ht']; simp
    have g := groups B h0
    have mem : ((((B.tys.map (·.cv)).zip ns).zip ((List.range B.tys.length).map fun m => (B.grp m).map B.ctv)).map fun (a : (ConstantVal × Nat) × List (ConstantVal × Nat)) => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape)) = (B.shp ns).members := by
      refine List.ext_getElem (by simp [shp, hl]) fun i i1 i2 => ?_
      have hi : i < B.tys.length := by simpa [shp] using i2
      have e1 : B.tys.getD i default = B.tys[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have e2 : ns.getD i 0 = ns[i]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [shp, List.getElem_map, List.getElem_zip, List.getElem_range, tv, e1, e2]
    have lp0 : t0.cv.levelParams = B.lps := by unfold lps tv; rw [et]; rfl
    have ty0 : t0.cv.type = (B.tv 0).type := by unfold tv; rw [et]; rfl
    have len : (B.tys.map (·.cv)).length = B.tys.length := List.length_map _
    have len2 : (B.cts.map fun c => (c.cv.1, c.np, c.nf)).length = B.cts.length := List.length_map _
    have nam : (B.tys.map (·.cv)).map (·.name) = B.names := by rw [List.map_map]; rfl
    have cs : (B.cts.map fun c => (c.cv.1, c.np, c.nf)).map (fun (c : ConstantVal × Nat × Nat) => (c.1, c.2.2)) = B.cts.map (·.cv) := by rw [List.map_map]; rfl
    have rcm : (B.rcs.map (·.tp)).map (fun (r : ConstantVal × Nat × Nat × Bool × List RecRule) => (⟨r.1, r.2.2.1, r.2.1, recTargetOf B.names r.2.1 r.1.type, r.2.2.2.2, r.2.2.2.1⟩ : RecShape)) = (B.shp ns).recs := by rw [List.map_map]; rfl
    have hm0 : B.tys.map (·.cv) = t0.cv :: tl.map (·.cv) := by rw [et]; rfl
    have hr0 : B.rcs.map (·.tp) = r0.tp :: rl.map (·.tp) := by rw [er]; rfl
    have hel : B.elim = match r0.lps with
        | e :: relps => if relps == B.lps && !B.lps.contains e then some e else none
        | [] => none := by unfold BlE.elim; rw [er]
    simp only [hm0, hr0] at hcnt f1 mem len nam rcm ⊢
    simp only [RcE.tp] at hcnt
    simp only [RcE.tp, lp0, nam, len, len2, hcnt, f1, f2, f3, cs, g, mem, ty0] at rcm ⊢
    rw [rcm]
    cases hl0 : r0.lps with
    | nil =>
      have he : B.elim = none := by rw [hel, hl0]
      simp only [shp, he]; rfl
    | cons e relps =>
      by_cases hb : (relps == B.lps && !B.lps.contains e) = true
      · have he : B.elim = some e := by rw [hel, hl0]; exact ite_eq_left hb
        simp only [hb, shp, he]; rfl
      · have he : B.elim = none := by rw [hel, hl0]; exact ite_eq_right hb
        simp only [hb, shp, he]; rfl
  unfold readBlock
  rw [hr]; rfl

end BlE
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.BlE.read
