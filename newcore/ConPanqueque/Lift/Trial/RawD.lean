import ConPanqueque.Lift.Trial.RawC
import ConLeche.Verify.Cached.StreamIndex

/-!
# Trial: the stored pairs are the reference's constants

**`dL_snd`**: the constants that the installation stores, in its order, are `blockConstants`.  **`tabs_mem`**: the tables of `blockTables` are those of the formers.
**`insB_of`**: what the end of the installation asks of both.
-/
namespace ConPanqueque.Lift.Front
open ConPanqueque.Lift
open ConLeche ConLeche.Model
open NM.L2 (State Atoms)

theorem ctL_range (nmC : Nat → Nat) (ciC : Nat → Nat → ConstantInfo) (g : Nat → List Nat) : ∀ n, ctL nmC ciC 0 ((List.range n).map g) = (List.range n).flatMap fun t => (g t).map fun j => (nmC j, ciC t j)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatMap_append, ← ctL_range nmC ciC g n]
    refine (ctL_snoc nmC ciC _ (g n) 0).trans ?_
    rw [List.length_map, List.length_range, Nat.zero_add]; simp

theorem flatMap_cg {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..), flatMap_cg fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem blockRecs_map (p : BlockShape) : ∀ l : List RecShape, blockRecs p l = l.map fun rc => .recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := recFire p rc }))
  | [] => rfl
  | rc :: l => by rw [blockRecs, blockRecs_map p l]; rfl

/-- **The numbered constants of the block**, in the order of the installation. -/
def dL (nT nC nR : Nat → Nat) (B : BlE) (P : BlockShape) (ir : Bool) : List (Nat × ConstantInfo) :=
  seqL nT (iT B P ir) B.tys.length ++ ctL nC (iC B) 0 ((List.range B.tys.length).map (gpu B.gm B.cts.length)) ++ seqL nR (iR B P) B.rcs.length

section
variable {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} {nT nC nR : Nat → Nat} {P : BlockShape}

theorem mbr_get {i : Nat} (hi : i < B.tys.length) : ((B.shc ns cv).withSort s0).members[i]? = some (B.mbr ns i (cvZ cv i)) := by
  show (List.map _ (List.range _))[i]? = _
  rw [List.getElem?_map, List.getElem?_range hi]; rfl

theorem dL_snd (hP : P = (B.shc ns cv).withSort s0) : (dL nT nC nR B P (blockIsRec P)).map (·.2) = blockConstants P := by
  unfold dL blockConstants
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    · unfold seqL blockFormers
      generalize blockIsRec P = ir
      have e : P.members.map (·.declared) = (List.range B.tys.length).map B.tv := by
        rw [hP]; show List.map _ (List.map _ (List.range _)) = _; rw [List.map_map]; rfl
      rw [e]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [iT]
    · rw [ctL_range, List.map_flatMap]
      unfold blockCtors BlockShape.ctorGroups
      have e : P.members = (List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i) := by rw [hP]; rfl
      have en : P.nP = B.np := by rw [hP]; rfl
      rw [e, List.map_map, List.flatMap_map, en]
      refine flatMap_cg fun i hi => ?_
      have hi := List.mem_range.1 hi
      show _ = List.map _ ((B.grp i).map B.ctv)
      rw [BlE.grp_eq hi, List.map_map, List.map_map]; rfl
  · rw [blockRecs_map]
    have e : P.recs = B.rcs.map B.rsh := by rw [hP]; rfl
    rw [e, List.map_map]
    unfold seqL
    refine List.ext_getElem (by simp) fun r h1 h2 => ?_
    have hr : r < B.rcs.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    unfold iR; rw [BlE.rcD_eq hr]; rfl

/-! ### The tables -/

/-- The table of a member at the place `i`. -/
def tbM (p : BlockShape) (i : Nat) (ms : MemberShape) : Option ProjTable :=
  if (p.flagsAt i).hasProjections = true then
    match ms.structCtor? with
    | some c => (structProjBodies ms.declared.name p.nP c.2 c.1.type).map fun bodies => ⟨ms.declared.name, p.lps, p.nP, c.1.name, c.2, bodies⟩
    | none => none
  else none

theorem tabs_mem (p : BlockShape) : ∀ (l : List MemberShape) (i : Nat) (Q : List ProjTable), blockTables p (projMembersFrom p i l) = some Q → ∀ t, t ∈ Q ↔ ∃ j ms, l[j]? = some ms ∧ tbM p (i + j) ms = some t
  | [], i, Q, h, t => by
    obtain rfl : [] = Q := Option.some.inj h
    simp
  | ms :: l, i, Q, h, t => by
    have shift : (∃ j m, (ms :: l)[j]? = some m ∧ tbM p (i + j) m = some t) ↔ tbM p i ms = some t ∨ ∃ j m, l[j]? = some m ∧ tbM p (i + 1 + j) m = some t := by
      constructor
      · rintro ⟨j, m, h1, h2⟩
        cases j with
        | zero => obtain rfl : ms = m := Option.some.inj h1; exact .inl h2
        | succ j => exact .inr ⟨j, m, h1, by rw [show i + 1 + j = i + (j + 1) from by omega]; exact h2⟩
      · rintro (h | ⟨j, m, h1, h2⟩)
        · exact ⟨0, ms, rfl, h⟩
        · exact ⟨j + 1, m, h1, by rw [show i + (j + 1) = i + 1 + j from by omega]; exact h2⟩
    rw [shift]
    unfold projMembersFrom at h
    by_cases c : (p.flagsAt i).hasProjections = true
    · rw [show p.projAllowed i = true from c, ite_eq_left rfl] at h
      cases hc : ms.structCtor? with
      | none =>
        rw [blockTables_cons_none hc] at h
        rw [tabs_mem p l (i + 1) Q h t]
        have : tbM p i ms = none := by unfold tbM; rw [hc]; split <;> rfl
        rw [this]; simp
      | some c' =>
        obtain ⟨bodies, Qr, q1, q2, rfl⟩ := blockTables_cons_some hc h
        rw [List.mem_cons, tabs_mem p l (i + 1) Qr q2 t]
        have : tbM p i ms = some ⟨ms.declared.name, p.lps, p.nP, c'.1.name, c'.2, bodies⟩ := by unfold tbM; rw [ite_eq_left c, hc]; simp only; rw [q1]; rfl
        rw [this, Option.some.injEq, eq_comm]
    · rw [show p.projAllowed i = false from Bool.eq_false_iff.2 c, ite_eq_right Bool.false_ne_true] at h
      rw [tabs_mem p l (i + 1) Q h t]
      have : tbM p i ms = none := by unfold tbM; rw [ite_eq_right c]
      rw [this]; simp

theorem tbO_mem (hP : P = (B.shc ns cv).withSort s0) {Q : List ProjTable} (h : blockTables P P.projMembers = some Q) (t : ProjTable) : t ∈ Q ↔ ∃ i, i < B.tys.length ∧ tbO B ns cv P i = some t := by
  rw [tabs_mem P P.members 0 Q h t]
  constructor
  · rintro ⟨j, ms, h1, h2⟩
    have hj : j < B.tys.length := by
      have := (List.getElem?_eq_some_iff.1 h1).1
      rw [hP] at this
      simpa [BlE.shc] using this
    rw [hP, mbr_get hj] at h1
    obtain rfl := Option.some.inj h1
    rw [Nat.zero_add] at h2
    exact ⟨j, hj, h2⟩
  · rintro ⟨i, hi, h2⟩
    exact ⟨i, _, by rw [hP]; exact mbr_get hi, by rw [Nat.zero_add]; exact h2⟩

theorem tbO_name {i : Nat} {t : ProjTable} (h : tbO B ns cv P i = some t) : t.structName = (B.tv i).name := by
  unfold tbO at h
  split at h
  · split at h
    · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · exact nomatch h
  · exact nomatch h

theorem projF_sub (p : BlockShape) : ∀ (l : List MemberShape) (i : Nat), (projMembersFrom p i l).Sublist l
  | [], _ => .refl _
  | ms :: l, i => by
    unfold projMembersFrom; split
    · exact (projF_sub p l _).cons_cons _
    · exact (projF_sub p l _).cons _

theorem dL_mem {ir : Bool} {x : Nat × ConstantInfo} : x ∈ dL nT nC nR B P ir ↔ (∃ i, i < B.tys.length ∧ x = (nT i, iT B P ir i)) ∨ (∃ t j, t < B.tys.length ∧ j ∈ gpu B.gm B.cts.length t ∧ x = (nC j, iC B t j)) ∨ ∃ r, r < B.rcs.length ∧ x = (nR r, iR B P r) := by
  unfold dL seqL
  rw [List.mem_append, List.mem_append, ctL_range, List.mem_flatMap, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [List.mem_map]; exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, List.mem_range.1 h1, h2.symm⟩, fun ⟨i, h1, h2⟩ => ⟨i, List.mem_range.2 h1, h2.symm⟩⟩
  · constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨j, h3, h4⟩ := List.mem_map.1 h2
      exact ⟨t, j, List.mem_range.1 h1, h3, h4.symm⟩
    · rintro ⟨t, j, h1, h3, h4⟩
      exact ⟨t, List.mem_range.2 h1, List.mem_map.2 ⟨j, h3, h4.symm⟩⟩
  · rw [List.mem_map]; exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, List.mem_range.1 h1, h2.symm⟩, fun ⟨i, h1, h2⟩ => ⟨i, List.mem_range.2 h1, h2.symm⟩⟩

/-- The numbers are different when the names are. -/
theorem dL_nd {f : Nat → Name} {D : List (Nat × ConstantInfo)} (hf : ∀ x ∈ D, f x.1 = x.2.name) (hnd : ((D.map (·.2)).map (·.name)).Nodup) : (D.map (·.1)).Nodup := by
  have e : (D.map (·.2)).map (·.name) = (D.map (·.1)).map f := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun x hx => (hf x hx).symm
  rw [e] at hnd
  exact (List.pairwise_map.1 hnd).imp fun h x => h (congrArg f x)

/-- **What the end of the installation asks.** -/
theorem insB_of (hP : P = (B.shc ns cv).withSort s0) {env : Env} {fs : State} {Q : List ProjTable} (hQ : blockTables P P.projMembers = some Q) (hnd : ((blockConstants P).map (·.name)).Nodup) (hfr : ∀ ci ∈ blockConstants P, env.find? ci.name = none)
    (hf : ∀ x ∈ dL nT nC nR B P (blockIsRec P), fs.atoms.name x.1 = x.2.name ∧ x.1 < 2 ^ 27 ∧ x.1 ≠ 0) :
    InsB env fs (dL nT nC nR B P (blockIsRec P)) (tabF nT (tbO B ns cv P) B.tys.length) (blockConstants P) Q := by
  have hsnd := dL_snd (nT := nT) (nC := nC) (nR := nR) hP
  have hmem : ∀ x ∈ dL nT nC nR B P (blockIsRec P), x.2 ∈ blockConstants P := fun x hx => hsnd ▸ List.mem_map_of_mem hx
  have hnd1 : ((dL nT nC nR B P (blockIsRec P)).map (·.1)).Nodup := dL_nd (f := fs.atoms.name) (fun x hx => (hf x hx).1) (by rw [hsnd]; exact hnd)
  have hinj : ∀ i j, i < B.tys.length → j < B.tys.length → nT i = nT j → i = j := fun i j hi hj e => by
    unfold dL at hnd1
    rw [List.map_append, List.map_append] at hnd1
    have h1 := (List.nodup_append.1 (List.nodup_append.1 hnd1).1).1
    unfold seqL at h1
    rw [List.map_map] at h1
    have := (List.pairwise_iff_getElem.1 h1)
    rcases Nat.lt_trichotomy i j with c | c | c
    · refine absurd ?_ (this i j (by simpa using hi) (by simpa using hj) c)
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]; exact e
    · exact c
    · refine absurd ?_ (this j i (by simpa using hj) (by simpa using hi) c)
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]; exact e.symm
  have hTi : ∀ i, i < B.tys.length → (B.tv i).name ∈ (blockConstants P).map (·.name) := fun i hi => List.mem_map.2 ⟨_, hmem _ (dL_mem.2 (.inl ⟨i, hi, rfl⟩)), rfl⟩
  have hdis : ∀ x ∈ dL nT nC nR B P (blockIsRec P), ∀ i, i < B.tys.length → x.2.name = (B.tv i).name → x.1 = nT i := fun x hx i hi e => by
    -- two pairs with one name are the same pair
    have hy := dL_mem (nT := nT) (nC := nC) (nR := nR) (B := B) (P := P) (ir := blockIsRec P) |>.2 (.inl ⟨i, hi, rfl⟩)
    obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨b, hb, eb⟩ := List.mem_iff_getElem.1 hy
    have hp := List.pairwise_iff_getElem.1 (show (((dL nT nC nR B P (blockIsRec P)).map (·.2)).map (·.name)).Nodup from by rw [hsnd]; exact hnd)
    rcases Nat.lt_trichotomy a b with c | c | c
    · refine absurd ?_ (hp a b (by simpa using ha) (by simpa using hb) c)
      simp only [List.getElem_map, ea, eb]; exact e
    · subst c; rw [← ea, eb]
    · refine absurd ?_ (hp b a (by simpa using hb) (by simpa using ha) c)
      simp only [List.getElem_map, ea, eb]; exact e.symm
  have hqn : ∀ t ∈ Q, ∃ i, i < B.tys.length ∧ tbO B ns cv P i = some t ∧ t.structName = (B.tv i).name := fun t ht => by
    obtain ⟨i, h1, h2⟩ := (tbO_mem hP hQ t).1 ht
    exact ⟨i, h1, h2, tbO_name h2⟩
  refine ⟨hf, fun ci => by rw [hsnd], hnd, hfr, ?_, fun t ht => ?_, fun x hx => ?_, fun t ht => ?_⟩
  · have h1 := ConLeche.Cached.blockTables_sublist P P.projMembers
    rw [hQ] at h1
    refine List.Nodup.sublist (h1.trans ((projF_sub P P.members 0).map _)) ?_
    have e : P.members.map (·.declared.name) = (blockFormers P (blockIsRec P)).map (·.name) := by
      unfold blockFormers
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_zipIdx]; rfl
    rw [e]
    unfold blockConstants at hnd
    rw [List.map_append, List.map_append] at hnd
    exact (List.nodup_append.1 (List.nodup_append.1 hnd).1).1
  · obtain ⟨i, h1, -, h3⟩ := hqn t ht
    rw [h3]; exact hTi i h1
  · by_cases hc : ∃ i, i < B.tys.length ∧ x.1 = nT i
    · obtain ⟨i, hi, e⟩ := hc
      have ex : x.2.name = (B.tv i).name := by
        rw [← (hf x hx).1, e]; exact (hf _ (dL_mem.2 (.inl ⟨i, hi, rfl⟩))).1
      rw [e, tabF_at hinj i hi]
      cases ht : tbO B ns cv P i with
      | some t => exact ⟨(tbO_mem hP hQ t).2 ⟨i, hi, ht⟩, (tbO_name ht).trans ex.symm⟩
      | none =>
        intro q
        obtain ⟨t, t1, t2⟩ := List.mem_map.1 q
        obtain ⟨i', h1, h2, h3⟩ := hqn t t1
        have : nT i = nT i' := e.symm.trans (hdis x hx i' h1 (t2.symm.trans h3))
        obtain rfl := hinj i i' hi h1 this
        rw [ht] at h2; exact nomatch h2
    · rw [tabF_new fun i hi e => hc ⟨i, hi, e.symm⟩]
      intro q
      obtain ⟨t, t1, t2⟩ := List.mem_map.1 q
      obtain ⟨i', h1, h2, h3⟩ := hqn t t1
      exact hc ⟨i', h1, hdis x hx i' h1 (t2.symm.trans h3)⟩
  · obtain ⟨i, hi, h2, -⟩ := hqn t ht
    unfold tbO at h2
    split at h2
    · split at h2
      · rename_i c hc
        obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h2
        have hcm : c ∈ (B.mbr ns i (cvZ cv i)).ctors := by
          unfold MemberShape.structCtor? at hc
          split at hc
          · rename_i c' e
            split at hc
            · rw [e, Option.some.inj hc]; exact List.mem_singleton.2 rfl
            · exact nomatch hc
          · exact nomatch hc
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show c ∈ (B.grp i).map B.ctv from hcm)
        rw [BlE.grp_eq hi] at hj
        have := hmem _ (dL_mem.2 (.inr (.inl ⟨i, j, hi, hj, rfl⟩)))
        refine ⟨(B.ctv j).1, (B.tv i).name, ?_, rfl⟩
        rw [show P.nP = B.np from by rw [hP]; rfl]; exact this
      · exact nomatch h2
    · exact nomatch h2
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.dL_snd
#print axioms ConPanqueque.Lift.Front.tbO_mem
#print axioms ConPanqueque.Lift.Front.insB_of
