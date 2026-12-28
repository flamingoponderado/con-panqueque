import ConPanqueque.NM.L2.InstallG

/-!
# NM/L2/InstallB: the constant table after a block is stored

**`CtOK'.many`**: several constants at once, of any kind, with the projection tables of the structures among them.
-/

namespace NM.L2
open ConLeche

/-- **The row `e` says what the constant `ci` is**, with its projection table `t`. -/
structure RowB (a : Atoms) (ns : Array NEnt) (ci : ConstantInfo) (t : Option ProjTable) (e : CEnt) : Prop where
  base : RowG a ns ci { e with tbl := none }
  tbl : match e.tbl, t with
    | some (tc, np, nf, nl), some t => a.name tc = t.ctor ∧ np = t.numParams ∧ nf = t.numFields ∧ nl = t.levelParams.length
    | none, none => True
    | _, _ => False
  bodies : ∀ t', t = some t' → e.bodies.length = t'.bodies.size ∧ ∀ i n, e.bodies[i]? = some n → n < ns.size ∧ absN a ns n = t'.bodies.getD i default
  tlps : ∀ t', t = some t' → e.lps = t'.levelParams

theorem CtOK'.many {env env' : Env} {ct ct' : CTab} {cfg cfg' : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns) (hwf : EnvWF env') (hcfg : CfgIs env' cfg' a)
    (hc : ∀ k, (env'.find? (a.name k) = env.find? (a.name k) ∧ env'.findTable? (a.name k) = env.findTable? (a.name k) ∧ ct' k = ct k) ∨
      ∃ ci, env'.find? (a.name k) = some ci ∧ RowB a ns ci (env'.findTable? (a.name k)) (ct' k)) : CtOK' env' ct' cfg' a ns := by
  exact {
    wf := hwf
    natLit := hcfg.natLit, byteLit := hcfg.byteLit, strOk := hcfg.strOk, bytesOk := hcfg.bytesOk
    natTy := hcfg.natTy, strTy := hcfg.strTy, bytesTy := hcfg.bytesTy, boolT := hcfg.boolT, boolF := hcfg.boolF
    lits := hcfg.lits
    natC := hcfg.natC
    kind := fun k => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q0, q]; exact h.kind k
      · rw [q]; exact he.base.kind
    defn := fun k cv v hint hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.defn k cv v hint hx
      · rw [q] at hx; cases hx
        obtain ⟨g1, g2, -⟩ := he.base.defn _ _ _ rfl
        exact ⟨he.base.lps, he.base.nlps, g1, g2⟩
    hint := fun k cv v hint hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.hint k cv v hint hx
      · rw [q] at hx; cases hx
        obtain ⟨-, -, g1, g2⟩ := he.base.defn _ _ _ rfl
        exact ⟨g1, g2⟩
    gen := fun k x hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.gen k x hx
      · rw [q] at hx; cases hx
        exact ⟨he.base.lps, he.base.nlps, he.base.ty.1, he.base.ty.2, he.base.arity, he.base.res⟩
    ctor := fun k cv np nf ind hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.ctor k cv np nf ind hx
      · rw [q] at hx; cases hx
        exact ⟨(he.base.ctor _ _ _ _ rfl).1, (he.base.ctor _ _ _ _ rfl).2.1, fun n => by rw [show (ct' k).arity = _ from he.base.arity]; exact piCount_iff⟩
    clps := fun k cv np nf ind hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.clps k cv np nf ind hx
      · rw [q] at hx; cases hx
        exact he.base.lps
    cty := fun k cv np nf ind hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.cty k cv np nf ind hx
      · rw [q] at hx; cases hx
        exact ⟨he.base.nlps, he.base.ty⟩
    induct := fun k cv np nf ind hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.induct k cv np nf ind hx
      · rw [q] at hx; cases hx
        exact (he.base.ctor _ _ _ _ rfl).2.2
    recr := fun k cv mI rP isK rules hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.recr k cv mI rP isK rules hx
      · rw [q] at hx; cases hx
        obtain ⟨g1, g2, -, g4⟩ := he.base.recr _ _ _ _ _ rfl
        exact ⟨he.base.lps, he.base.nlps, g1, g2, fun n => by rw [show (ct' k).arity = _ from he.base.arity]; exact piCount_iff, g4⟩
    isk := fun k cv mI rP isK rules hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.isk k cv mI rP isK rules hx
      · rw [q] at hx; cases hx
        exact (he.base.recr _ _ _ _ _ rfl).2.2.1
    ind := fun k cv caps hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.ind k cv caps hx
      · rw [q] at hx; cases hx
        exact ⟨he.base.lps, he.base.nlps, (he.base.ind _ _ rfl).1⟩
    nz := fun k cv caps hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.nz k cv caps hx
      · rw [q] at hx; cases hx
        exact (he.base.ind _ _ rfl).2.1
    icaps := fun k cv caps hx => by
      rcases hc k with ⟨q, -, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.icaps k cv caps hx
      · rw [q] at hx; cases hx
        exact (he.base.ind _ _ rfl).2.2
    tbl := fun k => by
      rcases hc k with ⟨-, q, q0⟩ | ⟨ci, q, he⟩
      · rw [q, q0]; exact h.tbl k
      · exact he.tbl
    bodies := fun k t hx => by
      rcases hc k with ⟨-, q, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.bodies k t hx
      · exact he.bodies t hx
    tlps := fun k t hx => by
      rcases hc k with ⟨-, q, q0⟩ | ⟨ci, q, he⟩
      · rw [q] at hx; rw [q0]; exact h.tlps k t hx
      · exact he.tlps t hx }

/-! ### The environment of a block -/

/-- The only entry of a key is the one that is found. -/
theorem find_uniq {α : Type} {key : α → Name} {l : List α} (hn : (l.map key).Nodup) {x : α} (hx : x ∈ l) : l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => exact nomatch hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · simp
    · have : (key y == key x) = false := by
        rw [beq_eq_false_iff_ne]; exact fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      rw [this]; exact ih hn.2 h

theorem find_none {α : Type} {key : α → Name} {l : List α} {n : Name} (h : n ∉ l.map key) : l.find? (fun y => key y == n) = none := by
  rw [List.find?_eq_none]
  intro x hx e
  exact h (by rw [← (beq_iff_eq.1 e : key x = n)]; exact List.mem_map_of_mem hx)

/-- A constant of the block is found. -/
theorem push_new {env : Env} {L : List ConstantInfo} {Q : List ProjTable} (hL : (L.map (·.name)).Nodup) {ci : ConstantInfo} (h : ci ∈ L) : (env.pushDelta L Q).find? ci.name = some ci := by
  unfold Env.pushDelta Env.find?
  rw [List.find?_append, find_uniq (key := ConstantInfo.name) (by rw [List.map_reverse]; exact List.pairwise_reverse.2 (hL.imp Ne.symm)) (List.mem_reverse.2 h)]; rfl

/-- Any other is what it was. -/
theorem push_old {env : Env} {L : List ConstantInfo} {Q : List ProjTable} {n : Name} (h : n ∉ L.map (·.name)) : (env.pushDelta L Q).find? n = env.find? n := by
  unfold Env.pushDelta Env.find?
  rw [List.find?_append, find_none (key := ConstantInfo.name) (by rw [List.map_reverse]; exact fun x => h (List.mem_reverse.1 x))]; rfl

/-- The table of a constant of the block is the block's. -/
theorem pushT_new {env : Env} (hwf : EnvWF env) {L : List ConstantInfo} {Q : List ProjTable} (hL : (L.map (·.name)).Nodup) {ci : ConstantInfo} (h : ci ∈ L) (hfr : env.find? ci.name = none)
    (hQ : (Q.map (·.structName)).Nodup) {t : Option ProjTable} (ht : match t with | some t => t ∈ Q ∧ t.structName = ci.name | none => ci.name ∉ Q.map (·.structName)) :
    (env.pushDelta L Q).findTable? ci.name = t := by
  rw [Env.findTable?_of_isSome (by rw [push_new hL h]; rfl)]
  show (Q.reverse ++ env.tables).find? _ = _
  rw [List.find?_append]
  cases t with
  | some t =>
    have := find_uniq (key := ProjTable.structName) (l := Q.reverse) (by rw [List.map_reverse]; exact List.pairwise_reverse.2 (hQ.imp Ne.symm)) (List.mem_reverse.2 ht.1)
    rw [ht.2] at this
    rw [this]; rfl
  | none =>
    rw [find_none (key := ProjTable.structName) (by rw [List.map_reverse]; exact fun x => ht (List.mem_reverse.1 x))]
    refine List.find?_eq_none.2 fun t' h1 h2 => ?_
    have := (hwf.tables t' h1).1
    rw [(beq_iff_eq.1 h2 : t'.structName = ci.name), hfr] at this
    exact nomatch this

theorem pushT_old {env : Env} {L : List ConstantInfo} {Q : List ProjTable} {n : Name} (h : n ∉ L.map (·.name)) (hQ : n ∉ Q.map (·.structName)) : (env.pushDelta L Q).findTable? n = env.findTable? n := by
  unfold Env.findTable?
  rw [push_old h]
  show (if _ then (Q.reverse ++ env.tables).find? _ else none) = _
  rw [List.find?_append, find_none (key := ProjTable.structName) (by rw [List.map_reverse]; exact fun x => hQ (List.mem_reverse.1 x))]; rfl

/-- **The table of constants after a block**: the rows of its constants say what they are, every other is as it was. -/
theorem CtOK'.block {env : Env} {ct ct' : CTab} {cfg cfg' : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns) {L : List ConstantInfo} {Q : List ProjTable}
    (hwf : EnvWF (env.pushDelta L Q)) (hcfg : CfgIs (env.pushDelta L Q) cfg' a) (hL : (L.map (·.name)).Nodup) (hfr : ∀ ci ∈ L, env.find? ci.name = none)
    (hQ : (Q.map (·.structName)).Nodup) (hQL : ∀ t ∈ Q, t.structName ∈ L.map (·.name)) (hold : ∀ k, a.name k ∉ L.map (·.name) → ct' k = ct k)
    (hnew : ∀ k, ∀ ci ∈ L, a.name k = ci.name → ∃ t : Option ProjTable, (match t with | some t => t ∈ Q ∧ t.structName = ci.name | none => ci.name ∉ Q.map (·.structName)) ∧ RowB a ns ci t (ct' k)) :
    CtOK' (env.pushDelta L Q) ct' cfg' a ns := by
  refine h.many hwf hcfg fun k => ?_
  by_cases hk : a.name k ∈ L.map (·.name)
  · obtain ⟨ci, h1, h2⟩ := List.mem_map.1 hk
    obtain ⟨t, t1, t2⟩ := hnew k ci h1 h2.symm
    refine .inr ⟨ci, by rw [← h2]; exact push_new hL h1, ?_⟩
    rw [← h2, pushT_new h.wf hL h1 (hfr ci h1) hQ t1]; exact t2
  · refine .inl ⟨push_old hk, pushT_old hk fun x => ?_, hold k hk⟩
    obtain ⟨t, h1, h2⟩ := List.mem_map.1 x
    exact hk (h2 ▸ hQL t h1)

end NM.L2
#print axioms NM.L2.CtOK'.block
#print axioms NM.L2.CtOK'.many
