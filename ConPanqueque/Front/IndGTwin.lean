import ConPanqueque.Front.IndTwin

/-! # The twin's inductive record at any number of types and recursors

`processIndG_ok`: `processLineCoreD st (.ind tys cts rcs)` pushes `indBlockG st tys cts rcs Ts` when every type
record is safe at the same parameter count, the constructor records come in block order
(type `i`'s constructors at the running offset `tyOff tys i`), their names are distinct, and every record's
redundant fields agree.  The general form of `processInd_ok` (one type, one recursor). -/

open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConLeche.Frontend (IdTable CVRec RuleRec DeclRec IndTypeRec IndCtorRec IndRecRec)
open IndTwin

set_option autoImplicit false

/-- The constructor records grouped by type, each with its type's name handle. -/
def ctorsOf : List IndTypeRec → List NIdx → List IndCtorRec → List (IndCtorRec × NIdx)
  | t :: ts, T :: Ts, cs => (cs.take t.ctors.length).map (·, T) ++ ctorsOf ts Ts (cs.drop t.ctors.length)
  | _, _, _ => []

/-- Where type `i`'s constructors start. -/
def tyOff (tys : List IndTypeRec) (i : Nat) : Nat := ((tys.take i).map (·.ctors.length)).sum

/-- A recursor record, read through the tables. -/
def recInfoT (st : StateD) (r : IndRecRec) : IConstantInfo :=
  .recInfo (cvOfD st r.cv) (r.numParams + r.numMotives + r.numMinors + r.numIndices)
    (r.numParams + r.numMotives + r.numMinors) r.k (r.rules.map (ruleOfD st))

/-- The block an inductive record installs: the types, the constructors in block order, the recursors. -/
def indBlockG (st : StateD) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec)
    (Ts : List NIdx) : List IConstantInfo :=
  tys.map (fun t => .indInfo (cvOfD st t.cv) { flags := indTypeRecFlags t }) ++
    (ctorsOf tys Ts cts).map (fun p => .ctorInfo (cvOfD st p.1.cv) p.1.numParams p.1.numFields p.2) ++
    rcs.map (recInfoT st)

theorem tyOff_zero (tys : List IndTypeRec) : tyOff tys 0 = 0 := by simp [tyOff]

theorem tyOff_cons_succ (t : IndTypeRec) (ts : List IndTypeRec) (i : Nat) :
    tyOff (t :: ts) (i + 1) = t.ctors.length + tyOff ts i := by
  simp [tyOff, List.take_succ_cons, List.map_cons, List.sum_cons]

theorem tyOff_succ (tys : List IndTypeRec) (i : Nat) (hi : i < tys.length) :
    tyOff tys (i + 1) = tyOff tys i + tys[i].ctors.length := by
  induction tys generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    rcases i with _ | i
    · simp [tyOff]
    · rw [tyOff_cons_succ, tyOff_cons_succ, ih i (by simpa using hi)]
      simp; omega

theorem tyOff_mono (tys : List IndTypeRec) {i j : Nat} (h : i ≤ j) : tyOff tys i ≤ tyOff tys j := by
  induction tys generalizing i j with
  | nil => simp [tyOff]
  | cons t ts ih =>
    rcases i with _ | i
    · simp [tyOff]
    · rcases j with _ | j
      · omega
      · rw [tyOff_cons_succ, tyOff_cons_succ]; have := ih (i := i) (j := j) (by omega); omega

theorem ctorsOf_length : ∀ (tys : List IndTypeRec) (Ts : List NIdx) (cs : List IndCtorRec),
    Ts.length = tys.length → tyOff tys tys.length = cs.length → (ctorsOf tys Ts cs).length = cs.length
  | [], _, cs, _, h => by simp [tyOff] at h; simp [ctorsOf, ← h]
  | t :: ts, [], _, h, _ => by simp at h
  | t :: ts, T :: Ts, cs, hl, h => by
    simp only [List.length_cons, tyOff_cons_succ] at h
    simp only [ctorsOf, List.length_append, List.length_map, List.length_take]
    rw [ctorsOf_length ts Ts (cs.drop t.ctors.length) (by simpa using hl) (by simp; omega)]
    simp; omega

theorem ctorsOf_mem : ∀ (tys : List IndTypeRec) (Ts : List NIdx) (cs : List IndCtorRec),
    ∀ p ∈ ctorsOf tys Ts cs, p.1 ∈ cs
  | [], _, _, p, hp => by simp [ctorsOf] at hp
  | _ :: _, [], _, p, hp => by simp [ctorsOf] at hp
  | t :: ts, T :: Ts, cs, p, hp => by
    simp only [ctorsOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨c, hc, rfl⟩ | hp
    · exact List.mem_of_mem_take hc
    · exact List.mem_of_mem_drop (ctorsOf_mem ts Ts _ p hp)

/-- Constructor `tyOff tys i + j` of the block is type `i`'s `j`-th. -/
theorem ctorsOf_get : ∀ (tys : List IndTypeRec) (Ts : List NIdx) (cs : List IndCtorRec),
    (hTl : Ts.length = tys.length) → tyOff tys tys.length = cs.length →
    ∀ i (hi : i < tys.length) j (_hj : j < tys[i].ctors.length) (h1 : tyOff tys i + j < (ctorsOf tys Ts cs).length)
      (h2 : tyOff tys i + j < cs.length),
      (ctorsOf tys Ts cs)[tyOff tys i + j] = (cs[tyOff tys i + j], Ts[i]'(by omega))
  | [], _, _, _, _, i, hi, _, _, _, _ => by simp at hi
  | t :: ts, [], _, h, _, _, _, _, _, _, _ => by simp at h
  | t :: ts, T :: Ts, cs, hl, h, i, hi, j, hj, h1, h2 => by
    have hcl : t.ctors.length ≤ cs.length := by
      have := tyOff_mono (t :: ts) (i := 1) (j := (t :: ts).length) (by simp)
      simp [tyOff] at this h; omega
    rcases i with _ | i
    · simp only [tyOff_zero, Nat.zero_add] at h1 h2 ⊢
      simp only [List.getElem_cons_zero] at hj ⊢
      simp only [ctorsOf]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    · simp only [List.getElem_cons_succ] at hj ⊢
      simp only [tyOff_cons_succ] at h1 h2 ⊢
      simp only [ctorsOf]
      rw [List.getElem_append_right (by simp; omega)]
      have e : t.ctors.length + tyOff ts i + j - ((cs.take t.ctors.length).map (·, T)).length = tyOff ts i + j := by
        simp; omega
      simp only [e]
      have hts : tyOff ts ts.length = (cs.drop t.ctors.length).length := by
        simp only [List.length_cons, tyOff_cons_succ] at h; simp; omega
      rw [ctorsOf_get ts Ts (cs.drop t.ctors.length) (by simpa using hl) hts i (by simpa using hi) j hj
        (by rw [ctorsOf_length _ _ _ (by simpa using hl) hts]; simp; omega) (by simp; omega)]
      simp [Nat.add_assoc]

/-! ## The constructor ordering, at any offset -/

/-- A constructor record's twin facts at local position `j` of a type named `T`, at `nPd` parameters. -/
structure CtorTw (st : StateD) (s : AState) (nPd : Nat) (T : NIdx) (c : IndCtorRec) (j : Nat) : Prop where
  cidx : c.cidx = none ∨ c.cidx = some j
  ind : ∀ iw, c.induct = some iw → st.names.get? iw = some T
  fw : nPd + c.numFields < 2 ^ 64
  ty : ∃ ch, st.exprs.get? c.cv.type = some ch ∧ indPiTeleLen (s.store.nodeCount + 1) ch s = .ok (nPd + c.numFields, s)

theorem stepG_ok (st : StateD) (s : AState) (T : NIdx) (ctorIx : Std.HashMap NIdx Nat)
    (cts : List IndCtorRec) (nPd : Nat) (n : NIdx) (g j : Nat) (hg : g < cts.length)
    (acc : Array (IndCtorRec × NIdx)) (hix : ctorIx[n]? = some g) (hc : CtorTw st s nPd T cts[g] j) :
    orderCtorStepD st (s.store.nodeCount + 1) T ctorIx cts.toArray nPd n j acc s =
      .ok (.yield (none, acc.push (cts[g], T), j + 1), s) := by
  obtain ⟨hcidx, hind, hw, ch, hch, ht⟩ := hc
  have hca : cts.toArray[g]? = some cts[g] := by simp [hg]
  unfold orderCtorStepD
  simp only [hix, hca]
  generalize cts[g] = c at hcidx hind hw hch ht ⊢
  rcases c with ⟨cv, isU, nF, nP, cidx, induct⟩
  simp only at hcidx hind hw hch ht ⊢
  have hd : getDeclD st cv.type = pure ch := by simp [getDeclD, StateD.expr, hch]
  rcases hcidx with rfl | rfl <;> rcases induct with _ | iw
  all_goals first
    | (have hn : st.name iw = pure T := by simp [StateD.name, hind iw rfl]
       simp only [hd, hn, pure_bind, beq_self_eq_true, ↓reduceIte])
    | simp only [hd, pure_bind, beq_self_eq_true, ↓reduceIte]
  all_goals (rw [bind_ok _ _ s _ ht]; simp only [addWord_ok hw, pure_bind, beq_self_eq_true, ↓reduceIte]; rfl)

theorem innerG_ok (st : StateD) (s : AState) (T : NIdx) (ctorIx : Std.HashMap NIdx Nat)
    (cts : List IndCtorRec) (nPd : Nat) (ns : List NIdx) (o : Nat) (hlen : o + ns.length ≤ cts.length)
    (hix : ∀ j (hj : j < ns.length), ctorIx[ns[j]]? = some (o + j))
    (hc : ∀ j (hj : j < ns.length), CtorTw st s nPd T (cts[o + j]'(by omega)) j) :
    ∀ d k (acc : Array (IndCtorRec × NIdx)), k + d = ns.length →
      orderTypeCtorsD st (s.store.nodeCount + 1) T ctorIx cts.toArray nPd (ns.drop k) k acc s =
        .ok ((none, acc ++ ((((cts.drop o).take ns.length).drop k).map (·, T)).toArray, ns.length), s) := by
  intro d
  induction d with
  | zero =>
    intro k acc hk
    simp only [Nat.add_zero] at hk
    subst hk
    have h1 : ns.drop ns.length = [] := by simp
    have h2 : ((cts.drop o).take ns.length).drop ns.length = [] := by simp
    simp only [orderTypeCtorsD, h1, h2, List.forIn_nil]
    simp [pure_run]
  | succ d ih =>
    intro k acc hk
    have hkl : k < ns.length := by omega
    rw [List.drop_eq_getElem_cons hkl]
    have hk2 : k < ((cts.drop o).take ns.length).length := by simp; omega
    rw [List.drop_eq_getElem_cons hk2]
    unfold orderTypeCtorsD
    rw [List.forIn_cons]
    dsimp only
    rw [bind_ok _ _ s _ (stepG_ok st s T ctorIx cts nPd _ (o + k) k (by omega) acc (hix k hkl) (hc k hkl))]
    have := ih (k + 1) (acc.push (cts[o + k]'(by omega), T)) (by omega)
    unfold orderTypeCtorsD at this
    dsimp only
    rw [this]
    have e : ((cts.drop o).take ns.length)[k] = cts[o + k]'(by omega) := by simp
    rw [e]
    have ea : acc.push (cts[o + k]'(by omega), T) ++
        ((((cts.drop o).take ns.length).drop (k + 1)).map (·, T)).toArray =
        acc ++ ((cts[o + k]'(by omega) :: ((cts.drop o).take ns.length).drop (k + 1)).map (·, T)).toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]
    rw [ea]

/-- The outer loop over the types, each at its running offset. -/
theorem outerG_ok (st : StateD) (s : AState) (ctorIx : Std.HashMap NIdx Nat) (cts : List IndCtorRec) (nPd : Nat) :
    ∀ (tys : List IndTypeRec) (Ts : List NIdx) (ls : List (List NIdx)) (o : Nat) (out : Array (IndCtorRec × NIdx)),
      (hT : Ts.length = tys.length) → (hl : ls.length = tys.length) →
      (hll : ∀ i (hi : i < ls.length), (ls[i]).length = (tys[i]'(by omega)).ctors.length) →
      o + tyOff tys tys.length ≤ cts.length →
      (∀ i (hi : i < tys.length) j (hj : j < (tys[i]).ctors.length),
        ctorIx[(ls[i]'(by omega))[j]'(by rw [hll i (by omega)]; exact hj)]? =
          some (o + tyOff tys i + j)) →
      (∀ i (hi : i < tys.length) j (_hj : j < (tys[i]).ctors.length) (hg : o + tyOff tys i + j < cts.length),
        CtorTw st s nPd (Ts[i]'(by omega)) cts[o + tyOff tys i + j] j) →
      orderBlockCtorsD st (s.store.nodeCount + 1) ctorIx cts.toArray nPd (Ts.zip ls) out s =
        .ok ((none, out ++ (ctorsOf tys Ts (cts.drop o)).toArray), s)
  | [], Ts, ls, o, out, hT, hl, _, _, _, _ => by
    have : Ts = [] := List.eq_nil_of_length_eq_zero hT
    subst this
    simp [orderBlockCtorsD, ctorsOf, pure_run]
  | t :: ts, [], _, _, _, hT, _, _, _, _, _ => by simp at hT
  | t :: ts, _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | t :: ts, T :: Ts, l :: ls, o, out, hT, hl, hll, hb, hix, hc => by
    have hl0 : l.length = t.ctors.length := by
      have := hll 0 (by simp); simp only [List.getElem_cons_zero] at this; exact this
    have hb' : o + t.ctors.length + tyOff ts ts.length ≤ cts.length := by
      simp only [List.length_cons, tyOff_cons_succ] at hb; omega
    have hin := innerG_ok st s T ctorIx cts nPd l o (by omega)
      (fun j hj => by
        have := hix 0 (by simp) j (by simpa [hl0] using hj)
        simpa [tyOff_zero] using this)
      (fun j hj => by
        have := hc 0 (by simp) j (by simpa [hl0] using hj) (by simp [tyOff_zero]; omega)
        simpa [tyOff_zero] using this)
      l.length 0 out (by omega)
    simp only [List.drop_zero] at hin
    have hs : orderBlockStepD st (s.store.nodeCount + 1) ctorIx cts.toArray nPd (T, l) out s =
        .ok (.yield (none, out ++ (((cts.drop o).take l.length).map (·, T)).toArray), s) := by
      unfold orderBlockStepD
      dsimp only
      rw [bind_ok _ _ s _ hin]
      rfl
    have ih := outerG_ok st s ctorIx cts nPd ts Ts ls (o + t.ctors.length)
      (out ++ (((cts.drop o).take l.length).map (·, T)).toArray) (by simpa using hT) (by simpa using hl)
      (fun i hi => by
        have := hll (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this; exact this) hb'
      (fun i hi j hj => by
        have := hix (i + 1) (by simp; omega) j (by simpa using hj)
        simp only [List.getElem_cons_succ, tyOff_cons_succ] at this
        rw [show o + t.ctors.length + tyOff ts i + j = o + (t.ctors.length + tyOff ts i) + j by omega]
        exact this)
      (fun i hi j hj hg => by
        have := hc (i + 1) (by simp; omega) j (by simpa using hj)
          (by simp only [tyOff_cons_succ]; omega)
        simp only [List.getElem_cons_succ, tyOff_cons_succ] at this
        have e : o + (t.ctors.length + tyOff ts i) + j = o + t.ctors.length + tyOff ts i + j := by omega
        simp only [e] at this
        exact this)
    unfold orderBlockCtorsD
    rw [List.zip_cons_cons, List.forIn_cons]
    dsimp only
    rw [bind_ok _ _ s _ hs]
    dsimp only
    unfold orderBlockCtorsD at ih
    rw [ih]
    have ea : out ++ (((cts.drop o).take l.length).map (·, T)).toArray ++
        (ctorsOf ts Ts (cts.drop (o + t.ctors.length))).toArray =
        out ++ (ctorsOf (t :: ts) (T :: Ts) (cts.drop o)).toArray := by
      apply Array.toList_inj.mp
      simp [ctorsOf, List.drop_drop, hl0]
    rw [ea]

/-! ## The recursor records -/

theorem recIdxList_ok (fuel : Nat) (rn T : NIdx) (ni nPd : Nat) (s : AState) (hw : nPd + ni < 2 ^ 64) :
    ∀ (l : List (NIdx × EIdx)),
      (∀ p ∈ l, p.1 = T → ∃ o, piSortTeleLen? fuel p.2 s = .ok (o, s) ∧ ∀ n, o = some n → nPd + ni = n) →
      checkRecIndicesD fuel rn T ni nPd l s = .ok ((none, ()), s)
  | [], _ => rfl
  | p :: l, h => by
    have hs : recIndexStepD fuel rn T ni nPd p s = .ok (.yield (none, ()), s) := by
      rcases p with ⟨T', ty⟩
      unfold recIndexStepD
      dsimp only
      split
      · rename_i heq
        have hT : T' = T := by simpa using heq
        obtain ⟨o, ho, hn⟩ := h (T', ty) (by simp) hT
        rw [bind_ok _ _ s _ ho]
        rcases o with _ | n
        · rfl
        · simp only [addWord_ok hw, pure_bind, hn n rfl, beq_self_eq_true, ↓reduceIte]
          rfl
      · rfl
    unfold checkRecIndicesD
    rw [List.forIn_cons, bind_ok _ _ s _ hs]
    exact recIdxList_ok fuel rn T ni nPd s hw l (fun q hq => h q (by simp [hq]))

/-- A recursor record's twin facts against a block of `nT` types named `Ts` with types `tyhs`. -/
structure RecTw (st : StateD) (s : AState) (Ts : List NIdx) (tyhs : List EIdx) (nPd nT nC : Nat) (r : IndRecRec) :
    Prop where
  rn : ∃ rn v, st.names.get? r.cv.name = some rn ∧ s.store.ns.view rn = some v ∧
    ∀ T x, v = .str T x → ∀ p ∈ Ts.zip tyhs, p.1 = T →
      ∃ o, piSortTeleLen? (s.store.nodeCount + 1) p.2 s = .ok (o, s) ∧ ∀ n, o = some n → nPd + r.numIndices = n
  rp : r.numParams = nPd
  iw : nPd + r.numIndices < 2 ^ 64
  rm : r.numMotives = nT
  rmin : r.numMinors = nC

theorem recsG_ok (st : StateD) (s : AState) (Ts : List NIdx) (tyhs : List EIdx) (nPd nT nC : Nat) :
    ∀ (rcs : List IndRecRec), (∀ r ∈ rcs, RecTw st s Ts tyhs nPd nT nC r) →
      checkRecRecordsD st (s.store.nodeCount + 1) Ts tyhs nPd nT nC rcs s = .ok ((none, ()), s)
  | [], _ => rfl
  | r :: rcs, h => by
    obtain ⟨⟨rn, v, hrn, hv, hidx⟩, hrp, hiw, hrm, hrmin⟩ := h r (by simp)
    have hvn : viewN rn s = .ok (v, s) := by
      unfold viewN
      rw [bind_ok _ _ s s rfl]
      simp only [hv]
      rfl
    have hs : recStepD st (s.store.nodeCount + 1) Ts tyhs nPd nT nC r s = .ok (.yield (none, ()), s) := by
      unfold recStepD
      simp only [StateD.name, hrn, hrp, hrm, hrmin, beq_self_eq_true, ↓reduceIte, pure_bind]
      rw [bind_ok _ _ s _ hvn]
      split
      · rename_i _ T'
        rw [bind_ok _ _ s _ (recIdxList_ok _ rn T' r.numIndices nPd s hiw _ (hidx T' "rec" rfl))]
        rfl
      · rfl
    unfold checkRecRecordsD
    rw [List.forIn_cons, bind_ok _ _ s _ hs]
    exact recsG_ok st s Ts tyhs nPd nT nC rcs (fun q hq => h q (by simp [hq]))

/-! ## The install -/

theorem installG_ok (st : StateD) (tys : List IndTypeRec) (cps : List (IndCtorRec × NIdx)) (rcs : List IndRecRec)
    (nPd : Nat)
    (hT : ∀ t ∈ tys, (st.names.get? t.cv.name).isSome ∧ (st.exprs.get? t.cv.type).isSome ∧
      ∀ x ∈ t.cv.levelParams, (st.names.get? x).isSome)
    (hC : ∀ p ∈ cps, (st.names.get? p.1.cv.name).isSome ∧ (st.exprs.get? p.1.cv.type).isSome ∧
      ∀ x ∈ p.1.cv.levelParams, (st.names.get? x).isSome)
    (hR : ∀ r ∈ rcs, (st.names.get? r.cv.name).isSome ∧ (st.exprs.get? r.cv.type).isSome ∧
      (∀ x ∈ r.cv.levelParams, (st.names.get? x).isSome) ∧
      (∀ ru ∈ r.rules, (st.names.get? ru.ctor).isSome ∧ (st.exprs.get? ru.rhs).isSome) ∧
      r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 64) :
    installIndD st tys cps rcs nPd =
      pure { st with decls := st.decls.push (.indDecl (tys.map (fun t => .indInfo (cvOfD st t.cv) { flags := indTypeRecFlags t }) ++
        cps.map (fun p => .ctorInfo (cvOfD st p.1.cv) p.1.numParams p.1.numFields p.2) ++
        rcs.map (recInfoT st)) nPd) } := by
  unfold installIndD
  rw [mapM_pure_of _ (fun t => IConstantInfo.indInfo (cvOfD st t.cv) { flags := indTypeRecFlags t }) tys (by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hT t ht
    simp [parseCVD_ok st t.cv h1 h2 h3])]
  rw [mapM_pure_of _ (fun p => IConstantInfo.ctorInfo (cvOfD st p.1.cv) p.1.numParams p.1.numFields p.2) cps (by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hC p hp
    simp [parseCVD_ok st p.1.cv h1 h2 h3])]
  rw [mapM_pure_of _ (recInfoT st) rcs (by
    intro r hr
    obtain ⟨h1, h2, h3, h4, hw⟩ := hR r hr
    have hru := mapM_pure_of (parseRuleD st) (ruleOfD st) r.rules
      (fun ru hru => parseRuleD_ok st ru (h4 ru hru).1 (h4 ru hru).2)
    simp [parseCVD_ok st r.cv h1 h2 h3, hru, recInfoT, addWord_ok (show r.numParams + r.numMotives < 2 ^ 64 by omega),
      addWord_ok (show r.numParams + r.numMotives + r.numMinors < 2 ^ 64 by omega), addWord_ok hw])]
  simp [pushDecl]

/-! ## The whole record -/

theorem flatten_names (st : StateD) (tys : List IndTypeRec) (ns : List NIdx) (hlen : tyOff tys tys.length = ns.length)
    (h : ∀ i (hi : i < tys.length) j (hj : j < tys[i].ctors.length) (hg : tyOff tys i + j < ns.length),
      st.names.get? tys[i].ctors[j] = some ns[tyOff tys i + j]) :
    (tys.map fun t => t.ctors.map fun x => (st.names.get? x).getD default).flatten = ns := by
  induction tys generalizing ns with
  | nil => simp [tyOff] at hlen; simp [List.eq_nil_of_length_eq_zero hlen.symm]
  | cons t ts ih =>
    simp only [List.length_cons, tyOff_cons_succ] at hlen
    simp only [List.map_cons, List.flatten_cons]
    have hl : t.ctors.length ≤ ns.length := by omega
    rw [← List.take_append_drop t.ctors.length ns]
    congr 1
    · apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      have := h 0 (by simp) j (by simpa using h1) (by simp [tyOff_zero]; simp at h1; omega)
      simp only [List.getElem_cons_zero, tyOff_zero, Nat.zero_add] at this
      simp [this]
    · refine ih (ns.drop t.ctors.length) (by simp; omega) (fun i hi j hj hg => ?_)
      have := h (i + 1) (by simp; omega) j (by simpa using hj) (by simp only [tyOff_cons_succ]; simp at hg; omega)
      simp only [List.getElem_cons_succ, tyOff_cons_succ] at this
      simp only [List.getElem_drop]
      have e : t.ctors.length + tyOff ts i + j = t.ctors.length + (tyOff ts i + j) := by omega
      simp only [e] at this
      exact this

theorem processIndG_ok (st : StateD) (s : AState) (tys : List IndTypeRec) (cts : List IndCtorRec)
    (rcs : List IndRecRec) (Ts : List NIdx) (tyhs : List EIdx) (ns : List NIdx) (nPd : Nat)
    (hne : tys ≠ []) (hu : ∀ t ∈ tys, t.isUnsafe = false)
    (hnp : ∀ t ∈ tys, t.numParams = nPd)
    (hTl : Ts.length = tys.length) (hyl : tyhs.length = tys.length)
    (hT : ∀ i (hi : i < tys.length), st.names.get? tys[i].cv.name = some (Ts[i]'(by omega)) ∧
      st.exprs.get? tys[i].cv.type = some (tyhs[i]'(by omega)) ∧ ∀ x ∈ tys[i].cv.levelParams, (st.names.get? x).isSome)
    (hoff : tyOff tys tys.length = cts.length) (hns : ns.length = cts.length)
    (hnl : ∀ i (hi : i < tys.length) j (hj : j < tys[i].ctors.length) (hg : tyOff tys i + j < cts.length),
      st.names.get? tys[i].ctors[j] = some (ns[tyOff tys i + j]'(by omega)) ∧
      CtorTw st s nPd (Ts[i]'(by omega)) cts[tyOff tys i + j] j)
    (hcn : ∀ g (hg : g < cts.length), st.names.get? cts[g].cv.name = some (ns[g]'(by omega)) ∧
      (st.exprs.get? cts[g].cv.type).isSome ∧ ∀ x ∈ cts[g].cv.levelParams, (st.names.get? x).isSome)
    (hnd : ns.Nodup)
    (hR : ∀ r ∈ rcs, (tys.any (·.numNested != 0) = false → RecTw st s Ts tyhs nPd tys.length cts.length r) ∧
      (st.names.get? r.cv.name).isSome ∧ (st.exprs.get? r.cv.type).isSome ∧
      (∀ x ∈ r.cv.levelParams, (st.names.get? x).isSome) ∧
      (∀ ru ∈ r.rules, (st.names.get? ru.ctor).isSome ∧ (st.exprs.get? ru.rhs).isSome) ∧
      r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 64)
    (hfl : blockFlagsErrD tys = none)
    (hallT : ∀ t ∈ tys, t.all.map (fun x => st.names.get? x) = Ts.map some)
    (hallR : ∀ r ∈ rcs, r.all.map (fun x => st.names.get? x) = Ts.map some) :
    processLineCoreD st (.ind tys cts rcs) s =
      .ok (.inl { st with decls := st.decls.push (.indDecl (indBlockG st tys cts rcs Ts) nPd) }, s) := by
  obtain ⟨t0, ts0, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hnPd : ((t0 :: ts0).map (·.numParams)).head?.getD 0 = nPd := by simp [hnp t0 (by simp)]
  have hall : ((t0 :: ts0).map (·.numParams)).all (· == nPd) = true := by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨t, ht, rfl⟩; simp [hnp t ht]
  have hany : (t0 :: ts0).any (·.isUnsafe) = false := by
    simp only [List.any_eq_false]; intro t ht; simp [hu t ht]
  generalize hL : t0 :: ts0 = tys at *
  have hTn : tys.mapM (fun t => st.name t.cv.name) = pure Ts :=
    mapM_name_idx st (fun t => t.cv.name) tys Ts hTl.symm (fun i hi => (hT i hi).1)
  have hTy : tys.mapM (fun t => getDeclD st t.cv.type) = pure tyhs := by
    have : ∀ (l : List IndTypeRec) (hs : List EIdx), (hlh : l.length = hs.length) →
        (∀ i (hi : i < l.length), st.exprs.get? l[i].cv.type = some (hs[i]'(by omega))) →
        l.mapM (fun t => getDeclD st t.cv.type) = pure hs := by
      intro l
      induction l with
      | nil => intro hs h _; cases hs with | nil => rfl | cons _ _ => simp at h
      | cons x xs ih =>
        intro hs h hh
        cases hs with
        | nil => simp at h
        | cons y ys =>
          have h0 := hh 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          rw [List.mapM_cons, ih ys (by simpa using h) (fun i hi => by
            have := hh (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this; exact this)]
          simp [getDeclD, StateD.expr, h0]
    exact this tys tyhs hyl.symm (fun i hi => (hT i hi).2.1)
  let ls : List (List NIdx) := tys.map fun t => t.ctors.map fun x => (st.names.get? x).getD default
  have hls : tys.mapM (fun t => t.ctors.mapM st.name) = pure ls := by
    refine mapM_pure_of _ _ tys (fun t ht => ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    refine mapM_pure_of _ _ _ (fun x hx => ?_)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hg : tyOff tys i + j < cts.length := by
      have := tyOff_succ tys i hi; have := tyOff_mono tys (i := i + 1) (j := tys.length) (by omega); omega
    exact name_ok st _ (by simp [(hnl i hi j hj hg).1])
  have hcnm : cts.mapM (fun c => st.name c.cv.name) = pure ns :=
    mapM_name_idx st (fun c => c.cv.name) cts ns hns.symm (fun g hg => (hcn g hg).1)
  have hflat : ls.flatten = ns := flatten_names st tys ns (by omega)
    (fun i hi j hj hg => (hnl i hi j hj (by omega)).1)
  have hix : ∀ g (hg : g < cts.length), (ns.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
      (mi.1.insert n mi.2, mi.2 + 1)) ({}, 0)).1[ns[g]'(by omega)]? = some g := by
    intro g hg
    rw [fold_ix ns hnd _ _ g (by omega)]
    simp
  have hout := outerG_ok st s (ns.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
      (mi.1.insert n mi.2, mi.2 + 1)) ({}, 0)).1 cts nPd tys Ts ls 0 #[] hTl (by simp [ls])
    (fun i hi => by simp [ls]) (by omega)
    (fun i hi j hj => by
      have hg : tyOff tys i + j < cts.length := by
        have := tyOff_succ tys i hi; have := tyOff_mono tys (i := i + 1) (j := tys.length) (by omega); omega
      have e : (ls[i]'(by simpa [ls] using hi))[j]'(by simpa [ls] using hj) = ns[tyOff tys i + j]'(by omega) := by
        simp [ls, (hnl i hi j hj hg).1]
      rw [e, hix _ hg]; simp)
    (fun i hi j hj hg => by simpa using (hnl i hi j hj (by omega)).2)
  simp only [List.drop_zero, List.toArray] at hout
  have hctsO : (#[] ++ (ctorsOf tys Ts cts).toArray).toList.length = cts.length := by
    simp [ctorsOf_length tys Ts cts hTl hoff]
  have hmA : ∀ (l : List Nat) (Ts : List NIdx), l.map (fun x => st.names.get? x) = Ts.map some →
      l.mapM st.name = pure Ts := by
    intro l
    induction l with
    | nil => intro Ts h; rcases Ts with _ | ⟨T, Ts⟩
             · rfl
             · simp at h
    | cons x l ih =>
      intro Ts h
      rcases Ts with _ | ⟨T, Ts⟩
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h
        rw [List.mapM_cons, ih Ts h.2]
        simp [StateD.name, h.1]
  have ham := allMismatchD_ok st s Ts tys rcs (fun t ht => hmA _ _ (hallT t ht)) (fun r hr => hmA _ _ (hallR r hr))
  have hv : validateIndD st tys cts rcs s = .ok (.inr (ctorsOf tys Ts cts, nPd), s) := by
    rw [validateIndD_unfold]
    simp only [hany, hnPd, hall, hTn, hfl, pure_bind, ↓reduceIte, Bool.false_eq_true]
    rw [bind_ok _ _ s _ ham]
    simp only [hTy, hls, hcnm, pure_bind, hflat, hnd, hns, ↓reduceIte, beq_self_eq_true]
    rw [bind_ok _ _ s _ (rfl : storeFuel s = .ok (s.store.nodeCount + 1, s))]
    rw [bind_ok _ _ s _ hout]
    dsimp only
    have hrl : ∀ r ∈ (if (tys.any fun t => t.numNested != 0) = true then [] else rcs),
        RecTw st s Ts tyhs nPd tys.length cts.length r := by
      cases hN : tys.any (fun t => t.numNested != 0)
      · intro r hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr; exact (hR r hr).1 hN
      · intro r hr; simp at hr
    rw [hctsO]
    rw [bind_ok _ _ s _ (recsG_ok st s Ts tyhs nPd tys.length cts.length _ hrl)]
    simp [pure_run]
  unfold processLineCoreD
  dsimp only
  rw [bind_ok _ _ s _ hv]
  dsimp only
  rw [installG_ok st tys (ctorsOf tys Ts cts) rcs nPd
    (fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨h1, h2, h3⟩ := hT i hi
      exact ⟨by simp [h1], by simp [h2], h3⟩)
    (fun p hp => by
      obtain ⟨g, hg, e⟩ := List.getElem_of_mem (ctorsOf_mem tys Ts cts p hp)
      obtain ⟨h1, h2, h3⟩ := hcn g hg
      rw [← e]; exact ⟨by simp [h1], h2, h3⟩)
    (fun r hr => by
      obtain ⟨-, h1, h2, h3, h4, h5⟩ := hR r hr
      exact ⟨h1, h2, h3, h4, h5⟩)]
  rfl

end ConPanqueque.Front
