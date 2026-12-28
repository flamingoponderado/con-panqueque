import ConPanqueque.Lift.Trial.BkKr

/-!
# Trial: the reference's checks of the generated rules

**`minSlot_at`**: as many minor premises as constructors, and one for each: so the minor premise of a constructor was generated from that constructor.  **`rule_ok`**: `classRuleCheck` accepts a rule that the program accepts.  **`recsRules_of`**, **`recTys_of`**, **`streamRecs_of`**: the loops over the recursors.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- **Pigeons**: `T` numbers that cover `T` different ones are different. -/
theorem pig {T : Nat} {f : Nat → Nat} {l : List Nat} (hn : l.Nodup) (hl : l.length = T) (hs : ∀ s ∈ l, ∃ q, q < T ∧ f q = s) {a b : Nat} (ha : a < T) (hb : b < T) (h : f a = f b) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  have hsub : l ⊆ ((List.range T).filter fun q => q != b).map f := fun s hs' => by
    obtain ⟨q, q1, q2⟩ := hs s hs'
    by_cases c : q = b
    · exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_range.2 ha, bne_iff_ne.2 hne⟩, by rw [h, ← c]; exact q2⟩
    · exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 q1, bne_iff_ne.2 c⟩, q2⟩
  have h1 := List.Nodup.length_le_of_subset hn hsub
  rw [List.length_map, hl] at h1
  have h2 : ((List.range T).filter fun q => q != b).length < (List.range T).length := List.length_filter_lt_length_iff_exists.2 ⟨b, List.mem_range.2 hb, by simp⟩
  rw [List.length_range] at h2
  omega

/-- **The minor premise of a constructor** is the one generated from it. -/
theorem minSlot_at {Ms : List TargetMajor} {sl : List ClassSlot} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level} {Y : Nat → ClassCtor} {Ni : Nat → Nat × List (Nat × Nat)} {PB : List Expr} (hcnt : minN sl = cB Ms Ms.length)
    (hN : ∀ c (h : c < Ms.length) j (hj : j < Ms[c].ctors.length), minHits sl c Ms[c].ctors[j].1.name = [Ni (cB Ms c + j)] ∧ (Y (cB Ms c + j)).cv = Ms[c].ctors[j].1)
    (hS : ∀ i, i < sl.length → SlE Ms js ty nP el Y sl i (nP + i) (PB.getD (nP + i) default)) {c : Nat} (hc : c < Ms.length) {j : Nat} (hj : j < Ms[c].ctors.length) :
    (Ni (cB Ms c + j)).1 < sl.length ∧ MinT Ms js nP (js.getD c 0) Ms[c] (Y (cB Ms c + j)) (nP + (Ni (cB Ms c + j)).1) (PB.getD (nP + (Ni (cB Ms c + j)).1) default) := by
  have eM : ∀ {c} (h : c < Ms.length), Ms.getD c default = Ms[c] := fun h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have lt : ∀ {c} (h : c < Ms.length) {j}, j < Ms[c].ctors.length → cB Ms c + j < cB Ms Ms.length := fun h j hj => by
    have := cB_succ h
    have := cB_le (Ms := Ms) (c := _ + 1) h (Nat.le_refl _)
    omega
  -- a minor premise's constructor
  have get : ∀ {i c K ihs}, sl[i]? = some (.minor c K ihs) → ∃ (h : c < Ms.length) (j : Nat) (hj : j < Ms[c].ctors.length), (Ni (cB Ms c + j)).1 = i ∧ MinT Ms js nP (js.getD c 0) Ms[c] (Y (cB Ms c + j)) (nP + i) (PB.getD (nP + i) default) := fun {i c K ihs} e => by
    have hi : i < sl.length := (List.getElem?_eq_some_iff.1 e).1
    have hb := hS i hi
    unfold SlE at hb
    rw [e] at hb
    obtain ⟨j, j1, j2, -, j4⟩ := hb
    have hc : c < Ms.length := by
      refine Classical.byContradiction fun q => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at j1
      exact absurd j1 (Nat.not_lt_zero _)
    rw [eM hc] at j1 j4
    obtain ⟨n1, n2⟩ := hN c hc j j1
    rw [← n2, j2] at n1
    have hm : (i, ihs) ∈ minHits sl c K := by
      rw [minHits_eq]
      exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by rw [e]; unfold hitO; simp⟩
    rw [n1] at hm
    exact ⟨hc, j, j1, by rw [← List.mem_singleton.1 hm], j4⟩
  obtain ⟨n1, n2⟩ := hN c hc j hj
  obtain ⟨l1, l2⟩ := minHits_lt (sl := sl) (c := c) (n := Ms[c].ctors[j].1.name) (Ni (cB Ms c + j)) (by rw [n1]; exact List.mem_singleton.2 rfl)
  obtain ⟨_, j', hj', g1, g2⟩ := get l2
  have hq : cB Ms c + j' = cB Ms c + j := by
    refine pig (f := fun q => (Ni q).1) (l := (List.range sl.length).filter fun i => (sl.getD i (.motive default)).isMinor) (List.Nodup.sublist List.filter_sublist List.nodup_range) ?_ (fun i hi => ?_) (lt hc hj') (lt hc hj) g1
    · rw [← hcnt]; unfold minN
      conv => rhs; rw [filt_range sl (fun i => sl.getD i (.motive default)) fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl]
      rw [List.filter_map, List.length_map]; rfl
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
      have h1 := List.mem_range.1 h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h2
      cases e : sl[i] with
      | motive c => rw [e] at h2; exact nomatch h2
      | minor c K ihs =>
        obtain ⟨h, j, hj, q1, -⟩ := get (i := i) (by rw [List.getElem?_eq_getElem h1, e])
        exact ⟨_, lt h hj, q1⟩
  obtain rfl : j' = j := by omega
  exact ⟨l1, g2⟩

/-! ### The environment of the rules -/

theorem bare_some {p : BlockShape} {n : Name} : ∀ {l : List (ConstantVal × Nat)} {m : Nat} {env : Env}, (env.find? n).isSome = true → ((consBlockRecsBare p m l env).find? n).isSome = true
  | [], _, _, h => h
  | (cv, k) :: l, m, env, h => by
    unfold consBlockRecsBare
    refine bare_some ?_
    rw [Env.find?_cons]
    split
    · rfl
    · exact h

theorem bare_new {p : BlockShape} : ∀ {l : List (ConstantVal × Nat)} {m : Nat} {env : Env}, ∀ r ∈ l, ((consBlockRecsBare p m l env).find? r.1.name).isSome = true
  | [], _, _, _, h => nomatch h
  | (cv, k) :: l, m, env, r, h => by
    unfold consBlockRecsBare
    rcases List.mem_cons.1 h with rfl | h
    · refine bare_some ?_
      rw [Env.find?_cons]
      split
      · rfl
      · next q => exact absurd rfl q
    · exact bare_new r h

/-- **The reference's check of a rule.** -/
theorem rule_ok {ops : CheckerOps CheckM} {env envR : Env} (hx : ∀ n, (env.find? n).isSome = true → (envR.find? n).isSome = true) {Ms : List TargetMajor} {js : List Nat} {PB : List Expr} {nP n k jj : Nat} {M M0 : TargetMajor} {ty E0 : Expr}
    (hr : RcT PB nP jj M0 ty E0) (h0 : E0.constsResolve env = true) (hn : nP + n < PB.length) {Y : ClassCtor} (hM : MinT Ms js nP k M Y (nP + n) (PB.getD (nP + n) default)) {hd : Nat → Option Expr} {cvR : ConstantVal} {E : Expr} (hl : RlC PB Ms nP n hd cvR.levelParams Y E)
    (hh : ∀ t e, hd t = some e → nrz envR e = true) : classRuleCheck ops (mkFEnv env) (mkFEnv envR) cvR (PB.length + Y.nF) E = .ok () := by
  obtain ⟨ds, r, -, rfl⟩ := hr
  have h1 := nrz_of h0
  rw [nrz_close (fun _ _ => rfl), List.all_append, Bool.and_eq_true, Bool.and_eq_true] at h1
  have hP := h1.1.1
  obtain ⟨r1, r2⟩ := hl.ru.resolves (fun _ => Expr.constsResolve_of_find hx) hx hP hM (all_getD.1 hP _ hn) hh
  obtain ⟨bs, b, st⟩ := hl.st
  have r1 := of_nrz r1 hl.cl.nf
  have r2 : bs.all (fun x => x.constsResolve env) = true := List.all_eq_true.2 fun x q => of_nrz (List.all_eq_true.1 (r2 bs b st) x q) (strip_nf st hl.cl.nf x q)
  unfold classRuleCheck
  simp only [hl.cl.cl, hl.cl.nf, hl.cl.lv, constsResolveF_eq, r1, r2, st, unwrapOr, Bool.not_false, Bool.and_self, bind, Except.bind, pure, Except.pure, ite_true]

theorem rhE_res {env : Env} {nm : Nat → Name} {f : Nat → Option Nat} {rl : List Level} {PV : List Expr} (hv : ∀ v ∈ PV, ∃ i T, v = .fvar i T) (hf : ∀ t r, f t = some r → (env.find? (nm r)).isSome = true) (t : Nat) (e : Expr) (h : rhE nm f rl PV t = some e) : nrz env e = true := by
  unfold rhE at h
  cases q : f t with
  | none => rw [q] at h; exact nomatch h
  | some r =>
    rw [q] at h
    obtain rfl := Option.some.inj h
    rw [nrz_app, nrz_fvs hv, Bool.and_true]
    exact hf t r q

/-! ### The loops -/

theorem rules_run {ops : CheckerOps CheckM} {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name} {cv : ConstantVal} {c : Nat} : ∀ {xs : List ClassCtor} {Er : Nat → Expr},
    (∀ j (h : j < xs.length), classGenRule g recOf (cv.levelParams.map .param) c xs[j] = some (Er j) ∧ classRuleCheck ops feT feR cv (g.nP + g.slots.length + xs[j].nF) (Er j) = .ok ()) →
    classRulesOk ops feT feR g recOf cv c xs = .ok ((List.range xs.length).map Er)
  | [], _, _ => rfl
  | x :: xs, Er, h => by
    obtain ⟨h1, h2⟩ := h 0 (Nat.zero_lt_succ _)
    have h1 : classGenRule g recOf (cv.levelParams.map .param) c x = some (Er 0) := h1
    have h2 : classRuleCheck ops feT feR cv (g.nP + g.slots.length + x.nF) (Er 0) = .ok () := h2
    have ih := rules_run (xs := xs) (Er := fun j => Er (j + 1)) fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
    unfold classRulesOk classRuleOk
    simp only [h1, h2, ih, unwrapOr, bind, Except.bind, pure, Except.pure]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

/-- **All generated rules.** -/
theorem recsRules_of {ops : CheckerOps CheckM} {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name} : ∀ {cvs : List ConstantVal} {cs : List Nat} {Er : Nat → Nat → Expr}, cvs.length = cs.length →
    (∀ r (h : r < cvs.length) j (hj : j < (g.ctors.getD (cs.getD r 0) []).length), classGenRule g recOf (cvs[r].levelParams.map .param) (cs.getD r 0) (g.ctors.getD (cs.getD r 0) [])[j] = some (Er r j) ∧
      classRuleCheck ops feT feR cvs[r] (g.nP + g.slots.length + (g.ctors.getD (cs.getD r 0) [])[j].nF) (Er r j) = .ok ()) →
    classRecsRulesOk ops feT feR g recOf cvs cs = .ok (cvs.mapIdx fun r cv => (cv, g.cls.getD (cs.getD r 0) default, (List.range (g.ctors.getD (cs.getD r 0) []).length).map (Er r)))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | cv :: cvs, c :: cs, Er, hl, h => by
    have h1 : classRulesOk ops feT feR g recOf cv c (g.ctors.getD c []) = .ok ((List.range (g.ctors.getD c []).length).map (Er 0)) := rules_run (xs := g.ctors.getD c []) (Er := Er 0) fun j hj => h 0 (Nat.zero_lt_succ _) j hj
    have ih := recsRules_of (cvs := cvs) (cs := cs) (Er := fun r => Er (r + 1)) (Nat.succ.inj hl) fun r hr j hj => h (r + 1) (Nat.succ_lt_succ hr) j hj
    unfold classRecsRulesOk
    simp only [h1, ih, bind, Except.bind, pure, Except.pure]
    rw [List.mapIdx_cons]; rfl

/-- **All generated types.** -/
theorem recTys_of {ops : CheckerOps CheckM} {fe : FEnv} {g : ClassGen} {k : Nat} : ∀ {rcs : List RecShape} {cs : List Nat} {Et : Nat → Expr}, rcs.length = cs.length →
    (∀ r (h : r < rcs.length), classRecTyOk ops fe g k rcs[r] rcs[r].cvR (cs.getD r 0) = .ok { rcs[r].cvR with type := Et r }) →
    classRecTysOk ops fe g k rcs (rcs.map (·.cvR)) cs = .ok (rcs.mapIdx fun r rc => { rc.cvR with type := Et r })
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | rc :: rcs, c :: cs, Et, hl, h => by
    have h1 : classRecTyOk ops fe g k rc rc.cvR c = .ok { rc.cvR with type := Et 0 } := h 0 (Nat.zero_lt_succ _)
    have ih := recTys_of (rcs := rcs) (cs := cs) (Et := fun r => Et (r + 1)) (Nat.succ.inj hl) fun r hr => h (r + 1) (Nat.succ_lt_succ hr)
    unfold classRecTysOk
    simp only [List.map_cons, h1, ih, bind, Except.bind, pure, Except.pure]
    rw [List.mapIdx_cons]

/-- **The stream's recursors.** -/
theorem streamRecs_of {ops : CheckerOps CheckM} {fe : FEnv} : ∀ {rcs : List RecShape}, (∀ rc ∈ rcs, checkConstantValF ops fe rc.cvR = .ok ()) → classStreamRecs ops fe rcs = .ok (rcs.map (·.cvR))
  | [], _ => rfl
  | rc :: rcs, h => by
    have ih := streamRecs_of (rcs := rcs) fun r q => h r (List.mem_cons_of_mem _ q)
    unfold classStreamRecs
    simp only [h rc List.mem_cons_self, ih, bind, Except.bind, pure, Except.pure]; rfl

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.minSlot_at
#print axioms ConPanqueque.Lift.Front.rule_ok
#print axioms ConPanqueque.Lift.Front.recsRules_of
#print axioms ConPanqueque.Lift.Front.recTys_of
#print axioms ConPanqueque.Lift.Front.streamRecs_of
