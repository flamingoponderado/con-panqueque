import ConPanqueque.Lift.Trial.TyIoTab

/-!
# Trial: the operations on the tables of cheap inference

`EPre.putVty`: the cheap type of a value is written into its row.  `tyi_get_wp`, `tyi_put_wp`: the table of the nodes.  `gua_get_wp`, `gua_put_wp`: the
table of the projection guard.  `EPre.grade`: the word of the grade is written.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName IdR lo32_small optW pair pair_inj pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FCell AtomOps InstOps LvlCmp Atoms State VOK VRec NEnt TKey Tabs setT getTyio2 putTyio2)

variable {σ : Type}

theorem assoc_consK {x k : TKey} {r : Nat} {l : List (TKey × Nat)} : NM.assoc k ((x, r) :: l) = if k = x then some r else NM.assoc k l := by
  rw [NM.assoc]
  by_cases q : x = k
  · rw [ite_eq_left (by simpa using q), ite_eq_left q.symm]
  · rw [ite_eq_right (by simpa using q), ite_eq_right fun e => q e.symm]

/-- The model's writes. -/
def addTy (k : TKey) (t : Nat) (tb : Tabs) : Tabs := { tb with tyio := (k, t) :: tb.tyio }
def addGu (v i : Nat) (tb : Tabs) : Tabs := { tb with guard := (v, i) :: tb.guard }

/-- The key under which the cheap type of the value `v` with row `r` is stored in its own row. -/
inductive OwnKey (v : Nat) (r : VRec) (k : TKey) : Prop
  | plain (h : r.isClos = false) (hk : k = .val v)
  | thunk (n f : Nat) (h : r = .thunk n f) (hk : k = .node n f)

section
variable {C : Ctx} {ch : W} {g : Gh} {m m' : W → W} {I : IdMap} {fs : State}

theorem thunk_nk (hwf : fs.WF) {v n f : Nat} (hv : fs.vals[v]? = some (.thunk n f)) : ¬ KNode fs n := by
  obtain ⟨⟨e, he, ha⟩, -⟩ := hwf.rows v _ hv
  rintro ⟨e', he', c⟩
  obtain rfl := Option.some.inj (he.symm.trans he')
  rcases c with ⟨a, b, c⟩ | ⟨a, b, d, c⟩ <;> (rw [c] at ha; cases ha)

/-- **The cheap type of a value is written in its row.** -/
theorem TyRep.putV (hD : DomL C) (h : TyRep C ch g m I fs) (hwf : fs.WF) {v t : Nat} {r : VRec} {k : TKey} (hv : VOK fs v) (hr : fs.vals[v]? = some r)
    (hk : OwnKey v r k) (ht : VOK fs t) (hm : ∀ q, TyOwn q → m' q = m q) : TyRep C ch (g.put 3 v (I.V t)) m' I (setT (addTy k t) fs) := by
  have own : (g.put 3 v (I.V t)).col 3 v = I.V t := ite_eq_left ⟨rfl, rfl⟩
  have oth : ∀ u, u ≠ v → (g.put 3 v (I.V t)).col 3 u = g.col 3 u := fun u q => ite_eq_right fun e => q e.2
  have hnk : ∀ n f, KNode fs n → k ≠ .node n f := fun n f hn e => by
    rcases hk with ⟨-, rfl⟩ | ⟨n', f', rfl, rfl⟩
    · cases e
    · cases e; exact thunk_nk hwf hr hn
  have e0 := h.keep (g' := g) (m' := m') hD (IdExt.refl I fs) (.refl _) rfl rfl rfl (fun _ => rfl) hm
  refine ⟨fun u hu => ?_, fun p hp => ?_, h.gok, fun u r' u0 hu hc => ?_, fun u n f hu huq hn => ?_, fun u n f hu => ?_, ?_, e0.gua, e0.chp⟩
  · rw [oth u fun e => absurd hv.2 (by rw [← e]; exact Nat.not_lt.mpr hu)]; exact h.vz u hu
  · rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨ht, ?_⟩
      rcases hk with ⟨-, rfl⟩ | ⟨n, f, rfl, rfl⟩
      · exact hv
      · obtain ⟨⟨e, he, -⟩, hf⟩ := hwf.rows v _ hr
        exact ⟨NM.L2.lt_of_get he, hf.elim fun _ q => NM.L2.lt_of_get q.1, .inr ⟨v, hv, hr⟩⟩
    · exact h.kok p hp
  · show _ = optW I.V (NM.assoc _ ((k, t) :: _))
    rw [assoc_consK]
    by_cases q : u = v
    · subst q
      obtain rfl := Option.some.inj (hr.symm.trans hu)
      rcases hk with ⟨-, rfl⟩ | ⟨n, f, rfl, rfl⟩
      · rw [own, ite_eq_left rfl]; rfl
      · cases hc
    · rw [oth u q, ite_eq_right fun e => ?_]
      · exact h.plain u r' u0 hu hc
      · rcases hk with ⟨-, rfl⟩ | ⟨n, f, rfl, rfl⟩
        · cases e; exact q rfl
        · cases e
  · show _ = optW I.V (NM.assoc _ ((k, t) :: _))
    rw [assoc_consK]
    by_cases q : u = v
    · subst q
      obtain rfl := Option.some.inj (hr.symm.trans hu)
      rcases hk with ⟨c, rfl⟩ | ⟨n', f', e, rfl⟩
      · cases c
      · cases e; rw [own, ite_eq_left rfl]; rfl
    · rw [oth u q, ite_eq_right fun e => ?_]
      · exact h.thunk u n f hu huq hn
      · rcases hk with ⟨-, rfl⟩ | ⟨n', f', rfl, rfl⟩
        · cases e
        · cases e; exact q (huq v hr).symm
  · rw [oth u fun e => ?_]
    · exact h.bind u n f hu
    · subst e
      have hu : fs.vals[u]? = some (.lam n f) ∨ fs.vals[u]? = some (.pi n f) := hu
      rcases hk with ⟨c, -⟩ | ⟨n', f', rfl, -⟩
      · rcases hu with hu | hu <;> (cases Option.some.inj (hr.symm.trans hu); cases c)
      · rcases hu with hu | hu <;> cases Option.some.inj (hr.symm.trans hu)
  · obtain ⟨F, f1, f2, f3⟩ := e0.tyi
    refine ⟨F, f1, fun x hx => ?_, fun n f t' hn ha => ?_⟩
    · obtain ⟨n, f, t', a, b, c⟩ := f2 x hx
      exact ⟨n, f, t', a, by show NM.assoc _ ((k, t) :: _) = _; rw [assoc_consK, ite_eq_right fun e => hnk n f a e.symm]; exact b, c⟩
    · have ha : NM.assoc _ ((k, t) :: _) = _ := ha
      rw [assoc_consK, ite_eq_right fun e => hnk n f hn e.symm] at ha
      exact f3 n f t' hn ha

/-- **The type of a node is stored.** -/
theorem TyRep.putN (hD : DomL C) (h : TyRep C ch g m I fs) (hwf : fs.WF) (hI : IdR I fs.frames.size fs.nodes.size) {n f t : Nat} (hn : KNode fs n) (hf : f < fs.frames.size) (ht : VOK fs t)
    (hlt : (I.V t).toNat < 2 ^ 32) {F : W → W} (f2 : ∀ k, F k ≠ 0 → ∃ n f t, KNode fs n ∧ NM.assoc (.node n f) fs.c.t.tyio = some t ∧ k = tyKey I n f)
    (f3 : ∀ n f t, KNode fs n → NM.assoc (.node n f) fs.c.t.tyio = some t → F (tyKey I n f) = I.V t)
    (hF : T64.Map64 C m' nTYI.d nTYI.p 28 (T64.fset F (tyKey I n f) (lo32 (I.V t)))) (hm : ∀ q, ¬ T64.Own nTYI.d nTYI.p 28 q → m' q = m q) :
    TyRep C ch g m' I (setT (addTy (.node n f) t) fs) := by
  have hnl : ∀ {n}, KNode fs n → n < fs.nodes.size := fun ⟨e, he, _⟩ => NM.L2.lt_of_get he
  have hinj : ∀ n' f', KNode fs n' → f' < fs.frames.size → tyKey I n' f' = tyKey I n f → n' = n ∧ f' = f := fun n' f' a b e => by
    obtain ⟨e1, e2⟩ := pair_inj (hI.F_lt _ b) (hI.N_lt _ (hnl a)) (hI.F_lt _ hf) (hI.N_lt _ (hnl hn)) e
    exact ⟨hI.N_inj _ _ (hnl a) (hnl hn) e2, hI.F_inj _ _ b hf e1⟩
  have hsep : ∀ q, T64.Own nGUARD.d nGUARD.p 24 q → ¬ T64.Own nTYI.d nTYI.p 28 q := fun q a b => by
    have e1 : nTYI.d.toNat = 68719483904 := rfl
    have e2 : nTYI.p.toNat = 196765286400 := rfl
    have e3 : nGUARD.d.toNat = 68719481600 := rfl
    have e4 : nGUARD.p.toNat = 213945155584 := rfl
    unfold T64.Own at a b; omega
  have hsc : ¬ T64.Own nTYI.d nTYI.p 28 GCHP := by unfold T64.Own; decide
  refine ⟨h.vz, fun p hp => ?_, h.gok, fun u r' u0 hu hc => ?_, fun u n' f' hu huq hn' => ?_, h.bind, ⟨_, hF, fun x hx => ?_, fun n' f' t' hn' ha => ?_⟩, ?_, ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ht, hnl hn, hf, .inl hn⟩
    · exact h.kok p hp
  · show _ = optW I.V (NM.assoc _ ((_, t) :: _))
    rw [assoc_consK, ite_eq_right fun e => nomatch e]; exact h.plain u r' u0 hu hc
  · show _ = optW I.V (NM.assoc _ ((_, t) :: _))
    have hn' : ¬ KNode fs n' := hn'
    rw [assoc_consK, ite_eq_right fun e => by cases e; exact hn' hn]; exact h.thunk u n' f' hu huq hn'
  · show ∃ n' f' t', KNode fs n' ∧ NM.assoc _ ((_, t) :: _) = _ ∧ _
    by_cases q : x = tyKey I n f
    · exact ⟨n, f, t, hn, by rw [assoc_consK, ite_eq_left rfl], q⟩
    · have hx : (if x = tyKey I n f then _ else F x) ≠ 0 := hx
      rw [ite_eq_right q] at hx
      obtain ⟨n', f', t', a, b, c⟩ := f2 x hx
      exact ⟨n', f', t', a, by rw [assoc_consK, ite_eq_right fun e => by cases e; exact q c]; exact b, c⟩
  · have ha : NM.assoc _ ((_, t) :: _) = _ := ha
    rw [assoc_consK] at ha
    show (if tyKey I n' f' = tyKey I n f then _ else F _) = _
    by_cases q : (TKey.node n' f') = .node n f
    · cases q
      rw [ite_eq_left rfl] at ha
      cases ha
      rw [ite_eq_left rfl, lo32_small hlt]
    · rw [ite_eq_right q] at ha
      rw [ite_eq_right fun e => ?_]
      · exact f3 n' f' t' hn' ha
      · obtain ⟨rfl, rfl⟩ := hinj n' f' hn' (h.kok _ (assoc_inT ha)).2.2.1 e
        exact q rfl
  · obtain ⟨G, g1, g2, g3⟩ := h.gua
    exact ⟨G, g1.frame (layGUA hD) fun a ha => hm a (hsep a ha), g2, g3⟩
  · rw [← h.chp, ld64, ld64, hm _ hsc]

/-- **A guard that has run is stored.** -/
theorem TyRep.putG (hD : DomL C) (h : TyRep C ch g m I fs) {v i : Nat} (hv : VOK fs v) (hi : i + 1 < 2 ^ 32) {w : W} (hw : lo32 w ≠ 0)
    {F : W → W} (f2 : ∀ k, F k ≠ 0 → ∃ p ∈ fs.c.t.guard, k = guKey I p.1 p.2) (f3 : ∀ p ∈ fs.c.t.guard, F (guKey I p.1 p.2) ≠ 0)
    (hF : T64.Map64 C m' nGUARD.d nGUARD.p 24 (T64.fset F (guKey I v i) (lo32 w))) (hm : ∀ q, ¬ T64.Own nGUARD.d nGUARD.p 24 q → m' q = m q) :
    TyRep C ch g m' I (setT (addGu v i) fs) := by
  have hsep : ∀ q, T64.Own nTYI.d nTYI.p 28 q → ¬ T64.Own nGUARD.d nGUARD.p 24 q := fun q a b => by
    have e1 : nTYI.d.toNat = 68719483904 := rfl
    have e2 : nTYI.p.toNat = 196765286400 := rfl
    have e3 : nGUARD.d.toNat = 68719481600 := rfl
    have e4 : nGUARD.p.toNat = 213945155584 := rfl
    unfold T64.Own at a b; omega
  have hsc : ¬ T64.Own nGUARD.d nGUARD.p 24 GCHP := by unfold T64.Own; decide
  refine ⟨h.vz, h.kok, fun p hp => ?_, h.plain, h.thunk, h.bind, ?_, ⟨_, hF, fun x hx => ?_, fun p hp => ?_⟩, ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hv, hi⟩
    · exact h.gok p hp
  · obtain ⟨G, g1, g2, g3⟩ := h.tyi
    exact ⟨G, g1.frame (layTYI hD) fun a ha => hm a (hsep a ha), g2, g3⟩
  · by_cases q : x = guKey I v i
    · exact ⟨(v, i), List.mem_cons_self, q⟩
    · have hx : (if x = guKey I v i then _ else F x) ≠ 0 := hx
      rw [ite_eq_right q] at hx
      obtain ⟨p, a, b⟩ := f2 x hx
      exact ⟨p, List.mem_cons_of_mem _ a, b⟩
  · show (if guKey I p.1 p.2 = guKey I v i then _ else F _) ≠ 0
    by_cases q : guKey I p.1 p.2 = guKey I v i
    · rw [ite_eq_left q]; exact hw
    · rw [ite_eq_right q]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd rfl q
      · exact f3 p hp
  · rw [← h.chp, ld64, ld64, hm _ hsc]
end

/-! ### In the engine -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **`fr_for`** for the engine. -/
theorem fr_for_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f n : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (hn : n < nn) :
    wp (Nm.l_fr_for C (I.F f) (I.N n)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun g fs' I' => (NM.L2.frFor f n fs = .ok (g, fs') ∧ ∃ fr, fs'.frames[g]? = some fr) ∧ x = I'.F g) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ hn)⟩
  refine (hp.evm.frFor hp.evc hp.top hf he).imp ?_ fun _ _ _ x => x
  intro x s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro g fs' I' ⟨q, -, -⟩
    obtain ⟨c1, c2, -⟩ := NM.L2.frFor_spec hp.wf he hf q
    have c3 := NM.L2.frFor_c q
    exact ⟨c1, c2, hp.cok.mono hp.wf c1 c3, by rw [c3]⟩
  · rintro g fs' I' ⟨q, q2, q3⟩
    exact ⟨⟨q, _, Array.getElem?_eq_getElem q3⟩, q2⟩

theorem EPre.idr (h : EPre L T nn ty b s I fs) : IdR I fs.frames.size fs.nodes.size := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  rw [hp.evm.nod.sz]; exact hM.idr
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- The columns of weak-head reduction do not see these writes. -/
theorem Cols.tyw {g g' : Gh} {m m' : W → W} (h : Cols C g m I fs) {f : Tabs → Tabs} (h1 : (f fs.c.t).wcc = fs.c.t.wcc) (h2 : (f fs.c.t).w = fs.c.t.w)
    (h3 : (f fs.c.t).red = fs.c.t.red) (h4 : (f fs.c.t).unf = fs.c.t.unf) (h5 : (f fs.c.t).dom = fs.c.t.dom) (h6 : (f fs.c.t).burn = fs.c.t.burn)
    (hz : ∀ v, fs.vals.size ≤ v → g'.col 3 v = 0) (hg : ∀ c v, c ≠ 3 → g'.col c v = g.col c v) (hm : m' GFUEL = m GFUEL) (gl : g'.lcol = g.lcol := by rfl) : Cols C g' m' I (setT f fs) where
  zero c v hv := by
    by_cases q : c = 3
    · subst q; exact hz v hv
    · rw [hg c v q]; exact h.zero c v hv
  wcc v r v0 a c := by rw [hg 1 v (by decide)]; show _ = optW I.V (NM.assoc v (f fs.c.t).wcc); rw [h1]; exact h.wcc v r v0 a c
  w v r v0 a c := by rw [hg 2 v (by decide)]; show _ = optW I.V (NM.assoc v (f fs.c.t).w); rw [h2]; exact h.w v r v0 a c
  red v a := by rw [hg 4 v (by decide)]; show _ = optW I.V (NM.assoc v (f fs.c.t).red); rw [h3]; exact h.red v a
  unf v a := by rw [hg 0 v (by decide)]; show _ = optW I.V (NM.assoc v (f fs.c.t).unf); rw [h4]; exact h.unf v a
  rwcc := by show ∀ p ∈ (f fs.c.t).wcc, _; rw [h1]; exact h.rwcc
  rw := by show ∀ p ∈ (f fs.c.t).w, _; rw [h2]; exact h.rw
  rred := by show ∀ p ∈ (f fs.c.t).red, _; rw [h3]; exact h.rred
  runf := by show ∀ p ∈ (f fs.c.t).unf, _; rw [h4]; exact h.runf
  fixC k r := by show NM.assoc k (f fs.c.t).wcc = _ → _; rw [h1]; exact fun q => (h.fixC k r q).imp id fun e => (by show NM.assoc r (f fs.c.t).wcc = _; rw [h1]; exact e)
  fixW k r := by show NM.assoc k (f fs.c.t).w = _ → _; rw [h2]; exact fun q => (h.fixW k r q).imp id fun e => (by show NM.assoc r (f fs.c.t).w = _; rw [h2]; exact e)
  dom v n f' a := by rw [hg 1 v (by decide)]; show _ = optW I.V (NM.assoc _ (f fs.c.t).dom); rw [h5]; exact h.dom v n f' a
  rdom := by show ∀ p ∈ (f fs.c.t).dom, _; rw [h5]; exact h.rdom
  ldom n f' := by rw [gl]; show _ = optW I.V (NM.assoc _ (f fs.c.t).dom); rw [h5]; exact h.ldom n f'
  rlam := by show ∀ p ∈ (f fs.c.t).dom, _; rw [h5]; exact h.rlam
  burn := by show ld64 C m' GFUEL = some (burnW (f fs.c.t).burn); rw [h6, ← h.burn, ld64, ld64, hm]
  burnLt := by show ∀ k, (f fs.c.t).burn = some k → _; rw [h6]; exact h.burnLt

/-- **`VTY(v) = t`.** -/
theorem EPre.putVty (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {v t : Nat} {r : VRec} {k : TKey}
    (hv : VOK fs v) (hr : fs.vals[v]? = some r) (hk : OwnKey v r k) (ht : VOK fs t) :
    ∃ m', st32 C s.mem (I.V v <<< (4 : Nat) + 8) (I.V t) = some m' ∧
      EStep (lvlSvc hctx hD hX slot S) (T ch) nn ty b s.mem s.ffi I fs (ty.put 3 v (I.V t)) { s with mem := m' } I (setT (addTy k t) fs) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S', F, hMa⟩ := hp.evm.mach
  obtain ⟨m', u1, -, u3⟩ := hMa.putCol (c := 3) (by decide) hv.1 hv.2 (h.vlt ht)
  obtain ⟨-, a2, a3, a4⟩ := hMa.st.aux hv.1 hv.2
  have hn := colA_nat (i := I.V v) (by omega) 3
  have r3 := align8_toNat (colA 3 (I.V v))
  have eF : GFUEL.toNat = 68719477800 := rfl
  have hne : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => u3 a fun q => ha (by rw [q]; unfold MemoA; omega)
  have hfu : m' GFUEL = s.mem GFUEL := u3 _ (ne_of_toNat (by omega))
  have oth : ∀ c u, c ≠ 3 → (ty.put 3 v (I.V t)).col c u = ty.col c u := fun c u q => ite_eq_right fun e => q e.1
  have hrep := (hT.get h.tab).putV (m' := m') hD h.wf hv hr hk ht fun q hq => hne q hq.sep.2.2.2.1
  refine ⟨m', u1, (h.tyw (ty' := ty.put 3 v (I.V t)) (s' := { s with mem := m' }) hV (addTy k t) (SameF.refl _) (fun S F cells q => ?_) (fun a a1 _ => hne a a1) ⟨rfl, rfl⟩ rfl rfl rfl
    (h.cols.tyw (g' := ty.put 3 v (I.V t)) (f := addTy k t) rfl rfl rfl rfl rfl rfl hrep.vz oth hfu) (hT.put (g' := ty.put 3 v (I.V t)) h.tab (SameF.refl _) ⟨?_, rfl, rfl, oth, fun a a1 _ => hne a a1, rfl, rfl⟩ hrep)).2⟩
  · obtain ⟨m2, f1, f2, -⟩ := q.putCol (c := 3) (by decide) hv.1 hv.2 (h.vlt ht)
    obtain rfl := Option.some.inj (f1.symm.trans u1)
    exact f2
  · exact (NM.L2.setT_spec h.wf h.cok (addTy k t)).1

theorem Mach.other {m m' : W → W} {cells : Array FCell} {S : ValSt} {F : FrSt} (h : Mach C m I S F cells nn fs ty) (hm : ∀ a, (AreaS a ∨ AreaFC a) → m' a = m a) : Mach C m' I S F cells nn fs ty :=
  h.own_same hm

/-- A step that writes only words of these tables outside the rows. -/
theorem EPre.tyo {ch' : W} (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {s' : St σ} (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ a, ¬ TyOwn a → s'.mem a = s.mem a) (f : Tabs → Tabs) (h1 : (f fs.c.t).wcc = fs.c.t.wcc) (h2 : (f fs.c.t).w = fs.c.t.w)
    (h3 : (f fs.c.t).red = fs.c.t.red) (h4 : (f fs.c.t).unf = fs.c.t.unf) (h5 : (f fs.c.t).dom = fs.c.t.dom) (h6 : (f fs.c.t).burn = fs.c.t.burn)
    (hR : TyRep C ch' ty s'.mem I (setT f fs))
    (h7 : ({ f fs.c.t with tyio := [], guard := [] } : Tabs) = { fs.c.t with tyio := [], guard := [] } := by rfl) : EStep (lvlSvc hctx hD hX slot S) (T ch') nn ty b s.mem s.ffi I fs ty s' I (setT f fs) :=
  (h.tyw hV f hφ (fun _ _ _ q => q.other fun a ha => hm a fun c => c.sep.1 (by rcases ha with ha | ha <;> simp [ha])) (fun a _ a2 => hm a a2) ⟨rfl, rfl⟩ h1 h2 h5
    (h.cols.tyw h1 h2 h3 h4 h5 h6 hR.vz (fun _ _ _ => rfl) (hm _ fun c => c.out.2.2 rfl))
    (hT.put h.tab hφ ⟨(NM.L2.setT_spec h.wf h.cok f (fun _ _ q => by rw [h1]; exact q) (fun _ _ q => by rw [h2]; exact q) fun p hp => .inl (h5 ▸ hp)).1, rfl, rfl,
      fun _ _ _ => rfl, fun a _ a2 => hm a a2, rfl, h7⟩ hR)).2

theorem tyKey_ne (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {n f : Nat} (hn : n < fs.nodes.size) (hf : f < fs.frames.size) : tyKey I n f ≠ 0 := fun e => by
  have q := h.idr
  have e := congrArg BitVec.toNat e
  rw [tyKey, pair_toNat (q.F_lt f hf) (q.N_lt n hn)] at e
  exact q.N_ne n hn (BitVec.eq_of_toNat_eq (by rw [show (0 : W).toNat = 0 from rfl] at e ⊢; omega))

/-- **The type of a node is looked up.** -/
theorem tyi_get_wp (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {n f : Nat} (hn : KNode fs n) (hf : f < fs.frames.size) :
    wp (Nm.l_tab_get C 68719483904 (tyKey I n f)) (fun x s' => x = optW I.V (NM.assoc (.node n f) fs.c.t.tyio) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  have hR := hT.get h.tab
  obtain ⟨F, f1, f2, f3⟩ := hR.tyi
  have hnl : ∀ {n}, KNode fs n → n < fs.nodes.size := fun ⟨e, he, _⟩ => NM.L2.lt_of_get he
  refine (T64.tab_get_wp (d := nTYI.d) (layTYI hD) f1 (tyKey_ne h (hnl hn) hf)).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨rfl, e1, e2⟩
  refine ⟨?_, e1, e2⟩
  cases a : NM.assoc (TKey.node n f) fs.c.t.tyio with
  | some t => exact f3 n f t hn a
  | none =>
    refine Decidable.byContradiction fun q => ?_
    obtain ⟨n', f', t, b1, b2, b3⟩ := f2 _ q
    have hI := h.idr
    obtain ⟨e1, e2⟩ := pair_inj (hI.F_lt _ hf) (hI.N_lt _ (hnl hn)) (hI.F_lt _ (hR.kok _ (assoc_inT b2)).2.2.1) (hI.N_lt _ (hnl b1)) b3
    obtain rfl := hI.N_inj _ _ (hnl hn) (hnl b1) e2
    obtain rfl := hI.F_inj _ _ hf (hR.kok _ (assoc_inT b2)).2.2.1 e1
    rw [a] at b2; cases b2

/-- **The type of a node is stored.** -/
theorem tyi_put_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {n f t : Nat} (hn : KNode fs n) (hf : f < fs.frames.size)
    (ht : VOK fs t) : wp (Nm.l_tab_put C 68719483904 (tyKey I n f) (I.V t)) (fun _ s' =>
      EStep (lvlSvc hctx hD hX slot S) (T ch) nn ty b s.mem s.ffi I fs ty s' I (setT (addTy (.node n f) t) fs)) X s := by
  have hR := hT.get h.tab
  obtain ⟨F, f1, f2, f3⟩ := hR.tyi
  have hnl : n < fs.nodes.size := by obtain ⟨e, he, _⟩ := hn; exact NM.L2.lt_of_get he
  have hd : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  refine (T64.tab_put_wp (d := nTYI.d) hX (layTYI hD) f1 (tyKey_ne h hnl hf) hd).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨e1, e2, e3⟩
  exact h.tyo hV hT e1 (fun a ha => e3 a fun c => ha (.inl c)) (addTy (.node n f) t) rfl rfl rfl rfl rfl rfl
    (hR.putN hD h.wf h.idr hn hf ht (h.vlt ht) f2 f3 e2 fun q hq => e3 q hq)

theorem guKey_ne (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {v i : Nat} (hv : VOK fs v) (hi : i + 1 < 2 ^ 32) : guKey I v i ≠ 0 := fun e => by
  have e := congrArg BitVec.toNat e
  rw [guKey, pair_toNat (h.vlt hv) (by rw [nw_toNat hi]; exact hi), nw_toNat hi, show (0 : W).toNat = 0 from rfl] at e
  omega

/-- **The memo of the guard is read.** -/
theorem gua_get_wp (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {v i : Nat} (hv : VOK fs v) (hi : i + 1 < 2 ^ 32) :
    wp (Nm.l_tab_get C 68719481600 (guKey I v i)) (fun x s' => (x = 0 ↔ (v, i) ∉ fs.c.t.guard) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  have hR := hT.get h.tab
  obtain ⟨F, f1, f2, f3⟩ := hR.gua
  refine (T64.tab_get_wp (d := nGUARD.d) (layGUA hD) f1 (guKey_ne h hv hi)).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨rfl, e1, e2⟩
  refine ⟨⟨fun q c => f3 _ c q, fun c => Decidable.byContradiction fun q => ?_⟩, e1, e2⟩
  obtain ⟨⟨v', i'⟩, a, a2⟩ := f2 _ q
  obtain ⟨g1, g2⟩ := hR.gok _ a
  obtain ⟨e1, e2⟩ := pair_inj (h.vlt hv) (by rw [nw_toNat hi]; exact hi) (h.vlt g1) (by rw [nw_toNat g2]; exact g2) a2
  obtain rfl := h.V_inj hv g1 e1
  have e3 : i + 1 = i' + 1 := nw_inj hi g2 e2
  obtain rfl : i = i' := by omega
  exact c a

/-- **A guard that has run is stored.** -/
theorem gua_put_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) {v i : Nat} (hv : VOK fs v) (hi : i + 1 < 2 ^ 32)
    {w : W} (hw : lo32 w ≠ 0) : wp (Nm.l_tab_put C 68719481600 (guKey I v i) w) (fun _ s' =>
      EStep (lvlSvc hctx hD hX slot S) (T ch) nn ty b s.mem s.ffi I fs ty s' I (setT (addGu v i) fs)) X s := by
  have hR := hT.get h.tab
  obtain ⟨F, f1, f2, f3⟩ := hR.gua
  have hd : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  refine (T64.tab_put_wp (d := nGUARD.d) hX (layGUA hD) f1 (guKey_ne h hv hi) hd).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨e1, e2, e3⟩
  exact h.tyo hV hT e1 (fun a ha => e3 a fun c => ha (.inr (.inl c))) (addGu v i) rfl rfl rfl rfl rfl rfl (hR.putG hD hv hi hw f2 f3 e2 fun q hq => e3 q hq)

theorem gchp_dom {C : Ctx} (hD : DomL C) : C.dom GCHP = true := hD.reg.glob _ (by decide) (by decide) (by decide)

/-- **The grade is read.** -/
theorem EPre.chp (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) : ld64 C s.mem 68719477808 = some ch := (hT.get h.tab).chp

/-- **The grade is changed.** -/
theorem EPre.grade (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : TyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T ch) nn ty b s I fs) (ch' : W) :
    st64 C s.mem 68719477808 ch' = some (upd1 s.mem GCHP ch') ∧
      EStep (lvlSvc hctx hD hX slot S) (T ch') nn ty b s.mem s.ffi I fs ty { s with mem := upd1 s.mem GCHP ch' } I fs := by
  have hd : C.dom GCHP = true := gchp_dom hD
  refine ⟨(st64_upd1 C s.mem GCHP ch').trans (ite_eq_left hd), ?_⟩
  have hm : ∀ q, q ≠ GCHP → upd1 s.mem GCHP ch' q = s.mem q := fun q hq => upd1_ne _ _ hq
  exact h.tyo (s' := { s with mem := upd1 s.mem GCHP ch' }) hV hT (SameF.refl _) (fun a ha => hm a fun c => ha (.inr (.inr c))) id rfl rfl rfl rfl rfl rfl
    ((hT.get h.tab).flip hD hm (by rw [ld64, ite_eq_left hd]; show some (upd1 s.mem GCHP ch' GCHP) = _; rw [upd1_self]))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.putVty
#print axioms ConPanqueque.Lift.Stores.tyi_put_wp
#print axioms ConPanqueque.Lift.Stores.gua_put_wp
#print axioms ConPanqueque.Lift.Stores.EPre.grade
#print axioms ConPanqueque.Lift.Stores.fr_for_eng
