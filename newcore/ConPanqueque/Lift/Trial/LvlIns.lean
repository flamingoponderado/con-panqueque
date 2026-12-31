import ConPanqueque.Lift.Trial.LvlStart
import ConPanqueque.Lift.Trial.LvlNames

/-!
# Trial: `inst_mk`

**`inst_mk_wp`**: the instance of a name list at a level list: its id if it is stored, a new row if it is not.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-! ### In the model -/

def pushIn (a : Atoms) (I : NM.Inst) : Atoms := { a with nin := a.nin + 1, inst := fun j => if j = a.nin then I else a.inst j }

theorem pushIn_ext (a : Atoms) (I : NM.Inst) : a.Ext (pushIn a I) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, fun _j hj => ite_eq_right (Nat.ne_of_lt hj), rfl, fun _ _ h => ⟨h, rfl⟩⟩

/-- The id of an instance. -/
def putInst (a : Atoms) (I : NM.Inst) : Nat × Atoms :=
  match (List.range a.nin).find? fun j => decide (a.inst j = I) with
  | some j => (j, a)
  | none => (a.nin, pushIn a I)

theorem putInst_stored {a : Atoms} (h : ∀ i j, i < a.nin → j < a.nin → a.inst i = a.inst j → i = j) {j : Nat} (hj : j < a.nin) {I : NM.Inst}
    (hI : a.inst j = I) : putInst a I = (j, a) := by
  unfold putInst
  split
  · rename_i i hf
    rw [h i j (List.mem_range.mp (List.mem_of_find?_eq_some hf)) hj ((of_decide_eq_true (List.find?_some hf :)).trans hI.symm)]
  · rename_i hf
    have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simp [hI] at this

theorem putInst_new {a : Atoms} {I : NM.Inst} (h : ∀ j, j < a.nin → a.inst j ≠ I) : putInst a I = (a.nin, pushIn a I) := by
  unfold putInst
  split
  · rename_i i hf
    exact absurd (of_decide_eq_true (List.find?_some hf :)) (h i (List.mem_range.mp (List.mem_of_find?_eq_some hf)))
  · rfl

/-- The instance of the parameters `ps` at the list `u`; none for no parameter. -/
def addInst (a : Atoms) (ps : List Name) (u : Nat) : Nat × Atoms := if ps = [] then (0, a) else putInst a ⟨ps, a.lvls u⟩

/-- `addInst` meets the contract of the flat machine's instance service (`NM.L2.InstOps.OK.instMk`). -/
theorem addInst_ok {a a' : Atoms} {ps : List Name} {u i : Nat} (h0 : 0 < a.nin) (h1 : a.inst 0 = NM.Inst.id) (h : addInst a ps u = (i, a')) :
    a.Ext a' ∧ i < a'.nin ∧ a'.inst i = NM.Inst.mk' ps (a.lvls u) ∧ (a.Inj → a'.Inj) := by
  unfold addInst at h
  split at h
  · rename_i e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨.refl _, h0, by rw [e]; exact h1, id⟩
  · rename_i e
    have hm : NM.Inst.mk' ps (a.lvls u) = ⟨ps, a.lvls u⟩ := by
      cases ps with
      | nil => exact absurd rfl e
      | cons p ps => rfl
    rw [hm]
    unfold putInst at h
    split at h
    · rename_i j hf
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨.refl _, List.mem_range.mp (List.mem_of_find?_eq_some hf), of_decide_eq_true (List.find?_some hf :), id⟩
    · rename_i hf
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨pushIn_ext a _, Nat.lt_succ_self _, ite_eq_left rfl, fun hI => ⟨hI.lvl, hI.lvls, fun x y hx hy e => ?_, hI.name, hI.lit⟩⟩
      have hno : ∀ j, j < a.nin → a.inst j ≠ ⟨ps, a.lvls u⟩ := fun j hj q => by
        have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
        simp [q] at this
      have hx : x < a.nin + 1 := hx
      have hy : y < a.nin + 1 := hy
      dsimp only [pushIn] at e
      split at e <;> split at e
      · omega
      · exact absurd e.symm (hno y (by omega))
      · exact absurd e (hno x (by omega))
      · exact hI.inst x y (by omega) (by omega) e

/-! ### Lists read back -/

theorem map_name_inj {f : Nat → Name} (hf : ∀ i j, f i = f j → i = j) : ∀ {l l' : List Nat}, l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | x :: l, y :: l', e => by
    rw [List.map_cons, List.map_cons] at e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [hf x y e1, map_name_inj hf e2]

/-- Only the lists' own words matter to the lists. -/
theorem Lists.mem {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} {r : Nat → LsK} {P : Nat} (h : Lists C m a r P) (h26 : a.nls < 2 ^ 26)
    (e : ∀ q, LlOwn q → m' q = m q) : Lists C m' a r P := by
  have hc := h.cap
  refine { h with
    cnt := (e _ (.inl rfl)).trans h.cnt
    fil := (e _ (.inr (.inl rfl))).trans h.fil
    rows := fun j hj => (h.rows j hj).frame (by omega) (h.room j hj) hc.2 rfl fun b b1 b2 => ld32_congr b1 (e _ (.inr (.inr (.inl (by rw [align8_toNat]; omega)))))
    tab := by
      obtain ⟨ib, b, nb, bits, slots, hR, k⟩ := h.tab
      exact ⟨ib, b, nb, bits, slots, hR.frame (layLL hD) fun q hq => e q (.inr (.inr (.inr hq))), k⟩ }

/-! ### The instances are told by their rows -/

theorem Insts.same {C : Ctx} {m : W → W} {a : Atoms} {r : Nat → LsK} {P : Nat} (hl : Lists C m a r P) (hv : LvRep C m a) (hi : Insts C m a r)
    {f : W → W} (h3 : ∀ i, 0 < i → i < a.nin → ∃ p u, InRow C m i p u ∧ p < a.nls ∧ u < a.nls ∧ f (pair (nw p) (nw u)) = nw i) (h26 : a.nls < 2 ^ 26)
    {i p u : Nat} (h0 : i < a.nin) (hp : p < a.nls) (hu : u < a.nls) (hp0 : 0 < p) (hnm : (r p).nm = true)
    (e : a.inst i = ⟨(r p).l.map a.name, a.lvls u⟩) : f (pair (nw p) (nw u)) = nw i ∧ 0 < i := by
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rw [hi.id] at e
    have := congrArg NM.Inst.ps e
    have : (r p).l.map a.name = [] := this.symm
    exact absurd (List.map_eq_nil_iff.mp this) (hl.ne p hp0 hp)
  · obtain ⟨p', u', g1, g2, g3, g4, g5, g6, g7⟩ := hi.rows i i0 h0
    obtain ⟨p2, u2, ⟨w1, w2⟩, w3, w4, w5⟩ := h3 i i0 h0
    obtain rfl := nw_inj (by omega) (by omega) (Option.some.inj (g1.symm.trans w1))
    obtain rfl := nw_inj (by omega) (by omega) (Option.some.inj (g2.symm.trans w2))
    rw [g7] at e
    obtain rfl := hl.dis _ _ g3 hp (g5.trans hnm.symm) (map_name_inj hv.name (congrArg NM.Inst.ps e))
    obtain rfl := hl.inj _ _ g4 hu (congrArg NM.Inst.us e)
    exact ⟨w5, i0⟩

/-! ### `inst_mk` -/

/-- What `inst_mk` may write. -/
def IcOwn (q : W) : Prop := q.toNat = 68719476776 ∨ IOwn q

theorem IcOwn.num {q : W} (h : IcOwn q) : ¬ LlOwn q ∧ ¬ LvOwn q ∧ ¬ T64.Own nLINST.d nLINST.p 26 q ∧ ¬ T64.Own nLSINST.d nLSINST.p 26 q := by
  rcases h with h | h
  · have e1 : nLV.d.toNat = 68719480832 := rfl
    have e2 : nLV.p.toNat = 153545080832 := rfl
    have e5 : nLINST.d.toNat = 68719481024 := rfl
    have e6 : nLINST.p.toNat = 167503724544 := rfl
    have e7 : nLSINST.d.toNat = 68719481088 := rfl
    have e8 : nLSINST.p.toNat = 169651208192 := rfl
    refine ⟨fun c => ?_, ?_, ?_, ?_⟩
    · rcases c with c | c | c | c
      · omega
      · omega
      · omega
      · have := LLt c; omega
    all_goals (try unfold LvOwn); unfold T64.Own; omega
  · exact ⟨h.nll, h.sep⟩

theorem inst_mk_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) {s : St σ} {a : Atoms}
    (h : Reps C s.mem a) (hf : DropOk s.ffi relName) {p u : Nat} {ps : List Name} (hp : NmL C s.mem a p ps) (hu1 : u < a.nls) :
    wp (Nm.l_inst_mk C (nw p) (nw u)) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ i a', addInst a ps u = (i, a') ∧ w = nw i ∧ Reps C s'.mem a' ∧
      ∀ q, ¬ IcOwn q → s'.mem q = s.mem q) X s := by
  obtain ⟨r, P, hP, h26, L1, L2⟩ := h.ls
  have hc1 := L1.cap; have hc2 := L2.cap
  unfold Nm.l_inst_mk
  show wp (Nm.s_inst_mk C _ _).1 _ _ _
  dsimp only [Nm.s_inst_mk]
  obtain ⟨hp1, hp⟩ := hp
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl : p = 0 := nw_inj (by omega) (by decide) q
    obtain rfl : ps = [] := by
      rcases hp with h | h
      · exact h.2
      · exact absurd h.1 (by decide)
    exact wp_pure ⟨.refl _, 0, a, rfl, rfl, h, fun _ _ => rfl⟩
  have p0 : 0 < p := Nat.pos_of_ne_zero fun e => q (by rw [e]; rfl)
  clear q
  obtain ⟨hnm, rfl⟩ : (r p).nm = true ∧ ps = (r p).l.map a.name := by
    rcases hp with h | ⟨-, k, g1, g2, g3, -, g4⟩
    · omega
    · have := g1.uniq (L1.rows p hp1) (by omega) g2 (Nat.le_trans (L1.room p hp1) hc1.2)
      rw [← this]; exact ⟨g3, g4⟩
  have hne : (r p).l.map a.name ≠ [] := fun e => L1.ne p p0 hp1 (List.map_eq_nil_iff.mp e)
  have hadd : addInst a ((r p).l.map a.name) u = putInst a ⟨(r p).l.map a.name, a.lvls u⟩ := ite_eq_right hne
  rw [hadd]
  obtain ⟨f, m1, m2, m3⟩ := h.mi
  have nwl : ∀ {i}, i < 2 ^ 32 → (nw i).toNat < 2 ^ 32 := fun {i} hi => by rw [nw_toNat hi]; exact hi
  have k0 : pair (nw p) (nw u) ≠ 0 := fun q => by
    have := congrArg BitVec.toNat q
    rw [pair_toNat (nwl (by omega)) (nwl (by omega)), nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  refine wp_retS ?_
  refine wp_call ((T64.tab_get_wp (s := s.dec) (layIN hD) m1 k0).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w ⟨m0, k1, f0⟩ ⟨rfl, e1, e2⟩
  obtain rfl : m0 = s.mem := e1
  obtain rfl : f0 = s.ffi := e2
  have uniq : ∀ i, i < a.nin → a.inst i = ⟨(r p).l.map a.name, a.lvls u⟩ → f (pair (nw p) (nw u)) = nw i ∧ 0 < i := fun i hi e =>
    L2.same L1 h.lv m3 h26 hi hp1 hu1 p0 hnm e
  refine wp_ite (fun hw => ?_) fun hw => wp_pure ?_
  case refine_2 =>
    obtain ⟨i, p', u', i0, i1, ⟨g1, g2⟩, g4, g5, g6, g7⟩ := m2 _ hw
    obtain ⟨q1, q2⟩ := pair_inj (nwl (by omega)) (nwl (by omega)) (nwl (by omega)) (nwl (by omega)) g6
    obtain rfl := nw_inj (by omega) (by omega) q1
    obtain rfl := nw_inj (by omega) (by omega) q2
    obtain ⟨p2, u2, w1, w2, w3, w4, w5, w6, w7⟩ := L2.rows i i0 i1
    obtain rfl := nw_inj (by omega) (by omega) (Option.some.inj (w1.symm.trans g1))
    obtain rfl := nw_inj (by omega) (by omega) (Option.some.inj (w2.symm.trans g2))
    refine ⟨.refl _, i, a, ?_, g7, h, fun _ _ => rfl⟩
    unfold putInst
    split
    · rename_i j hj
      have hj1 := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      have := (uniq j hj1 (of_decide_eq_true (List.find?_some hj :))).1
      rw [nw_inj (by omega) (by omega) (g7.symm.trans this)]
    · rename_i hj
      have := List.find?_eq_none.mp hj i (List.mem_range.mpr i1)
      simp [w7] at this
  have hnew : ∀ i, i < a.nin → a.inst i ≠ ⟨(r p).l.map a.name, a.lvls u⟩ := fun i hi e => by
    obtain ⟨q1, q2⟩ := uniq i hi e
    have hw : f (pair (nw p) (nw u)) = 0 := hw
    rw [hw] at q1
    exact absurd (nw_inj (a := 0) (by decide) (by omega) q1) (by omega)
  refine wp_ev (a := bitN (r u).nm) (by exact ((L1.rows u hu1).bytes (by omega)).2) (wp_ite (fun q => ?_) fun _ => wp_throw (hX1 _))
  have hnu : (r u).nm = false := by
    cases c : (r u).nm with
    | false => rfl
    | true => rw [c] at q; exact absurd (show (1 : W) = 0 from q) (by decide)
  clear q
  have G : (68719476776 : W).toNat = 68719476776 := rfl
  have cG : C.dom 68719476776 = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw a.nin) (by show ld64 C s.mem 68719476776 = _; rw [ld64, ite_eq_left cG, L2.cnt]) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hi27 : a.nin < 2 ^ 27 := by
    have q : ¬ (134217728 : W).toNat ≤ (nw a.nin).toNat := q
    rw [nw_toNat (by omega), show (134217728 : W).toNat = 134217728 from rfl] at q; omega
  clear q
  obtain ⟨q0, q4⟩ := INA_toNat hi27
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have dA : ∀ q : W, 93415538688 ≤ q.toNat → q.toNat < 94489280512 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hD.lv _ (by omega) (by omega) (by omega)
  obtain ⟨n1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s.mem) (a := INA a.nin) (nw p) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := n1) (a := INA a.nin + 4) (nw u) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n3, z1, z2, z3, z4⟩ := st64_frame (C := C) (m := n2) (a := 68719476776) (nw a.nin + 1) cG
  refine wp_upd (m := n1) (by exact u1) (wp_upd (m := n2) (by exact v1) (wp_upd (m := n3) (by exact z1) (wp_popS (wp_seqS ?_))))
  have a0 := hal (INA a.nin); have a4 := hal (INA a.nin + 4)
  have o64 : ∀ q : W, q.toNat ≠ 68719476776 → ¬ (93415538688 ≤ q.toNat ∧ q.toNat < 94489280512) → n3 q = s.mem q := fun q q1 q2 => by
    rw [z4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega)), u4 q (ne_of_toNat (by omega))]
  have o32 : ∀ i, i < a.nin → ∀ p u, InRow C s.mem i p u → InRow C n3 i p u := fun i hi p u hr => by
    obtain ⟨b0, b4⟩ := INA_toNat (i := i) (by omega)
    refine ⟨?_, ?_⟩
    · rw [z3 _ (by omega) (ne_of_toNat (by rw [hal]; omega)), v3 _ (by omega) (ne_of_toNat (by omega)), u3 _ (by omega) (ne_of_toNat (by omega))]; exact hr.1
    · rw [z3 _ (by omega) (ne_of_toNat (by rw [hal]; omega)), v3 _ (by omega) (ne_of_toNat (by omega)), u3 _ (by omega) (ne_of_toNat (by omega))]; exact hr.2
  have lo : ∀ k, k < 2 ^ 32 → lo32 (nw k) = nw k := fun k hk => lo32_small (nwl hk)
  have onew : InRow C n3 a.nin p u := by
    refine ⟨?_, ?_⟩
    · rw [z3 _ (by omega) (ne_of_toNat (by rw [hal]; omega)), v3 _ (by omega) (ne_of_toNat (by omega)), u2, lo _ (by omega)]
    · rw [z3 _ (by omega) (ne_of_toNat (by rw [hal]; omega)), v2, lo _ (by omega)]
  have tN : ∀ q, T64.Own nINST.d nINST.p 26 q → q.toNat ≠ 68719476776 ∧ ¬ (93415538688 ≤ q.toNat ∧ q.toNat < 94489280512) := fun q hq => by
    have e3 : nINST.d.toNat = 68719480960 := rfl
    have e4 : nINST.p.toNat = 163208757248 := rfl
    unfold T64.Own at hq; omega
  refine wp_call ((T64.tab_put_wp (s := St.dec ⟨n3, k1, s.ffi⟩) hX (layIN hD) (m1.frame (layIN hD) fun q hq => o64 q (tN q hq).1 (tN q hq).2) k0 hf).imp ?_
    fun _ _ _ x => wp_throw x)
  rintro _ s4 ⟨y1, y2, y3⟩
  have y3 : ∀ q, ¬ T64.Own nINST.d nINST.p 26 q → s4.mem q = n3 q := y3
  rw [lo _ (by omega)] at y2
  have hx := pushIn_ext a ⟨(r p).l.map a.name, a.lvls u⟩
  have fr : ∀ q, ¬ IcOwn q → s4.mem q = s.mem q := fun q hq => by
    simp only [IcOwn, IOwn, not_or] at hq
    rw [y3 q hq.2.2, o64 q hq.1 hq.2.1]
  have rw4 : ∀ i, i < 2 ^ 27 → ∀ p u, InRow C n3 i p u → InRow C s4.mem i p u := fun i hi p u hr => by
    obtain ⟨b0, b4⟩ := INA_toNat hi
    have k : ∀ b : W, b.toNat % 4 = 0 → 93415538688 ≤ b.toNat → b.toNat < 94489280512 → ld32 C s4.mem b = ld32 C n3 b := fun b b1 b2 b3 =>
      ld32_congr b1 (y3 _ fun c => (tN _ c).2 (by rw [hal]; omega))
    exact ⟨(k _ (by omega) (by omega) (by omega)).trans hr.1, (k _ (by omega) (by omega) (by omega)).trans hr.2⟩
  have L5 := L1.mem hD h26 fun q c => fr q fun d => d.num.1 c
  have v5 := h.lv.frame hD fun q c => fr q fun d => d.num.2.1 c
  refine wp_pure (wp_pure ⟨y1, a.nin, _, putInst_new hnew, rfl, ⟨?_, ⟨r, P, hP, h26, ?_, ?_⟩, h.ml.frame hD hx fun q c => fr q fun d => d.num.2.2.1 c,
    h.mls.frame hD hx fun q c => fr q fun d => d.num.2.2.2 c, _, y2, fun k hk => ?_, fun i i0 hi => ?_⟩, fr⟩)
  · obtain ⟨r, f, r0, h1, h2⟩ := v5.ex
    exact ⟨v5.cnt, v5.pos, v5.cap, v5.zero, v5.name, r, f, r0, fun j hj => ⟨(h1 j hj).w0, (h1 j hj).w4, (h1 j hj).w8, (h1 j hj).f4, (h1 j hj).fp, (h1 j hj).fz⟩, h2⟩
  · exact ⟨L5.cnt, L5.fil, L5.pos, L5.cap, L5.r0, fun j hj => ⟨(L5.rows j hj).w0, (L5.rows j hj).w4, (L5.rows j hj).w8, (L5.rows j hj).el⟩,
      L5.den, L5.room, L5.ne, L5.dis, L5.inj, L5.tab⟩
  · refine ⟨?_, Nat.succ_pos _, hi27, (hx.inst 0 L2.pos).trans L2.id, fun i i0 hi => ?_⟩
    · rw [y3 _ fun c => (tN _ c).1 rfl, z2]; exact nw_succ (by omega)
    · have hi : i < a.nin + 1 := hi
      by_cases e : i = a.nin
      · subst e
        obtain ⟨w1, w2⟩ := rw4 _ hi27 _ _ onew
        exact ⟨p, u, w1, w2, hp1, hu1, hnm, hnu, ite_eq_left rfl⟩
      · obtain ⟨p', u', g1, g2, g3, g4, g5, g6, g7⟩ := L2.rows i i0 (by omega)
        obtain ⟨w1, w2⟩ := rw4 i (by omega) _ _ (o32 i (by omega) p' u' ⟨g1, g2⟩)
        exact ⟨p', u', w1, w2, g3, g4, g5, g6, (hx.inst i (by omega)).trans g7⟩
  · unfold T64.fset at hk ⊢
    split at hk
    · rename_i e
      rw [ite_eq_left e]
      exact ⟨a.nin, p, u, L2.pos, Nat.lt_succ_self _, rw4 _ hi27 _ _ onew, hp1, hu1, e, rfl⟩
    · rename_i e
      rw [ite_eq_right e]
      obtain ⟨i, p', u', g1, g2, g3, g4⟩ := m2 k hk
      exact ⟨i, p', u', g1, Nat.lt_succ_of_lt g2, rw4 i (by omega) _ _ (o32 i g2 _ _ g3), g4⟩
  · have hi : i < a.nin + 1 := hi
    unfold T64.fset
    by_cases e : i = a.nin
    · subst e
      exact ⟨p, u, rw4 _ hi27 _ _ onew, hp1, hu1, ite_eq_left rfl⟩
    · obtain ⟨p', u', g3, g4, g5, g6⟩ := m3 i i0 (by omega)
      refine ⟨p', u', rw4 i (by omega) _ _ (o32 i (by omega) _ _ g3), g4, g5, ?_⟩
      rw [ite_eq_right, g6]
      intro q
      have hw : f (pair (nw p) (nw u)) = 0 := hw
      rw [q, hw] at g6
      exact absurd (nw_inj (a := 0) (by decide) (by omega) g6) (by omega)

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.inst_mk_wp
#print axioms ConPanqueque.Lift.Lvl.addInst_ok
