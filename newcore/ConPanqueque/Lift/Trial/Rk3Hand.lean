import ConPanqueque.Lift.Trial.Rk3All
import ConPanqueque.Lift.Trial.RkRec

/-!
# Trial: from the first reading to the last phase

At the end of the first reading (`RdI … []`) the nodes and the names are fixed for the rest of the run: `RdI.tb`.  **`RdI.iv3`**: the invariant of the last phase holds.  **`RdI.rw3`**: a saved record can be read again: its names, its expressions and its pairs mean what they meant when it was read first.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open ConLeche.Model (thmC defnC)
open NM (hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN Bnd hintReg Rec2 Snap)

variable {σ : Type}

/-- What a list lookup that comes back has looked up. -/
theorem mapM_each {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases e1 : f a with
    | error e => rw [e1] at h; cases h
    | ok y =>
      rw [e1] at h
      cases e2 : l.mapM f with
      | error e => rw [show (do let r ← Except.ok y; let rs ← l.mapM f; pure (r :: rs) : Except ε (List β)) = (do let rs ← l.mapM f; pure (y :: rs)) from rfl, e2] at h; cases h
      | ok zs =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨y, e1⟩
        · exact mapM_each e2 x hx

/-- An index that is found is in the table. -/
theorem idR_lt {α : Type} {t : IdTable α} {N : Nat} {g : Nat → α} (h : Txt.IdR t N g) {i : Nat} {x : α} (hx : t.get? i = some x) : i < N ∧ g i = x := by
  by_cases c : i < N
  · exact ⟨c, Option.some.inj ((h.get? c).symm.trans hx)⟩
  · exfalso
    have hs := h.size
    unfold IdTable.get? at hx
    rw [dite_eq_right (by omega), Std.HashMap.getElem?_of_isEmpty h.sp] at hx; cases hx

theorem name_get {st : StateD} {u : Nat} {n : Name} (h : st.name u = .ok n) : st.names.get? u = some n := by
  unfold StateD.name at h
  cases e : st.names.get? u with
  | none => rw [e] at h; cases h
  | some y => rw [e] at h; exact congrArg some (Except.ok.inj h)

/-- The names of a record's header were found. -/
theorem cvOf_names {st : StateD} {cv : CVRec} {c : ConstantVal} (h : cvOfF st.name st.level st.expr cv = .ok c) : ∀ u ∈ cv.name :: cv.levelParams, ∃ n, st.name u = .ok n := by
  unfold cvOfF at h
  cases e1 : st.name cv.name with
  | error e => rw [e1] at h; cases h
  | ok n =>
    rw [e1] at h
    cases e2 : st.expr cv.type with
    | error e => rw [e2] at h; cases h
    | ok t =>
      rw [e2] at h
      cases e3 : cv.levelParams.mapM st.name with
      | error e => rw [e3] at h; cases h
      | ok ps =>
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨n, e1⟩
        · exact mapM_each e3 u hu

theorem declOf_cv {st : StateD} {d : DeclRec} {D : Declaration} (h : declOf st.lk d = .ok (.inl D)) {cv : CVRec} (hc : cvD d = some cv) : ∃ c, cvOfF st.name st.level st.expr cv = .ok c := by
  have h : declOfF st.name st.level st.expr d = .ok (.inl D) := h
  cases e : cvOfF st.name st.level st.expr cv with
  | ok c => exact ⟨c, rfl⟩
  | error x =>
    exfalso
    cases d with
    | ind => cases hc
    | _ => obtain rfl := Option.some.inj hc; unfold declOfF at h; (try dsimp only at h); rw [e] at h; cases h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat}

/-- What is fixed from now on. -/
def RdC.tb (R : RdC σ C X) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hPr : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : R.cmp.OK) (hz : ∀ (a b : Atoms) (l : Nat), R.cmp.zero (mix a b) l = R.cmp.zero a l)
    (nnm nn : Nat) (N : Nat → W) (ns : Array NEnt) (A : Atoms) : Tb3 σ C X :=
  ⟨R.hctx, R.hA, hE, hPr, R.cmp, hcmp, hz, nnm, nn, N, absN A ns, R.f⟩

variable {hE : ∀ v s, X (nm [69, 114, 114]) v s} {hPr : ∀ s, X (nm [69, 114, 114]) 11 s} {hcmp : R.cmp.OK} {hz : ∀ (a b : Atoms) (l : Nat), R.cmp.zero (mix a b) l = R.cmp.zero a l}

/-- **The invariant of the last phase.** -/
theorem RdI.iv3 (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hp : PinC C s.mem fs.atoms fs.nodes I nn S.nn P.nm) (ho : Ev3 C R.env s.mem) (hx : Ex3 C R.env R.f S.nn s.mem) : Iv3 (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) R.env R.g s :=
  ⟨slot, B, R.Rl, nn, P, R.Lp, ty, R.b, I, fs, R.lz, R.c, Nat.le_refl _, fun _ _ => rfl, h.name, fun _ _ => rfl, hp, ho, hx, h.inv⟩

/-- A term of the stream is a node's. -/
theorem RdI.node (h : RdI R S l st p s slot B P nn ty I fs NE NL) {w : W} {e : Expr} (hd : Den C s.mem fs.atoms B w e) (hf : e.hasFvar = false) : ∃ n, n < nn ∧ I.N n = w ∧ absN fs.atoms fs.nodes n = e := by
  obtain ⟨n, n1, n2⟩ := h.inv.sur w e hd hf
  refine ⟨n, n1, n2, ?_⟩
  have h' := h.inv
  obtain ⟨cnt, ps, k, Q, sl, hn, rfl, hM⟩ := h'.ndm
  obtain ⟨cells, hp, -⟩ := h'.pre.far
  have dn := den_of_rep R.hA hp.evm.nod h'.wf.nodes (B := 2 ^ 31 + cnt) (fun n hn => ⟨by have := h'.hi n hn; have := h'.bB; omega, h'.hi n hn⟩) h'.mono n n1
  rw [n2] at dn
  exact dn.uniq hd

/-- Every row of the names' table has a name. -/
theorem RdI.nmU (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hup : ∀ u w, u < 268435456 → ld32 C R.m0 (nmxA u) = some w → w.toNat < R.n0) (u : Nat) (w : W) (hu : u < 268435456) (hw : ld32 C s.mem (nmxA u) = some w) : w.toNat < S.nn := by
  obtain ⟨A, e, hM⟩ := h.nms.mem
  have n2 := hM.tab.n1
  by_cases c : u < S.N
  · obtain ⟨a1, a2⟩ := hM.rd u c
    rw [Option.some.inj (hw.symm.trans a1), nw64 (by omega)]; omega
  · exact Nat.lt_of_lt_of_le (hup u w hu ((h.hi u (Nat.le_of_not_lt c) hu).symm.trans hw)) h.le

/-- **A saved record can be read again.** -/
theorem RdI.rw3 (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hup : ∀ u w, u < 268435456 → ld32 C R.m0 (nmxA u) = some w → w.toNat < R.n0) {lf x r : Nat} {D : Declaration} (hx : x ≤ 33554416) (hlf : lf ≤ 317827579904) (hr : SvRow C R.Ok s.mem fs.atoms B st lf x r D) :
    ∃ t : RowD, t.D = D ∧ 314606354432 ≤ t.a ∧ t.a % 8 = 0 ∧ t.a + t.l.length + 9 ≤ 317827579904 ∧ s.mem (rkrA r) = nw t.a ∧
      Rw3 (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) s.mem r t.D t.a t.k t.l t.d t.st := by
  obtain ⟨a, k, l0, d, st0, -, ⟨fl, f1, -⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hr
  obtain ⟨g, hg, hgx⟩ := h.ex.ex
  have ex : ∀ (j : Nat) (hj : j < (dcEs d).length), ∃ w e, s.mem (pxA (k + j)) = pairW (dcEs d)[j] w ∧ st0.exprs.get? (dcEs d)[j] = some e ∧ Den C s.mem fs.atoms B w e ∧ (dcEs d)[j] < NE ∧ e.hasFvar = false := fun j hj => by
    obtain ⟨w, e, a1, a2, a3⟩ := h12 j hj
    obtain ⟨b1, b2⟩ := idR_lt hg (h7.exprs _ _ a2)
    obtain ⟨-, -, -, c3⟩ := hgx _ b1
    exact ⟨w, e, a1, a2, a3, b1, b2 ▸ c3⟩
  refine ⟨⟨D, a, k, l0, d, st0⟩, rfl, h2, h3, by show a + l0.length + 9 ≤ _; omega, h1, ⟨fl, f1⟩, h1, by show _ ≤ a; omega, by show a + l0.length + 80 ≤ _; omega, h5, h6, h8, fun cv hc u hu => ?_, h9, h10, by show k + (dcEs d).length ≤ 33554416; omega, fun i hi => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc'⟩ := declOf_cv h8 hc
    obtain ⟨n, hn⟩ := cvOf_names hc' u hu
    have g1 := h7.names _ _ (name_get hn)
    obtain ⟨b1, b2⟩ := idR_lt h.nms.st g1
    obtain ⟨A, e, hM⟩ := h.nms.mem
    have n1 := hM.n1
    refine ⟨by omega, fun w hw => ?_⟩
    obtain ⟨a1, a2⟩ := hM.rd u b1
    exact ⟨S.ix u, a2, Option.some.inj (hw.symm.trans a1), hn.trans (congrArg Except.ok b2.symm)⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨_, _, -, -, -, b1, -⟩ := ex j hj
    have := h.ex.lim; exact Nat.lt_of_lt_of_le b1 this
  · obtain ⟨w, e, a1, a2, a3, -, a5⟩ := ex j hj
    obtain ⟨n, n1, n2, n3⟩ := h.node a3 a5
    exact ⟨n, n1, by rw [a1]; show _ = pairW _ (I.N n); rw [n2], by unfold StateD.expr; rw [a2]; exact congrArg Except.ok n3.symm⟩
  · intro u w hu hw; have := h.nmU hup u w hu hw; obtain ⟨A, e, hM⟩ := h.nms.mem; have := hM.tab.n1; omega
  · exact h.nmU hup
  · refine fun _ _ _ _ => ⟨fun _ => True, .all _ _ _, fun u n w _ hn hu hw => ?_⟩
    obtain ⟨b1, b2⟩ := idR_lt h.nms.st (h7.names _ _ (name_get hn))
    obtain ⟨A, e, hM⟩ := h.nms.mem
    have n1 := hM.tab.n1
    obtain ⟨a1, a2⟩ := hM.rd u b1
    rw [Option.some.inj (hw.symm.trans a1), nw64 (by omega)]; exact b2.symm
  · intro i hi e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨w, e', -, a2, -, -, a5⟩ := ex j hj
    have he' : st0.expr (dcEs d)[j] = .ok e' := by unfold StateD.expr; rw [a2]; rfl
    rw [← Except.ok.inj (he'.symm.trans he)]; exact a5

/-- **The rows of the last phase**: the built-in ones (`hB`), then con-leche's declarations in the order of the input. -/
theorem RdI.rows (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hup : ∀ u w, u < 268435456 → ld32 C R.m0 (nmxA u) = some w → w.toNat < R.n0) (hb : s.mem 68719478448 = nw R.nb)
    (hB : ∀ r, r < R.nb → ∃ t : RowD, (t.a + t.l.length + 9 ≤ 313532612608 ∨ (314606354432 ≤ t.a ∧ t.a % 8 = 0 ∧ t.a + t.l.length + 9 ≤ 317827579904)) ∧ s.mem (rkrA r) = nw t.a ∧
      Rw3 (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) s.mem r t.D t.a t.k t.l t.d t.st) :
    ∃ (T : Nat → RowD) (Dx : List Declaration), RowsI (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) T R.nb (R.nb + st.decls.size) 314606354432 Dx s.mem ∧ ∀ j (hj : j < st.decls.size), (T (R.nb + j)).D = st.decls[j] := by
  have hv := h.z.sv
  obtain ⟨lf, x, -, -, -, e4, -, e6, e7⟩ := hv.ex
  have hall : ∀ r, ∃ t : RowD, r < R.nb + st.decls.size → (t.a + t.l.length + 9 ≤ 313532612608 ∨ (314606354432 ≤ t.a ∧ t.a % 8 = 0 ∧ t.a + t.l.length + 9 ≤ 317827579904)) ∧ s.mem (rkrA r) = nw t.a ∧
      Rw3 (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) s.mem r t.D t.a t.k t.l t.d t.st ∧ ∀ j (hj : j < st.decls.size), r = R.nb + j → t.D = st.decls[j] := fun r => by
    by_cases c : r < R.nb
    · obtain ⟨t, t1, t2, t3⟩ := hB r c
      exact ⟨t, fun _ => ⟨t1, t2, t3, fun j hj e => absurd c (by omega)⟩⟩
    · by_cases c' : r < R.nb + st.decls.size
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
        have hj : j < st.decls.size := by omega
        obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := h.rw3 hup (hE := hE) (hPr := hPr) (hcmp := hcmp) (hz := hz) e6 e4 (e7 j hj)
        refine ⟨t, fun _ => ⟨.inr ⟨t2, t3, t4⟩, t5, t6, fun i hi e => ?_⟩⟩
        obtain rfl : j = i := by omega
        exact t1
      · exact ⟨⟨.axiomDecl default, 0, 0, [], .ax default false, st⟩, fun x => absurd x c'⟩
  refine ⟨fun r => Classical.choose (hall r), (List.range (R.nb + st.decls.size)).map fun r => (Classical.choose (hall r)).D, ⟨hv.n, hb, Nat.le_add_right _ _, hv.cap, fun r hr => (Classical.choose_spec (hall r) hr).1,
    fun r hr => (Classical.choose_spec (hall r) hr).2.1, fun r hr _ => (Classical.choose_spec (hall r) hr).2.2.1, fun r _ hr _ _ _ => List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩, fun j hj => (Classical.choose_spec (hall (R.nb + j)) (by omega)).2.2.2 j hj rfl⟩

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.iv3
#print axioms ConPanqueque.Lift.Front.RdI.rw3
#print axioms ConPanqueque.Lift.Front.RdI.rows
