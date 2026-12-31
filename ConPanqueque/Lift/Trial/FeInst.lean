import ConPanqueque.Lift.Trial.CRow

/-!
# Trial: a constant is installed

**`fe_inst_wp`**: `fe_inst` writes the row of a constant that has none: its type, its value, the list of its parameter names, the number of leading `∀`s of the type and
the sort they end in.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ld32_congr align8_toNat addK lo32_small ne_of_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State Atoms peelN sortOf nodeRow NEnt)

variable {σ : Type}

theorem peelN_snoc {s : State} : ∀ {k n t a b}, peelN s k n = some t → nodeRow s t = some (.pi a b) → peelN s (k + 1) n = some b
  | 0, n, t, a, b, h, e => by
    obtain rfl : n = t := Option.some.inj h
    rw [peelN, e]; rfl
  | k + 1, n, t, a, b, h, e => by
    obtain ⟨a', b', h1, h2⟩ := peelN_step k n t h
    rw [peelN, h1]; exact peelN_snoc h2 e

/-- The end of the `∀`s of the node `ty`. -/
structure PiEnd (fs : State) (ty k n : Nat) : Prop where
  peel : peelN fs k ty = some n
  stop : ∀ a b, nodeRow fs n ≠ some (.pi a b)
  le : k ≤ ty

/-- The word of a result sort. -/
def rsW : Option Nat → W
  | none => 4294967295
  | some u => nw u

/-- **What `fe_inst` leaves.** -/
structure InstQ (C : Ctx) (S : SPar) (fs : State) (I : IdMap) (m : W → W) (c : Nat) (kd fl vl : W) (ty : Nat) (xs : List Nat) (i pl k n : Nat) (a' : Atoms) (m' : W → W) : Prop where
  rowE : ∀ j, ld32 C m (cxC c) = some (nw j) → 0 < j → j < 2 ^ 25 → ld8 C m (rowA j) = some 0
  pos : 0 < i
  lt : i < 2 ^ 25
  cin : CinC C m'
  own : ld32 C m' (cxC c) = some (nw i)
  oth : ∀ c', c' < 2 ^ 27 → c' ≠ c → ld32 C m' (cxC c') = ld32 C m (cxC c') ∧ ∀ j, j < 2 ^ 25 → ld32 C m (cxC c') = some (nw j) → j ≠ i
  pl26 : pl < 2 ^ 26
  more : MoreLs fs.atoms a'
  rep : ∀ F, RepsN C (S.add pl (xs.map fs.atoms.name) F) m' a'
  pi : PiEnd fs ty k n
  row : RowF C m' (rowA i) kd fl (I.N ty) vl (nw pl) (nw xs.length) (nw k) (rsW (sortOf fs n))
  out : ∀ q : W, q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → ¬ LlOwn q →
    ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 32) → m' q = m q

theorem fe_inst_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hA : DomAll C) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hX14 : ∀ s, X (nm [69, 114, 114]) 14 s) {S : SPar} {s : St σ} {fs : State} {I : IdMap} {nn : Nat}
    (hS : RepsN C S s.mem fs.atoms) (hN : NodeRep C s.mem I nn fs.nodes) (hlt : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32) (hwf : fs.WF) (hf : DropOk s.ffi relName) (hroom : NameRoom fs.atoms) (hc : CinC C s.mem)
    {c : Nat} (h : c < 2 ^ 27) {kd fl vl p : W} (hkd : kd.toNat < 256) (hfl : fl.toNat < 256) (hvl : vl.toNat < 2 ^ 32) {ty : Nat} (hty : ty < nn) {xs : List Nat}
    (hp : ArgsAt C s.mem p (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 28) (hlen : xs.length < 2 ^ 28)
    (p1 : 104152956928 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712 ∨ (171798691840 ≤ p.toNat ∧ p.toNat + 4 * xs.length ≤ 335007449088)) :
    wp (Nm.l_fe_inst C (nw c) kd fl (I.N ty) vl p (nw xs.length)) (fun _ s' => SameF s.ffi s'.ffi ∧ ∃ i pl k n a', InstQ C S fs I s.mem c kd fl vl ty xs i pl k n a' s'.mem) X s := by
  have cN := cxC_nat h
  unfold Nm.l_fe_inst
  show wp (Nm.s_fe_inst C _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fe_inst]
  refine wp_retS (wp_call ((c_row_new_wp (s := s.dec) hA hX hc h).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨f1, i, rfl, P⟩
  have r0 := rowA_nat P.lt
  have o1 : ∀ q : W, q.toNat ≠ 68719476848 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → s1.mem q = s.mem q := P.out
  have dr : C.dom (align8 (rowA i)) = true := by have := align8_toNat (rowA i); have := P.lt; exact hA _ (by omega) (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, ld8 C s1.mem (rowA i) = some v := ⟨_, by rw [ld8_eq, ite_eq_left dr]⟩
  refine wp_ev (a := v) hv (wp_ite (fun _ => wp_throw (hX14 _)) fun hv0 => wp_popS ?_)
  have hv0 : v = 0 := Decidable.not_not.mp hv0
  subst hv0
  refine wp_seqI (fun vs s' => vs = [rowA i, nw c, kd, fl, I.N ty, vl, p, nw xs.length] ∧ s'.ffi = s.ffi ∧ (∀ q : W, q.toNat ≠ 68719477984 → s'.mem q = s1.mem q))
    (wp_call ((fe_pk_wp (s := s1.dec) hA (nw c)).imp (fun _ s' q => wp_pure ⟨rfl, q.1.trans f1, fun x hx => q.2 x (ne_of_toNat hx)⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro vs s2 ⟨rfl, f2, o2⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have o12 : ∀ q : W, q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → s2.mem q = s.mem q := fun q a1 a2 a3 => (o2 q a2).trans (o1 q a1 a3)
  have hS2 : RepsN C S s2.mem fs.atoms := by
    have fr : ∀ q, AtA q → s2.mem q = s.mem q := fun q hq => by
      have := hq.imp LvA.num LtA.num
      exact o12 q (by omega) (by omega) (by omega)
    exact ⟨hS.1.frame hD fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hD.reg rfl rfl fun q hq => fr q (.inr hq)⟩
  have hp2 : ArgsAt C s2.mem p (xs.map nw) := by
    refine ⟨hp.al, hp.fits, fun j x hj => ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have e := hp.toNat (Nat.le_of_lt hj')
    rw [List.length_map] at hj'
    have a8 := align8_toNat (Memo.slot4 p j)
    have := hp.al
    refine (ld32_congr (by omega) (o12 _ (by omega) (by omega) (by omega))).trans (hp.rd j x hj)
  refine wp_call ((names_wp (s := s2.dec) hD hX hS2 (by show DropOk s2.ffi _; rw [f2]; exact hf) hroom hp2 hxs hlen (by omega) p2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s3 ⟨f3, o3, pl, a', rfl, hpl, hmo, hrep⟩
  have o3 : ∀ q, ¬ LlOwn q → s3.mem q = s2.mem q := o3
  have f3 : SameF s.ffi s3.ffi := by have f3 : SameF s2.ffi s3.ffi := f3; rwa [f2] at f3
  -- the nodes are where they were
  have hN3 : NodeRep C s3.mem I nn fs.nodes := hN.frame hlt rfl fun q hq => by
    unfold AreaN at hq
    refine (o3 q fun x => ?_).trans (o12 q (by omega) (by omega) (by omega))
    have := (show LvA q from .inr (.inl x.ls)).num; omega
  refine wp_popS (wp_seqI (fun vs s' => s'.mem = s3.mem ∧ s'.ffi = s3.ffi ∧ ∃ k n, vs = [I.N n, nw k, nw pl, rowA i, nw c, kd, fl, I.N ty, vl, p, nw xs.length] ∧ PiEnd fs ty k n) ?_ ?_)
  · refine wp_while (fun vs s' => s'.mem = s3.mem ∧ s'.ffi = s3.ffi ∧ ∃ k n, vs = [I.N n, nw k, nw pl, rowA i, nw c, kd, fl, I.N ty, vl, p, nw xs.length] ∧ peelN fs k ty = some n ∧ k + n ≤ ty) ?_
      ⟨rfl, rfl, 0, ty, rfl, rfl, by omega⟩
    rintro vs s4 ⟨e1, e2, k, n, rfl, h1, h2⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hn : n < fs.nodes.size := by rw [hN.sz]; omega
    obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem hn⟩
    have hr : nodeRow fs n = some e.row := by unfold NM.L2.nodeRow; rw [he]; rfl
    have hrow := (hN3.row n e he).row
    obtain ⟨t1, t2, t3⟩ := hrow.tg
    have ht : (nw (tagN e.row) = 6) ↔ ∃ a b, e.row = .pi a b := by
      constructor
      · intro q
        have q := nw_inj (b := 6) (by omega) (by decide) q
        cases z : e.row with
        | pi a b => exact ⟨a, b, rfl⟩
        | lit j x => have := t3 j x z; rw [z] at q; simp only [tagN] at q; omega
        | _ => rw [z] at q; simp only [tagN] at q; omega
      · rintro ⟨a, b, q⟩; rw [q]; rfl
    refine ⟨if nw (tagN e.row) = 6 then 1 else 0, by rw [e1, t1]; rfl, fun q => ?_, fun q => ?_⟩
    · have q : ¬ nw (tagN e.row) = 6 := fun x => by rw [ite_eq_left x] at q; exact absurd q (by decide)
      exact ⟨e1, e2, k, n, rfl, h1, fun a b x => q (ht.mpr ⟨a, b, Option.some.inj (hr.symm.trans x)⟩), by omega⟩
    · have q : nw (tagN e.row) = 6 := Decidable.not_not.mp fun x => q (by rw [ite_eq_right x])
      obtain ⟨a, b, z⟩ := ht.mp q
      rw [z] at hrow
      obtain ⟨-, -, w1, -, w2⟩ := hrow
      have hlt' : b < n := hwf.nodes.kids n e he b (by rw [z]; simp [NM.L2.NRec.kids])
      refine wp_ev (a := I.N b) (by show ld32 C s4.mem _ = _; rw [e1]; exact w1) (wp_pure ⟨e1, e2, k + 1, b, ?_, peelN_snoc h1 (by rw [hr, z]), by omega⟩)
      simp only [List.set_cons_zero, List.set_cons_succ]
      rw [nw_succ (by have := hN.cap; omega)]
  rintro vs s4 ⟨e1, e2, k, n, rfl, hpi⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hn : n < fs.nodes.size := by
    have : ∀ k ty, ty < fs.nodes.size → peelN fs k ty = some n → n < fs.nodes.size := fun k => by
      induction k with
      | zero => intro ty q h; obtain rfl : ty = n := Option.some.inj h; exact q
      | succ k ih =>
        intro ty q h
        obtain ⟨a, b, z1, z2⟩ := peelN_step k ty n h
        have ⟨e, he⟩ : ∃ e, fs.nodes[ty]? = some e := ⟨_, Array.getElem?_eq_getElem q⟩
        have hr : e.row = .pi a b := by unfold NM.L2.nodeRow at z1; rw [he] at z1; exact Option.some.inj z1
        exact ih b (Nat.lt_trans (hwf.nodes.kids ty e he b (by rw [hr]; simp [NM.L2.NRec.kids])) q) z2
    exact this k ty (by rw [hN.sz]; exact hty) hpi.peel
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem hn⟩
  have hr : nodeRow fs n = some e.row := by unfold NM.L2.nodeRow; rw [he]; rfl
  have hrow := (hN3.row n e he).row
  obtain ⟨t1, t2, t3⟩ := hrow.tg
  have hnl := hS.1.nl.1
  refine wp_ev (a := nw (tagN e.row)) (by rw [e1]; exact t1) (wp_popS (wp_seqI (fun vs s' => s' = s4 ∧ vs = [rsW (sortOf fs n), I.N n, nw k, nw pl, rowA i, nw c, kd, fl, I.N ty, vl, p, nw xs.length] ∧ (rsW (sortOf fs n)).toNat < 2 ^ 32)
    (wp_ite (fun q => ?_) fun q => ?_) ?_))
  · have q := nw_inj (b := 2) (by omega) (by decide) q
    cases z : e.row with
    | sort u =>
      rw [z] at hrow
      have hs : sortOf fs n = some u := by unfold NM.L2.sortOf; rw [hr, z]
      have hu : u < fs.atoms.nl := by have := hwf.nodes.atoms n e he; rw [z] at this; exact this
      refine wp_ev (a := nw u) (by rw [e1]; exact hrow.2.1) (wp_pure ⟨rfl, ?_⟩)
      rw [hs]; exact ⟨rfl, by show (nw u).toNat < _; rw [nw_toNat (by omega)]; omega⟩
    | lit j x => have := t3 j x z; rw [z] at q; simp only [tagN] at q; omega
    | _ => rw [z] at q; simp only [tagN] at q; omega
  · have hs : sortOf fs n = none := by
      unfold NM.L2.sortOf; rw [hr]
      cases z : e.row with
      | sort u => rw [z] at q; exact absurd rfl q
      | _ => rfl
    rw [hs]; exact wp_pure ⟨rfl, rfl, by decide⟩
  rintro vs s5 ⟨rfl, rfl, hrs⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hk : k < 2 ^ 32 := by have := hpi.le; have := hN.cap; omega
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, g1, g2, g3, g4, g5, g6, g7, g8, g9, hF, ho⟩ := row_puts hA s5.mem P.lt (kd := kd) (fl := fl) (ty := I.N ty) (vl := vl) (ls := nw pl) (np := nw xs.length) (ar := nw k) (rs := rsW (sortOf fs n))
    hkd hfl (hlt ty hty) hvl (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat hk]; exact hk) hrs
  refine wp_upd (m := m1) g1 (wp_upd (m := m2) g2 (wp_upd (m := m3) g3 (wp_upd (m := m4) g4 (wp_upd (m := m5) g5 (wp_upd (m := m6) g6 (wp_upd (m := m7) g7 (wp_upd (m := m8) g8 (wp_upd (m := m9) g9 (wp_pure ?_)))))))))
  refine ⟨by show SameF s.ffi s5.ffi; rw [e2]; exact f3, i, pl, k, n, a', ?_⟩
  have iB := P.lt
  have o35 : ∀ q : W, ¬ LlOwn q → ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 32) → q.toNat ≠ 68719477984 → m9 q = s1.mem q := fun q a1 a2 a3 => by
    rw [ho q a2, e1, o3 q a1, o2 q a3]
  have cx : ∀ q : W, 98784247808 ≤ q.toNat → q.toNat < 99321118720 → m9 q = s1.mem q := fun q a1 a2 =>
    o35 q (fun x => by have := (show LvA q from .inr (.inl x.ls)).num; omega) (by omega) (by omega)
  have cx32 : ∀ c', c' < 2 ^ 27 → ld32 C m9 (cxC c') = ld32 C s1.mem (cxC c') := fun c' h' => by
    have := cxC_nat h'; have := align8_toNat (cxC c')
    exact ld32_congr (by omega) (cx _ (by omega) (by omega))
  refine ⟨fun j hj j0 jl => ?_, P.pos, P.lt, P.cin.keep ?_ cx, (cx32 c h).trans P.own, fun c' h' hne => ⟨(cx32 c' h').trans (P.oth c' h' hne).1, (P.oth c' h' hne).2⟩, hpl, hmo, fun F => ?_, hpi, hF, fun q a1 a2 a3 a4 a5 => ?_⟩
  · have e : j = i := by
      rcases P.was with w | w
      · exact nw_inj (by omega) (by omega) (Option.some.inj (hj.symm.trans w))
      · have := nw_inj (a := j) (b := 0) (by omega) (by decide) (Option.some.inj (hj.symm.trans w)); omega
    subst e
    refine (ld8_congr (o1 _ ?_ ?_)).symm.trans hv <;> (have := align8_toNat (rowA j); omega)
  · refine o35 _ (fun x => by have := (show LvA 68719476848 from .inr (.inl x.ls)).num; revert this; decide) ?_ (by decide)
    have : (68719476848 : W).toNat = 68719476848 := rfl; omega
  · obtain ⟨z1, z2, z3⟩ := hrep F
    have fr : ∀ q, AtA q → m9 q = s3.mem q := fun q hq => by
      have := hq.imp LvA.num LtA.num
      show m9 q = _
      rw [ho q (by omega), e1]
    exact ⟨z1.frame hD fun q hq => fr q (.inl hq), fun p ps q => (z2 p ps q).frame z1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), z3.frame hD.reg rfl rfl fun q hq => fr q (.inr hq)⟩
  · exact (o35 q a4 a5 a2).trans (o1 q a1 a3)
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.fe_inst_wp
