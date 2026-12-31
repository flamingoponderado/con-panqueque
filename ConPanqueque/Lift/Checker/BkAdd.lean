import ConPanqueque.Lift.Checker.BkTm
import ConPanqueque.Lift.Checker.BkFv

/-!
# the context of a query

`q_add(e)` enters the free variables of `e`, those of their types included, into the context: `XCN[i]` is the
node of the variable `i`.  `cx i` is the type of the variable `i` of the context; **`Cov cx t`**: all free
variables of `t` are in it.  A node is noted before its parts are done; `Pend` holds the nodes under way.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The free variables of `t` are in the context.** -/
def Cov (cx : Nat → Option Expr) (t : Expr) : Prop := ∀ l ∈ t.fvarLeaves, cx l.1 = some l.2

/-- The context grows. -/
def CxLe (cx cx' : Nat → Option Expr) : Prop := ∀ i T, cx i = some T → cx' i = some T

theorem CxLe.refl (cx : Nat → Option Expr) : CxLe cx cx := fun _ _ h => h
theorem CxLe.trans {a b c : Nat → Option Expr} (h : CxLe a b) (h' : CxLe b c) : CxLe a c := fun i T q => h' i T (h i T q)
theorem Cov.mono {cx cx' : Nat → Option Expr} (h : CxLe cx cx') {t : Expr} (hc : Cov cx t) : Cov cx' t := fun l hl => h _ _ (hc l hl)
theorem Cov.nil {cx : Nat → Option Expr} {t : Expr} (h : t.hasFvar = false) : Cov cx t := fun l hl => by
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at hl; exact nomatch hl
theorem Cov.ty {cx : Nat → Option Expr} {i : Nat} {T : Expr} (h : Cov cx (.fvar i T)) : Cov cx T := fun l hl => h l (by rw [Expr.fvarLeaves]; exact .tail _ hl)

/-- The words of the context. -/
def XcW (q : W) : Prop := q.toNat = 68719478280 ∨ (287762808832 ≤ q.toNat ∧ q.toNat < 287763070976)

/-- The entry `i` of the context. -/
abbrev xcA (i : Nat) : W := 287762808832 + nw i <<< (2 : Nat)

theorem xcA_nat {i : Nat} (hi : i < 65536) : (xcA i).toNat = 287762808832 + 4 * i := by
  have e : (nw i <<< (2 : Nat) : W).toNat = 4 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  show ((287762808832 : W) + nw i <<< (2 : Nat)).toNat = _
  rw [BitVec.toNat_add, e, show (287762808832 : W).toNat = 287762808832 from rfl]; omega

theorem xcA_al {i : Nat} (hi : i < 65536) : (align8 (xcA i)).toNat = (287762808832 + 4 * i) / 8 * 8 := by rw [align8_toNat, xcA_nat hi]

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The context `cx` of length `d`**, while the nodes `Pend` are under way. -/
structure Kx.Add (x : Kx V G g0 s) (cx : Nat → Option Expr) (d : Nat) (Pend : W → Prop) : Prop where
  xd : s.mem 68719478280 = nw d
  dl : d ≤ 65536
  no : ∀ i, d ≤ i → cx i = none
  cell : ∀ i, i < d → ∃ w, ld32 C s.mem (xcA i) = some w ∧ (cx i = none → w = 0) ∧ ∀ T, cx i = some T → x.D w (.fvar i T) ∧ (Cov cx T ∨ Pend w)
  memo : ∃ f, T64.Map64 C s.mem tXO.d tXO.p tXO.cap f ∧ ∀ K, f K ≠ 0 → ∃ N t, K = rkey N (cur 12 0) ∧ x.D N t ∧ (Cov cx t ∨ Pend N)

theorem Kx.Add.move {x : Kx V G g0 s} {cx : Nat → Option Expr} {d : Nat} {Pend : W → Prop} (h : x.Add cx d Pend) (y : Kx V G g0 s') (hd : ∀ w t, x.D w t → y.D w t) (hm : ∀ q, (TbW tXO q ∨ XcW q) → s'.mem q = s.mem q) : y.Add cx d Pend where
  xd := (hm _ (.inr (.inl rfl))).trans h.xd
  dl := h.dl
  no := h.no
  cell := fun i hi => by
    obtain ⟨w, h1, h2, h3⟩ := h.cell i hi
    have hi := Nat.lt_of_lt_of_le hi h.dl
    exact ⟨w, (ld32_congr (by rw [xcA_nat hi]; omega) (hm _ (.inr (.inr (by rw [xcA_al hi]; omega))))).trans h1, h2, fun T hT => ⟨hd _ _ (h3 T hT).1, (h3 T hT).2⟩⟩
  memo := by
    obtain ⟨f, h1, h2⟩ := h.memo
    refine ⟨f, h1.frame (layXO G.hA) fun q hq => hm q (.inl hq), fun K hK => ?_⟩
    obtain ⟨N, t, a1, a2, a3⟩ := h2 K hK
    exact ⟨N, t, a1, hd _ _ a2, a3⟩

/-- A node is done. -/
theorem Kx.Add.done {x : Kx V G g0 s} {cx : Nat → Option Expr} {d : Nat} {Pend : W → Prop} {N : W} {t : Expr} (h : x.Add cx d fun p => Pend p ∨ p = N) (hd : x.D N t) (hc : Cov cx t) : x.Add cx d Pend :=
  { h with
    cell := fun i hi => by
      obtain ⟨w, h1, h2, h3⟩ := h.cell i hi
      refine ⟨w, h1, h2, fun T hT => ⟨(h3 T hT).1, ?_⟩⟩
      rcases (h3 T hT).2 with q | q | rfl
      · exact .inl q
      · exact .inr q
      · obtain rfl := Den.uniq hd (h3 T hT).1; exact .inl hc.ty
    memo := by
      obtain ⟨f, h1, h2⟩ := h.memo
      refine ⟨f, h1, fun K hK => ?_⟩
      obtain ⟨M, u, a1, a2, a3⟩ := h2 K hK
      refine ⟨M, u, a1, a2, ?_⟩
      rcases a3 with q | q | rfl
      · exact .inl q
      · exact .inr q
      · obtain rfl := Den.uniq hd a2; exact .inl hc }

/-! ### Stores of the queries -/

/-- **A step in words that hold nothing of the block checker.** -/
theorem Kx.off (x : Kx V G g0 s) {Z : W → Prop} {Q' : Bst G x.g s'} (q1 : x.Q.Le Z Q') (hs : ∀ q, ¬ Z q → s'.mem q = s.mem q) (hb : ∀ q, Z q → BvW q) (hn : ∀ q, Z q → ¬ Arn q ∧ ¬ Pst q ∧ q.toNat ≠ 68719478272 ∧ ¬ SeA q)
    (ht : ∀ t ∈ mTabs, ∃ f, T64.Map64 C s'.mem t.d t.p t.cap f) : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.P = x.P :=
  ⟨⟨x.g, x.sg, x.P, Q', x.top, x.qp, ht, (hs _ fun z => (hn _ z).2.2.1 rfl).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move q1.den fun a ha => hs a fun z => (hn a z).2.2.2 ha⟩,
    fun _ => ⟨q1.mono fun q hq => .inl (hb q hq), fun _ h => h, Nat.le_refl _, fun q a1 _ => hs q fun z => (hn q z).1 a1, fun q a1 _ => hs q fun z => (hn q z).2.1 a1, fun _ => rfl⟩, rfl, rfl⟩

/-- The other tables are kept. -/
theorem Kx.tabs_off (x : Kx V G g0 s) (h : ∀ t ∈ mTabs, ∀ q, T64.Own t.d t.p t.cap q → s'.mem q = s.mem q) : ∀ t ∈ mTabs, ∃ f, T64.Map64 C s'.mem t.d t.p t.cap f :=
  fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) (h t ht)

/-- **A note in `T_XO`.** -/
theorem Kx.note (x : Kx V G g0 s) {f : W → W} (hf : T64.Map64 C s.mem tXO.d tXO.p tXO.cap f) {K v : W} (hK : K ≠ 0) :
    wp (Nm.l_tab_put C 68719482176 K v) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ T64.Map64 C s2.mem tXO.d tXO.p tXO.cap (T64.fset f K (lo32 v)) ∧ ∀ q, ¬ TbW tXO q → s2.mem q = s.mem q) X s := by
  refine (T64.tab_put_wp (G.hE 11) (layXO G.hA) hf hK x.Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, -, -⟩ := (MemoT.of G (T := tXO) (.head _)).stp x.Q e1 e3 ⟨_, e2⟩
  obtain ⟨y, h1, -, -, h4⟩ := x.back (Z := TbW tXO) (R := And2 NoR XoT) (P := fun _ => True) (L := []) ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨trivial, _, e2⟩, fun _ h => nomatch h⟩ (fun _ => tXO_xa) fun _ _ _ h => h.2
  exact ⟨y, h1, h4, e2, e3⟩

/-- **A step in the words of the context.** -/
theorem Kx.xcS (x : Kx V G g0 s) (hf : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ XcW q → s'.mem q = s.mem q) (hd : (s'.mem 68719478280).toNat ≤ 65536) : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top := by
  have hz : ∀ q : W, XcW q → BvW q ∧ ¬ Arn q ∧ ¬ Pst q ∧ q.toNat ≠ 68719478272 ∧ ¬ SeA q := fun q hq => by unfold XcW at hq; unfold BvW Arn Pst SeA; omega
  obtain ⟨Q', q1, -, -⟩ := x.Q.blk (Z := XcW) hf hs (fun q hq => (hz q hq).1)
    ⟨hd, fun t ht => (x.Q.inv.xo.tab t ht).imp fun _ q => q.frame (xLay G.hA t ht) fun a ha => hs a fun x => by
      have := xOwnR ht ha
      have q2 := (xOwn ht ha).2.1
      rcases x with e | e
      · exact q2 e
      · omega⟩
  obtain ⟨y, y1, yt, -⟩ := x.off q1 hs (fun q hq => (hz q hq).1) (fun q hq => (hz q hq).2) (x.tabs_off fun t ht q hq => hs q fun x => by
    have := mOwn ht hq; unfold XcW at x; omega)
  exact ⟨y, y1, yt⟩

/-- **A zero in an entry from the length on.** -/
theorem Kx.Add.zero {x : Kx V G g0 s} {cx : Nat → Option Expr} {d : Nat} {Pend : W → Prop} (h : x.Add cx d Pend) {j : Nat} (hd : d ≤ j) (hj : j < 65536) :
    ∃ m1, ConPanqueque.Lift.st32 C s.mem (xcA j) 0 = some m1 ∧ ld32 C m1 (xcA j) = some 0 ∧ (∀ k, k < 65536 → k ≠ j → ld32 C m1 (xcA k) = ld32 C s.mem (xcA k)) ∧
      ∃ y : Kx V G g0 (⟨m1, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k NoW y) ∧ y.Add cx d Pend := by
  have ha := xcA_nat hj
  have hal := xcA_al hj
  have hdl := h.dl
  obtain ⟨m1, e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s.mem) (a := xcA j) 0 (by omega) (G.hA _ (by omega) (by omega) (by omega))
  have e3 : ∀ k, k < 65536 → k ≠ j → ld32 C m1 (xcA k) = ld32 C s.mem (xcA k) := fun k hk hkj => e3 _ (by rw [xcA_nat hk]; omega) fun e => hkj (by have := congrArg BitVec.toNat e; rw [xcA_nat hk, ha] at this; omega)
  have hs : ∀ q, ¬ XcW q → m1 q = s.mem q := fun q hq => e4 q fun e => hq (.inr (by rw [e, hal]; omega))
  have xd1 : m1 68719478280 = nw d := (e4 _ fun e => by have := congrArg BitVec.toNat e; rw [hal, show (68719478280 : W).toNat = 68719478280 from rfl] at this; omega).trans h.xd
  obtain ⟨y, y1, -⟩ := x.xcS (s' := ⟨m1, s.clock, s.ffi⟩) (.refl _) hs (by show (m1 _).toNat ≤ _; rw [xd1, nw_toNat (by omega)]; exact h.dl)
  refine ⟨m1, e1, e2, e3, y, y1, xd1, h.dl, h.no, fun i hi => ?_, ?_⟩
  · obtain ⟨w, h1, h2, h3⟩ := h.cell i hi
    exact ⟨w, (e3 i (by omega) (by omega)).trans h1, h2, fun T hT => ⟨(y1 0).den (h3 T hT).1, (h3 T hT).2⟩⟩
  · obtain ⟨f, h1, h2⟩ := h.memo
    refine ⟨f, h1.frame (layXO G.hA) fun q hq => hs q fun h' => by have := ownXO hq; unfold XcW at h'; omega, fun K hK => ?_⟩
    obtain ⟨M, u, a1, a2, a3⟩ := h2 K hK
    exact ⟨M, u, a1, (y1 0).den a2, a3⟩

/-- **A variable enters the context**; the length has been set to `d'`. -/
theorem Kx.Add.put {x : Kx V G g0 s} {cx : Nat → Option Expr} {d : Nat} {Pend : W → Prop} (h : x.Add cx d Pend) {N : W} {i d' : Nat} {T : Expr} (hi : i < d') (h1 : d ≤ d') (h2 : d' ≤ 65536) (hn : cx i = none) (hd : x.D N (.fvar i T)) (hN : Pend N)
    {m0 : W → W} (hm : ∀ q, q ≠ 68719478280 → m0 q = s.mem q) (hx : m0 68719478280 = nw d') (hz : ∀ k, d ≤ k → k < d' → k ≠ i → ld32 C s.mem (xcA k) = some 0) :
    ∃ m1, ConPanqueque.Lift.st32 C m0 (xcA i) N = some m1 ∧ ∃ y : Kx V G g0 (⟨m1, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k NoW y) ∧ y.Add (fun j => if j = i then some T else cx j) d' Pend := by
  have ha := xcA_nat (i := i) (by omega)
  have hal := xcA_al (i := i) (by omega)
  have hN2 : N.toNat < 2 ^ 32 := (hd : Den _ _ _ _ _ _).lt.2
  have lo : lo32 N = N := BitVec.eq_of_toNat_eq (by unfold lo32; rw [BitVec.toNat_ofNat]; omega)
  obtain ⟨m1, e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m0) (a := xcA i) N (by omega) (G.hA _ (by omega) (by omega) (by omega))
  have xd1 : m1 68719478280 = nw d' := (e4 _ fun e => by have := congrArg BitVec.toNat e; rw [hal, show (68719478280 : W).toNat = 68719478280 from rfl] at this; omega).trans hx
  have hs : ∀ q, ¬ XcW q → m1 q = s.mem q := fun q hq => (e4 q fun e => hq (.inr (by rw [e, hal]; omega))).trans (hm q fun e => hq (.inl (by rw [e]; rfl)))
  have cl : ∀ k, k < d' → k ≠ i → ld32 C m1 (xcA k) = ld32 C s.mem (xcA k) := fun k hk hki => by
    have hk' := xcA_nat (i := k) (by omega)
    have hkl := xcA_al (i := k) (by omega)
    exact (e3 _ (by omega) fun e => hki (by have := congrArg BitVec.toNat e; omega)).trans (ld32_congr (by omega) (hm _ fun e => by have := congrArg BitVec.toNat e; rw [hkl, show (68719478280 : W).toNat = 68719478280 from rfl] at this; omega))
  have sub : CxLe cx fun j => if j = i then some T else cx j := fun j U hj => by
    show (if _ then _ else _) = _
    rw [ite_eq_right fun e => by rw [e, hn] at hj; exact nomatch hj]; exact hj
  obtain ⟨y, y1, -⟩ := x.xcS (s' := ⟨m1, s.clock, s.ffi⟩) (.refl _) hs (by show (m1 _).toNat ≤ _; rw [xd1, nw_toNat (by omega)]; exact h2)
  refine ⟨m1, e1, y, y1, xd1, h2, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · show (if _ then _ else _) = _
    rw [ite_eq_right (by omega)]; exact h.no j (by omega)
  · by_cases hji : j = i
    · subst hji
      refine ⟨N, by show ld32 C m1 _ = _; rw [e2, lo], fun q => ?_, fun U hU => ?_⟩
      · have q : (if j = j then some T else cx j) = none := q
        rw [ite_eq_left rfl] at q; exact nomatch q
      · have hU : (if j = j then some T else cx j) = some U := hU
        rw [ite_eq_left rfl] at hU
        obtain rfl := Option.some.inj hU
        exact ⟨(y1 0).den hd, .inr hN⟩
    · by_cases hjd : j < d
      · obtain ⟨w, h1, h2, h3⟩ := h.cell j hjd
        refine ⟨w, (cl j hj hji).trans h1, fun q => h2 ?_, fun U hU => ?_⟩
        · have q : (if j = i then some T else cx j) = none := q
          rwa [ite_eq_right hji] at q
        · have hU : (if j = i then some T else cx j) = some U := hU
          rw [ite_eq_right hji] at hU
          exact ⟨(y1 0).den (h3 U hU).1, (h3 U hU).2.imp_left (Cov.mono sub)⟩
      · refine ⟨0, (cl j hj hji).trans (hz j (by omega) hj hji), fun _ => rfl, fun U hU => ?_⟩
        have hU : (if j = i then some T else cx j) = some U := hU
        rw [ite_eq_right hji, h.no j (by omega)] at hU
        exact nomatch hU
  · obtain ⟨f, h1, h2⟩ := h.memo
    refine ⟨f, h1.frame (layXO G.hA) fun q hq => hs q fun h' => by have := ownXO hq; unfold XcW at h'; omega, fun K hK => ?_⟩
    obtain ⟨M, u, a1, a2, a3⟩ := h2 K hK
    exact ⟨M, u, a1, (y1 0).den a2, a3.imp_left (Cov.mono sub)⟩

/-! ### The parts of a node -/

/-- One call after another, below an earlier top. -/
theorem Kx.Le.then' {k : Nat} {Z : W → Prop} {s'' : St σ} {x : Kx V G g0 s} {y : Kx V G g0 s'} {z : Kx V G g0 s''} (h : x.Le k Z y) (h' : y.Le y.top Z z) (hk : k ≤ x.top := by exact Nat.le_refl _) : x.Le k Z z := h.trans h' (Nat.le_trans hk h.top)

theorem Kx.D.two {x : Kx V G g0 s} {N : W} {t F E : Expr} (h : x.D N t) (ht : t = .app F E ∨ t = .lam F E ∨ t = .forallE F E) : ∃ a b : W, ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ a.toNat < N.toNat ∧ b.toNat < N.toNat ∧ x.D a F ∧ x.D b E := by
  obtain ⟨_, a, b, _, r, -, v⟩ := Den.view h
  refine ⟨a, b, r.a, r.b, ?_⟩
  rcases ht with rfl | rfl | rfl <;> cases v <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem Kx.D.let3 {x : Kx V G g0 s} {N : W} {F E Y : Expr} (h : x.D N (.letE F E Y)) : ∃ a b c : W, ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ ld32 C s.mem (N <<< (4 : Nat) + 8) = some c ∧
    a.toNat < N.toNat ∧ b.toNat < N.toNat ∧ c.toNat < N.toNat ∧ x.D a F ∧ x.D b E ∧ x.D c Y := by
  obtain ⟨_, a, b, c, r, -, v⟩ := Den.view h
  cases v with
  | letE o1 o2 o3 h1 h2 h3 => exact ⟨a, b, c, r.a, r.b, r.c, o1, o2, o3, h1, h2, h3⟩

theorem Kx.D.prj {x : Kx V G g0 s} {N : W} {S : Name} {i : Nat} {E : Expr} (h : x.D N (.proj S i E)) : ∃ b : W, ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ b.toNat < N.toNat ∧ x.D b E := by
  obtain ⟨_, a, b, c, r, -, v⟩ := Den.view h
  cases v with
  | proj e e' g1 g2 o1 h1 => exact ⟨b, r.b, o1, h1⟩

theorem Kx.D.fv {x : Kx V G g0 s} {N : W} {i : Nat} {T : Expr} (h : x.D N (.fvar i T)) : ∃ b : W, ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ b.toNat < N.toNat ∧ x.D b T := by
  obtain ⟨_, a, b, c, r, -, v⟩ := Den.view h
  cases v with
  | fvar e g1 o1 h1 => exact ⟨b, r.b, o1, h1⟩

/-! ### The walk -/

theorem key12 {N : W} (hN : N.toNat < 2 ^ 32) : N ||| 13835058055282163712 = rkey N (cur 12 0) := by
  have h := rkey_eq (e := N) (c := 0) (op := 12) hN (by decide) (by decide)
  rw [show ((0 : W) <<< (32 : Nat)) = 0 from by decide, show ((12 : W) <<< (60 : Nat)) = 13835058055282163712 from by decide, show ∀ y : W, y ||| 0 = y from fun y => BitVec.or_zero] at h
  exact h

/-- What `q_add` leaves. -/
def AddP (t : Expr) (cx : Nat → Option Expr) (Pend : W → Prop) (_ : W) {s' : St σ} (y : Kx V G g0 s') : Prop := ∃ cx' d', CxLe cx cx' ∧ Cov cx' t ∧ y.Add cx' d' Pend

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`q_add`.** -/
theorem q_add_wp : ∀ (z : Nat) {s : St σ} (x : Kx V G g0 s) {N : W} {t : Expr} {cx : Nat → Option Expr} {d : Nat} {Pend : W → Prop}, N.toNat = z → x.D N t → x.Add cx d Pend → (∀ p, Pend p → N.toNat < p.toNat) →
    wp (Fd C Nm.prog (nm [113, 95, 97, 100, 100]) [N]) (x.Ret NoW (AddP t cx Pend)) X s := by
  intro z
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro s x N t cx d Pend hz hd hA hP
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view hd
  have hN2 := r.hi
  obtain ⟨fl, -, f1, -, -, f2, -⟩ := (x.via (Z := NoW) (one_mem hd)).inf (.head _)
  unfold Fd
  rw [Nm.F_q_add G.hctx]
  show wp (Nm.l_q_add C N) _ _ _
  dsimp only [Nm.l_q_add, Nm.s_q_add]
  refine wp_ev f1 (wp_ite (fun e => wp_pure ⟨x, .refl _, cx, d, .refl _, .nil (f2.1 e), hA⟩) fun e => ?_)
  have hfv : t.hasFvar ≠ false := fun x => e (f2.2 x)
  rw [key12 hN2]
  obtain ⟨f, m1, m2⟩ := hA.memo
  have hK : rkey N (cur 12 0) ≠ 0 := rkeyOk.ne r.lo hN2 (by decide)
  refine wp_retS (wp_call ((T64.tab_get_wp (s := s.dec) (layXO G.hA) m1 hK).imp (fun w s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have xx : ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.Add cx d Pend := ⟨x.still e2 e3, fun _ => x.le_still e2 e3, hA.move _ (fun _ _ => (x.le_still (k := 0) (Z := NoW) e2 e3).den) fun q _ => by rw [e2]; rfl⟩
  obtain ⟨y, y1, hA1⟩ := xx
  refine wp_ite (fun w0 => wp_popS (wp_seqS (wp_call ((y.dec.note (f := f) (by show T64.Map64 C s2.mem _ _ _ _; rw [e2]; exact m1) (v := 1) hK).imp (fun _ s3 ⟨u, u1, u2, u3, u4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))) fun w0 => ?_
  case refine_2 =>
    -- the node is noted
    obtain ⟨M, t', a1, a2, a3⟩ := m2 _ (e1 ▸ w0)
    obtain ⟨rfl, -⟩ := rkeyOk.inj hN2 (a2 : Den _ _ _ _ _ _).lt.2 (by decide) (by decide) a1
    obtain rfl := Den.uniq hd a2
    exact wp_pure ⟨y, y1 _, cx, d, .refl _, a3.resolve_right fun q => Nat.lt_irrefl _ (hP _ q), hA1⟩
  show wp _ _ _ _
  nrm
  have xu : ∀ k, x.Le k NoW u := fun k => ((y1 k).trans y.le_dec (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)
  have hA2 : u.Add cx d fun p => Pend p ∨ p = N := by
    have hx : ∀ q, XcW q → ¬ TbW tXO q := fun q h1 h2 => by have := ownXO h2; unfold XcW at h1; omega
    refine ⟨(u4 _ (hx _ (.inl rfl))).trans hA1.xd, hA.dl, hA.no, fun i hi => ?_, _, u3, fun K hK2 => ?_⟩
    · obtain ⟨w, h1, h2, h3⟩ := hA1.cell i hi
      exact ⟨w, (ld32_congr (by rw [xcA_nat (Nat.lt_of_lt_of_le hi hA1.dl)]; omega) (u4 _ (hx _ (.inr (by have := hA1.dl; rw [xcA_al (Nat.lt_of_lt_of_le hi hA1.dl)]; omega))))).trans h1, h2, fun T hT => ⟨((y.le_dec (Z := NoW)).trans (u1 0) (Nat.le_refl _)).den (h3 T hT).1, (h3 T hT).2.imp_right .inl⟩⟩
    · unfold T64.fset at hK2
      by_cases e : K = rkey N (cur 12 0)
      · exact ⟨N, t, e, (xu 0).den hd, .inr (.inr rfl)⟩
      · rw [ite_eq_right e] at hK2
        obtain ⟨M, t', a1, a2, a3⟩ := m2 K hK2
        exact ⟨M, t', a1, (xu 0).den a2, a3.imp_right .inl⟩
  have cellx : ∀ i, i < 65536 → ld32 C s3.mem (xcA i) = ld32 C s.mem (xcA i) := fun i hi => ld32_congr (by rw [xcA_nat hi]; omega) ((u4 _ fun h2 => by have := ownXO h2; rw [xcA_al hi] at this; omega).trans (by show s2.mem _ = _; rw [e2]; rfl))
  have kid : ∀ {s2 : St σ} {y : Kx V G g0 s2} {M : W} {T : Expr} {cx1 : Nat → Option Expr} {d1 : Nat} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, M.toNat < N.toNat → y.D M T → y.Add cx1 d1 (fun p => Pend p ∨ p = N) →
      (∀ w s3 (z : Kx V G g0 s3) cx2 d2, y.Le y.top NoW z → CxLe cx1 cx2 → Cov cx2 T → z.Add cx2 d2 (fun p => Pend p ∨ p = N) → wp (κ w) Q X s3) → wp (PM.call (Fd C Nm.prog (nm [113, 95, 97, 100, 100]) [M]) κ PM.throw) Q X s2 :=
    fun {s2 y M T cx1 d1 κ Q} hM h1 h2 hQ => y.call (ih _ (by omega) y.dec rfl ((y.le_dec (k := 0) (Z := NoW)).den h1) (h2.move _ (fun _ _ => (y.le_dec (k := 0) (Z := NoW)).den) fun _ _ => rfl) fun p hp => by
      rcases hp with q | rfl
      · have := hP p q; omega
      · exact hM) fun w s3 z z1 ⟨cx2, d2, z2, z3, z4⟩ => hQ w s3 z cx2 d2 z1 z2 z3 z4
  -- the end
  have fin : ∀ {s3 : St σ} {z : Kx V G g0 s3} {cx1 : Nat → Option Expr} {d1 : Nat} (w : W), x.Le x.top NoW z → CxLe cx cx1 → Cov cx1 t → z.Add cx1 d1 (fun p => Pend p ∨ p = N) → x.Ret NoW (AddP t cx Pend) w s3 :=
    fun w h1 h2 h3 h4 => ⟨_, h1, _, _, h2, h3, h4.done (h1.den hd) h3⟩
  have hdu := (xu 0).den hd
  obtain ⟨tg', a', b', c', r', hk', v'⟩ := Den.view hdu
  refine wp_ev r'.tg (wp_popS ?_)
  cases v' with
  | bvar | sort | const | lit => exact absurd rfl hfv
  | @fvar i T e hi o1 h1 =>
    subst e
    refine wp_seqS (wp_ite (fun _ => ?_) fun x => absurd rfl x)
    refine wp_ev r'.a (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hi16 => ?_)
    have hi16 : i < 65536 := Nat.lt_of_not_le fun q => hi16 (by rw [BitVec.le_def, nw_toNat hi]; exact q)
    have hdl := hA.dl
    have l0 : ld64 C s3.mem 68719478280 = some (nw d) := by rw [← hA2.xd]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    have ei : (nw i + 1 : W) = nw (i + 1) := nw_add' (j := 1) (by omega)
    -- the variable is stored, and its type is walked
    have last : cx i = none → ∀ {sz : St σ} (z : Kx V G g0 sz) {d' : Nat} {m0 : W → W} {Q : SR → St σ → Prop}, (∀ k, x.Le k NoW z) → z.Add cx d (fun p => Pend p ∨ p = N) → i < d' → d ≤ d' → d' ≤ 65536 →
        (∀ q, q ≠ 68719478280 → m0 q = sz.mem q) → m0 68719478280 = nw d' → (∀ k, d ≤ k → k < d' → k ≠ i → ld32 C sz.mem (xcA k) = some 0) → (∀ w s5, x.Ret NoW (AddP (.fvar i T) cx Pend) w s5 → Q (SR.retv w) s5) →
        wp (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (xcA i) N) (PM.ev (fun s => ld32 C s.mem (N <<< (4 : Nat) + 4)) fun y => PM.call (Fd C Nm.prog (nm [113, 95, 97, 100, 100]) [y]) (fun w => PM.pure (SR.retv w)) PM.throw)) Q X ⟨m0, sz.clock, sz.ffi⟩ :=
      fun hn {sz} z {d' m0 Q} xz hz h1 h2 h3 h4 h5 h6 hQ => by
        obtain ⟨m1, p1, y, y1, y2⟩ := hz.put h1 h2 h3 hn ((xz 0).den hd) (.inr rfl) h4 h5 h6
        have sub : CxLe cx fun j => if j = i then some T else cx j := fun j U hj => by
          show (if _ then _ else _) = _
          rw [ite_eq_right fun e => by rw [e, hn] at hj; exact nomatch hj]; exact hj
        have xy : ∀ k, x.Le k NoW y := fun k => (xz k).trans (y1 k) (Nat.le_refl _)
        obtain ⟨b, q1, q2, q3⟩ := ((xy 0).den hd).fv
        refine wp_upd p1 (wp_ev q1 (kid q2 q3 y2 fun w s5 z cx2 d2 z1 z2 z3 z4 => wp_pure (hQ _ _ (fin w ((xy _).trans z1 (xy 0).top) (sub.trans z2) (fun l hl => ?_) z4))))
        rw [Expr.fvarLeaves] at hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact z2 i T (by show (if _ then _ else _) = _; rw [ite_eq_left rfl])
        · exact z3 l hl
    refine wp_ev l0 (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => ?_)))
    · -- below the length
      have hid : i < d := (nw_ltI hi (by omega)).1 q
      obtain ⟨w, w1, w2, w3⟩ := hA2.cell i hid
      refine wp_ev w1 (wp_ite (fun w0 => wp_pure ?_) fun w0 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun wn => wp_pure ?_)
      · have hn : cx i = none := by
          cases h : cx i with
          | none => rfl
          | some U =>
            obtain ⟨_, _, _, _, rr, -⟩ := Den.view (w3 U h).1
            have := rr.lo; rw [w0] at this; exact absurd this (by decide)
        show wp _ _ _ _
        nrm
        exact last hn u (d' := d) (m0 := s3.mem) xu hA2 hid (Nat.le_refl _) hdl (fun _ _ => rfl) hA2.xd (fun k k1 k2 _ => absurd k2 (Nat.not_lt.2 k1)) fun w s5 q => q
      · -- the variable is in the context
        obtain rfl : w = N := Classical.not_not.1 wn
        cases h : cx i with
        | none => exact absurd (w2 h) w0
        | some U =>
          obtain ⟨d1, -⟩ := w3 U h
          obtain rfl : T = U := by have := Den.uniq hdu d1; injection this
          obtain ⟨w', q1, -, q3⟩ := hA.cell i hid
          obtain rfl : w = w' := Option.some.inj (w1.symm.trans ((cellx i hi16).trans q1))
          have hc : Cov cx T := (q3 T h).2.resolve_right fun q => Nat.lt_irrefl _ (hP _ q)
          refine fin 0 (xu _) (.refl _) (fun l hl => ?_) hA2
          rw [Expr.fvarLeaves] at hl
          rcases List.mem_cons.1 hl with rfl | hl
          · exact h
          · exact hc l hl
    · -- the entries up to the variable become empty
      have hid : d ≤ i := Nat.le_of_not_lt fun h => q ((nw_ltI hi (by omega)).2 h)
      refine wp_seqS (wp_while (fun vs s4 => ∃ (z : Kx V G g0 s4) (j : Nat), d ≤ j ∧ j ≤ i ∧ vs = [nw j, nw i, nw 13, w, rkey N (cur 12 0), N] ∧ (∀ k, x.Le k NoW z) ∧ z.Add cx d (fun p => Pend p ∨ p = N) ∧ ∀ k, d ≤ k → k < j → ld32 C s4.mem (xcA k) = some 0) ?_
        ⟨u, d, Nat.le_refl _, hid, rfl, xu, hA2, fun k k1 k2 => absurd k2 (Nat.not_lt.2 k1)⟩)
      rintro vs s4 ⟨z, j, j1, j2, rfl, xz, z1, z2⟩
      refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
      · nrm at e
        have hj : ¬ j < i := fun h => by rw [ite_eq_left ((nw_ltI (by omega) hi).2 h)] at e; exact absurd e (by decide)
        obtain rfl : j = i := by omega
        show wp _ _ _ _
        nrm
        refine wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_pure ?_)
        show wp _ _ _ _
        nrm
        exact last (hA.no _ hid) z (d' := j + 1) (m0 := upd1 s4.mem 68719478280 (nw j + 1)) xz z1 (Nat.lt_succ_self _) (by omega) (by omega) (fun _ h => upd1_ne _ _ h) ((upd1_self _ _ _).trans ei) (fun k k1 k2 k3 => z2 k k1 (by omega)) fun w s5 q => q
      · nrm at e
        have hj : j < i := Classical.byContradiction fun h => e (ite_eq_right fun h' => h ((nw_ltI (by omega) hi).1 h'))
        nrm
        obtain ⟨m1, e1, e2, e3, y, y1, y2⟩ := (z1.move z.dec (fun _ _ h => h) fun _ _ => rfl).zero (j := j) j1 (by omega)
        refine wp_upd e1 (wp_pure ⟨y, j + 1, by omega, hj, ?_, fun k => ((xz k).trans z.le_dec (Nat.le_refl _)).trans (y1 k) (Nat.le_refl _), y2, fun k k1 k2 => ?_⟩)
        · rw [show (nw j + 1 : W) = nw (j + 1) from nw_add' (j := 1) (by omega)]
        · by_cases e : k = j
          · subst e; exact e2
          · exact (e3 k (by omega) e).trans (z2 k k1 (by omega))
  | @app T1 B1 _ _ _ _ =>
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    obtain ⟨a, b, q1, -, o1, -, d1, -⟩ := (hdu : u.D N _).two (.inl rfl)
    refine wp_ev q1 (kid o1 d1 hA2 fun w s4 y cx1 e1 z1 z2 z3 z4 => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨a, b, -, q1, -, o1, -, d1⟩ := (z1.den hdu).two (.inl rfl)
    refine wp_ev q1 (kid o1 d1 z4 fun w s5 y2 cx2 e2 k1 k2 k3 k4 => (wp_pure (fin _ (((xu _).trans z1 (xu 0).top).then' k1) (z2.trans k2) ?_ k4)))
    intro l hl
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.1 hl).elim (fun q => (z3.mono k2) l q) fun q => k3 l q
  | @lam T1 B1 _ _ _ _ =>
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    obtain ⟨a, b, q1, -, o1, -, d1, -⟩ := (hdu : u.D N _).two (.inr (.inl rfl))
    refine wp_ev q1 (kid o1 d1 hA2 fun w s4 y cx1 e1 z1 z2 z3 z4 => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨a, b, -, q1, -, o1, -, d1⟩ := (z1.den hdu).two (.inr (.inl rfl))
    refine wp_ev q1 (kid o1 d1 z4 fun w s5 y2 cx2 e2 k1 k2 k3 k4 => (wp_pure (fin _ (((xu _).trans z1 (xu 0).top).then' k1) (z2.trans k2) ?_ k4)))
    intro l hl
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.1 hl).elim (fun q => (z3.mono k2) l q) fun q => k3 l q
  | @pi T1 B1 _ _ _ _ =>
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    obtain ⟨a, b, q1, -, o1, -, d1, -⟩ := (hdu : u.D N _).two (.inr (.inr rfl))
    refine wp_ev q1 (kid o1 d1 hA2 fun w s4 y cx1 e1 z1 z2 z3 z4 => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨a, b, -, q1, -, o1, -, d1⟩ := (z1.den hdu).two (.inr (.inr rfl))
    refine wp_ev q1 (kid o1 d1 z4 fun w s5 y2 cx2 e2 k1 k2 k3 k4 => (wp_pure (fin _ (((xu _).trans z1 (xu 0).top).then' k1) (z2.trans k2) ?_ k4)))
    intro l hl
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.1 hl).elim (fun q => (z3.mono k2) l q) fun q => k3 l q
  | @letE T1 V1 B1 _ _ _ _ _ _ =>
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    obtain ⟨a, b, c, q1, -, -, o1, -, -, d1, -, -⟩ := hdu.let3
    refine wp_ev q1 (kid o1 d1 hA2 fun w s4 y cx1 e1 z1 z2 z3 z4 => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    obtain ⟨a, b, c, -, -, q1, -, -, o1, -, -, d1⟩ := (z1.den hdu).let3
    refine wp_ev q1 (kid o1 d1 z4 fun w s5 y2 cx2 e2 j1 j2 j3 j4 => wp_pure ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨a, b, c, -, q1, -, -, o1, -, -, d1, -⟩ := (j1.den (z1.den hdu)).let3
    refine wp_ev q1 (kid o1 d1 j4 fun w s5 y3 cx3 e3 k1 k2 k3 k4 => (wp_pure (fin _ ((((xu _).trans z1 (xu 0).top).then' j1).then' k1) ((z2.trans j2).trans k2) ?_ k4)))
    intro l hl
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.1 hl with hl | hl
    · rcases List.mem_append.1 hl with hl | hl
      · exact ((z3.mono j2).mono k2) l hl
      · exact k3 l hl
    · exact (j3.mono k2) l hl
  | @proj S i E _ _ _ _ _ _ =>
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨b, q1, o1, d1⟩ := hdu.prj
    refine wp_ev q1 (kid o1 d1 hA2 fun w s5 y3 cx3 e3 k1 k2 k3 k4 => (wp_pure (fin _ ((xu _).trans k1 (xu 0).top) k2 ?_ k4)))
    intro l hl
    rw [Expr.fvarLeaves] at hl
    exact k3 l hl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.q_add_wp
