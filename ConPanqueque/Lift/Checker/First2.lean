import ConPanqueque.Lift.Checker.First1

/-!
# the first invariant

From the memory after the six functions of the start (`Boot`) to the invariant between two records (`FInv`) and to that of the reader (`Bs`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConPanqueque.Lift.Nf ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart Carry)

variable {σ : Type}

/-- No node has a term yet. -/
theorem noDen {C : Ctx} {m : W → W} {A : Atoms} {N : W} {t : Expr} (z : ld8 C m ((2147483648 : W) + 12) = some 0) (h : Den C m A (2 ^ 31 + 16) N t) : False := by
  have go : ∀ {tag : Nat} {a b c : W}, Row C m (2 ^ 31 + 16) N tag a b c → 0 < tag → tag < 256 → False := fun {tag a b c} r h0 h1 => by
    have e : N = 2147483648 := BitVec.eq_of_toNat_eq (by have := r.lo; have := r.bd; have := r.al; rw [show (2147483648 : W).toNat = 2147483648 from rfl]; omega)
    have q := r.tg
    rw [e, z] at q
    have := congrArg BitVec.toNat (Option.some.inj q)
    rw [Vals.nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this
    omega
  cases h with
  | lit r h1 h2 _ _ => exact go r (by omega) (by omega)
  | bvar r _ => exact go r (by omega) (by omega)
  | sort r _ _ => exact go r (by omega) (by omega)
  | const r _ _ _ => exact go r (by omega) (by omega)
  | app r _ _ _ _ => exact go r (by omega) (by omega)
  | lam r _ _ _ _ => exact go r (by omega) (by omega)
  | pi r _ _ _ _ => exact go r (by omega) (by omega)
  | letE r _ _ _ _ _ _ => exact go r (by omega) (by omega)
  | proj r _ _ _ _ => exact go r (by omega) (by omega)
  | fvar r _ _ _ => exact go r (by omega) (by omega)

/-- The first map of the machine's numbers. -/
def I0 : IdMap := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- The lists of names that there are: the empty one. -/
def nl0 (p : Nat) (ps : List Name) : Prop := p = 0 ∧ ps = []

/-- No level list is saved. -/
def lsp0 : Lsp := ⟨0, fun _ => 0⟩

section
variable {C : Ctx} {m0 : W → W} {φ : HolFfiState σ} {s : St σ} {name : Nat → Name}

/-- What is still zero. -/
theorem Boot.z (h : Boot C m0 φ s) (h0 : Blank m0) {q : W} (a : q.toNat % 8 = 0) (h1 : 2 ^ 30 ≤ q.toNat) (h2 : q.toNat < 335007449088) (h3 : ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744))
    (h4 : q.toNat ≠ 68719476736) (h5 : q.toNat ≠ 68719478784) (h6 : q.toNat ≠ 68719477960) (h7 : ¬ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912)) (o1 : ¬ LbW q) (o2 : ¬ FeW q) (o3 : ¬ LatW q) : s.mem q = 0 :=
  (h.same q o1 o2 o3).trans (h0 q a h1 h2 h3 h4 h5 h6 h7)

/-- … for the areas that nothing of the start touches. -/
theorem Boot.zz (h : Boot C m0 φ s) (h0 : Blank m0) {q : W} (a : q.toNat % 8 = 0)
    (r : ((2 ^ 30 ≤ q.toNat ∧ q.toNat < 2 ^ 32) ∨ 12884901888 ≤ q.toNat ∧ q.toNat < 68719476736) ∨ (86973087760 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ (114890375176 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (119185342464 ≤ q.toNat ∧ q.toNat < 136366260224) ∨ (136367312928 ≤ q.toNat ∧ q.toNat < 138512695296) ∨ (300647711232 ≤ q.toNat ∧ q.toNat < 300647776256) ∨
      (300647777280 ≤ q.toNat ∧ q.toNat < 312995741696) ∨ (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904)) : s.mem q = 0 := by
  refine h.z h0 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun c => ?_) (fun c => ?_) fun c => ?_
  · unfold LbW at c; omega
  · have := c.num; omega
  · unfold LatW LatW0 ScW at c; omega

/-- Single cells that stay zero. -/
def zcL : List W := [68719476792, 68719476800, 68719476808, 68719476840, 68719476848, 68719483136, 68719483400, 68719478448, 68719484776, 68719478848, 68719478856, 68719478864, 68719478624]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- … and single cells. -/
theorem Boot.zc (h : Boot C m0 φ s) (h0 : Blank m0) (q : W) (hq : q ∈ zcL := by decide) : s.mem q = 0 := by
  have go : ∀ q : W, 68719476792 ≤ q.toNat → q.toNat < 68719484777 → q.toNat % 8 = 0 → ¬ LbW q → ¬ FeW q → ¬ LatW q → q.toNat ≠ 68719478784 → q.toNat ≠ 68719477960 → s.mem q = 0 := fun q q1 q2 q3 q4 q5 q6 hx2 hx3 =>
    h.z h0 q3 (by omega) (by omega) (by omega) (by omega) hx2 hx3 (by omega) q4 q5 q6
  simp only [zcL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact go _ (by decide) (by decide) (by decide) (by unfold LbW; decide) (fun c => absurd c.num (by decide)) (by unfold LatW LatW0 ScW; decide) (by decide) (by decide)

theorem Boot.z32 (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) {q : W} (a : q.toNat % 4 = 0)
    (r : ((2 ^ 30 ≤ q.toNat ∧ q.toNat < 2 ^ 32) ∨ 12884901888 ≤ q.toNat ∧ q.toNat < 68719476736) ∨ (86973087760 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ (114890375176 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (119185342464 ≤ q.toNat ∧ q.toNat < 136366260224) ∨ (136367312928 ≤ q.toNat ∧ q.toNat < 138512695296) ∨ (300647711232 ≤ q.toNat ∧ q.toNat < 300647776256) ∨
      (300647777280 ≤ q.toNat ∧ q.toNat < 312995741696) ∨ (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904)) : ld32 C s.mem q = some 0 := by
  have a8 := align8_toNat q
  exact ld32_zero a (hA _ (by omega) (by omega) (by omega)) (h.zz h0 (by omega) (by omega))

theorem Boot.z8 (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) {q : W}
    (r : ((2 ^ 30 ≤ q.toNat ∧ q.toNat < 2 ^ 32) ∨ 12884901888 ≤ q.toNat ∧ q.toNat < 68719476736) ∨ (86973087760 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ (114890375176 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (119185342464 ≤ q.toNat ∧ q.toNat < 136366260224)) : ld8 C s.mem q = some 0 := by
  have a8 := align8_toNat q
  rw [ld8_eq, ite_eq_left (hA _ (by omega) (by omega) (by omega)), h.zz h0 (by omega) (by omega)]
  exact congrArg some (by simp)

/-- The cell of a row of the watch table. -/
theorem Boot.cl (h : Boot C m0 φ s) (hA : DomAll C) (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) (i : Nat) {p : W} {n : Name} (e : (WL[i]?).map WE.cell = some p) (e2 : WNm.getD (i + 1) .anonymous = n) (hi : i < 85) :
    Cell C s.mem p (i + 1) ∧ name (i + 1) = n := by
  obtain ⟨r, r1, r2⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨-, c8⟩ := wl_cell r (List.mem_of_getElem? r1)
  have hc := (wl_cell r (List.mem_of_getElem? r1)).1
  unfold CellW at hc
  rw [r2] at c8 hc
  refine ⟨⟨?_, by omega⟩, (hn (i + 1) (by omega) (by omega)).trans e2⟩
  rw [ld64_at hA _ c8 (by omega) (by omega), ← r2, h.fe.cell i r r1]

theorem Boot.repsI (h : Boot C m0 φ s) (hi : ∀ i j, name i = name j → i = j) : Reps C s.mem (atomsI name) :=
  Stores.Reps.mix (b := atomsI name) (h.reps name hi fun _ x => .natVal x)

theorem Boot.litI (h : Boot C m0 φ s) : LitRep C 0 s.mem (atomsI name) := by
  obtain ⟨N, ⟨n1, n2⟩, hB, -⟩ := h.big
  obtain rfl : N = 1 := by omega
  refine ⟨1, fun _ => 0, fun _ => [], 1, fun _ => 0, fun _ => false, fun _ => [], 127775277056, ⟨{ hB with r1 := fun i a b => absurd b (by omega), hlt := fun i a b => absurd b (by omega), tab := ?_ }, fun i a b => absurd b (by omega), fun i a b => absurd b (by omega), fun i j a b => absurd b (by omega)⟩,
    ⟨Nat.le_refl _, by decide, h.fe.nbl, h.fe.psi, Nat.le_refl _, by decide, by decide, fun i a b => absurd b (by omega), fun i a b => absurd b (by omega), fun i a b => absurd b (by omega), fun i a b => absurd b (by omega), fun i j a b => absurd b (by omega), ?_⟩,
    ⟨fun x => ⟨fun q => q.2, fun q => ⟨rfl, q⟩⟩, fun x _ => rfl, fun x => ⟨fun q => absurd q.1 (by decide), fun q => absurd q.2 (by omega)⟩, fun x a b => absurd b (by omega),
      fun x => ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1.2 (by omega)⟩, fun x a b => absurd b (by omega), fun x => ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1.2 (by omega)⟩, fun x a b => absurd b (by omega), fun k x q => .inl q.1⟩⟩
  · obtain ⟨ib, b, nb, bits, slots, q1, q2, q3, q4⟩ := hB.tab
    exact ⟨ib, b, nb, bits, slots, q1, q2, q3, fun x => ⟨fun ⟨i, a, b, _⟩ => absurd b (by omega), fun q => by obtain ⟨i, a, b, _⟩ := (q4 x).2 q; omega⟩⟩
  · obtain ⟨ib, b, nb, bits, slots, q1, q2, q3, q4⟩ := (show T8.Set8 C s.mem aL pL 27 (fun _ => False) 0 from h.fe.tabs nBLOB (by decide))
    exact ⟨ib, b, nb, bits, slots, q1, q2, q3, fun x => ⟨fun ⟨i, a, b, _⟩ => absurd b (by omega), fun q => ((q4 x).2 q).elim⟩⟩

theorem Boot.leqI (h : Boot C m0 φ s) : LeqRep C s.mem (atomsI name) := by
  have e : s.mem 68719477904 = 149786984456 := h.lvnf
  refine ⟨⟨?_, ?_, ?_, fun _ => 0, h.lvt nLVNF (by decide), fun k q => absurd rfl q⟩, ⟨fun _ => 0, h.lvt nLVEQ (by decide), fun k q => absurd rfl q⟩⟩
  all_goals (rw [show s.mem 68719477904 = 149786984456 from e]; decide)

theorem Boot.litc (h : Boot C m0 φ s) (hA : DomAll C) (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) : ∀ p N, (p, N) ∈ litCells → ∃ c, s.mem p = nw c ∧ 0 < c ∧ c < 2 ^ 27 ∧ name c = N := by
  have go : ∀ (i : Nat) {p : W} {n : Name}, (WL[i]?).map WE.cell = some p → WNm.getD (i + 1) .anonymous = n → i < 85 → ∃ c, s.mem p = nw c ∧ 0 < c ∧ c < 2 ^ 27 ∧ name c = n := fun i p n e1 e2 hi => by
    obtain ⟨r, r1, r2⟩ := Option.map_eq_some_iff.mp e1
    exact ⟨i + 1, by rw [← r2]; exact h.fe.cell i r r1, by omega, by omega, (h.cl hA hn i e1 e2 hi).2⟩
  intro p N hx
  simp only [litCells, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go 1 rfl rfl (by decide)
  · exact go 2 rfl rfl (by decide)
  · exact go 3 rfl rfl (by decide)
  · exact go 33 rfl rfl (by decide)
  · exact go 34 rfl rfl (by decide)
  · exact go 38 rfl rfl (by decide)
  · exact go 39 rfl rfl (by decide)
  · exact go 40 rfl rfl (by decide)
  · exact go 41 rfl rfl (by decide)
  · exact go 42 rfl rfl (by decide)
  · exact go 43 rfl rfl (by decide)
  · exact go 44 rfl rfl (by decide)
  · exact go 30 rfl rfl (by decide)
  · exact go 31 rfl rfl (by decide)

set_option maxRecDepth 8000 in
theorem Boot.cfgT (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) (hr : RetOk φ instrName) (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) : CfgTab C s.mem s.ffi (atomsI name) cfgI (fsI name).ct := by
  have cl := fun i {p n} e1 e2 hi => h.cl (name := name) hA hn i (p := p) (n := n) e1 e2 hi
  have fl : ∀ q : W, q.toNat % 8 = 0 → 2 ^ 31 ≤ q.toNat → q.toNat < 335007449088 → s.mem q = 0 → Flag C s.mem q false := fun q g1 g2 g3 g4 => ⟨0, (ld64_at hA _ g1 g2 g3).trans (congrArg some g4), fun _ => rfl, fun _ => rfl⟩
  have c1 : ∀ i {p : W} {n : Name}, (WL[i]?).map WE.cell = some p → WNm.getD (i + 1) .anonymous = n → i < 85 → Cell C s.mem p (i + 1) := fun i p n e1 e2 hi => (h.cl hA hn i e1 e2 hi).1
  refine ⟨hr.same h.ffi, fl _ (by decide) (by decide) (by decide) (h.zc h0 _), fl _ (by decide) (by decide) (by decide) (h.zc h0 _), h.cl hA hn 2 rfl rfl (by decide), h.cl hA hn 3 rfl rfl (by decide), ⟨c1 21 rfl rfl (by decide), (h.cl hA hn 21 rfl rfl (by decide)).2, by decide⟩, ⟨c1 22 rfl rfl (by decide), (h.cl hA hn 22 rfl rfl (by decide)).2, by decide⟩,
    fun i N hN => ?_, ⟨36, h.cl hA hn 35 rfl rfl (by decide)⟩, ⟨37, h.cl hA hn 36 rfl rfl (by decide)⟩, h.cl hA hn 30 rfl rfl (by decide), h.cl hA hn 33 rfl rfl (by decide), ⟨false, 32, fl _ (by decide) (by decide) (by decide) (h.zc h0 _), c1 31 rfl rfl (by decide), rfl⟩, ⟨35, c1 34 rfl rfl (by decide), rfl⟩,
    c1 39 rfl rfl (by decide), c1 40 rfl rfl (by decide), c1 41 rfl rfl (by decide), c1 43 rfl rfl (by decide), c1 44 rfl rfl (by decide), c1 46 rfl rfl (by decide), c1 47 rfl rfl (by decide), c1 32 rfl rfl (by decide), c1 1 rfl rfl (by decide), (h.cl hA hn 32 rfl rfl (by decide)).2, (h.cl hA hn 1 rfl rfl (by decide)).2, rfl⟩
  have e : opNs = (WNm.drop 5).take 14 := rfl
  have i14 : i < 14 := (List.getElem?_eq_some_iff.mp hN).1
  have w : ∀ i, i < 14 → (WL[i + 4]?).map WE.cell = some (68719477272 + nw i <<< (3 : Nat)) := by decide
  rw [e, List.getElem?_take, ite_eq_left i14, List.getElem?_drop, Nat.add_comm] at hN
  obtain ⟨q1, q2⟩ := h.cl hA hn (i + 4) (n := N) (w i i14) (by rw [List.getD_eq_getElem?_getD, hN]; rfl) (by omega)
  exact ⟨i + 4 + 1, q1, q2, by omega⟩

theorem Boot.ctI (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) (P : SPar) (hP : P.nm = nl0) : CtTab C P (fun _ => 0) (fun _ => 0) 0 s.mem I0 (atomsI name) (fsI name).ct := fun c hc => by
  have a1 : (98784247808 + nw c <<< (2 : Nat) : W).toNat = 98784247808 + 4 * c := by
    have e : (nw c).toNat = c := Vals.nw_toNat (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, show (98784247808 : W).toNat = 98784247808 from rfl]; omega
  have z4 : ∀ q : W, q.toNat % 4 = 0 → 94489280512 ≤ q.toNat → q.toNat < 94489280640 → ld32 C s.mem q = some 0 := fun q a a1 a2 => h.z32 hA h0 a (by omega)
  have z8 : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 94489280640 → ld8 C s.mem q = some 0 := fun q a1 a2 => h.z8 hA h0 (by omega)
  refine ⟨0, h.z32 hA h0 (by omega) (by omega), ?_⟩
  have ec : (fsI name).ct c = {} := rfl
  rw [ec]
  exact {
    pool := ⟨fun q => absurd q (by decide), fun q => absurd rfl q, fun q => absurd q (by decide)⟩
    ctnf := fun q => absurd q (by decide)
    cts := fun q => absurd q (by decide)
    dfn := fun q => absurd q (by decide)
    lt := by decide
    kind := ⟨z8 _ (by decide) (by decide), by decide⟩
    flags := ⟨0, z8 _ (by decide) (by decide), by decide, by decide⟩
    arity := ⟨z4 _ (by decide) (by decide) (by decide), by decide⟩
    nlps := ⟨z4 _ (by decide) (by decide) (by decide), by decide⟩
    lps := ⟨z4 _ (by decide) (by decide) (by decide), by show P.nm 0 []; rw [hP]; exact ⟨rfl, rfl⟩⟩
    tbl := (fun _ _ _ _ q => nomatch q)
    val := fun q => absurd q (by decide)
    ctor := fun q => absurd q (by decide)
    ind := fun q => absurd q (by decide)
    gen := fun q => absurd rfl q
    bod := fun q => absurd rfl q
    recu := fun q => absurd q (by decide) }

theorem Boot.stat (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) (hr : RetOk φ instrName) (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) (P : SPar) (hP : P.nm = nl0) (hF : P.fe = s.mem) (slot : Nat → Nat → Nat) (cmp : LvlCmp) :
    Stat C P (fun _ => 0) (fun _ => 0) 0 slot cmp s.mem s.ffi I0 (fsI name) where
  leq := h.leqI
  ct := h.ctI hA h0 P hP
  cfg := ⟨h.cfgT hA h0 hr hn, fun q _ => by rw [hF]⟩
  more := ⟨(fun _ _ _ _ _ q => nomatch q), (fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩), (fun _ _ => Nat.pow_pos (by decide)), rfl⟩
  cls := fun c _ q => absurd rfl q
  ci := fun c c' w _ _ q => absurd rfl q
  ar := fun c _ q => absurd rfl q
  nhi := fun n q => absurd q (Nat.not_lt_zero n)

section
variable {X : MlS → W → St σ → Prop}

theorem Boot.pre (h : Boot C m0 φ s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h0 : Blank m0) (hr : RetOk φ instrName) (hd : DropOk φ relName) (hi : ∀ i j, name i = name j → i = j)
    (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) (cmp : LvlCmp) :
    EPre (lvlSvc hctx hA.domL hX (fun _ _ => 0) ⟨nl0, 0, s.mem⟩) (recSvc hctx hA hX (fun _ _ => 0) ⟨nl0, 0, s.mem⟩ (fun _ => 0) (fun _ => 0) 0 cmp [] lsp0) 0 gh0 143881404416 s I0 (fsI name) := by
  obtain ⟨m1, p1, p2, p3⟩ := h.post
  have n0 : ∀ (n : Nat) (e : NM.L2.NEnt), (fsI name).nodes[n]? = some e → False := fun n e h => by
    have h : (#[] : Array NM.L2.NEnt)[n]? = some e := h
    simp at h
  have hL : RepsN C ⟨nl0, 0, s.mem⟩ s.mem (atomsI name) := ⟨h.repsI hi, fun p ps q => ⟨by rw [q.1]; exact Nat.zero_lt_one, .inl q⟩, h.litI⟩
  have hC : ld64 C s.mem GCHP = some 0 := (ld64_at hA _ (by decide) (by decide) (by decide)).trans (congrArg some h.cheap)
  have dm : ∀ a : W, a.toNat % 8 = 0 → (AreaC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → C.dom a = true := fun a a8 ha => by
    have hs1 : SSBn = 143881404416 := rfl
    have hs2 : SSE = 148176367616 := rfl
    rcases ha with c | c | c | c | rfl | rfl
    · unfold AreaC at c; exact hA a a8 (by omega) (by omega)
    · unfold AreaL at c; exact hA a a8 (by omega) (by omega)
    · unfold AreaK at c; exact hA a a8 (by omega) (by omega)
    · unfold AreaT at c; exact hA a a8 (by omega) (by omega)
    · exact hA _ (by decide) (by decide) (by decide)
    · exact hA _ (by decide) (by decide) (by decide)
  exact epre_start (L := lvlSvc hctx hA.domL hX (fun _ _ => 0) ⟨nl0, 0, s.mem⟩) p1 hA.reg ⟨fun a a1 a2 a3 => hA a a1 (by omega) (by omega), hA _ (by decide) (by decide) (by decide), hA _ (by decide) (by decide) (by decide), fun a a1 a2 a3 => hA a a1 (by omega) (by omega), fun a a1 a2 a3 => hA a a1 (by omega) (by omega)⟩ ⟨fun a a1 a2 a3 => hA a a1 (by omega) (by omega), hA _ (by decide) (by decide) (by decide)⟩ h.tyb rfl (fun _ _ => rfl) fsI_fresh atomsI_ok (fsI_inv hi).wf.nodes
    ⟨rfl, by decide, fun n q => absurd q (Nat.not_lt_zero n), fun n q => absurd q (Nat.not_lt_zero n), fun n e q => (n0 n e q).elim, fun n e q => (n0 n e q).elim, fun n e q => (n0 n e q).elim, fun n q => absurd q (Nat.not_lt_zero n)⟩ (fun n q => absurd q (Nat.not_lt_zero n)) (fun n _ q => absurd q (Nat.not_lt_zero n)) hL p2 p3
    ⟨fun w s => hE w s, dm, fun i n _ q => absurd q (Nat.not_lt_zero n)⟩ ⟨by decide, by decide, by decide⟩ h.gss (hd.same h.ffi) (tb_start hA p1 fsI_fresh (h.stat hA h0 hr hn ⟨nl0, 0, s.mem⟩ rfl rfl _ cmp) hC lsp0 rfl
      (.of (.zero (fun q q8 hq => by have := AreaMa.num hq; exact hA q q8 (by omega) (by omega)) (fun q q8 hq q1 => by
        have hq := AreaMa.num hq
        have q1 : q.toNat ≠ 68719479296 := fun x => q1 (BitVec.eq_of_toNat_eq x)
        exact h.z h0 q8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun c => by unfold LbW at c; omega) (fun c => by have := c.num; omega) fun c => by unfold LatW LatW0 ScW at c; omega) p1.mp) (fsI_inv hi).wf))

/-- No node is there: the invariant of the nodes. -/
theorem Boot.frI (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) : FrS C s.mem (atomsI name) (2 ^ 31 + 16) Env.empty := by
  have z := h.z8 hA h0 (q := (2147483648 : W) + 12) (.inl (by decide))
  have nD : ∀ {N : W} {t : Expr}, Den C s.mem (atomsI name) (2 ^ 31 + 16) N t → False := noDen z
  have nc : ∀ c, c < 2 ^ 27 → (98784247808 + nw c <<< (2 : Nat) : W).toNat = 98784247808 + 4 * c := fun c hc => by
    have e : (nw c).toNat = c := Vals.nw_toNat (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, show (98784247808 : W).toNat = 98784247808 from rfl]; omega
  refine ⟨⟨fun c hc => ?_, ⟨?_, ?_, ?_, h.litc hA hn⟩, fun N t q => (nD q).elim, by decide, fun N n1 n2 n0 => .inl ?_⟩, fun N t q => (nD q).elim, fun N t q => (nD q).elim, fun N t q => (nD q).elim, h.fe.tabs nRWT (by decide), ⟨_, h.tabs nTPN (by decide)⟩⟩
  · have a1 := nc c hc
    exact ⟨0, 0, h.z32 hA h0 (by omega) (by omega), h.z8 hA h0 (by decide), ⟨fun q => absurd rfl q, fun q => nomatch q⟩, by decide, by decide⟩
  · rw [h.zc h0 _]; exact ⟨fun q => absurd rfl q, fun q => nomatch q⟩
  · rw [h.zc h0 _]; exact ⟨fun q => absurd rfl q, fun q => nomatch q⟩
  · rw [h.zc h0 _]; exact ⟨fun q => absurd rfl q, fun q => nomatch q⟩
  · have a1 := (okA_nat n1 n2).1
    exact h.z8 hA h0 (by omega)

theorem Boot.ndI (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) : ∃ cnt ps n P sl hn, NdF C s.mem (atomsI name) Env.empty (2 ^ 31 + 16) cnt ps n P sl hn := by
  have z := h.z8 hA h0 (q := (2147483648 : W) + 12) (.inl (by decide))
  have nD : ∀ {N : W} {t : Expr}, Den C s.mem (atomsI name) (2 ^ 31 + 16) N t → False := noDen z
  obtain ⟨hn, n1, n2, n3, n4⟩ := h.fe.hn
  obtain ⟨ib, b, nb, bits, slots, q1, q2, q3, q4⟩ := (show T8.Set8 C s.mem dPS pPS 17 (fun _ => False) 0 from h.fe.tabs nPSET (by decide))
  refine ⟨1, fun _ => [], 1, 0, fun _ => 0, hn, rfl, fun N t q => (nD q).elim, ⟨⟨by decide, by decide, h.fe.nps, h.zc h0 _, by decide, rfl, fun i a b => absurd b (by omega), ib, b, nb, bits, slots, q1, q2, fun j x q => ((q4 x).2 ⟨j, q⟩).elim⟩, fun k hk => .inl ?_, fun l hl v hv => .inl ?_, fun j hj v hv => .inl ?_, fun _ _ _ => rfl⟩,
    ?_, ⟨_, h.fe.tabs nXFT (by decide)⟩, ⟨⟨⟨fun j => .inl rfl, fun j j' q => absurd rfl q, fun n a b => absurd b (by omega), fun j _ => rfl, by decide, by omega, by omega, fun n n' a b => absurd b (by omega)⟩, fun j hj => ?_, n2, n3⟩, fun n a b => absurd b (by omega), by decide, n1, n4, ?_, h.fe.nd⟩⟩
  · have e : (nw k).toNat = k := Vals.nw_toNat (by omega)
    have a1 : (ceA k).toNat = 136365211648 + 8 * k := by
      unfold ceA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, show (136365211648 : W).toNat = 136365211648 from rfl]; omega
    exact h.zz h0 (by omega) (by omega)
  · have e : (nw l).toNat = l := Vals.nw_toNat (by omega)
    have a1 : (LVM l).toNat = 124554051584 + 4 * l := by
      unfold LVM; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, show (124554051584 : W).toNat = 124554051584 from rfl]; omega
    exact Option.some.inj (hv.symm.trans (h.z32 hA h0 (by omega) (by omega)))
  · have e : (nw j).toNat = j := Vals.nw_toNat (by omega)
    have a1 : (LSM j).toNat = 125627793408 + 4 * j := by
      unfold LSM; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, show (125627793408 : W).toNat = 125627793408 from rfl]; omega
    exact Option.some.inj (hv.symm.trans (h.z32 hA h0 (by omega) (by omega)))
  · unfold WmN; rw [h.zc h0 _]; decide
  · have a1 := slA_nat hj
    exact h.z32 hA h0 (by omega) (by omega)
  · unfold Nd.limF; split <;> omega

/-- **The first invariant.** -/
theorem Boot.finv (h : Boot C m0 φ s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h0 : Blank m0) (hr : RetOk φ instrName) (hd : DropOk φ relName) (hk : KpF φ) (hi : ∀ i j, name i = name j → i = j)
    (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) (hj : ∃ v, name 0 = .num .anonymous v) (hroom : ∀ L : List Name, ∃ p, p ∉ L ∧ ∀ i, name i ≠ p) (cmp : LvlCmp) :
    FInv hctx hA hX (fun _ _ => 0) cmp (2 ^ 31 + 16) 86 Env.empty ⟨nl0, 0, s.mem⟩ (fun _ => 0) (fun _ => 0) 0 gh0 143881404416 s I0 (fsI name) (fsI name) [] lsp0 := by
  have z := h.z8 hA h0 (q := (2147483648 : W) + 12) (.inl (by decide))
  have n0 : ∀ (n : Nat) (e : NM.L2.NEnt), (fsI name).nodes[n]? = some e → False := fun n e h => by
    have h : (#[] : Array NM.L2.NEnt)[n]? = some e := h
    simp at h
  exact {
    pre := h.pre hctx hA hX hE h0 hr hd hi hn cmp
    fr := h.frI hA h0 hn
    ct := fsI_ct hn
    inj := atomsI_inj hi
    lt := fun n e x q => (n0 n e q).elim
    nam := ⟨fun a b _ _ q => hi a b q, by decide, fun c hc => by
      have e : (nw c).toNat = c := Vals.nw_toNat (by omega)
      have a1 : (115964116992 + nw c <<< (4 : Nat) + 8 : W).toNat = 115964116992 + 16 * c + 8 := watch_nat (by omega)
      refine ⟨_, ld64_at hA _ (by omega) (by omega) (by omega), fun q => ?_⟩
      by_cases c0 : c = 0
      · subst c0
        show NM.L2.special (name 0) = false ∧ name 0 ∉ watchedNames
        obtain ⟨v, hv⟩ := hj
        rw [hv]
        have := num_plain v
        exact ⟨by cases e : NM.L2.special (.num .anonymous v) with | false => exact e | true => exact absurd (.inl e) this, fun q => this (.inr q)⟩
      · have w := h.fe.wat c (by omega) hc
        unfold nmr at w
        rw [w] at q
        exact absurd (congrArg BitVec.toNat q) (by rw [e]; exact c0)⟩
    room := hroom
    cin := by
      have zz : ∀ c, c < 2 ^ 27 → ld32 C s.mem (cxC c) = some 0 := fun c hc => by
        have a1 : (cxC c).toNat = 98784247808 + 4 * c := by
          unfold cxC; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Vals.nw_toNat (by omega), show (98784247808 : W).toNat = 98784247808 from rfl]; omega
        exact h.z32 hA h0 (by omega) (by omega)
      refine ⟨0, (ld64_at hA _ (by decide) (by decide) (by decide)).trans (congrArg some (h.zc h0 _)), by decide, fun c hc => ⟨0, zz c hc, by decide⟩, fun c c' i a1 a2 a3 a4 a5 _ => ?_⟩
      have := congrArg BitVec.toNat (Option.some.inj ((zz c a1).symm.trans a5))
      rw [Vals.nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
    tok := fun c _ q => absurd rfl q
    tbl0 := fun _ _ => rfl
    bB := by decide
    hi := fun n q => absurd q (Nat.not_lt_zero n)
    mono := fun i j _ q => absurd q (Nat.not_lt_zero j)
    den := fun N a b c => absurd b (by omega)
    sur := fun N t q => (noDen z q).elim
    nd := h.ndI hA h0
    z := z
    cano := fun N k a b c q _ r => absurd r.bd (by have := r.al; omega)
    near := .refl _
    car := fsI_car hi
    drop := hd.same h.ffi
    stat := hk.same h.ffi
    xo := ⟨by rw [h.xd]; decide, fun t ht => by
      simp only [xTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨_, h.tabs nXAB (by decide)⟩
      · exact ⟨_, h.tabs nXRB (by decide)⟩
      · exact ⟨_, h.tabs nXSC (by decide)⟩
      · exact ⟨_, h.tabs nXSB (by decide)⟩⟩
    rul := ⟨1, (ld64_at hA _ (by decide) (by decide) (by decide)).trans (congrArg some h.fe.c2), by decide, fun c _ q => absurd (show (0 : Nat) = 6 from q) (by decide), fun T tc np nf nl q => nomatch q⟩
    cxn := by rw [h.fe.c1]; decide
    core := h.core _ }

/-- The constants of the reader before the first text. -/
def RdC.zero (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (cmp : LvlCmp) (f : Nat → Name) (m : W → W) : RdC σ C X where
  hctx := hctx
  hA := hA
  hX := hE 11
  hP := hE 15
  hD := hE 17
  hI := hE 1
  cmp := cmp
  env := Env.empty
  Lp := fun _ => 0
  Rl := fun _ => 0
  b := 143881404416
  g := fsI f
  lz := []
  c := lsp0
  f := f
  Ok := fun _ => True
  nb := 0
  x0 := 0
  y0 := 0
  Pv := fun _ _ _ => True
  hPv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  m0 := m
  tlo := 69793218560
  tl0 := ⟨Nat.le_refl _, by decide⟩
  nl := nl0
  n0 := 0
  Gd := fun _ _ => True
  hGd := fun _ _ _ _ _ _ _ => trivial
  hOk := fun _ _ _ _ _ => trivial

/-- The names' table before the first text: the watched names. -/
def smW : Sm := { K := Kw, nn := 86, ix := fun i => if i = 0 then 1 else 0, N := 1 }

/-- **The reader's invariant before the first text.** -/
theorem Boot.bs (h : Boot C m0 φ s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h0 : Blank m0) (hr : RetOk φ instrName) (hd : DropOk φ relName) (hk : KpF φ) (hi : ∀ i j, name i = name j → i = j)
    (hN : NmD Kw 86 name) (hroom : ∀ L : List Name, ∃ p, p ∉ L ∧ ∀ i, name i ≠ p) (cmp : LvlCmp) :
    Bs (RdC.zero hctx hA hE cmp name s.mem) smW s (fun _ _ => 0) (2 ^ 31 + 16) ⟨nl0, 0, s.mem⟩ 0 gh0 I0 (fsI name) 0 1 {} (IdTable.singleton .zero) := by
  have hn := wl_name hN (Nat.le_refl _) fun _ _ _ => rfl
  have nx : ∀ i, i < 268435456 → (nmxA i).toNat = 114890375168 + 4 * i := fun i hi => nmxA_nat (by omega)
  have lx : ∀ i, i < 134217728 → (ll1A i).toNat = 113816633344 + 4 * i := fun i hi => by
    unfold ll1A; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Vals.nw_toNat (by omega), show (113816633344 : W).toNat = 113816633344 from rfl]; omega
  exact {
    inv := h.finv hctx hA (hE 11) hE h0 hr hd hk hi hn hN.z0 hroom cmp
    name := rfl
    nl := rfl
    tab := h.fe.tab
    ix := fun i hi => by
      have e := nx i hi
      have d0 : C.dom 114890375168 = true := hA _ (by decide) (by decide) (by decide)
      show ld32 C s.mem (nmxA i) = some (nw (if i = 0 then 1 else 0)) ∧ (if i = 0 then 1 else 0) < 86
      by_cases i0 : i = 0
      · subst i0
        rw [ite_eq_left rfl]
        refine ⟨?_, by decide⟩
        rw [show nmxA 0 = 114890375168 from rfl, ld32_lo C _ _ (by decide), ite_eq_left d0, h.fe.nmx]; rfl
      · rw [ite_eq_right i0]
        refine ⟨?_, by decide⟩
        by_cases i1 : i = 1
        · subst i1
          rw [show nmxA 1 = 114890375172 from rfl, ld32_hi C _ _ (by decide), show align8 114890375172 = 114890375168 from by decide, ite_eq_left d0, h.fe.nmx]; rfl
        · exact h.z32 hA h0 (by omega) (by omega)
    z := rfl
    nd := hN
    inj := hi
    kn := fun n q => by
      obtain ⟨i, i1, i2, i3⟩ := wl_known q
      exact ⟨i, i2, (hn i (by omega) i2).trans i3⟩
    w0 := h.fe.w0
    ex := .none (h.zc h0 _) fun i q => by have := Nd.xiA_nat (i := i) q; exact h.z32 hA h0 (by omega) (by omega)
    lv := .start h.fe.nlv ⟨0, h.z32 hA h0 (by decide) (by decide), Nat.zero_lt_one, rfl⟩ ⟨0, by decide, h.z32 hA h0 (by decide) (by decide), fun q => absurd rfl q⟩
      fun i _ q => by have := lx i q; exact h.z32 hA h0 (by omega) (by omega)
    cls := h.fe.cls }

theorem Boot.l1z (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) : L1z C s.mem := by
  refine ⟨fun i hi => ?_, fun i _ hi => ?_⟩
  · have := Nd.xiA_nat hi; exact h.z32 hA h0 (by omega) (by omega)
  · have : (ll1A i).toNat = 113816633344 + 4 * i := by
      unfold ll1A; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Vals.nw_toNat (by omega), show (113816633344 : W).toNat = 113816633344 from rfl]; omega
    exact h.z32 hA h0 (by omega) (by omega)

/-- No pin is there. -/
theorem Boot.pa (h : Boot C m0 φ s) (hA : DomAll C) (h0 : Blank m0) (Dn : W → Expr → Prop) : PaI C s.mem Dn := by
  refine ⟨fun x k h1 h2 => ?_, ⟨0, by decide, h.zc h0 _⟩, ⟨0, h.zc h0 _, .inl (by decide)⟩⟩
  have e : ∀ o, o % 4 = 0 → o < 4096 → ld32 C s.mem (nw (ptB x k + o)) = some 0 := fun o o1 o2 => by
    have : (nw (ptB x k + o)).toNat = ptB x k + o := nw64 (by unfold ptB; omega)
    unfold ptB at this ⊢
    exact h.z32 hA h0 (by omega) (by omega)
  exact ⟨⟨0, e 0 (by decide) (by decide), .inl rfl⟩, ⟨0, by decide, e 4 (by decide) (by decide), fun j q => absurd q (Nat.not_lt_zero j)⟩, ⟨0, by decide, e 8 (by decide) (by decide), fun j q => absurd q (Nat.not_lt_zero j)⟩⟩

/-- The names that the pins need are at their cells. -/
theorem Boot.pcell (h : Boot C m0 φ s) (hA : DomAll C) (hN : NmD Kw 86 name) : ∀ a n, (a, n) ∈ pinCells → ∃ i, i < 86 ∧ ld64 C s.mem a = some (nw i) ∧ name i = n := fun a n q => by
  obtain ⟨i, r, i1, i2, i3, i4⟩ := pin_wl a n q
  have hn := wl_name hN (Nat.le_refl _) fun _ _ _ => rfl
  obtain ⟨c1, c2⟩ := h.cl hA hn i (by rw [i2]; exact congrArg some i3) i4 i1
  exact ⟨i + 1, by omega, c1.1, c2⟩
end
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Boot.bs
#print axioms ConPanqueque.Lift.Front.Boot.pa
#print axioms ConPanqueque.Lift.Front.Boot.pcell
