import ConPanqueque.Lift.Trial.BkGa

/-!
# Trial: the loops of `nest_cont_new`

`Kx.Grp`: the arrays of a group.  `Kx.growRun`: the group grows by the mates.  `Kx.actRun`: its keys become active.
`Kx.accRun`: its keys are accepted.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 s' : St σ}

/-- **The group `g`**: the names at `gn`, the types at `gt`, room for `n`. -/
structure Kx.Grp (x : Kx V G g0 s) (gn gt : W) (n : Nat) (g : List (Name × Expr)) : Prop where
  bn : x.Buf gn n
  ap : gn.toNat + 4 * n ≤ gt.toNat
  bt : x.Buf gt n
  ln : g.length ≤ n
  nn : ∀ j (h : j < g.length), ∃ w, ld32 C s.mem (ad4 gn j) = some w ∧ x.Nm w g[j].1
  tt : ∀ j (h : j < g.length), ∃ w, ld32 C s.mem (ad4 gt j) = some w ∧ x.D w g[j].2

theorem Kx.Grp.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {gn gt : W} {n : Nat} {g : List (Name × Expr)} (h : x.Grp gn gt n g) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) : y.Grp gn gt n g := by
  have h1 := h.ln
  refine ⟨hl.buf h.bn, h.ap, hl.buf h.bt, h1, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨w, w1, w2⟩ := h.nn j hj
    obtain ⟨-, a2, a3, a4, -⟩ := ar_at h.bn.1 h.bn.2.1 h.bn.2.2 x.th x.t8 (Nat.lt_of_lt_of_le hj h1)
    exact ⟨w, (ld32_congr a2 (hl.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans w1, hl.nm w2⟩
  · obtain ⟨w, w1, w2⟩ := h.tt j hj
    obtain ⟨-, a2, a3, a4, -⟩ := ar_at h.bt.1 h.bt.2.1 h.bt.2.2 x.th x.t8 (Nat.lt_of_lt_of_le hj h1)
    exact ⟨w, (ld32_congr a2 (hl.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans w1, hl.den w2⟩

theorem Kx.Grp.nma {x : Kx V G g0 s} {gn gt : W} {n : Nat} {g : List (Name × Expr)} (h : x.Grp gn gt n g) : x.Nma gn (g.map (·.1)) := by
  have h1 := h.ln
  refine ⟨⟨h.bn.1, h.bn.2.1, by rw [List.length_map]; have := h.bn.2.2; omega⟩, fun j hj => ?_⟩
  rw [List.length_map] at hj
  rw [List.getElem_map]; exact h.nn j hj

theorem Kx.Grp.ts {x : Kx V G g0 s} {gn gt : W} {n : Nat} {g : List (Name × Expr)} (h : x.Grp gn gt n g) : x.Ts gt (g.map (·.2)) := by
  refine Kx.Fil.ts (n := n) (S := fun j => j < g.length) (f := fun j => (g.map (·.2)).getD j (.sort .zero)) ⟨h.bt, fun j _ hj => ?_⟩ (by rw [List.length_map]; exact h.ln) (fun j hj => by rwa [List.length_map] at hj) fun j hj => getDE hj
  obtain ⟨w, w1, w2⟩ := h.tt j hj
  refine ⟨w, w1, w2.lt32, ?_⟩
  have hj : j < g.length := hj
  show x.D w ((g.map (·.2)).getD j (.sort .zero))
  rw [← getDE (by rw [List.length_map]; exact hj), List.getElem_map]; exact w2

/-- **One more member.** -/
theorem Kx.Grp.push {x : Kx V G g0 s} {gn gt : W} {n : Nat} {g : List (Name × Expr)} (h : x.Grp gn gt n g) (hn : g.length < n) {c ty : W} {I : Name} {T : Expr} (hc : x.Nm c I) (ht : x.D ty T) :
    ∃ m1, ConPanqueque.Lift.st32 C s.mem (ad4 gn g.length) c = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (ad4 gt g.length) ty = some m2 ∧
      ∃ y : Kx V G g0 (⟨m2, s.clock, s.ffi⟩ : St σ), x.Le (gn.toNat / 8 * 8) NoW y ∧ y.top = x.top ∧ y.Grp gn gt n (g ++ [(I, T)]) := by
  obtain ⟨⟨b1, b2, b3⟩, ap, ⟨c1, c2, c3⟩, ln, nn, tt⟩ := h
  have hx := x.th
  have an : ∀ {i}, i < n → (ad4 gn i).toNat = gn.toNat + 4 * i := fun hi => ad4_toNat (by omega)
  have at' : ∀ {i}, i < n → (ad4 gt i).toNat = gt.toNat + 4 * i := fun hi => ad4_toNat (by omega)
  have e1 := an hn; have e2 := at' hn
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun h q => h (congrArg _ q)
  obtain ⟨m1, p1, r1, g1, y1, l1, t1, -⟩ := x.st32 (Z := NoW) (k := gn.toNat / 8 * 8) (a := ad4 gn g.length) c (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, r2, g2, y2, l2, t2, -⟩ := y1.st32 (Z := NoW) (k := gn.toNat / 8 * 8) (a := ad4 gt g.length) ty (by omega) (by omega) (by omega) (by omega)
  have L := l1.trans l2 (Nat.le_refl _)
  refine ⟨m1, p1, m2, p2, y2, L, t2.trans t1, ⟨b1, b2, by have t2 : y2.top = y1.top := t2; have t1 : y1.top = x.top := t1; omega⟩, ap, ⟨c1, c2, by have t2 : y2.top = y1.top := t2; have t1 : y1.top = x.top := t1; omega⟩, by rw [List.length_append]; exact hn, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases q : j < g.length
    · rw [List.getElem_append_left q]
      obtain ⟨w, w1, w2⟩ := nn j q
      have := an (Nat.lt_trans q hn)
      exact ⟨w, (g2 _ (by omega) (ne (by omega))).trans ((g1 _ (by omega) (ne (by omega))).trans w1), L.nm w2⟩
    · obtain rfl : j = g.length := by rw [List.length_append, List.length_singleton] at hj; omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨c, (g2 _ (by omega) (ne (by omega))).trans (by rw [r1, lo32_small hc.lt]), L.nm hc⟩
  · by_cases q : j < g.length
    · rw [List.getElem_append_left q]
      obtain ⟨w, w1, w2⟩ := tt j q
      have := at' (Nat.lt_trans q hn)
      exact ⟨w, (g2 _ (by omega) (ne (by omega))).trans ((g1 _ (by omega) (ne (by omega))).trans w1), L.den w2⟩
    · obtain rfl : j = g.length := by rw [List.length_append, List.length_singleton] at hj; omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨ty, by rw [r2, lo32_small ht.lt32], L.den ht⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Is the name in the group?** -/
theorem Kx.dupRun (x : Kx V G g0 s) {gn gt : W} {n : Nat} {g : List (Name × Expr)} (h : x.Grp gn gt n g) (hn : n < 2 ^ 32) {v i : W} {I : Name} (hv : x.Nm v I) {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → Q (SR.norm (nw g.length :: obw (decide (I ∈ g.map (·.1))) :: v :: i :: nw g.length :: gt :: gn :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 6 0 + x.getD 0 0 <<< (2 : Nat))) fun v => (if v = x.getD 2 0 then PM.pure (SR.norm (x.set 1 1)) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))
      (0 :: 0 :: v :: i :: nw g.length :: gt :: gn :: r)) Q X s := by
  have hln := h.ln
  refine wp_count (a := 0) (b := 4) (n := g.length) (by omega) (fun k vs s5 => k ≤ g.length ∧ ∃ y : Kx V G g0 s5, vs = nw k :: obw (decide (I ∈ (g.map (·.1)).take k)) :: v :: i :: nw g.length :: gt :: gn :: r ∧ x.Le x.top NoW y)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, by simp [obw]; rfl, .refl _⟩
  · rintro k vs s5 hk ⟨-, y, rfl, y1⟩
    obtain ⟨w, w1, w2⟩ := (h.move y1 (Nat.le_refl _)).nn k hk
    have e := y.nm_iff w2 (y1.nm hv)
    have hs : (I ∈ (g.map (·.1)).take (k + 1)) ↔ (I ∈ (g.map (·.1)).take k ∨ I = g[k].1) := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_map]; exact hk), List.mem_append, List.mem_singleton, List.getElem_map]
    have yd : x.Le x.top NoW y.dec := y1.trans y.le_dec y1.top
    refine wp_ev w1 (wp_seqS (wp_ite (fun q => wp_pure (wp_pure ⟨hk, y.dec, ?_, yd⟩)) fun q => wp_pure (wp_pure ⟨hk, y.dec, ?_, yd⟩)))
    · have q : I = g[k].1 := (e.1 q).symm
      show (nw k + 1) :: 1 :: _ = _
      rw [nw_add1, decide_eq_true (hs.2 (.inr q))]; rfl
    · have q : ¬ I = g[k].1 := fun h => q (e.2 h.symm)
      show (nw k + 1) :: _ :: _ = _
      rw [nw_add1, show decide (I ∈ (g.map (·.1)).take (k + 1)) = decide (I ∈ (g.map (·.1)).take k) from decide_eq_decide.2 (hs.trans (or_iff_left q))]
  rintro vs s5 ⟨-, y, rfl, y1⟩
  rw [show (g.map (·.1)).take g.length = g.map (·.1) from List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)]
  exact hQ _ y y1

/-- The group grown, for any operations with the reference's head reduction. -/
def GwR (env : Env) (ctx : NestCtx) (hi : Nat) (us : List Level) (ds : List Expr) (l : List Name) (g g' : List (Name × Expr)) : Prop :=
  ∀ (ops : CheckerOps CheckM) (env' : Env), EnvX env env' → ops.whnf = ConLeche.whnf .verified false → nestGrowGroup ctx ops env' hi us ds l g = .ok g'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The mates join the group.** -/
theorem Kx.growRun {x : Kx V G g0 s0} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} (hW : x.Wx ctx q T) (hf : FndX G.env ctx.find?) {hi : Nat} (h1 : ctx.nP ≤ hi) (h2 : hi < 2 ^ 32) {al gn gt uw dw : W} {L : List Name} (hA : x.AlL al L)
    {n : Name} {cty : Expr} {us : List Level} {ds : List Expr} (hu : x.Lz uw us) (hd : x.Ts dw ds) (hl : ds.length < 2 ^ 32) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hG : z.Grp gn gt (L.length + 2) [(n, cty)]) (hm : x.top ≤ gn.toNat)
    {wn wq ff pp pn kb c : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s') g, x.Le x.top NoW y → z.top ≤ y.top → y.Grp gn gt (L.length + 2) g → GwR G.env ctx hi us ds (mates n L) [(n, cty)] g →
      Q (SR.norm (nw L.length :: nw g.length :: gt :: gn :: nw L.length :: al :: nw hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nw ds.length :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 6 0 + x.getD 0 0 <<< (2 : Nat))) fun v => (if v = x.getD 2 0 then PM.pure (SR.norm (x.set 1 1)) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: 0 :: v :: x)).seqS fun x => (if x.getD 1 0 = 0 then (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 110, 115, 116, 95, 116, 121, 112, 101]) [x.getD 9 0, x.getD 2 0, x.getD 17 0, x.getD 18 0, x.getD 19 0]).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 6 0 + x.getD 4 0 <<< (2 : Nat)) (x.getD 2 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + x.getD 4 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 1)))))) PM.throw else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 1)))))
      (0 :: 1 :: gt :: gn :: nw L.length :: al :: nw hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nw ds.length :: r)) Q X s := by
  have hLl := hA.1
  have x8 := x.t8
  refine wp_count (a := 0) (b := 4) (n := L.length) (by omega) (fun i vs s5 => i ≤ L.length ∧ ∃ (y : Kx V G g0 s5) (g : List (Name × Expr)), vs = nw i :: nw g.length :: gt :: gn :: nw L.length :: al :: nw hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nw ds.length :: r ∧
      x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.Grp gn gt (L.length + 2) g ∧ g.length ≤ i + 1 ∧ g.map (·.1) = n :: mates n (L.take i) ∧ GwR G.env ctx hi us ds (mates n (L.take i)) [(n, cty)] g)
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, [(n, cty)], rfl, xz, Nat.le_refl _, hG, Nat.le_refl _, rfl, fun _ _ _ _ => rfl⟩
  · rintro i vs s5 hi' ⟨-, y, g, rfl, y1, y2, y3, y4, y5, y6⟩
    obtain ⟨v, v1, v2, -⟩ := (y1.alL (fun _ q => q.elim) hA).2 i hi'
    have hs : mates n (L.take (i + 1)) = if L[i] ∈ g.map (·.1) then mates n (L.take i) else mates n (L.take i) ++ [L[i]] := by
      rw [List.take_succ_eq_append_getElem hi', mates_snoc, y5]
    refine wp_ev v1 (wp_popS (wp_seqS ?_))
    have yd : y.Le y.top NoW y.dec := y.le_dec
    refine y.dec.dupRun (y3.move yd (Nat.le_refl _)) (by omega) (yd.nm v2) fun s6 u u1 => ?_
    have yu : y.Le y.top NoW u := yd.trans u1 (Nat.le_refl _)
    have xu : x.Le x.top NoW u := y1.trans yu y1.top
    refine wp_seqS ?_
    refine wp_ite (fun w0 => ?_) fun w0 => wp_pure (wp_pure ?_)
    · have hn : L[i] ∉ g.map (·.1) := of_decide_eq_false (obw0.1 w0)
      rw [ite_eq_right hn] at hs
      show wp (PM.call (Fd C Nm.prog _ [nw hi, v, uw, dw, nw ds.length]) _ _) _ _ _
      rw [Fd_nest_inst_type G.hctx]
      have xud : x.Le x.top NoW u.dec := xu.trans u.le_dec xu.top
      have wu := hW.move (t := 0) xud.no (Nat.le_refl _)
      refine wp_call ((u.dec.instType wu.wc hf wu.nn wu.st h1 h2 ((yu.trans u.le_dec yu.top).nm v2) (xud.lz hu) (xud.ts hd (Nat.le_refl _)) hl hdc).imp (fun w s7 ⟨e, ty, e1, e2, _, _, e3⟩ => ?_) fun _ _ _ q => wp_throw q)
      have ue : u.Le u.top NoW e := u.le_dec.trans e1 (Nat.le_refl _)
      have ye : y.Le y.top NoW e := yu.trans ue yu.top
      obtain ⟨m1, p1, m2, p2, a, a1, a2, a3⟩ := (y3.move ye (Nat.le_refl _)).push (by omega) (ye.nm v2) e2
      have a2 : a.top = e.top := a2
      refine wp_upd p1 (wp_upd p2 (wp_pure (wp_pure ⟨hi', a, g ++ [(L[i], ty)], ?_, (y1.trans ye y1.top).trans (a1.mono (by omega) fun _ q => q) (Nat.le_refl _), by have := ye.top; omega, a3, by rw [List.length_append, List.length_singleton]; omega, by rw [List.map_append, y5, hs]; rfl, ?_⟩)))
      · show (nw i + 1) :: (nw g.length + 1) :: _ = _
        rw [nw_add1, nw_add1, List.length_append, List.length_singleton]
      · rw [hs]
        exact fun ops env' he hw => grow_snoc (e3 ops env' he hw) (y6 ops env' he hw)
    · have hn : L[i] ∈ g.map (·.1) := Classical.byContradiction fun h => w0 (obw0.2 (decide_eq_false h))
      rw [ite_eq_left hn] at hs
      refine ⟨hi', u, g, by show (nw i + 1) :: _ = _; rw [nw_add1], xu, by have := yu.top; omega, y3.move yu (Nat.le_refl _), by omega, by rw [hs]; exact y5, by rw [hs]; exact y6⟩
  rintro vs s5 ⟨-, y, g, rfl, y1, y2, y3, y4, y5, y6⟩
  rw [List.take_length] at y6
  exact hQ _ y g y1 y2 y3 y6

/-- The words of the active keys. -/
def AcZ (q : W) : Prop := 293165072384 ≤ q.toNat ∧ q.toNat < 293181849600

theorem AcZ.ky {q : W} (h : AcZ q) : KyZ q := by unfold AcZ at h; unfold KyZ; omega

/-- The keys of a group. -/
def gkeys (us : List Level) (ds : List Expr) (g : List (Name × Expr)) : List NestKey := g.map fun p => (⟨p.1, us, ds⟩ : NestKey)

theorem gkeys_snoc {us : List Level} {ds : List Expr} {g : List (Name × Expr)} {i : Nat} (hi : i < g.length) : gkeys us ds (g.take (i + 1)) = gkeys us ds (g.take i) ++ [⟨g[i].1, us, ds⟩] := by
  unfold gkeys; rw [List.take_succ_eq_append_getElem hi, List.map_append]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The keys of the group become active.** -/
theorem Kx.actRun (x : Kx V G g0 s) {l : List NestKey} (hk : x.Keys 293165072384 l) {gn gt uw dsn : W} {N : Nat} {g : List (Name × Expr)} (hG : x.Grp gn gt N g) (hr : l.length + g.length < 2 ^ 20) {us : List Level} {ds : List Expr} (hu : x.Lz uw us) (hd : x.D dsn (lsE ds))
    {nall al hi wn wq ff pp pn kb c dw nds npc cty : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top AcZ y → y.Keys 293165072384 (l ++ gkeys us ds g) →
      Q (SR.norm (nw g.length :: nw l.length :: nw g.length :: gt :: gn :: nall :: al :: hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nds :: npc :: cty :: dsn :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293165072384 + (x.getD 1 0 + x.getD 0 0) <<< (4 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293165072384 + (x.getD 1 0 + x.getD 0 0) <<< (4 : Nat) + 4) (x.getD 15 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293165072384 + (x.getD 1 0 + x.getD 0 0) <<< (4 : Nat) + 8) (x.getD 20 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293165072384 + (x.getD 1 0 + x.getD 0 0) <<< (4 : Nat) + 12) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))))))
      (0 :: nw l.length :: nw g.length :: gt :: gn :: nall :: al :: hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nds :: npc :: cty :: dsn :: r)) Q X s := by
  refine wp_count (a := 0) (b := 2) (n := g.length) (by omega) (fun i vs s5 => i ≤ g.length ∧ ∃ y : Kx V G g0 s5, vs = nw i :: nw l.length :: nw g.length :: gt :: gn :: nall :: al :: hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nds :: npc :: cty :: dsn :: r ∧
      x.Le x.top AcZ y ∧ y.Keys 293165072384 (l ++ gkeys us ds (g.take i)))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, by rw [List.take_zero, show gkeys us ds [] = [] from rfl, List.append_nil]; exact hk⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2⟩
    obtain ⟨v, v1, v2⟩ := (hG.move y1 (Nat.le_refl _)).nn i hi'
    have yd : y.Le y.top NoW y.dec := y.le_dec
    have x1 : x.Le x.top AcZ y.dec := y1.trans yd.no y1.top
    have hln : (l ++ gkeys us ds (g.take i)).length = l.length + i := by unfold gkeys; rw [List.length_append, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi')]
    have a1 : (293165072384 : W).toNat = 293165072384 := rfl
    have k1 : y.dec.Keys 293165072384 (l ++ gkeys us ds (g.take i)) := y2.keep (yd.mono (Z' := NoW) (Nat.le_refl _) fun _ q => q) (by decide) (by decide) (by rw [hln, a1]; omega) fun _ q => q.elim
    obtain ⟨m1, p1, m2, p2, m3, p3, m4, p4, a, b1, b2, b3⟩ := y.dec.keyPut k1 (n := l.length + i) hln.symm (by decide) (by decide) (by rw [a1]; omega) (yd.nm v2) (x1.lz hu) (x1.den hd) (e := 293165072384 + (nw l.length + nw i) <<< (4 : Nat)) (by rw [nwA])
    refine wp_ev v1 (wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_upd p4 (wp_pure ⟨hi', a, by show (nw i + 1) :: _ = _; rw [nw_add1], x1.trans (b1.mono (Nat.le_refl _) fun q hq => ?_) x1.top, ?_⟩)))))
    · rw [a1] at hq; have := hq.1; have := hq.2; unfold AcZ; omega
    · rw [gkeys_snoc hi', ← List.append_assoc]; exact b3
  rintro vs s5 ⟨-, y, rfl, y1, y2⟩
  rw [List.take_length] at y2
  exact hQ _ y y1 y2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The keys of the group are accepted.** -/
theorem Kx.accRun (x : Kx V G g0 s) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hK : x.Wks H st l t) {gn gt uw dsn : W} {N : Nat} {g : List (Name × Expr)} (hG : x.Grp gn gt N g) (hgl : g.length < 2 ^ 32) {us : List Level} {ds : List Expr} (hu : x.Lz uw us) (hd : x.D dsn (lsE ds))
    {act nall al hi wn wq ff pp pn kb c dw nds npc cty : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top KyZ y → y.Wks H { st with keys := nestAcceptGroup us ds g st.keys } l t →
      Q (SR.norm (nw g.length :: act :: nw g.length :: gt :: gn :: nall :: al :: hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nds :: npc :: cty :: dsn :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun x => ld64 C x.mem 292057776384) fun v_1 => PM.popS (fun vs => vs.tail.tail) ((Nm.l_nest_key_in C 293131517952 v_1 v (x.getD 15 0) (x.getD 20 0)).call (fun w => PM.popS List.tail ((if w = 0 then if 1048576 ≤ v_1 then PM.throw (nm [69, 114, 114]) 11 else PM.upd (fun x => ConPanqueque.Lift.st32 C x (293131517952 + v_1 <<< (4 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293131517952 + v_1 <<< (4 : Nat) + 4) (x.getD 15 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293131517952 + v_1 <<< (4 : Nat) + 8) (x.getD 20 0)) (PM.upd (fun x => ConPanqueque.Lift.st32 C x (293131517952 + v_1 <<< (4 : Nat) + 12) 0) (PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776384 (v_1 + 1)) (PM.pure (SR.norm (w :: v_1 :: v :: x))))))) else PM.pure (SR.norm (w :: v_1 :: v :: x))).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 1))))) PM.throw))
      (0 :: act :: nw g.length :: gt :: gn :: nall :: al :: hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nds :: npc :: cty :: dsn :: r)) Q X s := by
  refine wp_count (a := 0) (b := 2) (n := g.length) hgl (fun i vs s5 => i ≤ g.length ∧ ∃ y : Kx V G g0 s5, vs = nw i :: act :: nw g.length :: gt :: gn :: nall :: al :: hi :: wn :: wq :: ff :: pp :: pn :: kb :: c :: uw :: dw :: nds :: npc :: cty :: dsn :: r ∧
      x.Le x.top KyZ y ∧ y.Wks H { st with keys := nestAcceptGroup us ds (g.take i) st.keys } l t)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, hK⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2⟩
    obtain ⟨v, v1, v2⟩ := (hG.move y1 (Nat.le_refl _)).nn i hi'
    have yd : y.Le y.top NoW y.dec := y.le_dec
    obtain ⟨ks, hks⟩ : ∃ ks, ks = nestAcceptGroup us ds (g.take i) st.keys := ⟨_, rfl⟩
    have hs : nestAcceptGroup us ds (g.take (i + 1)) st.keys = (if (nestAcceptGroup us ds (g.take i) st.keys).contains ⟨g[i].1, us, ds⟩ then nestAcceptGroup us ds (g.take i) st.keys else (nestAcceptGroup us ds (g.take i) st.keys).push ⟨g[i].1, us, ds⟩) := by
      rw [List.take_succ_eq_append_getElem hi']; exact accept_snoc
    rw [← hks] at hs y2
    have hsz : ks.size ≤ 2 ^ 20 := y2.kl
    have kc : s5.mem 292057776384 = nw ks.size := y2.kc
    refine wp_ev v1 (wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some kc)) (wp_popS ?_))
    show wp (PM.call (Nm.l_nest_key_in C 293131517952 (nw ks.size) v uw dsn) _ _) _ _ _
    have a1 : (293131517952 : W).toNat = 293131517952 := rfl
    have a2 : (293165072384 : W).toNat = 293165072384 := rfl
    have yk : y.dec.dec.Wks H { st with keys := ks } l t := (y2.no yd (Nat.le_refl _)).no y.dec.le_dec (Nat.le_refl _)
    have x2 : x.Le x.top KyZ y.dec.dec := y1.trans (yd.trans y.dec.le_dec yd.top).no y1.top
    have hq := y.dec.dec.keyIn (X := X) (b := 293131517952) (l := ks.toList) yk.ky (by rw [Array.length_toList]; omega) (by decide) ((yd.trans y.dec.le_dec yd.top).nm v2) (x2.lz hu) (x2.den hd)
    rw [Array.length_toList] at hq
    refine y.dec.callR hq fun w s6 u u1 u1t _ hw => ?_
    subst hw
    have xu : x.Le x.top KyZ u := (y1.trans yd.no y1.top).trans (u1 _ _) (Nat.le_trans y1.top yd.top)
    have uK : u.Wks H { st with keys := ks } l t := (y2.no yd (Nat.le_refl _)).no (u1 y.dec.top NoW) (Nat.le_refl _)
    have uv : u.Nm v g[i].1 := (u1 0 NoW).nm (yd.nm v2)
    refine wp_popS (wp_seqS (wp_ite (fun w0 => ?_) fun w0 => wp_pure (wp_pure ?_)))
    · have hn : (⟨g[i].1, us, ds⟩ : NestKey) ∉ ks.toList := of_decide_eq_false (obw0.1 w0)
      have hn' : ks.contains ⟨g[i].1, us, ds⟩ = false := by rw [← Bool.not_eq_true, Array.contains_iff_mem, Array.mem_def]; exact hn
      rw [hn'] at hs
      have hs : nestAcceptGroup us ds (g.take (i + 1)) st.keys = ks.push ⟨g[i].1, us, ds⟩ := hs
      refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_
      have hc : ks.size < 2 ^ 20 := by
        refine Nat.lt_of_not_le fun q => hc (BitVec.le_def.2 ?_)
        show (1048576 : W).toNat ≤ (nw ks.size).toNat
        rw [nw_toNat (by omega), show (1048576 : W).toNat = 1048576 from rfl]; exact q
      obtain ⟨m1, p1, m2, p2, m3, p3, m4, p4, a, b1, b2, b3⟩ := u.keyPut (ks := ks.toList) uK.ky (n := ks.size) (Array.length_toList ..).symm (by decide) (by decide) (by rw [a1]; omega) uv (xu.lz hu) (xu.den hd) (e := 293131517952 + nw ks.size <<< (4 : Nat)) rfl
      obtain ⟨p5, b, c1, c2, -⟩ := a.st64 (Z := fun q => q = 292057776384) (k := a.top) (a := 292057776384) (v := nw ks.size + 1) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
      have b2 : a.top = u.top := b2
      have ub : u.Le u.top KyZ b := (b1.mono (Nat.le_refl _) fun q hq => by rw [a1] at hq; have := hq.1; have := hq.2; unfold KyZ; omega).trans (c1.mono (Nat.le_refl _) fun q hq => by subst hq; unfold KyZ; decide) (Nat.le_of_eq b2.symm)
      have ak := uK.ak
      have al := uK.al
      have cak : (upd1 m4 292057776384 (nw ks.size + 1)) 292057776392 = s6.mem 292057776392 := by
        rw [upd1_ne _ _ (by decide)]
        exact b1.ps _ (by unfold Pst; decide) fun hq => by rw [a1] at hq; exact absurd (Nat.le_trans (Nat.le_add_right _ _) hq.1) (by decide)
      refine wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_upd p4 (wp_upd p5 (wp_pure (wp_pure ⟨hi', b, by show (nw i + 1) :: _ = _; rw [nw_add1], xu.trans ub xu.top, ?_⟩))))))
      rw [hs]
      refine uK.keys ub (Nat.le_refl _) rfl ?_ (by show (ks.push _).size ≤ _; rw [Array.size_push]; omega) ?_ (cak.trans uK.ac) al ?_ uK.am
      · show (upd1 m4 292057776384 (nw ks.size + 1)) 292057776384 = nw (ks.push _).size
        rw [upd1_self, Array.size_push, nw_add1]
      · show b.Keys _ (ks.push _).toList
        rw [Array.toList_push]
        exact b3.keep c1 (by decide) (by decide) (by rw [List.length_append, Array.length_toList, a1]; simp only [List.length_singleton]; omega) fun q hq => by subst hq; rw [a1, show (292057776384 : W).toNat = 292057776384 from rfl]; omega
      · refine ak.keep ((b1.mono (Nat.le_refl _) fun q hq => (.inl hq : _ ∨ q = 292057776384)).trans (c1.mono (Nat.le_refl _) fun q hq => .inr hq) (Nat.le_of_eq b2.symm)) (by decide) (by decide) (by rw [a2]; omega) fun q hq => ?_
        rw [a2]
        rcases hq with hq | rfl
        · rw [a1] at hq; have := hq.1; have := hq.2; omega
        · rw [show (292057776384 : W).toNat = 292057776384 from rfl]; omega
    · have hn : (⟨g[i].1, us, ds⟩ : NestKey) ∈ ks.toList := Classical.byContradiction fun h => w0 (obw0.2 (decide_eq_false h))
      have hn' : ks.contains ⟨g[i].1, us, ds⟩ = true := by rw [Array.contains_iff_mem, Array.mem_def]; exact hn
      rw [hn'] at hs
      have hs : nestAcceptGroup us ds (g.take (i + 1)) st.keys = ks := hs
      exact ⟨hi', u, by show (nw i + 1) :: _ = _; rw [nw_add1], xu, by rw [hs]; exact uK⟩
  rintro vs s5 ⟨-, y, rfl, y1, y2⟩
  rw [List.take_length] at y2
  exact hQ _ y y1 y2
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Grp.push
#print axioms ConPanqueque.Lift.Front.Kx.dupRun
#print axioms ConPanqueque.Lift.Front.Kx.growRun
#print axioms ConPanqueque.Lift.Front.Kx.actRun
#print axioms ConPanqueque.Lift.Front.Kx.accRun
