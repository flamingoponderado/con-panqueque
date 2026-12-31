import ConPanqueque.Lift.Checker.BkKs

/-!
# the block's constants in a new array; the stream's recursors

**`Kx.qMore`**: `q_more` moves the entries of the query telescope to the end of the arena.  **`Kx.strRecs`**: the first loop of `ind_gen_rec_check`: every recursor of the stream passes `checkConstantVal`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- An entry is two half words of an array. -/
theorem pr8_ad4 {p : W} {j : Nat} (hj : j < 2 ^ 29) (hp : p.toNat < 2 ^ 40) : pr8 p j = ad4 p (2 * j) ∧ pr8 p j + 4 = ad4 p (2 * j + 1) := by
  obtain ⟨a1, a2⟩ := pr8_nat (p := p) (j := j) (by omega) hp
  exact ⟨BitVec.eq_of_toNat_eq (by rw [a1, ad4_toNat (by omega)]; omega), BitVec.eq_of_toNat_eq (by rw [a2, ad4_toNat (by omega)]; omega)⟩

/-- **The names of the recursors are names of the export.** -/
structure NmRc (C : Ctx) (m : W → W) (nnm : Nat) (B : BlE) : Prop where
  nm : ∀ r, r < B.rcs.length → ∀ w, ld32 C m (rwR r + 0) = some w → w.toNat < nnm
  lp : ∀ r, r < B.rcs.length → ∀ o, ld32 C m (rwR r + 24) = some o → ∀ j, j < (B.rcD r).lps.length → ∀ w, ld32 C m (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w → w.toNat < nnm

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- `Lp` are the numbers of the names `ns`. -/
def NmA (x : Kx V G g0 s) (Lp : List W) (ns : List Name) : Prop := Lp.length = ns.length ∧ ∀ j (h1 : j < Lp.length) (h2 : j < ns.length), x.Nm Lp[j] ns[j]

theorem NmA.eq {x : Kx V G g0 s} {Lp : List W} {ns : List Name} (h : NmA x Lp ns) : nms x.Q.fs.atoms Lp = ns := by
  refine List.ext_getElem (by unfold nms; rw [List.length_map, h.1]) fun j h1 h2 => ?_
  have h1 : j < Lp.length := by unfold nms at h1; rw [List.length_map] at h1; exact h1
  obtain ⟨i, i1, i2, i3⟩ := h.2 j h1 h2
  have e : (nms x.Q.fs.atoms Lp)[j]'(by unfold nms; rw [List.length_map]; exact h1) = x.Q.fs.atoms.name (Lp[j]).toNat := List.getElem_map ..
  rw [e, i1, nw_toNat (by omega)]; exact i3

theorem NmA.le {x : Kx V G g0 s} {y : Kx V G g0 s'} {Lp : List W} {ns : List Name} (h : NmA x Lp ns) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) : NmA y Lp ns := ⟨h.1, fun j h1 h2 => hl.nm (h.2 j h1 h2)⟩

/-- **Names of the pool, for the questions.** -/
theorem Kx.Np.lpb {x : Kx V G g0 s} {pl : Nat} {o n : W} {ns : List Name} (h : x.Np pl o n ns) (hp : pl ≤ 134217728) (hlt : ∀ j, j < ns.length → ∀ w, ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w → w.toNat < G.nnm) :
    ∃ Lp : List W, NmA x Lp ns ∧ LpB C s.mem (292326211584 + o <<< (2 : Nat)) n Lp ∧ (∀ w ∈ Lp, w.toNat < G.nnm) ∧ ∀ i, i < Lp.length → PoW (align8 (ad4 (292326211584 + o <<< (2 : Nat)) i)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h.pl hp
  have ch : ∀ j : Fin ns.length, ∃ w, ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ x.Nm w ns[j.1] := fun j => m6 j.1 j.2
  let Lp : List W := List.ofFn fun j => Classical.choose (ch j)
  have hln : Lp.length = ns.length := List.length_ofFn
  have hLp : ∀ j (h1 : j < Lp.length) (h2 : j < ns.length), ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some Lp[j] ∧ x.Nm Lp[j] ns[j] := fun j h1 h2 => by
    rw [List.getElem_ofFn]; exact Classical.choose_spec (ch ⟨j, h2⟩)
  have po : ∀ i, i < Lp.length → PoW (align8 (ad4 (292326211584 + o <<< (2 : Nat)) i)) := fun i hi => by
    have := align8_toNat (ad4 (292326211584 + o <<< (2 : Nat)) i)
    rw [ad4_toNat (by omega)] at this
    unfold PoW; omega
  refine ⟨Lp, ⟨hln, fun j h1 h2 => (hLp j h1 h2).2⟩, ⟨⟨by omega, fun i hi => (hLp i hi (by omega)).1⟩, by rw [m1, nw_toNat (by omega), hln], m3, by omega, fun i hi q => ?_⟩, fun w hw => ?_, po⟩
  · exact q.nbv (by have := po i hi; unfold PoW at this; unfold BvW; omega)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact hlt j (by omega) _ (hLp j hj (by omega)).1

/-! ### More room -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`q_more`.** -/
theorem Kx.qMore (x : Kx V G g0 s) {p : W} {cap : Nat} {es : List QE} (h : x.Tl p cap es) {n : Nat} (hn : es.length + n < 2 ^ 28) :
    wp (Nm.l_q_more C (nw n)) (fun _ s' => ∃ (y : Kx V G g0 s') (p' : W), x.Le x.top TlC y ∧ y.Tl p' (es.length + n) es ∧ p'.toNat = x.top) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨p1, p2, p3⟩ := h.pl
  have hx := x.th
  have x8 := x.t8
  have hle := h.le
  dsimp only [Nm.l_q_more, Nm.s_q_more]
  refine wp_ev (a := nw es.length) ((x.dm _ _ (by decide)).trans (congrArg some h.nq)) (wp_ev (a := p) ((x.dm _ _ (by decide)).trans (congrArg some h.qb)) (wp_retS ?_))
  have e : ((nw es.length + nw n + 1) <<< (3 : Nat) : W) = nw (8 * (es.length + n + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [nwA, e1, BitVec.toNat_shiftLeft, nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [e]
  refine wp_call ((xalloc_wp x.dec (n := 8 * (es.length + n + 1)) (by omega)).imp (fun p' s2 ⟨y, y1, y2, y3, _⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y2 : p'.toNat = x.top := y2
  have y3 : x.top + 8 * (es.length + n + 1) ≤ y.top := y3
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  clear y1
  have em : (nw es.length <<< (1 : Nat) : W) = nw (2 * es.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [em]
  have hx0 := x.tl
  -- every half word of the entries is there
  have rd : ∀ i, i < 2 * es.length → ∃ v, ld32 C s.mem (ad4 p i) = some v ∧ v.toNat < 2 ^ 32 := fun i hi => by
    have q := ad4_toNat (p := p) (i := i) (by omega)
    obtain ⟨w, l, a1, a2, -, -⟩ := h.ent (i / 2) (by omega)
    obtain ⟨b1, b2⟩ := pr8_ad4 (p := p) (j := i / 2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with c | c
    · have : ad4 p i = pr8 p (i / 2) := by rw [b1]; congr 1; omega
      rw [this]; exact ⟨w, a1, Nd.ld32_lt (by rw [← this]; omega) a1⟩
    · have : ad4 p i = pr8 p (i / 2) + 4 := by rw [b2]; congr 1; omega
      rw [this]; exact ⟨l, a2, Nd.ld32_lt (by rw [← this]; omega) a2⟩
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 1) (n := 2 * es.length) (by omega) (fun i vs s5 => i ≤ 2 * es.length ∧ vs = [nw i, nw (2 * es.length), p', p, nw es.length, nw n] ∧ ∃ z : Kx V G g0 s5, x.Le x.top NoW z ∧ z.Buf p' (2 * (es.length + n + 1)) ∧ ∀ j, j < i → ld32 C s5.mem (ad4 p' j) = ld32 C s.mem (ad4 p j))
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, y, xy, ⟨by omega, by omega, by omega⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3⟩
    obtain ⟨v, v1, v2⟩ := rd i hi
    have q := ad4_toNat (p := p) (i := i) (by omega)
    have q8 := align8_toNat (ad4 p i)
    have r1 : ld32 C s5.mem (ad4 p i) = some v := (ld32_congr (by omega) (z1.ar _ (by unfold Arn; omega) (by omega))).trans v1
    obtain ⟨m', u1, u2, u3, u, u4, u5⟩ := z.dec.wst (p := p') (n := 2 * (es.length + n + 1)) z2 (j := i) (by omega) v2
    refine wp_ev (a := v) (by exact r1) (wp_upd (by exact u1) (wp_pure ⟨hi, by show [nw i + 1, _, _, _, _, _] = _; rw [e1], u, z1.trans ((z.le_dec (k := x.top)).trans ((u4 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _)) (Nat.le_refl _), ⟨z2.1, z2.2.1, by rw [u5]; exact z2.2.2⟩, fun j hj => ?_⟩))
    by_cases c : j = i
    · subst c; exact u2.trans v1.symm
    · refine (u3 _ (by rw [ad4_toNat (by omega)]; omega) fun e => ?_).trans (z3 j (by omega))
      have := congrArg BitVec.toNat e
      rw [ad4_toNat (by omega), ad4_toNat (by omega)] at this; omega
  rintro vs s5 ⟨-, rfl, z, z1, z2, z3⟩
  obtain ⟨o1, u, u0, u2, -⟩ := z.st64 (Z := fun q => q = 292057776664) (k := z.top) (a := 292057776664) (v := p') (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  have u1 : z.Le z.top TlC u := u0.mono (Nat.le_refl _) fun _ q => .inr q
  have xu : x.Le x.top TlC u := z1.no.trans u1 z1.top
  refine wp_upd (by exact o1) (wp_pure ⟨u, p', xu, ⟨?_, upd1_self s5.mem 292057776664 p', ⟨by omega, by omega, by rw [u2]; have := z2.2.2; omega⟩, Nat.le_add_right _ _, fun j hj => ?_, (u0.se (by decide)).trans ((z1.se id).trans h.se)⟩, y2⟩)
  · exact (upd1_ne (a := 292057776664) s5.mem p' (show (292057776656 : W) ≠ 292057776664 by decide)).trans ((z1.ps _ (by unfold Pst; decide) id).trans h.nq)
  · obtain ⟨w, l, a1, a2, a3, a4⟩ := h.ent j hj
    obtain ⟨b1, b2⟩ := pr8_ad4 (p := p) (j := j) (by omega) (by omega)
    obtain ⟨c1, c2⟩ := pr8_ad4 (p := p') (j := j) (by omega) (by omega)
    have k : ∀ i, i < 2 * es.length → ld32 C (upd1 s5.mem 292057776664 p') (ad4 p' i) = ld32 C s.mem (ad4 p i) := fun i hi => by
      have q := ad4_toNat (p := p') (i := i) (by omega)
      have q8 := align8_toNat (ad4 p' i)
      have := z2.2.2
      have := z.th
      exact (ld32_congr (by omega) (u1.ar _ (by unfold Arn; omega) (by omega))).trans (z3 i hi)
    exact ⟨w, l, by rw [c1, k _ (by omega), ← b1]; exact a1, by rw [c2, k _ (by omega), ← b2]; exact a2, xu.den a3, xu.lvs a4⟩

/-! ### The stream's recursors -/

variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

/-- The names stay where the rows do. -/
theorem NmRc.le {x : Kx V G g0 s} (h : NmRc C s.mem G.nnm B) (ht : x.Tab pl B) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ TbA q) : NmRc C s'.mem G.nnm B := by
  have hnr := ht.nrl
  have rd : ∀ a : W, a.toNat % 4 = 0 → TbA (align8 a) → ld32 C s'.mem a = ld32 C s.mem a := fun a h4 ha => ld32_congr h4 (hl.ps _ (by unfold TbA at ha; unfold Pst; omega) fun q => hZ _ q ha)
  have row : ∀ {r} (o : W), r < B.rcs.length → o.toNat < 64 → o.toNat % 4 = 0 → ld32 C s'.mem (rwR r + o) = ld32 C s.mem (rwR r + o) := fun {r} o hr ho h4 => by
    have e : (rwR r + o).toNat = 292059873280 + 64 * r + o.toNat := rw_at (T := 292059873280) (i := r) (by decide) (by omega) ho
    have a := align8_toNat (rwR r + o)
    exact rd _ (by omega) (by unfold TbA; omega)
  refine ⟨fun r hr w hw => h.nm r hr w ((row 0 hr (by decide) (by decide)).symm.trans hw), fun r hr o ho j hj w hw => ?_⟩
  have ho := (row 24 hr (by decide) (by decide)).symm.trans ho
  refine h.lp r hr o ho j hj w ((rd _ ?_ ?_).symm.trans hw) <;>
  · obtain ⟨o', n, l1, -, k, rfl, -, l3, -⟩ := (ht.rc r hr).lp
    obtain rfl : o = nw k := Option.some.inj (ho.symm.trans l1)
    have := ht.pll
    have eR : B.rcD r = B.rcs[r] := by show B.rcs.getD r _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
    rw [eR] at hj
    have e := pl_at (o := k + j) (by omega)
    have a := align8_toNat (plP (k + j))
    rw [pl_add (o := k) (j := j) (by omega)]
    first | (unfold TbA; omega) | omega

/-- A half word of a recursor's row stays. -/
theorem Kx.Le.rcw {x : Kx V G g0 s} {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ TbA q) {r : Nat} (hr : r < 16384) {o : W} (ho : o.toNat < 64) (h4 : o.toNat % 4 = 0) : ld32 C s'.mem (rwR r + o) = ld32 C s.mem (rwR r + o) := by
  have e : (rwR r + o).toNat = 292059873280 + 64 * r + o.toNat := rw_at (T := 292059873280) (i := r) (by decide) (by omega) ho
  have a := align8_toNat (rwR r + o)
  have t : TbA (align8 (rwR r + o)) := by unfold TbA; omega
  exact ld32_congr (by omega) (hl.ps _ (by unfold TbA at t; unfold Pst; omega) fun q => hZ _ q t)

/-- **The level parameters of the last question** are those of the recursor `r`. -/
def CLp (C : Ctx) (m : W → W) (r : Nat) : Prop := ∀ o n, ld32 C m (rwR r + 24) = some o → ld32 C m (rwR r + 28) = some n → m 292057776672 = 292326211584 + o <<< (2 : Nat) ∧ m 292057776680 = n

theorem CLp.le {x : Kx V G g0 s} {r : Nat} (h : CLp C s.mem r) (hr : r < 16384) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ TbA q ∧ q ≠ 292057776672 ∧ q ≠ 292057776680) : CLp C s'.mem r := fun o n e1 e2 => by
  have c1 : s'.mem 292057776672 = s.mem 292057776672 := hl.ps _ (by unfold Pst; decide) fun z => (hZ _ z).2.1 rfl
  have c2 : s'.mem 292057776680 = s.mem 292057776680 := hl.ps _ (by unfold Pst; decide) fun z => (hZ _ z).2.2 rfl
  rw [c1, c2]
  exact h o n ((hl.rcw (fun q z => (hZ q z).1) hr (by decide) (by decide)).symm.trans e1) ((hl.rcw (fun q z => (hZ q z).1) hr (by decide) (by decide)).symm.trans e2)

/-- **A recursor of the stream is checked.** -/
theorem Kx.Phs.rcConst {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) (hn : NmRc C s.mem G.nnm B) (Y : Gy G) {r : Nat} (hr : r < B.rcs.length) {c t o n : W} (h0 : ld32 C s.mem (rwR r + 0) = some c) (h4 : ld32 C s.mem (rwR r + 4) = some t)
    (h24 : ld32 C s.mem (rwR r + 24) = some o) (h28 : ld32 C s.mem (rwR r + 28) = some n) :
    wp (Nm.l_q_const C c t (292326211584 + o <<< (2 : Nat)) n) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top CsZ y ∧ y.Phs pl B ns F cv p cap es ∧ CvS G.env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty ∧
      (∃ Lp, NmA y Lp (B.rcD r).lps ∧ QB y (qC es) (qT es) p (292326211584 + o <<< (2 : Nat)) n Lp) ∧ ∀ m, y.P m → x.P m ∧ CvQ G.env m.M (qC es) (qT es) (B.rcD r).lps (B.rcD r).ty) X s := by
  have R := h.tab.rc r hr
  have eR : B.rcD r = B.rcs[r] := by show B.rcs.getD r _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hn1 := hn.nm r hr c h0
  have hn2 := hn.lp r hr o h24
  rw [eR] at hn2 ⊢
  obtain ⟨c', a1, a2, -⟩ := R.nm
  obtain rfl : c = c' := Option.some.inj (h0.symm.trans a1)
  obtain ⟨t', b1, b2⟩ := R.ty
  obtain rfl : t = t' := Option.some.inj (h4.symm.trans b1)
  obtain ⟨o', n', d1, d2, d3⟩ := R.lp
  obtain rfl : o = o' := Option.some.inj (h24.symm.trans d1)
  obtain rfl : n = n' := Option.some.inj (h28.symm.trans d2)
  obtain ⟨Lp, l1, l2, l3, l4⟩ := d3.lpb h.tab.pll hn2
  obtain ⟨j, rfl, j1, j2⟩ := a2
  rw [← j2]
  rw [nw_toNat (by omega)] at hn1
  have st : ∀ i, i < Lp.length → x.Sty (align8 (ad4 (292326211584 + o <<< (2 : Nat)) i)) := fun i hi => .inr (.inr (l4 i hi))
  refine (x.qConst Y h.wc h.tl h.im h.f8 h.s0 hn1 b2 l2 l3 (fun i hi => (st i hi).kpa) st fun i hi q => ?_).imp (fun _ s1 ⟨y, y1, y2, y4, y3⟩ => ?_) fun _ _ _ q => q
  · have := l4 i hi
    unfold PoW at this; unfold CsZ QsW at q
    rcases q with q | q | q <;> (rw [q] at this; revert this; decide)
  · rw [l1.eq] at y2 y3
    exact ⟨y, y1, h.le y1 (Nat.le_refl _) fun q hq => hq.ph, y2, ⟨Lp, l1.le y1, y4⟩, y3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The loop over the stream's recursors.** -/
theorem Kx.strRecs {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) (hn : NmRc C s.mem G.nnm B) (Y : Gy G) {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top CsZ y → y.Phs pl B ns F cv p cap es → (∀ r, r < B.rcs.length → CvS G.env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty) → (∀ r, r + 1 = B.rcs.length → CLp C s'.mem r) →
      (∀ m, y.P m → x.P m ∧ ∀ r, r < B.rcs.length → CvQ G.env m.M (qC es) (qT es) (B.rcD r).lps (B.rcD r).ty) → Q (.norm [nw B.rcs.length, nw B.rcs.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 0)) fun v => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 4)) fun v_1 =>
      PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 24)) fun v_2 => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 28)) fun v_3 =>
        ((Fd C Nm.prog (nm [113, 95, 99, 111, 110, 115, 116]) [v, v_1, 292326211584 + v_2 <<< (2 : Nat), v_3]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) [0, nw B.rcs.length]) Q X s := by
  have hnr := h.tab.nrl
  refine wp_count (a := 0) (b := 1) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, nw B.rcs.length] ∧ ∃ z : Kx V G g0 s5, x.Le x.top CsZ z ∧ z.Phs pl B ns F cv p cap es ∧ NmRc C s5.mem G.nnm B ∧
      (∀ r, r < i → CvS G.env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty) ∧ (∀ r, r + 1 = i → CLp C s5.mem r) ∧ ∀ m, z.P m → x.P m ∧ ∀ r, r < i → CvQ G.env m.M (qC es) (qT es) (B.rcD r).lps (B.rcD r).ty)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ (fun vs s5 ⟨_, e, z, z1, z2, _, z4, z5, z6⟩ => by subst e; exact hQ _ z z1 z2 z4 z5 z6) (i0 := 0)
    ⟨Nat.zero_le _, rfl, x, .refl _, h, hn, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (by omega), fun _ h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3, z4, z5, z6⟩
  have zd := z.le_dec (k := z.top) (Z := NoW)
  have hP := z2.no zd
  have hR := hP.tab.rc i hi
  obtain ⟨c, a1, -, -⟩ := hR.nm
  obtain ⟨t, b1, -⟩ := hR.ty
  obtain ⟨o, n, d1, d2, -⟩ := hR.lp
  refine wp_ev (a := c) (by exact a1) (wp_ev (a := t) (by exact b1) (wp_ev (a := o) (by exact d1) (wp_ev (a := n) (by exact d2) (wp_seqS ?_))))
  rw [Fd_q_const G.hctx]
  have hP' := hP.no z.dec.le_dec
  refine wp_call ((hP'.rcConst (z3) Y hi a1 b1 d1 d2).imp (fun _ s6 ⟨y, y1, y2, y3, y4, y5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have zy : z.Le z.top CsZ y := (zd.no.trans z.dec.le_dec (Nat.le_refl _)).trans y1 (Nat.le_refl _)
  refine wp_pure ⟨hi, by show [nw i + 1, _] = _; rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl], y, z1.trans zy z1.top, y2, z3.le z2.tab zy fun q hq => hq.ph.2.2, fun r hr => ?_, fun r hr => ?_, fun m hm => ?_⟩
  · by_cases c : r = i
    · subst c; exact y3
    · exact z4 r (by omega)
  · obtain rfl : r = i := by omega
    obtain ⟨Lp, -, k2⟩ := y4
    intro o' n' e1 e2
    obtain rfl : o = o' := Option.some.inj (d1.symm.trans ((zy.rcw (fun q hq => hq.ph.2.2) (by omega) (by decide) (by decide)).symm.trans e1))
    obtain rfl : n = n' := Option.some.inj (d2.symm.trans ((zy.rcw (fun q hq => hq.ph.2.2) (by omega) (by decide) (by decide)).symm.trans e2))
    exact ⟨k2.lp.p, k2.lp.n⟩
  · obtain ⟨p1, p2⟩ := y5 m hm
    obtain ⟨p3, p4⟩ := z6 m (zd.p m (z.dec.le_dec (k := 0) (Z := NoW) |>.p m p1))
    refine ⟨p3, fun r hr => ?_⟩
    by_cases c : r = i
    · subst c; exact p2
    · exact p4 r (by omega)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.qMore
#print axioms ConPanqueque.Lift.Front.Kx.strRecs
