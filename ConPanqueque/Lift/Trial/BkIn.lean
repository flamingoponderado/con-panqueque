import ConPanqueque.Lift.Trial.BkRd

/-!
# Trial: the setup of a block

**`Kx.indInit`**: `ind_init` empties the small map, puts the lists of level parameters of the constructors and of the recursors into their rows, and makes the node of `Prop`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- A column of lists of names. -/
def Kx.NmC (x : Kx V G g0 s) (T o : W) (n : Nat) (f : Nat → List Name) : Prop := ∀ i, i < n → ∃ w, ld32 C s.mem (T + nw i <<< (6 : Nat) + o) = some w ∧ x.Nms w (f i)

theorem Kx.Nms.lt {x : Kx V G g0 s} {w : W} {ns : List Name} (h : x.Nms w ns) : w.toNat < 2 ^ 32 := by
  obtain ⟨j, rfl, h1⟩ := h
  have := nls_lt x.Q
  have := (x.Q.view.2 _ _ h1).1
  rw [nw_toNat (by omega)]; omega

theorem Kx.NmC.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z S : W → Prop} {T o : W} {n : Nat} {f : Nat → List Name} (h : x.NmC T o n f) (hl : x.Lt k Z S y) (hT : T = 292058824704 ∨ T = 292059873280 ∨ T = 292066164736)
    (hn : n ≤ 65536) (hn2 : T ≠ 292066164736 → n ≤ 16384) (ho : o.toNat < 64 ∧ o.toNat % 4 = 0) (hS : ∀ i, i < n → ¬ S (T + nw i <<< (6 : Nat) + o)) : y.NmC T o n f := fun i hi => by
  obtain ⟨w, w1, w2⟩ := h i hi
  obtain ⟨-, h2, h3⟩ := row_num (o := o) hT (Nat.lt_of_lt_of_le hi hn) (fun q => Nat.lt_of_lt_of_le hi (hn2 q)) ho.1
  exact ⟨w, (hl.hw _ (h2 ho.2) h3 (hS i hi)).trans w1, hl.le.nms w2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The lists of a table are made.** -/
theorem colNms_wp (x : Kx V G g0 s) {pl n : Nat} {T op on o : W} {f : Nat → List Name} (hpl : pl ≤ 134217728) (hT : T = 292058824704 ∨ T = 292059873280 ∨ T = 292066164736) (hn : n ≤ 65536) (hn2 : T ≠ 292066164736 → n ≤ 16384)
    (ho : o.toNat < 64 ∧ o.toNat % 4 = 0) (hr : ∀ s' (y : Kx V G g0 s'), x.Lt x.top NoW (Col T.toNat o.toNat n) y → ∀ i, i < n → ∃ a b, ld32 C s'.mem (T + nw i <<< (6 : Nat) + op) = some a ∧ ld32 C s'.mem (T + nw i <<< (6 : Nat) + on) = some b ∧ y.Np pl a b (f i))
    {R : List W → PM σ SR} {Q : SR → St σ → Prop} (hk : ∀ s' (y : Kx V G g0 s'), x.Lt x.top NoW (Col T.toNat o.toNat n) y → y.NmC T o n f → wp (R []) Q X s') :
    wp ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (fun x =>
      PM.ev (fun s => ld32 C s.mem (T + x.getD 1 0 <<< (6 : Nat) + op)) fun y => PM.ev (fun s => ld32 C s.mem (T + x.getD 1 0 <<< (6 : Nat) + on)) fun y_1 =>
        (Nm.l_ll_mk C (292326211584 + y <<< (2 : Nat)) y_1 1).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (T + x.getD 1 0 <<< (6 : Nat) + o) w) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1))))) PM.throw)
      [nw n, 0])).seqS R) Q X s := by
  refine wp_seqS (wp_popS ?_)
  refine wp_count (n := n) (by omega) (fun i vs s2 => ∃ z : Kx V G g0 s2, i ≤ n ∧ vs = [nw n, nw i] ∧ x.Lt x.top NoW (Col T.toNat o.toNat n) z ∧ z.NmC T o i f) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_
    (fun vs s2 ⟨z, _, h2, h3, h4⟩ => by subst h2; exact hk s2 z h3 h4) (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rintro i vs s2 hi ⟨z0, -, rfl, z1, z2⟩
  obtain ⟨z, z1, z2⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt x.top NoW (Col T.toNat o.toNat n) z ∧ z.NmC T o i f := ⟨z0.dec, z1.trans ((z0.le_dec (k := z0.top)).ltN) z1.top, fun j hj => (z2 j hj).imp fun _ q => ⟨q.1, (z0.le_dec (k := z0.top) (Z := NoW)).nms q.2⟩⟩
  obtain ⟨a, b, c1, c2, c3⟩ := hr _ z z1 i hi
  obtain ⟨rfl, n1, n2, n3, n4, n5⟩ := c3.pl hpl
  refine wp_ev c1 (wp_ev c2 (z.call (z.dec.lln (ns := f i) (fun j hj => ?_) n2 (by omega) (by omega) (.inr ⟨by omega, by omega⟩)) fun w s3 y y1 hw => ?_))
  · obtain ⟨w, w1, w2⟩ := n5 j hj
    exact ⟨w, w1, (z.le_dec (k := 0) (Z := NoW)).nm w2⟩
  have hw : y.Nms w (f i) := hw
  obtain ⟨r1, r2, r3⟩ := row_num (T := T) (i := i) (o := o) hT (by omega) (fun q => Nat.lt_of_lt_of_le hi (hn2 q)) ho.1
  obtain ⟨m', e1, e2, t, t1, t2⟩ := y.wrow (a := T + nw i <<< (6 : Nat) + o) w (r2 ho.2) r3
  have zy : z.Lt z.top NoW (Col T.toNat o.toNat n) y := y1.ltN
  have zt := zy.trans ((t1 y.top NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => ⟨i, hi, by rw [hb]; exact r1⟩) y1.top
  refine wp_upd e1 (wp_pure ?_)
  refine ⟨t, hi, by show _ = [_, nw (i + 1)]; rw [← nwA]; rfl, z1.trans zt z1.top, fun j hj => ?_⟩
  by_cases e : j = i
  · subst e; exact ⟨w, e2.trans (congrArg some (lo32_of hw.lt)), (t1 y.top NoW).le.nms hw⟩
  · obtain ⟨v, v1, v2⟩ := z2 j (by omega)
    obtain ⟨q1, q2, q3⟩ := row_num (T := T) (i := j) (o := o) hT (by omega) (fun q => Nat.lt_of_lt_of_le (by omega) (hn2 q)) ho.1
    have h1 := (y1.ltN (Z := NoW) (S := fun _ => False)).hw _ (q2 ho.2) q3 id
    have h2 := (t1 y.top NoW).hw _ (q2 ho.2) q3 fun q => e (by have := congrArg BitVec.toNat q; omega)
    exact ⟨v, h2.trans (h1.trans v1), zt.le.nms v2⟩

theorem Kx.CtL.move' {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} {B : BlE} (h : x.CtL B) (hl : x.Lt k Z (fun _ => False) y) (hn : B.cts.length ≤ 65536) : y.CtL B := fun i hi => by
  obtain ⟨w, w1, w2⟩ := h i hi
  obtain ⟨-, h2, h3⟩ := row_num (T := 292066164736) (i := i) (o := 44) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)
  exact ⟨w, (hl.hw _ (h2 (by decide)) h3 id).trans w1, hl.le.nms w2⟩

/-- The cells of the setup. -/
def InZ (q : W) : Prop := ImW q ∨ q = 68719478616

theorem InZ.ntb {q : W} (h : InZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with h | rfl
  · exact h.ntb
  · unfold TbA TbC; decide

/-- The half words of the setup. -/
def InS (B : BlE) (b : W) : Prop := Col 292066164736 44 B.cts.length b ∨ Col 292059873280 60 B.rcs.length b

theorem InS.sta {B : BlE} {pl : Nat} {b : W} (hnr : B.rcs.length ≤ 16384) (hnc : B.cts.length ≤ 65536) (h : InS B b) : ¬ StA pl b := by
  rcases h with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> rintro (⟨j, o, a1, a2, a3⟩ | ⟨j, o, a1, a2, a3⟩ | ⟨j, o, a1, a2, a3⟩ | ⟨j, o, a1, a2, a3⟩ | ⟨o, a1, a2, a3⟩) <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_init`.** -/
theorem Kx.indInit (x : Kx V G g0 s) {pl : Nat} {B : BlE} {F : Name → Nat → W} (hT : x.Tab pl B) (him : x.Im F) :
    wp (Nm.l_ind_init C) (fun _ s' => ∃ y : Kx V G g0 s', x.Lt x.top InZ (InS B) y ∧ y.Tab pl B ∧ y.Im (fun _ _ => 0) ∧ y.CtL B ∧ y.NmC 292059873280 60 B.rcs.length (fun i => (B.rcs.map (·.lps)).getD i []) ∧ y.S0) X s := by
  have hnr := hT.nrl
  have hnc := hT.ncl
  have hTR : (292059873280 : W) = 292058824704 ∨ (292059873280 : W) = 292059873280 ∨ (292059873280 : W) = 292066164736 := .inr (.inl rfl)
  have hTC : (292066164736 : W) = 292058824704 ∨ (292066164736 : W) = 292059873280 ∨ (292066164736 : W) = 292066164736 := .inr (.inr rfl)
  dsimp only [Nm.l_ind_init, Nm.s_ind_init]
  refine wp_retS (wp_seqS (wp_call ((x.dec.tclr (F := F) (by obtain ⟨f, f1, f2⟩ := him; exact ⟨f, f1, f2⟩)).imp (fun _ s1 ⟨a, a1, a2, a3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have xa : x.Lt x.top InZ (InS B) a := ((x.le_dec (k := x.top)).trans ((a1 x.top).mono (Nat.le_refl _) fun _ h => .inl h) (Nat.le_refl _)).lt fun q hq => hq.ntb.1
  have aT := xa.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnr hnc
  refine wp_ev (a := nw B.cts.length) (by rw [← aT.nc]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_
  refine colNms_wp a (pl := pl) (f := fun i => (B.cts.map (·.lps)).getD i []) hT.pll hTC hnc (fun q => absurd rfl q) (by decide) (fun s' y hy i hi => ?_) fun s2 b b1 b2 => ?_
  · have yT := hy.tab aT (fun _ q => q.elim) fun b hb => InS.sta (B := B) hnr hnc (.inl hb)
    obtain ⟨o, n, c1, c2, c3⟩ := (yT.ct i hi).lp
    exact ⟨o, n, c1, c2, by rw [show (B.cts.map (·.lps)).getD i [] = B.cts[i].lps by simp [List.getD, hi]]; exact c3⟩
  have ab : a.Lt a.top InZ (InS B) b := b1.mono (Nat.le_refl _) (fun _ q => q.elim) fun _ => .inl
  have xb := xa.trans ab (by rw [a2]; exact Nat.le_refl _)
  have bT := xb.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnr hnc
  refine wp_ev (a := nw B.rcs.length) (by rw [← bT.nr]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_
  refine colNms_wp b (pl := pl) (f := fun i => (B.rcs.map (·.lps)).getD i []) hT.pll hTR (by omega) (fun _ => hnr) (by decide) (fun s' y hy i hi => ?_) fun s3 c c1 c2 => ?_
  · have yT := hy.tab bT (fun _ q => q.elim) fun b hb => InS.sta (B := B) hnr hnc (.inr hb)
    obtain ⟨o, n, c1, c2, c3⟩ := (yT.rc i hi).lp
    exact ⟨o, n, c1, c2, by rw [show (B.rcs.map (·.lps)).getD i [] = B.rcs[i].lps by simp [List.getD, hi]]; exact c3⟩
  have bc : b.Lt b.top InZ (InS B) c := c1.mono (Nat.le_refl _) (fun _ q => q.elim) fun _ => .inr
  have xc := xb.trans bc xb.top
  have cT := xc.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnr hnc
  have cI : c.Im (fun _ _ => 0) := c1.im (b1.im a3 noImW) noImW
  have cC : c.CtL B := fun i hi => by
    obtain ⟨w, w1, w2⟩ := b2.move c1 hTC hnc (fun q => absurd rfl q) (by decide) (fun i hi ⟨j, j1, j2⟩ => by
      have r1 := (row_num (T := 292066164736) (i := i) (o := 44) hTC (by omega) (fun q => absurd rfl q) (by decide)).1
      have a0 : (292059873280 : W).toNat = 292059873280 := rfl
      have a1 : (292066164736 : W).toNat = 292066164736 := rfl
      have a2 : (44 : W).toNat = 44 := rfl
      have a3 : (60 : W).toNat = 60 := rfl
      omega) i hi
    exact ⟨w, w1, by rw [show B.cts[i].lps = (B.cts.map (·.lps)).getD i [] by simp [List.getD, hi]]; exact w2⟩
  rw [Fd_ndmk G.hctx]
  refine c.call (c.dec.sort (u := .zero) c.dec.lv0) fun w s4 d d1 hd => ?_
  have hd : d.D w (.sort .zero) := hd
  obtain ⟨e1, e, h1, h2, -⟩ := d.st64 (Z := fun q => q = 68719478616) (k := d.top) (a := 68719478616) (v := w) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  refine wp_upd e1 (wp_pure ?_)
  have ce : c.Lt c.top InZ (fun _ => False) e := (d1.no.trans (h1.mono (Nat.le_refl _) fun _ q => .inr q) d1.top).lt fun q hq => hq.ntb.1
  have xe := xc.trans (ce.mono (Nat.le_refl _) (fun _ h => h) fun _ h => h.elim) xc.top
  refine ⟨e, xe, xe.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnr hnc, ?_, cC.move' ce hnc, c2.move ce hTR (by omega) (fun _ => hnr) (by decide) (fun _ _ h => h), ?_⟩
  · exact h1.im (d1.im cI noImW) fun q hq hi => by subst hq; have := ownIm hi; revert this; decide
  · show e.Q.D (upd1 s4.mem 68719478616 w 68719478616) _
    rw [upd1_self]
    exact h1.den hd
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.indInit
