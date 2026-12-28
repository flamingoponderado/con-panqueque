import ConPanqueque.Lift.Trial.GtEq
import ConPanqueque.Lift.Trial.RdConst

/-!
# Trial: levels, pinned names and the small constructors of the gates

`LvR l u`: the word `l` is the level `u`.  `CelR`: the cells of the pinned names.  With them the builders `pn_*` of the program make the terms that con-leche writes.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (AtomOps InstOps Atoms)
open ConLeche (Level Name)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- `ll_mk` of a list that may lie in the upper scratch words. -/
theorem ll_at_wpN (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {S : SPar} {s : St σ} {a : Atoms} {p : W} {xs : List Nat} (hS : RepsN C S s.mem a) (hf : DropOk s.ffi relName) (hp : ArgsAt C s.mem p (xs.map nw))
    (hxs : ∀ x ∈ xs, x < a.nl ∧ x < 2 ^ 32) (hlen : xs.length < 2 ^ 28) (p1 : 94489280512 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712 ∨ (171798691840 ≤ p.toNat ∧ p.toNat + 4 * xs.length ≤ 335007449088)) :
    wp (Nm.l_ll_mk C p (nw xs.length) 0) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ j a', putLvls a (xs.map a.lvl) = (j, a') ∧ x = nw j ∧ j < 2 ^ 32 ∧ a.Ext a' ∧
      j < a'.nls ∧ RepsN C S s'.mem a' ∧ ∀ q, ¬ AtA q → s'.mem q = s.mem q) X s := by
  have hr : Reps C s.mem a := hS.1
  obtain ⟨r1, P1, hP1, h26, R1, R2⟩ := hr.ls
  have lt1 : ∀ x ∈ xs, x < a.nl := fun x hx => (hxs x hx).1
  by_cases h0 : xs = []
  · subst h0
    have hV : a.lvls 0 = [] := by
      rcases R1.den 0 R1.pos with ⟨-, -, g⟩ | ⟨g, -⟩
      · rw [g, R1.r0.2]; rfl
      · rw [R1.r0.1] at g; exact absurd g (by decide)
    unfold Nm.l_ll_mk
    show wp (Nm.s_ll_mk C _ _ _).1 _ _ _
    dsimp only [Nm.s_ll_mk]
    exact wp_ite (fun _ => wp_pure ⟨SameF.refl _, 0, a, putLvls_stored R1.inj R1.pos hV, rfl, by decide, .refl _, R1.pos, hS, fun _ _ => rfl⟩) fun q => absurd rfl q
  have hden : LsDen a (xs.map a.lvl) ⟨false, xs, P1⟩ := .inl ⟨rfl, lt1, rfl⟩
  refine (ll_mk_wpN (nmf := false) hD hX R1 h26 hr.lv hf hp (List.length_pos_iff.mpr h0) hlen (fun x hx => (hxs x hx).2) ⟨by omega, p2⟩ hden
    (fun q => absurd q (by decide))).imp ?_ fun _ _ _ x => x
  rintro w s5 ⟨hf5, hfr5, hor⟩
  have lv5 : LvRep C s5.mem a := hr.lv.frame hD fun q c => hfr5 q fun d => c.sep.1 d.ls
  have ml5 : MemL C s5.mem a := hr.ml.frame hD (.refl _) fun q c => hfr5 q fun d => (LiT.sep c).1 d.ls
  have mls5 : MemLs C s5.mem a := hr.mls.frame hD (.refl _) fun q c => hfr5 q fun d => LsT.sep c d.ls
  have out : ∀ q, ¬ AtA q → s5.mem q = s.mem q := fun q hq => hfr5 q fun c => hq (.inl (.inr (.inl c.ls)))
  have lt : ∀ a', a'.lit = a.lit → a'.litR = a.litR → Lit.LitRep C S.keep s5.mem a' := fun a' h1 h2 =>
    hS.2.2.frame hD.reg h1 h2 fun q c => hfr5 q fun d => LvA.nlt (.inr (.inl d.ls)) c
  rcases hor with ⟨j, hj, hj1, hj2, rfl, L5⟩ | ⟨hno, rfl, r', P', hP', hr', h26'', -, L5⟩
  · have hjV : a.lvls j = xs.map a.lvl := by
      rcases R1.den j hj with ⟨-, -, g⟩ | ⟨g, -⟩
      · rw [g, hj2]
      · rw [hj1] at g; exact absurd g (by decide)
    exact ⟨hf5, j, a, putLvls_stored R1.inj hj hjV, rfl, by omega, .refl _, hj, ⟨⟨lv5,
      ⟨r1, P1, hP1, h26, L5, R2.move (.refl _) rfl (fun _ _ => rfl) hfr5⟩, ml5, mls5,
      hr.mi.frame hD hr.ls.nin rfl (Nat.le_refl _) fun q c => hfr5 q c.nll⟩, fun p ps q => (hS.2.1 p ps q).move h26 R1 L5 (.refl _) fun _ _ => rfl, lt _ rfl rfl⟩, out⟩
  · have hx := pushLs_ext a (xs.map a.lvl)
    exact ⟨hf5, a.nls, pushLs a (xs.map a.lvl), putLvls_new (R1.fresh hr.lv lt1 hno), rfl, by omega, hx, Nat.lt_succ_self _, ⟨⟨lv5.push _, ⟨r', P', hP', h26'', L5, R2.move hx rfl hr' hfr5⟩,
      ml5.frame hD hx fun _ _ => rfl, mls5.frame hD hx fun _ _ => rfl,
      hr.mi.frame hD hr.ls.nin rfl hx.nls fun q c => hfr5 q c.nll⟩, fun p ps q => (hS.2.1 p ps q).move h26 R1 L5 hx hr', lt _ rfl rfl⟩, out⟩

end ConPanqueque.Lift.Stores

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}
theorem FInv.llmkN (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {p : W} {xs : List Nat} (hp : ArgsAt C s.mem p (xs.map nw)) (hxs : ∀ x ∈ xs, x < fs.atoms.nl ∧ x < 2 ^ 32) (hlen : xs.length < 2 ^ 28)
    (p1 : 94489280512 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712 ∨ (171798691840 ≤ p.toNat ∧ p.toNat + 4 * xs.length ≤ 335007449088)) :
    wp (Nm.l_ll_mk C p (nw xs.length) 0) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ j a' ty', w = nw j ∧ j < 2 ^ 26 ∧ j < a'.nls ∧ a'.lvls j = xs.map fs.atoms.lvl ∧ a'.nl = fs.atoms.nl ∧ a'.lvl = fs.atoms.lvl ∧ fs.atoms.Ext a' ∧
      (∀ q, ¬ AtA q → s'.mem q = s.mem q) ∧ FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b s' I { fs with atoms := a' } g l c) X s := by
  refine (ll_at_wpN hA.domL hX h.pre.rep h.drop hp hxs hlen p1 p2).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, j, a', e2, rfl, -, hx, hj, hR, o⟩
  obtain ⟨-, -, q3, q4, q5⟩ := putLvls_spec fs.atoms (xs.map fs.atoms.lvl)
  have hinj := putLvls_inj h.inj (xs.map fs.atoms.lvl)
  rw [e2] at q3 q4 q5 hinj
  obtain ⟨ty', st⟩ := h.pre.atoms' (envN_of hA) e1 hx hR o
  exact ⟨e1, j, a', ty', rfl, Nat.lt_of_lt_of_le hj (Reps_ls0 hR.1).1, hj, q3, q4, q5, hx, o, h.atoms (fs' := { fs with atoms := a' }) st.sf (fun q hq => o q (AreaG.nat hq)) hx hinj rfl rfl rfl rfl rfl rfl rfl st.pre⟩
end

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ}

/-- **More atoms, the same nodes.** -/
theorem Bst.atoms (Q : Bst G g s) {a' : Atoms} {ty' : Gh} (hφ : SameF s.ffi s'.ffi) (hx : Q.fs.atoms.Ext a') (o : ∀ q, ¬ AtA q → s'.mem q = s.mem q)
    (h : FInv G.hctx G.hA (G.hE 11) Q.slot G.cmp Q.B G.nnm G.env Q.S Q.Lp Q.Rl Q.nn ty' Q.b s' Q.I { Q.fs with atoms := a' } g Q.l Q.c) : ∃ Q' : Bst G g s', Q.Le NoW Q' ∧ Q'.fs.atoms = a' := by
  refine ⟨⟨Q.slot, Q.B, Q.S, Q.Lp, Q.Rl, Q.nn, ty', Q.b, Q.I, _, Q.l, Q.c, h⟩, ⟨hφ, hx.name, fun _ _ h => h, fun w t hd => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nl, hx.lvl j hj⟩, fun q hq _ _ => o q fun x => hq (.inr (.inl x)), Nat.le_refl _, fun _ _ => rfl, fun n hn => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nls, hx.lvls j hj⟩, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nin, hx.inst j hj⟩⟩, rfl⟩
  · exact (Nd.den_mem (fun q q1 q2 => o q fun x => by have := x.num'; omega) hd).keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact NM.L2.absN_ext Q.inv.wf.nodes hx (fun _ _ h => h) n _ (Array.getElem?_eq_getElem (by rw [Q.inv.sz]; exact hn))

/-- The word `l` is the level `u`. -/
def LvR (l : W) (u : Level) (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∃ j, l = nw j ∧ j < Q.fs.atoms.nl ∧ Q.fs.atoms.lvl j = u

instance {Z : W → Prop} {l : W} {u : Level} : Kept Z (LvR (G := G) l u) := ⟨fun _ _ h ⟨j, h1, h2, h3⟩ => ⟨j, h1, (h.lv j h2).1, (h.lv j h2).2.trans h3⟩⟩

/-- The cells of the pinned names. -/
def CelR (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∀ a n, (a, n) ∈ pinCells → ∃ i, i < G.nnm ∧ ld64 C s.mem a = some (nw i) ∧ Q.fs.atoms.name i = n

theorem CelR.kept {Z : W → Prop} (hz : ∀ q, PinA q → ¬ Z q) : Kept Z (CelR (G := G)) := ⟨fun Q Q' h r a n hx => by
  obtain ⟨i, i1, i2, i3⟩ := r a n hx
  have hp := pinCells_at _ hx
  exact ⟨i, i1, (ld64_congr' (h.mem _ (fun q => by
    unfold QuW at q; unfold PinA at hp
    rcases q with q | q | q | q | q
    · have q := q.1; unfold NW at q; omega
    · have := q.num'; omega
    · omega
    · omega
    · omega) (hz _ hp) hp.g.1)).trans i2, by rw [h.name]; exact i3⟩⟩

/-- What a thing that is kept says. -/
class Has (R R' : ∀ (g : State) (s : St σ), Bst G g s → Prop) : Prop where
  has : ∀ {g : State} {s : St σ} (Q : Bst G g s), R g s Q → R' g s Q
instance (priority := high) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} : Has R R := ⟨fun _ h => h⟩
instance {R R1 R' : ∀ (g : State) (s : St σ), Bst G g s → Prop} [h : Has R R'] : Has (And2 R R1) R' := ⟨fun Q r => h.has Q r.1⟩
instance {R R1 R' : ∀ (g : State) (s : St σ), Bst G g s → Prop} [h : Has R1 R'] : Has (And2 R R1) R' := ⟨fun Q r => h.has Q r.2⟩

theorem nl_lt (Q : Bst G g s) : Q.fs.atoms.nl < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := Q.inv.pre.far
  have := hp.evm.lvl.1.lv.cap
  omega

variable {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} {a b c l : W} {F T E Y : Expr} {u : Level}

/-- The level 0. -/
theorem Blt.lv0 (h : Blt V Z R Q0 P L s') : Blt V Z (And2 R (LvR 0 .zero)) Q0 P L s' := h.re fun _ Q r => by
  obtain ⟨cells, hp, -⟩ := Q.inv.pre.far
  exact ⟨r, 0, rfl, hp.evm.lvl.1.lv.pos, hp.evm.lvl.1.lv.zero⟩

/-- A level. -/
theorem Blt.lvmk [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {t x y : Nat} {u : Level} (hL : ∀ {g1 : State} (Q : Bst G g1 s'), R g1 s' Q → Q.fs.atoms.name = Q0.fs.atoms.name → LvDen Q.fs.atoms Q.fs.atoms.nl t x y u ∧ Kids Q.fs.atoms u) :
    wp (Nm.l_lv_mk C (nw t) (nw x) (nw y)) (fun w s2 => Blt V Z (And2 R (LvR w u)) Q0 P L s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨l1, l2⟩ := hL Q hr h1.name
  refine (Q.inv.lvmk l1 l2).imp (fun w s2 ⟨e1, j, a', ty', e2, _, e3, e4, e5, e6, e7⟩ => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1, q2⟩ := Q.atoms e1 e5 (fun q hq => e6 q fun x => hq (.inl (.inl (.inl x)))) e7
  exact ⟨g1, sg, Q', hq, h1.trans q1.no, ⟨hK.keep _ _ q1 hr, j, e2, by rw [q2]; exact e3, by rw [q2]; exact e4⟩, fun p hp => q1.den _ _ (h2 p hp)⟩

theorem Blt.sort [hK : Kept NoW R] [hl : Has R (LvR l u)] (h : Blt V Z R Q0 P L s') : wp (Nm.l_nd_mk C 2 l 0 0) (fun w s2 => Blt V Z R Q0 P ((w, .sort u) :: L) s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨j, rfl, j1, j2⟩ := hl.has Q hr
  have j32 := Nat.lt_trans j1 (nl_lt Q)
  have hv : View Q.fs.atoms Q.D (nw Q.B) (nw j) 0 0 2 (.sort u) := by rw [← j2]; exact .sort rfl j32 j1
  refine (Q.node (k := 2) hv (by decide) (by unfold Canon; simp) (by rw [nw_toNat j32]; exact j32) (by decide) (by decide) (fun x => absurd x (by decide))).imp (fun w s2 ⟨Q', q1, q2⟩ => ?_) fun _ _ _ x => x
  exact ⟨g1, sg, Q', hq, h1.trans q1.no, hK.keep _ _ q1 hr, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact q2
      · exact q1.den _ _ (h2 p hp)⟩

/-- The scratch words of the builders. -/
def BuW (q : W) : Prop := 300647743744 ≤ q.toNat ∧ q.toNat < 300647841792

/-- **A constant with one level.** -/
theorem Blt.const1 [hB : Kept BuW R] [hl : Has R (LvR l u)] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {k : Nat} (hk : k < 2 ^ 27) :
    wp (Nm.l_pn_c1 C (nw k) l) (fun w s2 => Blt V Z R Q0 P ((w, .const (Q0.fs.atoms.name k) [u]) :: L) s2) X s' := by
  have hK : Kept NoW R := hB.no
  dsimp only [Nm.l_pn_c1, Nm.s_pn_c1]
  have a8 : align8 (300647743744 : W) = 300647743744 := by decide
  obtain ⟨m5, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s'.mem) (a := 300647743744) l (by decide) (by rw [a8]; exact G.hA _ (by decide) (by decide) (by decide))
  have h5 : Blt V Z R Q0 P L { s' with mem := m5 } := h.scr (Z' := BuW) hz (.refl _) (fun q hq => v4 q fun x => hq (by subst x; rw [a8]; unfold BuW; decide)) fun q x => .inl (by unfold BuW at x; unfold RkW; omega)
  refine wp_upd v1 (wp_retS ?_)
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h5.dec
  obtain ⟨j, rfl, j1, j2⟩ := hl.has Q hr
  have j32 := Nat.lt_trans j1 (nl_lt Q)
  refine callT ((Q.inv.llmkN (p := 300647743744) (xs := [j]) ⟨by decide, by show (300647743744 : W).toNat + 4 * 1 < 2 ^ 64; decide, fun i w hi => ?_⟩ (fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨j1, j32⟩) (by show 1 < 2 ^ 28; decide) (by decide)
    (.inr ⟨by decide, by show (300647743744 : W).toNat + 4 * 1 ≤ 335007449088; decide⟩))) fun w s6 h6 => ?_
  · cases i with
    | zero => obtain rfl := Option.some.inj hi; exact v2.trans (congrArg some (lo32_of (by rw [nw_toNat j32]; exact j32)))
    | succ i => simp at hi
  obtain ⟨f6, ls, a6, ty6, rfl, l26, l1, l2, n1, l3, x6, o6, i6⟩ := h6
  obtain ⟨Q', q1, q2⟩ := Q.atoms f6 x6 o6 i6
  refine wp_popS ?_
  rw [Fd_ndmk G.hctx]
  let Q'' := Q'.still (s' := s6.dec) rfl rfl
  have q3 := Q'.le_still (Z := NoW) (s' := s6.dec) rfl rfl
  have e2 : Q''.fs.atoms = a6 := q2
  have hv : View Q''.fs.atoms Q''.D (nw Q''.B) (nw k) (nw ls) 0 3 (.const (Q0.fs.atoms.name k) [u]) := by
    have e : a6.lvls ls = [u] := by rw [l2]; show [Q.fs.atoms.lvl j] = _; rw [j2]
    have n : a6.name = Q0.fs.atoms.name := x6.name.trans h1.name
    rw [e2, ← n, ← e]; exact .const rfl rfl hk (by omega) l1
  refine callT (s := s6) (Q''.node (k := 3) hv (by decide) (by unfold Canon; simp) (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega) (by decide) fun _ j' hj' e => ?_) fun w s2 ⟨Q3, q4, q5⟩ => wp_pure ?_
  · obtain rfl : ls = j' := nw_inj (by omega) hj' e
    rw [e2]
    exact ⟨[j], fun x hx => by rw [List.mem_singleton.1 hx]; rw [n1]; exact j1, by rw [l2, l3]⟩
  · have q := (q1.trans q3).trans q4
    exact ⟨g1, sg, Q3, hq, h1.trans q.no, hK.keep _ _ q hr, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact q5
      · exact q.den _ _ (h2 p hp)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Blt.const1
