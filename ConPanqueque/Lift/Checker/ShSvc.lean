import ConPanqueque.Lift.Checker.ShNd
import ConPanqueque.Lift.Checker.ShKeep
import ConPanqueque.Lift.Checker.ShLs
import ConPanqueque.Lift.Checker.NfEng
import ConPanqueque.Lift.Checker.Case3
import ConPanqueque.Lift.Checker.LnBase
import ConPanqueque.Lift.Checker.NatDivmod
import ConPanqueque.Lift.Checker.InferAtom

/-!
# the old program's functions on levels, as the core uses them

**`Lvs`**: what the core keeps of the old program's state: the stores of levels and literals, the tables of the comparison of levels, and every word that neither the core nor these functions write.
**`svc`**: the functions of the old program do what the core asks (`Svc`).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConPanqueque.Lift.Lvl (Reps RepsN LvA LiOwn LvOwn LsOwn IcOwn LlOwn NmL LvRep LsRep DomL)
open ConPanqueque.Lift.Nf (LeqRep LeqOwn)
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

variable {σ : Type}

/-- The word of the remainder (`nat_divmod`). -/
abbrev Rem : W := nw 149253259296

/-- The words that the functions on levels and the core write. -/
def Wm (q : W) : Prop := LvA q ∨ LeqOwn q ∨ OwnK q.toNat ∨ q = Rem

/-- **What the core keeps of the old program's state**, since it was `m0` with the atoms `A0`. -/
structure Lvs (C : Ctx) (S : SPar) (m0 : W → W) (A0 : Atoms) (m : W → W) (A : Atoms) : Prop where
  ext : A0.Ext A
  rep : RepsN C S m A
  leq : LeqRep C m A
  same : ∀ q, ¬ Wm q → m q = m0 q
  inj : A0.Inj → A.Inj

theorem own_lvA {q : W} (h : LvA q) : ¬ OwnK q.toNat := by have := h.num; unfold OwnK; omega
theorem own_ltA {q : W} (h : Lit.LtA q) : ¬ OwnK q.toNat := by have := h.num; unfold OwnK; omega
theorem own_leq {q : W} (h : LeqOwn q) : ¬ OwnK q.toNat := by have := h.num; unfold OwnK; omega
theorem lvA_leq {q : W} (h : LvA q) : ¬ LeqOwn q := fun c => (leqOwn_sep c).2.1 (.inl h)
theorem ltA_leq {q : W} (h : Lit.LtA q) : ¬ LeqOwn q := fun c => (leqOwn_sep c).2.1 (.inr h)

section
variable {C : Ctx} {S : SPar} {m0 m m' : W → W} {A0 A A' : Atoms}

/-- The literals, when only the word of the remainder changed. -/
theorem litRep_rem (hC : Region.Dom C) {keep : Nat} (h : Lit.LitRep C keep m A) (e1 : A'.lit = A.lit) (e2 : A'.litR = A.litR) (e : ∀ q, Lit.LtA q → q ≠ Rem → m' q = m q) : Lit.LitRep C keep m' A' := by
  obtain ⟨N, off, L, nb, P, F, B, t, h1, h2, h3⟩ := h
  have r : Rem.toNat = 149253259296 := rfl
  refine ⟨N, off, L, nb, P, F, B, t, h1.frame hC fun q hq => e q (.inl hq) fun c => ?_, h2.frame hC fun q hq => e q (.inr (.inr (.inl hq))) fun c => ?_, h3.at e1 e2⟩
  · have := Big.bigOwn_range hq; rw [c, r] at this; omega
  · have e5 : Blob.aL.toNat = 68719483008 := rfl
    have e6 : Blob.pL.toNat = 176901062656 := rfl
    rw [c] at hq; unfold Blob.BlOwn T8.Own at hq; rw [r] at hq; omega

theorem Lvs.start (h : RepsN C S m0 A0) (hl : LeqRep C m0 A0) : Lvs C S m0 A0 m0 A0 := ⟨.refl _, h, hl, fun _ _ => rfl, id⟩

/-- **The core's own words** do not matter to it. -/
theorem Lvs.own (hD : DomL C) (h : Lvs C S m0 A0 m A) (e : ∀ q : W, ¬ OwnK q.toNat → m' q = m q) : Lvs C S m0 A0 m' A :=
  ⟨h.ext, ⟨h.rep.1.frame hD fun q hq => e q (own_lvA hq), fun p ps q => (h.rep.2.1 p ps q).frame h.rep.1.n26 (.refl _) fun q hq => e q (own_lvA (.inr (.inl hq.ls))), h.rep.2.2.frame hD.reg rfl rfl fun q hq => e q (own_ltA hq)⟩,
    h.leq.frame hD (.refl _) fun q hq => e q (own_leq hq), fun q hq => (e q fun c => hq (.inr (.inr (.inl c)))).trans (h.same q hq), h.inj⟩

theorem Lvs.fr (hD : DomL C) : Fr (Lvs C S m0 A0) := fun _ _ _ h e => h.own hD fun q hq => by
  have := e q.toNat q.isLt hq
  rwa [show nw q.toNat = q from BitVec.eq_of_toNat_eq (nw64 q.isLt)] at this

/-- **A function on levels**: more levels, in their own words. -/
theorem Lvs.step (hD : DomL C) (h : Lvs C S m0 A0 m A) (hx : A.Ext A') (e1 : A'.lit = A.lit) (e2 : A'.litR = A.litR) (hr : Reps C m' A') (hn : ∀ p ps, NmL C m A p ps → NmL C m' A' p ps)
    (hi : A.Inj → A'.Inj) (e : ∀ q, ¬ LvA q → ¬ OwnK q.toNat → m' q = m q) : Lvs C S m0 A0 m' A' :=
  ⟨h.ext.trans hx, ⟨hr, fun p ps q => hn p ps (h.rep.2.1 p ps q), h.rep.2.2.frame hD.reg e1 e2 fun q hq => e q (fun c => Lvl.LvA.nlt c hq) (own_ltA hq)⟩,
    h.leq.frame hD hx fun q hq => e q (fun c => lvA_leq c hq) (own_leq hq), fun q hq => (e q (fun c => hq (.inl c)) fun c => hq (.inr (.inr (.inl c)))).trans (h.same q hq), fun q => hi (h.inj q)⟩

end

/-! ## The invariant -/

section
variable {p : Pm} {m m' : W → W} {g : Gs}

/-- **The invariant with more levels**: the core's words are as they were, but for those that mean nothing. -/
theorem Inv.lev {A' : Atoms} (hC : Dm p.C) (h : Inv p m g) (hx : g.A.Ext A') (hP : p.P m' A') (e : ∀ k, OwnK k ∨ (2147483648 ≤ k ∧ k < 4026531840) → ¬ Qt k → m' (nw k) = m (nw k)) : Inv p m' { g with A := A' } := by
  have c0 : col N0 = 249108105216 := rfl
  have cE : col NE = 251255588864 := rfl
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => e j (by unfold OwnK; omega) (by unfold Qt; omega)
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [c0] at h1; rw [cE] at h2; exact e j (by unfold OwnK; omega) (by unfold Qt; omega)
  exact ⟨hP, h.perm,
    h.rows.frame hx fun k h1 h2 => e k (by unfold OwnK; omega) (by unfold Qt; omega),
    by rw [e _ (by unfold OwnK; omega) (by unfold Qt; omega)]; exact h.nk, by rw [e _ (by unfold OwnK; omega) (by unfold Qt; omega)]; exact h.nn,
    h.cells.congr h.rows h.log hL hc,
    h.hk.congr (Nat.le_refl _) (by decide) (e _ (by unfold OwnK; omega) (by unfold Qt; omega)) fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega),
    h.hn.congr (Nat.le_refl _) (by decide) (e _ (by unfold OwnK; omega) (by unfold Qt; omega)) fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega),
    h.walks.congr (e _ (by unfold OwnK; omega) (by unfold Qt; omega)) fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega),
    (h.facts.congr hC fun k hk => by unfold TbW at hk; exact e k (by unfold OwnK; omega) (by unfold Qt; omega)).mono hx (Le.refl _),
    h.opn.congr h.rows (e _ (by unfold OwnK; omega) (by unfold Qt; omega)) (fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega)) hc,
    h.log.congr hL,
    h.gch.congr fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega), (h.lch.congr fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega)).mono hx,
    h.rwm.congr h.rows hc, (h.sld.congr fun j h1 h2 => e j (by unfold OwnK; omega) (by unfold Qt; omega)).mono (Le.refl _) hx⟩

/-- A quiet step, where no word of the core changed. -/
theorem stq_lev {A' : Atoms} (h : Inv p m g) (hx : g.A.Ext A') (e : ∀ k, OwnK k → m' (nw k) = m (nw k)) : Stq m m' g { g with A := A' } where
  D := Le.refl _
  A := hx
  gn := Nat.le_refl _
  wk := fun _ _ => rfl
  op := rfl
  pl := fun n T hn => by
    have r := h.rows.Rng hn; unfold Rng at r
    exact rd_congr (by unfold col; omega) (e _ (by unfold OwnK col; omega))
  top := e _ (by unfold OwnK; omega)
  ss := fun k h1 _ h2 => e k (by unfold OwnK; omega)
  par := fun k hk => e k (by unfold Par at hk; unfold OwnK; omega)
  all := fun k h1 h2 => e k (by unfold OwnK; omega)
  gn' := rfl
  wk' := rfl

theorem k_lvA {k : Nat} (h : OwnK k ∨ (2147483648 ≤ k ∧ k < 4026531840)) : ¬ LvA (nw k) ∧ ¬ LeqOwn (nw k) := by
  have e : (nw k).toNat = k := nw64 (by unfold OwnK at h; omega)
  constructor
  · intro c; have := c.num; unfold OwnK at h; omega
  · intro c; have := c.num; unfold OwnK at h; omega

end

/-! ## The functions -/

section
variable {C : Ctx} {S : SPar} {m0 : W → W} {A0 : Atoms} {env : Env} {B : Nat} {D0 : Nat → Option Expr}

/-- The parameters of the core, for the checker. -/
abbrev pq (C : Ctx) (S : SPar) (m0 : W → W) (A0 : Atoms) (env : Env) (B : Nat) (D0 : Nat → Option Expr) : Pm := ⟨Lvs C S m0 A0, C, env, B, D0⟩

/-- **What a function on levels leaves.** -/
theorem nx_lev (hA : DomAll C) {s s' : St σ} {g : Gs} {A' : Atoms} {Q : Gs → W → Prop} {w : W} (h : Inv (pq C S m0 A0 env B D0) s.mem g) (hφ : SameF s.ffi s'.ffi) (hx : g.A.Ext A') (e1 : A'.lit = g.A.lit) (e2 : A'.litR = g.A.litR)
    (hr : Reps C s'.mem A') (hn : ∀ p ps, NmL C s.mem g.A p ps → NmL C s'.mem A' p ps) (hi : g.A.Inj → A'.Inj) (e : ∀ q, ¬ LvA q → s'.mem q = s.mem q) (hQ : Q { g with A := A' } w) : Nx (pq C S m0 A0 env B D0) s g Q w s' :=
  ⟨{ g with A := A' }, h.lev (Dm.of hA) hx (Lvs.step hA.domL h.old hx e1 e2 hr hn hi fun q q1 _ => e q q1) fun _ hk _ => e _ (k_lvA hk).1, stq_lev h hx fun _ hk => e _ (k_lvA (.inl hk)).1, hφ, hQ⟩

/-- **What a comparison of levels leaves.** -/
theorem nx_leq (hA : DomAll C) {s s' : St σ} {g : Gs} {Q : Gs → W → Prop} {w : W} (h : Inv (pq C S m0 A0 env B D0) s.mem g) (hs : Nf.LeqSt C g.A s.mem s.ffi s') (hQ : Q g w) : Nx (pq C S m0 A0 env B D0) s g Q w s' :=
  ⟨g, h.lev (A' := g.A) (Dm.of hA) (.refl _) ⟨h.old.ext, ⟨h.old.rep.1.frame hA.domL fun q hq => hs.out q (lvA_leq hq), fun p ps q => (h.old.rep.2.1 p ps q).frame h.old.rep.1.n26 (.refl _) fun q hq => hs.out q (lvA_leq (.inr (.inl hq.ls))),
      h.old.rep.2.2.frame hA.domL.reg rfl rfl fun q hq => hs.out q (ltA_leq hq)⟩, hs.rep, fun q hq => (hs.out q fun c => hq (.inr (.inl c))).trans (h.old.same q hq), h.old.inj⟩ fun _ hk _ => hs.out _ (k_lvA hk).2,
    stq_lev h (.refl _) fun _ hk => hs.out _ (k_lvA (.inl hk)).2, hs.ffi, hQ⟩

/-- The names of a list, when the lists are as they were. -/
theorem nmL_li {m m' : W → W} {A A' : Atoms} (h : Reps C m A) (hx : A.Ext A') (e : ∀ q, ¬ LiOwn q → m' q = m q) : ∀ p ps, NmL C m A p ps → NmL C m' A' p ps := fun _ _ q => q.frame h.n26 hx fun q hq => e q (Lvl.LiOwn.nll hq)

/-- The words of the table of the permanent terms are none of the core's. -/
theorem nds_lev (hA : DomAll C) {m m' : W → W} {sl : Nat → W} {cnt hn : Nat} (h : Nd.NdS C m sl cnt hn) (e : ∀ q, ¬ Wm q → m' q = m q) (hc : 2 ^ 31 + 16 * cnt ≤ N1) : Nd.NdS C m' sl cnt hn := by
  have n1 : N1 = 4026531840 := rfl
  have o : ∀ q : W, (2147483648 ≤ q.toNat ∧ q.toNat < 4026531840) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ q.toNat = 68719476744 → m' q = m q := fun q hq => e q fun c => by
    rcases c with c | c | c | c
    · have := c.num; omega
    · have := c.num; omega
    · unfold OwnK at c; omega
    · have := congrArg BitVec.toNat c; have r : Rem.toNat = 149253259296 := rfl; omega
  have k : ∀ i, i < cnt → Nd.keyOf m' i = Nd.keyOf m i := fun i hi => by
    have hid := Nd.nid_nat (n := i) (by omega)
    have a1 := Front.w1A_toNat (N := Nd.nid i) (by omega)
    unfold Nd.keyOf; rw [o _ (by omega), o _ (by omega)]
  exact ⟨⟨h.tab.congr k, fun j hj => (Nd.sl_same hA (fun q hq => o q (by unfold Nd.InT at hq; omega)) hj).trans (h.rd j hj), h.hn28, (o _ (by decide)).trans h.hnc⟩, fun i i0 hi => by rw [k i hi]; exact h.ch i i0 hi, h.pos, h.h20,
    (o _ (by decide)).trans h.lim, h.le, (o _ (by decide)).trans h.nd⟩

theorem addInst_lit (a : Atoms) (ps : List Name) (u : Nat) : (Lvl.addInst a ps u).2.lit = a.lit ∧ (Lvl.addInst a ps u).2.litR = a.litR := by
  unfold Lvl.addInst Lvl.putInst
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- **The functions of the old program do what the core asks.** -/
theorem svc (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hok : A0.OK) {sl : Nat → W} {cnt hn : Nat} (hT : Nd.NdS C m0 sl cnt hn) (hB : B = 2 ^ 31 + 16 * cnt) (hB1 : B ≤ N1) : Svc σ (pq C S m0 A0 env B D0) where
  ok := fun m g h => by
    have h1 := h.old.rep.1.nl; have h2 := h.old.rep.1.n26
    exact ⟨hok.ext h.old.ext, h1.1, by omega, h1.2⟩
  li := fun X s g l i hY h hf hl hi => by
    have hr := h.old.rep.1
    refine (Lvl.linst_wp hctx hA.domL (fun s => hY.cap 11 s (by decide)) (s.clock + 1) s g.A l i hr hl hi hf (Nat.lt_succ_self _)).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, j, a', h2, rfl, h3, h4⟩
    have sp := Lvl.addLvl_spec (Lvl.atI g.A i (g.A.lvl l)) hr.lv.ok
    rw [h2] at sp
    have x1 : Lvl.LExt g.A a' := sp.ext
    exact nx_lev hA h h1 x1.ext x1.lit x1.litR h3 (nmL_li hr x1.ext h4) (fun hI => (Lvl.lvlOps_keepsInj fun _ _ => 0).linst g.A a' l i j hI (by
      show (open Classical in if Lvl.LvOK g.A then Except.ok (Lvl.addLvl (Lvl.atI g.A i (g.A.lvl l)) g.A) else Except.error NM.L2.Err.internal) = _
      rw [ite_eq_left hr.lv.ok, h2])) (fun q hq => h4 q fun c => hq (.inl c)) ⟨j, rfl, sp.lt, sp.eq⟩
  ls := fun X s g l i hY h ht hf hl hi => by
    have hr := h.old.rep.1
    obtain ⟨t1, t2, t3⟩ := ht
    have e0 : (nw 68719477760 : W) = Stores.GSS := rfl
    have sb : Stores.SSBn = 143881404416 := rfl
    have se : Stores.SSE = 148176367616 := rfl
    unfold ssp at t1 t2 t3
    rw [e0] at t1 t2 t3
    refine (Lvl.lsinst_wp hctx hA.domL (fun s => hY.cap 11 s (by decide)) hr hl hi hf (b := s.mem Stores.GSS) ⟨by omega, by omega, by omega⟩ rfl).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, j, a', h2, rfl, h3, h4, h5, h6, h8⟩
    have ej : (Lvl.lvlOps fun _ _ => 0).lsinst g.A l i = Except.ok (j, a') := by
      show (open Classical in if Lvl.LvOK g.A then Except.ok (Lvl.addLs g.A l ((g.A.lvls l).map (Lvl.atI g.A i))) else Except.error NM.L2.Err.internal) = _
      rw [ite_eq_left hr.lv.ok, h2]
    have sp := (Lvl.lvlOps_ok fun _ _ => 0).lsinst g.A a' l i j hl hi ej
    obtain ⟨x1, x2, x3⟩ := sp
    have hl' := Lvl.addLs_lit g.A l ((g.A.lvls l).map (Lvl.atI g.A i)) hr.lv.ok
    rw [h2] at hl'
    have gs : Stores.GSS.toNat = 68719477760 := rfl
    -- what is not on the stack
    have o : ∀ q, ¬ LvA q → ¬ AreaT q → q ≠ Stores.GSS → s'.mem q = s.mem q := fun q q1 q2 => h6 q q1 fun c => q2 c.1
    have ok : ∀ k, OwnK k ∨ (2147483648 ≤ k ∧ k < 4026531840) → ¬ Qt k → s'.mem (nw k) = s.mem (nw k) := fun k hk hq => by
      have e : (nw k).toNat = k := nw64 (by unfold OwnK at hk; omega)
      refine o _ (k_lvA hk).1 (fun c => hq ?_) fun c => hq ?_
      · unfold AreaT at c; rw [e, sb] at c; unfold Qt; omega
      · have := congrArg BitVec.toNat c; rw [e, gs] at this; unfold Qt; omega
    have hP : Lvs C S m0 A0 s'.mem a' := Lvs.step hA.domL h.old x1 hl'.1 hl'.2 h3 h8 (fun hI => (Lvl.lvlOps_keepsInj fun _ _ => 0).lsinst g.A a' l i j hI ej) fun q q1 q2 => o q q1 (fun c => q2 (by unfold AreaT at c; rw [sb] at c; unfold OwnK; omega)) fun c => q2 (by rw [c, gs]; unfold OwnK; omega)
    refine ⟨{ g with A := a' }, h.lev (Dm.of hA) x1 hP ok, ⟨⟨Le.refl _, x1, Nat.le_refl _, fun _ _ => rfl, rfl, fun n T hn => ?_, h4, fun k k1 k2 k3 => ?_⟩, fun k hk => ?_⟩, h1, j, rfl, x2, x3⟩
    · have r := h.rows.Rng hn; unfold Rng at r
      exact rd_congr (by unfold col; omega) (ok _ (.inl (by unfold OwnK col; omega)) (by unfold Qt col; omega))
    · unfold ssp at k2
      rw [e0] at k2
      have e : (nw k).toNat = k := nw64 (by omega)
      by_cases c : k % 8 = 0
      · have t4 : k + 8 ≤ (s.mem Stores.GSS).toNat := by omega
        have w : ∀ j, j = k ∨ j = k + 4 → rd s'.mem j = rd s.mem j := fun j hj => by
          have e' : (nw j).toNat = j := nw64 (by omega)
          have q := h5 (nw j) (by rw [e', sb]; omega) (by rw [e']; omega) (by rw [e']; omega)
          rw [ld32_rd (Dm.of hA) (by omega) (by omega) (by omega), ld32_rd (Dm.of hA) (by omega) (by omega) (by omega)] at q
          have a := rd_lt s'.mem j; have b := rd_lt s.mem j
          exact (nw_iff (by omega) (by omega)).1 (Option.some.inj q)
        have w0 := w k (.inl rfl); have w4 := w (k + 4) (.inr rfl)
        unfold rd at w0 w4
        rw [ite_eq_left c, ite_eq_left c] at w0
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel] at w4
        refine BitVec.eq_of_toNat_eq ?_
        omega
      · exact h6 _ (k_lvA (k := k) (.inl (by unfold OwnK; omega))).1 (fun z => c (by have := z.2; omega)) fun z => by have := congrArg BitVec.toNat z; rw [e, gs] at this; omega
    · unfold Par at hk
      have e : (nw k).toNat = k := nw64 (by omega)
      exact o _ (k_lvA (k := k) (.inl (by unfold OwnK; omega))).1 (fun c => by unfold AreaT at c; rw [e, sb] at c; omega) fun c => by have := congrArg BitVec.toNat c; rw [e, gs] at this; omega
  nd := fun X s g t a b c h ht ha hb hc hh => by
    subst hB
    exact nd_get_row hA (nds_lev hA hT h.old.same hB1) ht ha hb hc hh
  lr := fun m g h => h.old.rep.1.lv
  lv := fun X s g t x y L hY h hf hL => by
    have hr := h.old.rep.1
    refine (Lvl.lv_mk_wp hA.domL (fun s => hY.cap 11 s (by decide)) hr.lv hf hL).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, j, a', h2, rfl, h3, h4⟩
    have sp := Lvl.putLvl_spec hr.lv.ok (hL.kids (Nat.le_refl _))
    rw [h2] at sp
    have x1 : Lvl.LExt g.A a' := sp.ext
    exact nx_lev hA h h1 x1.ext x1.lit x1.litR (hr.lvl hA.domL h3 x1 h4) (nmL_li hr x1.ext fun q hq => h4 q fun c => hq (.inl c)) (fun hI => by have := _root_.ConPanqueque.Lift.Lvl.putLvl_inj hr.lv.ok (hL.kids (Nat.le_refl _)) hI; rwa [h2] at this) (fun q hq => h4 q fun c => hq (.inl (.inl c))) ⟨j, rfl, sp.lt, sp.eq⟩
  nz := fun X s g l h hl => by
    have := lv_never_zero_wp (X := X) hctx (s.clock + 1) s g.A l h.old.rep.1.lv hl (Nat.lt_succ_self _)
    rwa [Fd_never hctx] at this
  le := fun X s g x y hY h hf hx hy => by
    refine (Nf.lv_eq_wp hctx hA.domL (fun s => hY.cap 11 s (by decide)) h.old.rep.1.lv h.old.leq hx hy hf).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, rfl⟩
    exact nx_leq hA h h1 fun c => Classical.byContradiction fun q => c (ite_eq_right q)
  les := fun X s g x y hY h hf hx hy => by
    refine (Nf.lvs_eq_wp hctx hA.domL (fun s => hY.cap 11 s (by decide)) (fun s => hY.cap 1 s (by decide)) h.old.rep.1.lv h.old.rep.1.ls h.old.leq hx hy hf).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, h2⟩
    exact nx_leq hA h h1 fun c => by
      cases e : Level.isEquivList (g.A.lvls x) (g.A.lvls y) with
      | true => rfl
      | false => exact absurd (h2.2 e) c
  im := fun X s g q u ps hY h hf hq hu => by
    have hr := h.old.rep.1
    refine (Lvl.inst_mk_wp hA.domL (fun s => hY.cap 11 s (by decide)) (fun s => hY.cap 1 s (by decide)) hr hf hq hu).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, i, a', h2, rfl, h3, h4⟩
    have hk := hok.ext h.old.ext
    obtain ⟨x1, x2, x3, x4⟩ := Lvl.addInst_ok hk.nin hk.inst0 h2
    have hl := addInst_lit g.A ps u
    rw [h2] at hl
    exact nx_lev hA h h1 x1 hl.1 hl.2 h3 (fun p ps q => q.frame hr.n26 x1 fun q hq => h4 q fun c => c.num.1 hq) x4 (fun q hq => h4 q fun c => hq (c.elim (fun c => .inr (.inl (.inl (by omega)))) fun c => c.lv)) ⟨i, rfl, x2, x3⟩
  ll := fun X s g b l hY h hf hn h4 h1 h2 hl => by
    have hr := h.old.rep.1
    have hk := hok.ext h.old.ext
    by_cases c : l.length = 0
    · obtain rfl := List.length_eq_zero_iff.mp c
      unfold Nm.l_ll_mk
      show wp (Nm.s_ll_mk C _ _ _).1 _ _ _
      dsimp only [Nm.s_ll_mk]
      refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
      exact nx_lev hA h (.refl _) (.refl _) rfl rfl hr (fun _ _ q => q) id (fun _ _ => rfl) ⟨0, rfl, hk.nls, hk.lvls0⟩
    have e : (nw b).toNat = b := nw64 (by omega)
    obtain ⟨r, P, hP, h26, R1, R2⟩ := hr.ls
    have nl := hr.nl.1
    have hx : ∀ x ∈ l, x < g.A.nl := fun x hx => by obtain ⟨j, hj⟩ := List.getElem?_of_mem hx; exact (hl j x hj).2
    have hp : ArgsAt C s.mem (nw b) (l.map nw) := ⟨by omega, by rw [List.length_map]; omega, fun j x hj => by
      rw [List.getElem?_map] at hj
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hj
      have := (List.getElem?_eq_some_iff.mp hy).1
      rw [show slot4 (nw b) j = nw (b + 4 * j) from nw_add b (4 * j), ld32_rd (Dm.of hA) (by omega) (by omega) (by omega), (hl j y hy).1]⟩
    have hden : Lvl.LsDen g.A (l.map g.A.lvl) ⟨false, l, P⟩ := .inl ⟨rfl, hx, rfl⟩
    refine (Lvl.ll_mk_wp (nmf := false) hA.domL (fun s => hY.cap 11 s (by decide)) R1 h26 hr.lv hf hp (by omega) hn (fun x q => by have := hx x q; omega) ⟨by omega, by omega⟩ hden fun q => absurd q (by decide)).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨f5, hfr, hor⟩
    have hfr : ∀ q, ¬ LlOwn q → s'.mem q = s.mem q := hfr
    have hlv : ∀ q, ¬ LvA q → s'.mem q = s.mem q := fun q hq => hfr q fun c => hq (.inr (.inl c.ls))
    have lv5 : LvRep C s'.mem g.A := hr.lv.frame hA.domL fun q c => hfr q fun d => c.sep.1 d.ls
    have ml5 := hr.ml.frame hA.domL (.refl _) fun q c => hfr q fun d => (Lvl.LiT.sep c).1 d.ls
    have mls5 := hr.mls.frame hA.domL (.refl _) fun q c => hfr q fun d => Lvl.LsT.sep c d.ls
    rcases hor with ⟨j, hj, hj1, hj2, rfl, L5⟩ | ⟨hno, rfl, r', P', hP', hr', h26'', L5⟩
    · have hjV : g.A.lvls j = l.map g.A.lvl := by
        rcases R1.den j hj with ⟨-, -, g⟩ | ⟨g, -⟩
        · rw [g, hj2]
        · rw [hj1] at g; exact absurd g (by decide)
      exact nx_lev hA h f5 (.refl _) rfl rfl ⟨lv5, ⟨r, P, hP, h26, L5, R2.move (.refl _) rfl (fun _ _ => rfl) hfr⟩, ml5, mls5, hr.mi.frame hA.domL hr.ls.nin rfl (Nat.le_refl _) fun q c => hfr q c.nll⟩
        (fun p ps q => q.move h26 R1 L5 (.refl _) fun _ _ => rfl) id hlv ⟨j, rfl, hj, hjV⟩
    · have hx' := Lvl.pushLs_ext g.A (l.map g.A.lvl)
      exact nx_lev hA h f5 hx' rfl rfl ⟨lv5.push _, ⟨r', P', hP', h26'', L5, R2.move hx' rfl hr' hfr⟩, ml5.frame hA.domL hx' fun _ _ => rfl, mls5.frame hA.domL hx' fun _ _ => rfl,
        hr.mi.frame hA.domL hr.ls.nin rfl hx'.nls fun q c => hfr q c.nll⟩ (fun p ps q => q.move h26 R1 L5 hx' hr') (fun hI => ⟨hI.lvl, L5.inj, hI.inst, hI.name, hI.lit⟩) hlv ⟨g.A.nls, rfl, Nat.lt_succ_self _, ite_eq_left rfl⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.svc
