import ConPanqueque.Lift.Checker.ShMc

/-!
# `sc_abs`: open variables become bound ones

**`sc_abs_wp`**: the last `n` open variables of a term (`plc`) become loose ones.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- **The place of an open variable** among the last `n`, the last one's 0. -/
def plc (op : List Nat) (n i : Nat) : Option Nat := if op.idxOf i < op.length ∧ op.length ≤ op.idxOf i + n then some (op.length - 1 - op.idxOf i) else none

theorem absF_hom (f : Nat → Option Nat) : Hom (absF f) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem dn_true : Dn fun _ _ => True := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => trivial⟩

section
variable {σ : Type}

/-! ## The text -/

noncomputable def a1P (C : Ctx) (w : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun v => if w = v then PM.pure (SR.norm (x.getD 4 0 :: x)) else g1P C w x
noncomputable def a4P (C : Ctx) (w w1 : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun v2 =>
    if ((if w = v then 1 else 0) &&& if w1 = v2 then 1 else 0 : W) = 0 then g4P C w w1 x else PM.pure (SR.norm (w :: x.getD 4 0 :: x))
noncomputable def a5P (C : Ctx) (w w1 : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun v2 =>
    if ((if w = v then 1 else 0) &&& if w1 = v2 then 1 else 0 : W) = 0 then g5P C w w1 x else PM.pure (SR.norm (w :: x.getD 4 0 :: x))

noncomputable def agP (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld64 C s.mem 68720001128) fun v => if a0 < v then PM.pure a0 else
    PM.ev (fun s => ld8 C s.mem (a0 <<< (4 : Nat) + 12)) fun v => ((if v = 14 then
        PM.ev (fun s => ld32 C s.mem (214748366848 + a0 <<< (4 : Nat) + 4)) fun v => PM.ev (fun s => ld64 C s.mem 68720001032) fun v1 => if v ≤ v1 then PM.pure (SR.retv a0) else
          PM.ev (fun s => ld64 C s.mem 68720001120) fun v2 => PM.popS List.tail ((Nm.l_sc_mk C 1 (a1 + v2 - v) 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw)
      else PM.pure (SR.norm [v, a0, a1])).seqS (mwP C (mcB C (Nm.l_sc_ag C) (a1P C) (a4P C) (a5P C)))).retS

theorem Fd_sc_ag {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 97, 103]) [a0, a1] = Nm.l_sc_ag C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_ag h]; rfl

theorem sc_ag_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_ag (σ := σ) C a0 a1 = agP C a0 a1 := by
  have e1 : Nm.l_sc_ag (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 97, 103]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ag h _ _).symm
  unfold agP mcB a1P a4P a5P g1P g4P g5P
  conv => rhs; rw [e1]
  rfl

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-! ## What is not changed is not made again -/

theorem both {w v w1 v2 : W} (h : ¬ ((if w = v then 1 else 0) &&& if w1 = v2 then 1 else 0 : W) = 0) : w = v ∧ w1 = v2 := by
  by_cases c : w = v
  · by_cases c' : w1 = v2
    · exact ⟨c, c'⟩
    · rw [ite_eq_right c'] at h; split at h <;> exact absurd rfl h
  · rw [ite_eq_right c] at h; split at h <;> exact absurd rfl h

theorem Inv.nw_inj {m : W → W} {g : Gs} (h : Inv p m g) {a b : Nat} {A B : Expr} (ha : g.D a = some A) (hb : g.D b = some B) (e : nw a = nw b) : A = B := by
  have h1 := h.rows.lt32 ha; have h2 := h.rows.lt32 hb
  obtain rfl := (nw_iff (by omega) (by omega)).1 e
  rw [ha] at hb; exact Option.some.inj hb

theorem a1_ok (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) : G1Ok p R φ N X f (a1P p.C) := fun s g k e w i sn E a y z hA he hw => by
  obtain ⟨-, i32, a', b', a1', a2', a3', d1', d2', d3', -⟩ := hA.inv.rdProj hY.dm he
  refine wp_ev a2' (wp_ite (fun c => wp_pure ⟨nw e, rfl, g, e, rfl, ?_, hA, Up.refl _⟩) fun _ => g1_ok hY hS hR hφ hH s g k e w i sn E a y z hA he hw)
  rw [hH.proj, hA.inv.nw_inj hw d3' c]; exact he

theorem a4_ok (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) : G4Ok p R φ N X f (a4P p.C) := fun s g k e w w1 F Y a y z hA he hw hw1 => by
  obtain ⟨-, a', b', c', a1', a2', -, d1', d2', -⟩ := hA.inv.rdApp hY.dm he
  refine wp_ev a1' (wp_ev a2' (wp_ite (fun _ => g4_ok hY hS hR hφ hH s g k e w w1 F Y a y z hA he hw hw1) fun c => wp_pure ⟨nw e, rfl, g, e, rfl, ?_, hA, Up.refl _⟩))
  rw [hH.app, hA.inv.nw_inj hw d1' (both c).1, hA.inv.nw_inj hw1 d2' (both c).2]; exact he

theorem a5_ok (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) : G5Ok p R φ N X f (a5P p.C) := fun s g k e w w1 t E T B a y z hA he hE hw hw1 => by
  have : ∃ a' b', ld32 p.C s.mem (nw e <<< (4 : Nat)) = some (nw a') ∧ ld32 p.C s.mem (nw e <<< (4 : Nat) + 4) = some (nw b') ∧ g.D a' = some T ∧ g.D b' = some B := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, a', b', q1, q2, q3, q4, -⟩ := hA.inv.rdLam hY.dm he; exact ⟨a', b', q1, q2, q3, q4⟩
    · obtain ⟨-, a', b', q1, q2, q3, q4, -⟩ := hA.inv.rdPi hY.dm he; exact ⟨a', b', q1, q2, q3, q4⟩
  obtain ⟨a', b', a1', a2', d1', d2'⟩ := this
  refine wp_ev a1' (wp_ev a2' (wp_ite (fun _ => g5_ok hY hS hR hφ hH s g k e w w1 t E T B a y z hA he hE hw hw1) fun c => wp_pure ⟨nw e, rfl, g, e, rfl, ?_, hA, Up.refl _⟩))
  have h1 := hA.inv.nw_inj hw d1' (both c).1; have h2 := hA.inv.nw_inj hw1 d2' (both c).2
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hH.lam, h1, h2]; exact he
  · rw [hH.pi, h1, h2]; exact he

/-! ## The walk -/

/-- **What the walk finds**: how many variables are left alone; a number that none of the others is below. -/
structure Abz (R : (W → W) → Gs → Prop) (op : List Nat) (n mn : Nat) : Prop where
  opn : ∀ m g, R m g → g.op = op ∧ OpnS m op
  p : ∀ m g, R m g → m (nw 68720001032) = nw (op.length - n)
  som : ∀ m g, R m g → m (nw 68720001128) = nw mn
  le : ∀ i j, plc op n i = some j → mn ≤ i
  n0 : N3 < mn ∧ mn < 2 ^ 32
  ln : n ≤ op.length ∧ op.length ≤ 2 ^ 24

/-- The word of a variable says its place. -/
theorem Inv.place {m : W → W} {g : Gs} (h : Inv p m g) (hs : OpnS m g.op) {e : Nat} {T : Expr} (he : g.D e = some (.fvar e T)) :
    (rd m (col e + 4) = 0 ∧ g.op.idxOf e = g.op.length) ∨ (rd m (col e + 4) = g.op.idxOf e + 1 ∧ g.op.idxOf e < g.op.length) := by
  by_cases c : e ∈ g.op
  · right
    have hl := List.idxOf_lt_length_of_mem c
    exact ⟨hs _ _ (by rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]), hl⟩
  · left
    refine ⟨Classical.byContradiction fun c' => c ?_, List.idxOf_eq_length c⟩
    exact List.mem_of_getElem? (h.opn.say e T he c')

theorem absF_none {f : Nat → Option Nat} {e : Expr} (h : ∀ l ∈ e.fvarLeaves, f l.1 = none) (k : Nat) : absF f e k = e := absF_self (Top.of_leaves h)

theorem sc_ag_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {op : List Nat} {n mn : Nat} (hV : Abz R op n mn) {γ : Nat} (hW : Wkg R γ (absF (plc op n))) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → k ≤ 65520 → wp (Nm.l_sc_ag p.C (nw e) (nw k)) (Ans p R φ N g (absF (plc op n) E k)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g k e E hA he hk
    have hC := hY.dm
    have q := (hA.inv.rows.Rng he).ad; have q' := hA.inv.rows.Rng he; unfold Rng at q'
    have hn0 := hV.n0; have hln := hV.ln
    have rc : RaOk p R φ N X (absF (plc op n)) (fun _ _ => True) (2 ^ 32) (Nm.l_sc_ag p.C) := fun s g k e E h1 h2 h3 h4 _ _ =>
      (ih s.dec.clock h2 s.dec g k e E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h3).imp (fun w s' h => h.le (Nat.le_of_lt h2)) fun _ _ _ x => x
    rw [sc_ag_eq hctx]
    unfold agP
    have e1 : ld64 p.C s.mem 68720001128 = some (nw mn) := by rw [← hV.som _ _ hA.r]; exact ld64_nw hC (k := 68720001128) (by decide) (by decide) (by decide)
    refine wp_ev e1 (wp_ite (fun c => wp_pure ⟨g, e, rfl, ?_, hA, Up.refl _⟩) fun c => ?_)
    · have c := (nw_lt (by omega) (by omega)).1 c
      rw [absF_none fun l hl => ?_]; exact he
      cases c' : plc op n l.1 with
      | none => rfl
      | some j => have := hV.le _ _ c'; have := (hA.inv.rows.leaf e E he l hl).1; omega
    have c : N3 < e := by have := mt (nw_lt (a := e) (b := mn) (by omega) (by omega)).2 c; omega
    have hf := (hA.inv.rows.fv _ _ he).1 c
    obtain ⟨t, fl, -, h2, -, h3, -, -, h5⟩ := hA.inv.hd hC he
    refine wp_ev h3 (wp_retS (wp_seqS (wp_ite (fun c1 => ?_) fun c1 => wp_pure ?_)))
    · obtain ⟨T, rfl⟩ : ∃ T, E = .fvar e T := by
        have t1 : ld8 p.C s.mem (nw e <<< (4 : Nat) + 12) = some (nw 14) := by rw [h3, c1]; rfl
        cases E with
        | fvar i T => obtain ⟨-, rfl, -⟩ := hA.inv.rdFvar hC he; exact ⟨T, rfl⟩
        | bvar | sort | const | lit => exact nomatch hf
        | app => exact absurd ((hA.inv.rdApp hC he).1.symm.trans t1) (by decide)
        | lam => exact absurd ((hA.inv.rdLam hC he).1.symm.trans t1) (by decide)
        | forallE => exact absurd ((hA.inv.rdPi hC he).1.symm.trans t1) (by decide)
        | letE => exact absurd ((hA.inv.rdLet hC he).1.symm.trans t1) (by decide)
        | proj => exact absurd ((hA.inv.rdProj hC he).1.symm.trans t1) (by decide)
      obtain ⟨o1, o2⟩ := hV.opn _ _ hA.r
      have pl := hA.inv.place (by rw [o1]; exact o2) he
      rw [o1] at pl
      rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
      refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) ?_
      rw [show 214748366848 + 2 ^ 4 * e + 4 = col e + 4 by unfold col; omega]
      have e2 : ld64 p.C s.mem 68720001032 = some (nw (op.length - n)) := by rw [← hV.p _ _ hA.r]; exact ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)
      have e3 : ld64 p.C s.mem 68720001120 = some (nw op.length) := by rw [← o1, ← hA.inv.opn.len.1]; exact ld64_nw hC (k := 68720001120) (by decide) (by decide) (by decide)
      refine wp_ev e2 (wp_ite (fun c2 => wp_pure ⟨g, e, rfl, ?_, hA, Up.refl _⟩) fun c2 => wp_ev e3 ?_)
      · have c2 := (nw_le (by omega) (by omega)).1 c2
        have : plc op n e = none := by unfold plc; rw [if_neg (by omega)]
        rw [NM.Sh.absF, this]; exact he
      · have c2 := mt (nw_le (a := rd s.mem (col e + 4)) (b := op.length - n) (by omega) (by omega)).2 c2
        have : plc op n e = some (op.length - 1 - op.idxOf e) := by unfold plc; rw [if_pos (by omega)]
        have ev : absF (plc op n) (.fvar e T) k = .bvar (k + (op.length - 1 - op.idxOf e)) := by rw [NM.Sh.absF, this]
        rw [nw_add, nw_sub (by omega) (by omega), ev, show k + op.length - rd s.mem (col e + 4) = k + (op.length - 1 - op.idxOf e) by omega]
        exact wp_popS (wp_mk hR hA (mkBvar_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) (by omega)) fun w s' h => wp_pure h)
    · refine mwP_wp hY hR hφ hW hA he (by omega) fun hk' y z => mcB_wp hY hS hR hφ (absF_hom _) dn_true rc (a1_ok hY hS hR hφ (absF_hom _)) (a4_ok hY hS hR hφ (absF_hom _)) (a5_ok hY hS hR hφ (absF_hom _)) hA he h3 ?_ hk' trivial q.1 _ _ _
      cases E with
      | fvar i T => rw [(hA.inv.rdFvar hC he).1] at h3; exact absurd (Option.some.inj h3).symm c1
      | bvar | sort | const | lit => exact nomatch hf
      | _ => rfl

/-! ## `sc_abs` -/

/-- `R` is closed under steps with walks of their own. -/
def Clw (R : (W → W) → Gs → Prop) : Prop := ∀ m m' g g', R m g → Stw m m' g g' → R m' g'
theorem Clw.clo {R : (W → W) → Gs → Prop} (h : Clw R) : Clo R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.stw
theorem Cla.clw {R : (W → W) → Gs → Prop} (h : Cla R) : Clw R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.toSta

/-- `R` is closed under steps with walks that set only the parameters in `S`. -/
def ClS (S : Nat → Prop) (R : (W → W) → Gs → Prop) : Prop := ∀ m m' g g', R m g → Sta m m' g g' → (∀ k, Par k → ¬ S k → m' (nw k) = m (nw k)) → R m' g'
theorem ClS.clw {S : Nat → Prop} {R : (W → W) → Gs → Prop} (h : ClS S R) : Clw R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.toSta fun k hk _ => h2.par k hk
theorem Cla.cls {S : Nat → Prop} {R : (W → W) → Gs → Prop} (h : Cla R) : ClS S R := fun m m' g g' h1 h2 _ => h m m' g g' h1 h2
theorem ClT.cls {S : Nat → Prop} {R : (W → W) → Gs → Prop} (h : ClT S R) : ClS S R := fun m m' g g' h1 h2 h3 => h m m' g g' h1 h2.toStp h3
/-- The parameters of the walk that puts in levels. -/
def SLv (k : Nat) : Prop := k = 68720001024 ∨ k = 68720001032

/-- **A walk is begun**, the parameters set (`m1`); what it answers holds of the state before. -/
theorem walk_go (hY : Hyp p X) {S : Nat → Prop} (hS0 : S 68720001024) (hR : ClS S R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {m1 : W → W} (hm : ∀ k, k < 2 ^ 64 → ¬ (Par k ∧ S k) → m1 (nw k) = s.mem (nw k)) (f : Expr → Nat → Expr) {e : Expr} {Q : SR → St σ → Prop} {x : List W} {K : List W → PM σ SR}
    (hQ : ∀ w s', Ans p R φ N g e w s' → Q (.retv w) s')
    (hK : ∀ (s2 : St σ) (g2 : Gs) (R2 : (W → W) → Gs → Prop), Clw R2 → At p R2 φ N s2 g2 → Wkg R2 (g.gn + 1) f → (∀ m g', R2 m g' → Sta s.mem m g g' ∧ (∀ k, Par k → k ≠ 68720001024 → m (nw k) = m1 (nw k)) ∧ g'.op = g.op ∧ (OpnS s.mem g.op → OpnS m g.op)) → Up g g2 →
      wp (K x) (fun r s' => ∃ w, r = .retv w ∧ Ans p R2 φ N g2 e w s') X s2) :
    wp (((Nm.l_sc_walk p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X { s with mem := m1 } := by
  obtain ⟨i1, a1⟩ := hA.inv.par (m' := m1) hY.fr hY.dm fun k hk hn => hm k hk fun c => hn c.1
  refine wp_seqS (wp_callN (s := { s with mem := m1 }) (Q' := fun _ s' => Inv p s'.mem (g.walk (mng f)) ∧ Sta m1 s'.mem g (g.walk (mng f)) ∧ s'.ffi = s.ffi ∧ s'.mem (nw 68720001024) = nw (g.gn + 1) ∧
    ∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → s'.mem (nw k) = m1 (nw k)) hA.clk (fun _ => sc_walk_wp (s := St.dec { s with mem := m1 }) hY i1 (hφ.same hA.ffi) (mng f)) fun _ s2 hc2 ⟨i2, a2, f2, e2, o2⟩ => wp_pure ?_)
  have hst : ∀ m g', Stw s2.mem m (g.walk (mng f)) g' → Sta s.mem m g g' := fun m g' h => (a1.trans a2).trans h.toSta
  refine (hK s2 (g.walk (mng f)) (fun m g' => Stw s2.mem m (g.walk (mng f)) g') (fun _ _ _ _ h1 h2 => h1.trans h2) ⟨i2, Stw.refl _ _, by rw [f2]; exact hA.ffi, hc2⟩
    (fun m g' h => ⟨by rw [h.par _ (.inl rfl)]; exact e2, by rw [h.wk (g.gn + 1) (Nat.le_refl _)]; exact if_pos rfl⟩) (fun m g' h => ⟨hst m g' h, fun k h1 h2 => ?_, h.op, (hst m g' h).ops hA.inv.opn⟩) ⟨Le.refl _, Atoms.Ext.refl _⟩).imp ?_ fun _ _ _ x => x
  · rw [h.par k h1]; exact o2 k (by unfold Par at h1; omega) h2 (by unfold Par at h1; omega)
  · rintro _ s3 ⟨w, rfl, g3, r, rfl, h1, h2, h3⟩
    refine hQ _ _ ⟨g3, r, rfl, h1, ⟨h2.inv, hR _ _ _ _ hA.r (hst _ _ h2.r) (fun k hk hn => ?_), h2.ffi, h2.clk⟩, ⟨h3.D, h3.A⟩⟩
    have k0 : k ≠ 68720001024 := fun c => hn (by rw [c]; exact hS0)
    rw [h2.r.par k hk, o2 k (by unfold Par at hk; omega) k0 (by unfold Par at hk; omega)]; exact hm k (by unfold Par at hk; omega) fun c => hn c.2

/-- The same for a walk that may use the scratch stack above the top. -/
theorem walk_gu (hY : Hyp p X) {S : Nat → Prop} (hS0 : S 68720001024) (hR : ClT S R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {m1 : W → W} (hm : ∀ k, k < 2 ^ 64 → ¬ (Par k ∧ S k) → m1 (nw k) = s.mem (nw k)) (f : Expr → Nat → Expr) {e : Expr} {Q : SR → St σ → Prop} {x : List W} {K : List W → PM σ SR}
    (hQ : ∀ w s', Ans p R φ N g e w s' → Q (.retv w) s')
    (hK : ∀ (s2 : St σ) (g2 : Gs) (R2 : (W → W) → Gs → Prop), Clu R2 → At p R2 φ N s2 g2 → Wkg R2 (g.gn + 1) f → (∀ m g', R2 m g' → Stp s.mem m g g' ∧ (∀ k, Par k → k ≠ 68720001024 → m (nw k) = m1 (nw k)) ∧ g'.op = g.op ∧ (OpnS s.mem g.op → OpnS m g.op)) → Up g g2 →
      wp (K x) (fun r s' => ∃ w, r = .retv w ∧ Ans p R2 φ N g2 e w s') X s2) :
    wp (((Nm.l_sc_walk p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X { s with mem := m1 } := by
  obtain ⟨i1, a1⟩ := hA.inv.par (m' := m1) hY.fr hY.dm fun k hk hn => hm k hk fun c => hn c.1
  refine wp_seqS (wp_callN (s := { s with mem := m1 }) (Q' := fun _ s' => Inv p s'.mem (g.walk (mng f)) ∧ Sta m1 s'.mem g (g.walk (mng f)) ∧ s'.ffi = s.ffi ∧ s'.mem (nw 68720001024) = nw (g.gn + 1) ∧
    ∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → s'.mem (nw k) = m1 (nw k)) hA.clk (fun _ => sc_walk_wp (s := St.dec { s with mem := m1 }) hY i1 (hφ.same hA.ffi) (mng f)) fun _ s2 hc2 ⟨i2, a2, f2, e2, o2⟩ => wp_pure ?_)
  have hst : ∀ m g', Stu s2.mem m (g.walk (mng f)) g' → Stp s.mem m g g' := fun m g' h => (a1.trans a2).toStp.trans h.toStp
  refine (hK s2 (g.walk (mng f)) (fun m g' => Stu s2.mem m (g.walk (mng f)) g') ⟨fun _ _ _ _ h1 h2 => h1.trans h2, fun m g' h => (hR.tp _ _ hA.r).of (hst m g' h).top⟩ ⟨i2, Stu.refl _ _, by rw [f2]; exact hA.ffi, hc2⟩
    (fun m g' h => ⟨by rw [h.par _ (.inl rfl)]; exact e2, by rw [h.wk (g.gn + 1) (Nat.le_refl _)]; exact if_pos rfl⟩) (fun m g' h => ⟨hst m g' h, fun k h1 h2 => ?_, h.op, (hst m g' h).ops hA.inv.opn⟩) ⟨Le.refl _, Atoms.Ext.refl _⟩).imp ?_ fun _ _ _ x => x
  · rw [h.par k h1]; exact o2 k (by unfold Par at h1; omega) h2 (by unfold Par at h1; omega)
  · rintro _ s3 ⟨w, rfl, g3, r, rfl, h1, h2, h3⟩
    refine hQ _ _ ⟨g3, r, rfl, h1, ⟨h2.inv, hR _ _ _ _ hA.r (hst _ _ h2.r) (fun k hk hn => ?_), h2.ffi, h2.clk⟩, ⟨h3.D, h3.A⟩⟩
    have k0 : k ≠ 68720001024 := fun c => hn (by rw [c]; exact hS0)
    rw [h2.r.par k hk, o2 k (by unfold Par at hk; omega) k0 (by unfold Par at hk; omega)]; exact hm k (by unfold Par at hk; omega) fun c => hn c.2

theorem plc_some {op : List Nat} {n i j : Nat} (h : plc op n i = some j) : op.idxOf i < op.length ∧ op.length ≤ op.idxOf i + n ∧ op[op.idxOf i]? = some i ∧ j = op.length - 1 - op.idxOf i := by
  unfold plc at h
  by_cases c : op.idxOf i < op.length ∧ op.length ≤ op.idxOf i + n
  · rw [if_pos c] at h
    exact ⟨c.1, c.2, by rw [List.getElem?_eq_getElem c.1, List.getElem_idxOf c.1], (Option.some.inj h).symm⟩
  · rw [if_neg c] at h; exact nomatch h

/-- **`sc_abs`**: the last `n` open variables out. -/
theorem sc_abs_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Cla R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e n : Nat} {E : Expr} (he : g.D e = some E) (ho : OpnS s.mem g.op) (hn : n ≤ g.op.length) :
    wp (Nm.l_sc_abs p.C (nw e) (nw n)) (Ans p R φ N g (absF (plc g.op n) E 0)) X s := by
  have hC := hY.dm
  have q := (hA.inv.rows.Rng he).ad; have q' := hA.inv.rows.Rng he; unfold Rng at q'
  have hl := hA.inv.opn.len
  have ne3 := (hA.inv.lt_sn he).2.2.2.2
  have same : (∀ l ∈ E.fvarLeaves, plc g.op n l.1 = none) → ∀ s1, At p R φ N s1 g → Ans p R φ N g (absF (plc g.op n) E 0) (nw e) s1 := fun h s1 h1 => ⟨g, e, rfl, by rw [absF_none h]; exact he, h1, Up.refl _⟩
  show wp (if (if (2290089984 : W) ≤ nw e then 0 else 1 : W) = 0 then PM.ev (fun s => ld64 p.C s.mem (nw 68720001120)) _ else PM.pure (nw e)) _ _ _
  simp only [Fd_sc_ag hctx]
  refine wp_ite (fun c0 => ?_) fun c0 => wp_pure (same (fun l hm => ?_) s hA)
  rotate_left
  · have : ¬ N3 ≤ e := fun c => c0 (ite_eq_left (show (2290089984 : W) ≤ nw e from (nw_le (a := N3) (by omega) (by omega)).2 c))
    have := (hA.inv.rows.leaf e E he l hm)
    have h3 := (hA.inv.rows.fv _ _ this.2).2 rfl; omega
  refine wp_ev (ld64_nw hC (by decide) (by decide) (by decide)) ?_
  rw [hl.1, nw_sub hn (by omega)]
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => ∃ mn i, vs = [nw mn, nw i, nw g.op.length, nw e, nw n] ∧ N3 < mn ∧ mn < 2 ^ 32 ∧ g.op.length - n ≤ i ∧ i ≤ g.op.length ∧ (∀ j x, g.op.length - n ≤ j → j < i → g.op[j]? = some x → mn ≤ x) ∧ At p R φ N s1 g ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_
    ⟨4294967295, g.op.length - n, rfl, by omega, by omega, by omega, by omega, fun j x h1 h2 => by omega, hA, rfl, rfl⟩))
  rintro _ s1 ⟨mn, i, rfl, m1, m2, i1, i2, hmn, hA1, hm1, hf1⟩
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have hi : i = g.op.length := by
      by_cases c1 : i < g.op.length
      · exact absurd c (by show ¬ (if nw i < nw g.op.length then (1 : W) else 0) = 0; rw [ite_eq_left ((nw_lt (by omega) (by omega)).2 c1)]; decide)
      · omega
    subst hi
    have hle : ∀ i j, plc g.op n i = some j → mn ≤ i := fun i j h => by
      obtain ⟨h1, h2, h3, -⟩ := plc_some h; exact hmn _ _ (by omega) h1 h3
    show wp (if nw e < nw mn then PM.pure (SR.retv (nw e)) else _) _ _ _
    refine wp_ite (fun c1 => wp_pure (same (fun l hm => ?_) s1 hA1)) fun c1 => ?_
    · have c1 := (nw_lt (by omega) (by omega)).1 c1
      cases c' : plc g.op n l.1 with
      | none => rfl
      | some j => have := hle _ _ c'; have := (hA.inv.rows.leaf e E he l hm).1; omega
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [nw_sub hn (by omega)]
    refine wp_upd (st64_nw hC (k := 68720001032) _ (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001128) _ (by decide) (by decide) (by decide)) ?_)
    generalize hm : upd1 (upd1 s1.mem (nw 68720001032) (nw (g.op.length - n))) (nw 68720001128) (nw mn) = mm
    have ev : ∀ k, k < 2 ^ 64 → mm (nw k) = if k = 68720001128 then nw mn else if k = 68720001032 then nw (g.op.length - n) else s1.mem (nw k) := fun k hk => by rw [← hm, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
    refine walk_go hY (S := Par) (.inl rfl) hR.cls hφ hA1 (fun k hk hn => have hn := fun c => hn ⟨c, c⟩; by rw [ev k hk, ite_eq_right fun c => hn (by unfold Par; omega), ite_eq_right fun c => hn (by unfold Par; omega)]) (absF (plc g.op n)) (e := absF (plc g.op n) E 0) (fun w s' h => h) ?_
    intro s2 g2 R2 c2 hA2 hW hV hU
    refine wp_callN hA2.clk (fun _ => sc_ag_wp hctx hY hS c2.clo hφ (op := g.op) (n := n) (mn := mn) ⟨fun m g' h => ⟨(hV m g' h).2.2.1, (hV m g' h).2.2.2 (by rw [hm1]; exact ho)⟩, fun m g' h => ?_, fun m g' h => ?_, hle, ⟨m1, m2⟩, ⟨hn, hl.2⟩⟩ hW N s2.dec g2 0 e E hA2.dec (hU.D _ _ he) (by omega)) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
    · rw [(hV m g' h).2.1 _ (by unfold Par; omega) (by decide), ev _ (by decide)]; rfl
    · rw [(hV m g' h).2.1 _ (by unfold Par; omega) (by decide), ev _ (by decide)]; rfl
  · have hi : i < g.op.length := by
      by_cases c1 : i < g.op.length
      · exact c1
      · exact absurd (ite_eq_right fun c' => c1 ((nw_lt (by omega) (by omega)).1 c')) c
    obtain ⟨o1, T, o2⟩ := hA.inv.opn.at_ i _ (List.getElem?_eq_getElem hi)
    have o3 := (hA.inv.rows.fv _ _ o2).2 rfl
    have o4 := hA.inv.rows.lt32 o2
    show wp (PM.ev (fun s => ld32 p.C s.mem (245886877696 + nw i <<< (2 : Nat))) _) _ _ _
    rw [nw_shl (by omega), show (245886877696 : W) = nw 245886877696 from rfl, nw_add]
    refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS ?_))
    rw [show s1.dec.mem = s.mem from hm1, show 245886877696 + 2 ^ 2 * i = 245886877696 + 4 * i by omega, o1]
    have e1 : nw i + 1 = nw (i + 1) := by rw [show (1 : W) = nw 1 from rfl, nw_add]
    have fin : ∀ mn', N3 < mn' → mn' < 2 ^ 32 → mn' ≤ mn → mn' ≤ g.op[i] → ∀ j x, g.op.length - n ≤ j → j < i + 1 → g.op[j]? = some x → mn' ≤ x := fun mn' _ _ h1 h2 j x h3 h4 h5 => by
      by_cases c : j = i
      · subst c; rw [List.getElem?_eq_getElem hi] at h5; cases h5; exact h2
      · exact Nat.le_trans h1 (hmn j x h3 (by omega) h5)
    refine wp_ite (fun c1 => wp_pure (wp_pure ⟨g.op[i], i + 1, ?_, o3, o4, by omega, by omega, fin _ o3 o4 ?_ (Nat.le_refl _), hA1.dec, hm1, hf1⟩)) fun c1 => wp_pure (wp_pure ⟨mn, i + 1, ?_, m1, m2, by omega, by omega, fin _ m1 m2 (Nat.le_refl _) ?_, hA1.dec, hm1, hf1⟩)
    · show [_, nw i + 1, _, _, _] = _; rw [e1]
    · exact Nat.le_of_lt ((nw_lt (by omega) (by omega)).1 c1)
    · show [_, nw i + 1, _, _, _] = _; rw [e1]
    · have := mt (nw_lt (a := g.op[i]) (b := mn) (by omega) (by omega)).2 c1; omega
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_abs_wp
