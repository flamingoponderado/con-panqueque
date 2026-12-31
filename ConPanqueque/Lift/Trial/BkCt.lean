import ConPanqueque.Lift.Trial.BkFv
import ConPanqueque.Lift.Trial.BkLv
import ConPanqueque.Lift.Trial.BkQ

/-!
# Trial: the constants of the block are replaced

The leaves of `rw_go` for `targetAbs` (the members become holes) and `replaceApps` (a member applied to the canonical
parameters becomes a hole): **`lf_tabs_wp`**, **`rapp_hit_wp`**; **`Kx.tabs`**, **`Kx.rapp`**: `ix_tabs`, `ix_rapp`.
`MemR names`: the small map has the places of the names.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opTabs opTabs_des opRapp opRapp_des)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

set_option maxRecDepth 8000

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- **The places of the member names.** -/
def MemR (names : List Name) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  ∃ f, T64.Map64 C s.mem imT.d imT.p imT.cap f ∧ ∀ k, k < 2 ^ 27 → f (imK k 1) = posW (names.findIdx? (· == Q.fs.atoms.name k))

theorem MemR.move {names : List Name} {g g' : State} {s s' : St σ} {Q : Bst G g s} {Q' : Bst G g' s'} (h : MemR names g s Q) {Z : W → Prop} (hq : Q.Le Z Q') (hm : ∀ a, T64.Own imT.d imT.p imT.cap a → s'.mem a = s.mem a) : MemR names g' s' Q' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1.frame (imLay G.hA) hm, fun k hk => by rw [hq.name]; exact h2 k hk⟩

instance {names : List Name} : Kept (TbW tXO) (MemR (G := G) names) := ⟨fun Q Q' h r => r.move h fun a ha => by
  have := ownIm ha
  exact keepW h (by unfold BvW; omega) (by omega)⟩

/-- **`ind_member`**. -/
theorem MemR.get {names : List Name} {g : State} {s : St σ} {Q : Bst G g s} (h : MemR names g s Q) {k : Nat} (hk : k < 2 ^ 27) :
    wp (Nm.l_ind_member C (nw k)) (fun w s2 => w = posW (names.findIdx? (· == Q.fs.atoms.name k)) ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) X s := by
  obtain ⟨f, h1, h2⟩ := h
  dsimp only [Nm.l_ind_member, Nm.s_ind_member]
  have ek : (nw k ||| 1099511627776 : W) = imK k 1 := rfl
  have h0 : imK k 1 ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [imK_nat (by omega) (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  rw [ek]
  exact wp_retS (wp_call ((T64.tab_get_wp (s := s.dec) (imLay G.hA) h1 h0).imp (fun w s2 ⟨e1, e2, e3⟩ => wp_pure ⟨e1.trans (h2 k hk), e2, e3⟩) fun _ _ _ x => wp_throw x))

theorem posW_ne {o : Option Nat} (h : posW o ≠ 0) : ∃ j, o = some j := by
  cases o with
  | none => exact absurd rfl h
  | some j => exact ⟨j, rfl⟩

theorem find_lt {names : List Name} {n : Name} {j : Nat} (h : names.findIdx? (· == n) = some j) : j < names.length := by
  obtain ⟨h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact h1

/-- **What `targetAbs` needs.** -/
structure TabR (names : List Name) (lvls : List Level) (holes : List Expr) (p : W) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  c1 : s.mem 68719478288 = p
  lv : LdR (s.mem 68719478296) lvls g s Q
  ml : MemR names g s Q
  ho : ArrR p holes g s Q
  len : names.length ≤ holes.length

instance {names : List Name} {lvls : List Level} {holes : List Expr} {p : W} : Kept (TbW tXO) (TabR (G := G) names lvls holes p) := ⟨fun Q Q' h r => by
  have k := fun (a : W) (h1 : 68719478272 ≤ a.toNat) (h2 : a.toNat < 68719478336) => keepW h (q := a) (by unfold BvW; omega) (by omega)
  exact ⟨(k _ (by decide) (by decide)).trans r.c1, by rw [k _ (by decide) (by decide)]; exact Kept.keep _ _ h r.lv, Kept.keep _ _ h r.ml, Kept.keep _ _ h r.ho, r.len⟩⟩

/-- An array of names. -/
def NaR (p : W) (names : List Name) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  (p.toNat % 4 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * names.length ≤ 287762808832) ∧ ∀ j (h : j < names.length), ∃ k, ld32 C s.mem (ad4 p j) = some (nw k) ∧ k < 2 ^ 27 ∧ Q.fs.atoms.name k = names[j]

instance {p : W} {names : List Name} : Kept (TbW tXO) (NaR (G := G) p names) := ⟨fun Q Q' h ⟨h1, h2⟩ => ⟨h1, fun j hj => by
  obtain ⟨w, h3, h4, h5⟩ := h2 j hj
  have e := ad4_toNat (p := p) (i := j) (by omega)
  have a8 := align8_toNat (ad4 p j)
  exact ⟨w, (ld32_congr (by omega) (keepW h (by unfold BvW; omega) (by omega))).trans h3, h4, by rw [h.name]; exact h5⟩⟩⟩

/-- **What `replaceApps` at the canonical holes needs**: the names are the members, or in an array. -/
structure RapR (names : List Name) (us : List Level) (n : Nat) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  lv : LdR (s.mem 68719478288) us g s Q
  c2 : s.mem 68719478296 = nw n
  s0 : S0R g s Q
  nms : (s.mem 68719478304 = 0 ∧ MemR names g s Q) ∨ (s.mem 68719478312 = nw names.length ∧ NaR (s.mem 68719478304) names g s Q)
  lt : n + names.length < 2 ^ 32

instance {names : List Name} {us : List Level} {n : Nat} : Kept (TbW tXO) (RapR (G := G) names us n) := ⟨fun Q Q' h r => by
  have k := fun (a : W) (h1 : 68719478272 ≤ a.toNat) (h2 : a.toNat < 68719478336) => keepW h (q := a) (by unfold BvW; omega) (by omega)
  refine ⟨by rw [k _ (by decide) (by decide)]; exact Kept.keep _ _ h r.lv, (k _ (by decide) (by decide)).trans r.c2, Kept.keep _ _ h r.s0, ?_, r.lt⟩
  rcases r.nms with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨(k _ (by decide) (by decide)).trans h1, Kept.keep _ _ h h2⟩
  · exact .inr ⟨(k _ (by decide) (by decide)).trans h1, by rw [k _ (by decide) (by decide)]; exact Kept.keep _ _ h h2⟩⟩

theorem nm_eq {g : State} {s : St σ} (Q : Bst G g s) {j k : Nat} (hj : j < 2 ^ 27) (hk : k < 2 ^ 27) : nw j = nw k ↔ Q.fs.atoms.name j = Q.fs.atoms.name k :=
  ⟨fun e => by rw [nw_inj (by omega) (by omega) e], fun e => by rw [Q.inv.inj.name _ _ e]⟩

/-- **`ix_rapp_name`**. -/
theorem RapR.get {names : List Name} {us : List Level} {n : Nat} {g : State} {s : St σ} {Q : Bst G g s} (h : RapR names us n g s Q) {k : Nat} (hk : k < 2 ^ 27) :
    wp (Nm.l_ix_rapp_name C (nw k)) (fun w s2 => w = posW (names.findIdx? (· == Q.fs.atoms.name k)) ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) X s := by
  dsimp only [Nm.l_ix_rapp_name, Nm.s_ix_rapp_name]
  have l3 : ld64 C s.mem 68719478304 = some (s.mem 68719478304) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have l4 : ld64 C s.mem 68719478312 = some (s.mem 68719478312) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have ln := h.lt
  refine wp_ev l3 ?_
  rcases h.nms with ⟨h1, h2⟩ | ⟨h1, ⟨⟨p1, p2, p3⟩, h3⟩⟩
  · rw [h1]
    exact wp_ite (fun _ => wp_retS (wp_call ((MemR.get (Q := Q.still (s' := s.dec) rfl rfl) h2 hk).imp (fun w s2 e => wp_pure e) fun _ _ _ x => wp_throw x))) fun x => absurd rfl x
  · generalize hp : s.mem 68719478304 = p at p1 p2 p3 h3 ⊢
    refine wp_ite (fun e => absurd e fun e => by rw [e] at p2; exact absurd p2 (by decide)) fun _ => wp_ev l4 (wp_retS (wp_seqS ?_))
    rw [h1]
    refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ i, i ≤ names.length ∧ vs = [nw i, nw names.length, p, nw k] ∧ ∀ j (hj : j < i) (h14 : j < names.length), names[j] ≠ Q.fs.atoms.name k) ?_ ⟨⟨rfl, rfl⟩, 0, Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rintro vs s1 ⟨h1, i, hi, rfl, no⟩
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · nrm at z
      have hge : ¬ i < names.length := fun h => by
        rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 h)] at z; exact absurd z (by decide)
      refine wp_pure ⟨?_, h1.1, h1.2⟩
      rw [List.findIdx?_eq_none_iff.2 fun x hx => ?_]
      · rfl
      · obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem hx
        exact beq_eq_false_iff_ne.2 (no j (by omega) j1)
    · nrm at z
      have hlt : i < names.length := Classical.byContradiction fun h => z (ite_eq_right fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
      nrm
      obtain ⟨u, u1, u2, u3⟩ := h3 i hlt
      have e1 : nw i + 1 = nw (i + 1) := nw_add' (i := i) (j := 1) (by omega)
      refine wp_ev (a := nw u) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact u1) (wp_ite (fun q => wp_pure ⟨?_, h1.1, h1.2⟩) fun q => wp_pure ⟨h1, i + 1, by omega, by rw [e1], fun j hj hj' => ?_⟩)
      · have q := (nm_eq Q u2 hk).1 q
        rw [show names.findIdx? (· == Q.fs.atoms.name k) = some i from List.findIdx?_eq_some_iff_getElem.2 ⟨hlt, beq_iff_eq.2 (u3.symm.trans q), fun j hj e => no j hj (by omega) (beq_iff_eq.1 e)⟩]
        exact e1
      · by_cases e : j = i
        · subst e; exact fun x => q ((nm_eq Q u2 hk).2 (u3.trans x))
        · exact no j (by omega) hj'

section
variable {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)} [hR : Kept (TbW tXO) R]

/-- Level lists are equal if their words are. -/
theorem LdR.eq_iff {l l' : W} {us us' : List Level} {g : State} {s : St σ} {Q : Bst G g s} (h : LdR l us g s Q) (h' : LdR l' us' g s Q) : l = l' ↔ us = us' := by
  obtain ⟨j, rfl, j1, rfl⟩ := h
  obtain ⟨j', rfl, j3, rfl⟩ := h'
  have := nls_lt Q
  exact ⟨fun e => by rw [nw_inj (by omega) (by omega) e], fun e => by rw [Q.inv.inj.lvls _ _ j1 j3 e]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The leaves of `targetAbs`.** -/
theorem lf_tabs_wp {names : List Name} {lvls : List Level} {holes : List Expr} {p : W} (hI : ∀ g s Q, R g s Q → TabR names lvls holes p g s Q) {N : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) (c : Nat) :
    wp (Fd C Nm.prog (nm [114, 119, 95, 108, 102, 95, 99, 116]) [8, N]) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des (opTabs names lvls holes) 0 c t) ∨ (w ≠ 0 ∧ ∃ t', opTabs names lvls holes c t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  have hW : ∀ {s2 : St σ}, s2.mem = s'.mem → s2.ffi = s'.ffi → Wlt V Z R F Q0 P L s2 := fun e1 e2 => Blt.still (R := And2 R (Wk F [])) ⟨g1, sg, Q, hq, h1, hr, h2⟩ e1 e2
  have hh := hW (s2 := s') rfl rfl
  have tl := hI _ _ _ hr.1
  have hN : Q.D N t := h2 _ hm
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view hN
  unfold Fd
  rw [Nm.F_rw_lf_ct G.hctx]
  show wp (Nm.l_rw_lf_ct C 8 N) _ _ _
  dsimp only [Nm.l_rw_lf_ct, Nm.s_rw_lf_ct]
  have l1 : ld64 C s'.mem 68719478288 = some p := by rw [← tl.c1]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have l2 : ld64 C s'.mem 68719478296 = some (s'.mem 68719478296) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  refine wp_ev r.tg (wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun e => wp_pure (.inl ⟨rfl, hh, opTabs_des _ _ _ _ _ fun n us e' => ?_⟩)) fun e => ?_)
  · subst e'; cases v; exact absurd rfl e
  have tag : ∃ k n us, t = .const n us ∧ a = nw k ∧ k < 2 ^ 27 ∧ n = Q.fs.atoms.name k ∧ LdR b us g1 s' Q := by
    have e := Classical.not_not.1 e
    cases v with
    | const e1 e2 k1 k2 k3 => exact ⟨_, _, _, rfl, e1, k1, rfl, _, e2, k3, rfl⟩
    | lit e1 e2 j1 j2 => exfalso; have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (3 : W).toNat = 3 from rfl] at this; omega
    | sort | fvar | app | lam | pi | letE | proj | bvar => exact absurd e (by decide)
  obtain ⟨k, n, us, rfl, rfl, hk, rfl, hu⟩ := tag
  refine wp_ev r.b (wp_ev l2 (wp_ite (fun e2 => wp_pure (.inl ⟨rfl, hh, opTabs_des _ _ _ _ _ fun n us e' => ?_⟩)) fun e2 => wp_ev r.a (wp_retS (wp_call ((MemR.get (Q := Q.still (s' := s'.dec) rfl rfl) tl.ml hk).imp (fun w s2 ⟨e3, e4, e5⟩ => ?_) fun _ _ _ x => wp_throw x)))))
  · injection e' with e3 e4; subst e3 e4
    rw [targetAbs, ite_eq_right fun x => e2 ((hu.eq_iff tl.lv).2 (beq_iff_eq.1 x))]
  have e2 : us = lvls := (hu.eq_iff tl.lv).1 (Classical.not_not.1 e2)
  subst e2 e3
  have e3 : (Q.still (s' := s'.dec) rfl rfl).fs.atoms.name k = Q.fs.atoms.name k := rfl
  rw [e3]
  refine wp_ite (fun e6 => wp_pure (.inl ⟨rfl, hW e4 e5, opTabs_des _ _ _ _ _ fun n us e' => ?_⟩)) fun e6 => ?_
  · injection e' with e7 e8; subst e7 e8
    rw [targetAbs, ite_eq_left (beq_iff_eq.2 rfl)]
    cases hf : names.findIdx? (· == Q.fs.atoms.name k) with
    | none => rfl
    | some j =>
      have hl := find_lt hf
      have hb := tl.ho.1.2.2; have hn := tl.len
      rw [hf] at e6
      exact absurd (congrArg BitVec.toNat e6) (by show (nw (j + 1)).toNat ≠ 0; rw [nw_toNat (by have := tl.ho.1.2.1; omega)]; omega)
  · obtain ⟨j, hj⟩ := posW_ne e6
    have hl := find_lt hj
    have hb := tl.ho.1.2.2; have hb1 := tl.ho.1.2.1; have hn := tl.len
    obtain ⟨w, w1, w2⟩ := tl.ho.2 j (by omega)
    rw [hj]
    have ej : posW (some j) - 1 = nw j := by show nw (j + 1) - 1 = nw j; exact nw_subI (i := j + 1) (j := 1) (by omega) (by omega)
    rw [ej]
    refine wp_ev (by rw [e4]; exact l1) (wp_ev (by rw [e4]; exact w1) (wp_pure (.inr ?_)))
    have := Blt.still (R := And2 R (Wk F [])) (L := (w, holes[j]'(by omega)) :: L) ⟨g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) w2 h2⟩ e4 e5
    refine ⟨this.ne0 (.head _), _, ?_, this⟩
    show _ = targetAbs _ _ _ _
    rw [targetAbs, ite_eq_left (beq_iff_eq.2 rfl), hj]
    show _ = holes.getD j _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem phApp_app0 (b : Nat) (f a : Expr) : (Expr.app f a).phApp? b 0 = none := by cases a <;> rfl

/-- The canonical hole of a member. -/
theorem canon_some {names : List Name} {us : List Level} {n : Nat} {c : Name} {j : Nat} (h : names.findIdx? (· == c) = some j) : nestCanonSub names us n c us = some (.fvar (n + j) (.sort .zero)) := by
  unfold nestCanonSub
  rw [ite_eq_left (beq_iff_eq.2 rfl), h]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`ix_rapp_hit`**. -/
theorem rapp_hit_wp {names : List Name} {us : List Level} {n : Nat} (hI : ∀ g s Q, R g s Q → RapR names us n g s Q) {N : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) :
    wp (Fd C Nm.prog (nm [105, 120, 95, 114, 97, 112, 112, 95, 104, 105, 116]) [N]) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ t.appHole? (nestCanonSub names us n) 0 n = none) ∨ (w ≠ 0 ∧ ∃ t', t.appHole? (nestCanonSub names us n) 0 n = some t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  have hW : ∀ {s2 : St σ}, s2.mem = s'.mem → s2.ffi = s'.ffi → Wlt V Z R F Q0 P L s2 := fun e1 e2 => Blt.still (R := And2 R (Wk F [])) ⟨g1, sg, Q, hq, h1, hr, h2⟩ e1 e2
  have tl := hI _ _ _ hr.1
  have hN : Q.D N t := h2 _ hm
  have ln := tl.lt
  unfold Fd
  rw [Nm.F_ix_rapp_hit G.hctx]
  show wp (Nm.l_ix_rapp_hit C N) _ _ _
  dsimp only [Nm.l_ix_rapp_hit, Nm.s_ix_rapp_hit]
  have cel : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → ld64 C s'.mem a = some (s'.mem a) := fun a a1 a2 a3 => ld64_dom (G.hA _ a1 (Nat.le_trans (by decide) a2) (by omega))
  have l1 := cel 68719478288 (by decide) (by decide) (by decide)
  have l2 : ld64 C s'.mem 68719478296 = some (nw n) := by rw [← tl.c2]; exact cel _ (by decide) (by decide) (by decide)
  have l0 := cel 68719478616 (by decide) (by decide) (by decide)
  have non : ∀ {s2 : St σ}, s2.mem = s'.mem → s2.ffi = s'.ffi → t.phApp? 0 n = none → ((0 : W) = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ t.appHole? (nestCanonSub names us n) 0 n = none) := fun e1 e2 e => ⟨rfl, hW e1 e2, by unfold Expr.appHole?; rw [e]; rfl⟩
  refine wp_ev l2 (wp_retS (wp_seqS ?_))
  refine wp_while (fun vs s1 => (s1.mem = s'.mem ∧ s1.ffi = s'.ffi) ∧ ∃ j x T, j ≤ n ∧ vs = [nw j, x, nw n, N] ∧ Q.D x T ∧ t.phApp? 0 n = T.phApp? 0 j) ?_ ⟨⟨rfl, rfl⟩, n, N, t, Nat.le_refl _, rfl, hN, rfl⟩
  rintro vs s1 ⟨⟨m1, m2⟩, j, x, T, hj, rfl, hx, hph⟩
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view hx
  rw [← m1] at r l1 l2 l0
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · -- the constant
    nrm at z
    obtain rfl : j = 0 := nw_inj (by omega) (by decide) z
    show wp _ _ _ _
    nrm
    refine wp_ev r.tg (wp_ite (fun e => wp_pure (.inl (non m1 m2 (hph.trans ?_)))) fun e => ?_)
    · cases v with
      | const => exact absurd rfl e
      | app => exact phApp_app0 _ _ _
      | _ => rfl
    have tag : ∃ k u v, T = .const u v ∧ a = nw k ∧ k < 2 ^ 27 ∧ u = Q.fs.atoms.name k ∧ LdR b v g1 s' Q := by
      have e := Classical.not_not.1 e
      cases v with
      | const e1 e2 k1 k2 k3 => exact ⟨_, _, _, rfl, e1, k1, rfl, _, e2, k3, rfl⟩
      | lit e1 e2 j1 j2 => exfalso; have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (3 : W).toNat = 3 from rfl] at this; omega
      | sort | fvar | app | lam | pi | letE | proj | bvar => exact absurd e (by decide)
    obtain ⟨k, u, vl, rfl, rfl, hk, rfl, hu⟩ := tag
    have hph : t.phApp? 0 n = some (Q.fs.atoms.name k, vl) := hph
    have ah : t.appHole? (nestCanonSub names us n) 0 n = nestCanonSub names us n (Q.fs.atoms.name k) vl := by unfold Expr.appHole?; rw [hph]; rfl
    refine wp_ev r.b (wp_ev l1 (wp_ite (fun e2 => wp_pure (.inl ⟨rfl, hW m1 m2, ?_⟩)) fun e2 => ?_))
    · rw [ah]; unfold nestCanonSub
      exact ite_eq_right fun x => e2 (by rw [m1]; exact (hu.eq_iff tl.lv).2 (beq_iff_eq.1 x))
    have e2 : vl = us := (hu.eq_iff tl.lv).1 (by have := Classical.not_not.1 e2; rwa [m1] at this)
    subst e2
    have hr1 : RapR names vl n _ s1.dec (Q.still (s' := s1.dec) m1 m2) := (Kept.keep (Z := TbW tXO) Q _ (Q.le_still (s' := s1.dec) m1 m2) tl)
    refine wp_ev r.a (wp_call ((hr1.get hk).imp (fun w s2 ⟨e3, e4, e5⟩ => ?_) fun _ _ _ x => wp_throw x))
    have e4 : s2.mem = s'.mem := e4.trans m1
    have e5 : s2.ffi = s'.ffi := e5.trans m2
    subst e3
    show wp _ _ _ _
    have e3 : (Q.still (s' := s1.dec) m1 m2).fs.atoms.name k = Q.fs.atoms.name k := rfl
    rw [e3]
    refine wp_ite (fun e6 => wp_pure (.inl ⟨rfl, hW e4 e5, ?_⟩)) fun e6 => ?_
    · rw [ah]; unfold nestCanonSub
      rw [ite_eq_left (beq_iff_eq.2 rfl)]
      cases hf : names.findIdx? (· == Q.fs.atoms.name k) with
      | none => rfl
      | some j =>
        have hl := find_lt hf
        rw [hf] at e6
        exact absurd (congrArg BitVec.toNat e6) (by show (nw (j + 1)).toNat ≠ 0; rw [nw_toNat (by omega)]; omega)
    · obtain ⟨j, hj⟩ := posW_ne e6
      have hl := find_lt hj
      rw [hj]
      have ej : nw n + (posW (some j) - 1) = nw (n + j) := by
        show nw n + (nw (j + 1) - 1) = _
        rw [show nw (j + 1) - 1 = nw j from nw_subI (i := j + 1) (j := 1) (by omega) (by omega), nw_add' (by omega)]
      rw [ej]
      refine wp_ev (a := s'.mem 68719478616) (by rw [e4]; exact cel _ (by decide) (by decide) (by decide)) (wp_popS ?_)
      rw [Fd_ndmk G.hctx]
      have := Blt.still (R := And2 R (Wk F [])) (L := (s'.mem 68719478616, .sort .zero) :: L) (s'' := s2.dec) ⟨g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) tl.s0 h2⟩ e4 e5
      exact wp_call ((this.fvar (i := n + j) (by omega) (.head _)).imp (fun w s3 h3 => wp_pure (.inr ⟨h3.ne0 (.head _), _, ah.trans (canon_some hj), h3.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))⟩)) fun _ _ _ x => wp_throw x)
  · -- one more argument
    nrm at z
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun e => z (by rw [e]; rfl)
                                                   omega⟩
    show wp _ _ _ _
    nrm
    have r : Row C s1.dec.mem _ x tg a b c0 := r
    have ej : nw (j + 1) - 1 = nw j := nw_subI (i := j + 1) (j := 1) (by omega) (by omega)
    refine wp_ev r.tg (wp_ite (fun e => wp_pure (.inl (non m1 m2 (hph.trans ?_)))) fun e => ?_)
    · cases v with
      | app => exact absurd rfl e
      | _ => rfl
    have tag : ∃ f y, T = .app f y ∧ Q.D a f ∧ Q.D b y := by
      have e := Classical.not_not.1 e
      cases v with
      | app o1 o2 k1 k2 => exact ⟨_, _, rfl, k1, k2⟩
      | lit e1 e2 j1 j2 => exfalso; have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (4 : W).toNat = 4 from rfl] at this; omega
      | sort | fvar | const | lam | pi | letE | proj | bvar => exact absurd e (by decide)
    obtain ⟨f, y, rfl, d1, d2⟩ := tag
    obtain ⟨tg', a', b', c', r', htg', v'⟩ := Den.view d2
    rw [← m1] at r'
    have r' : Row C s1.dec.mem _ b tg' a' b' c' := r'
    rw [ej]
    refine wp_ev r.b (wp_ev r'.tg (wp_ite (fun e => wp_pure (.inl (non m1 m2 (hph.trans ?_)))) fun e => ?_))
    · cases v' with
      | fvar => exact absurd rfl e
      | _ => rfl
    have tag : ∃ i U, y = .fvar i U ∧ a' = nw i ∧ i < 2 ^ 32 := by
      have e := Classical.not_not.1 e
      cases v' with
      | fvar e1 e2 => exact ⟨_, _, rfl, e1, e2⟩
      | lit e1 e2 j1 j2 => exfalso; have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (13 : W).toNat = 13 from rfl] at this; omega
      | sort | const | app | lam | pi | letE | proj | bvar => exact absurd e (by decide)
    obtain ⟨i, U, rfl, rfl, hi⟩ := tag
    have hph : t.phApp? 0 n = if i = 0 + j then f.phApp? 0 j else none := hph
    refine wp_ev r'.a (wp_ite (fun e => wp_pure (.inl (non m1 m2 (hph.trans (ite_eq_right fun x => e (by rw [x, Nat.zero_add])))))) fun e => ?_)
    have e : i = j := nw_inj hi (by omega) (Classical.not_not.1 e)
    rw [ite_eq_left (by omega)] at hph
    exact wp_ev r.a (wp_pure ⟨⟨m1, m2⟩, j, a, f, by omega, rfl, d1, hph⟩)

/-- **The walk of `targetAbs`.** -/
theorem go_tabs (hz : ∀ q, TbW tXO q → Z q) {names : List Name} {lvls : List Level} {holes : List Expr} {p : W} (hF : F 8 = some (opTabs names lvls holes)) (hI : ∀ g s Q, R g s Q → TabR names lvls holes p g s Q) : GoOk V Z R F Q0 P 8 (opTabs names lvls holes) := fun h hm hc =>
  rw_go_wp hz hF (by decide) (.inr ⟨rfl, by decide⟩) (fun h hm hc => by
    haveI : Kept NoW R := hR.no
    rw [Fd_rwLf G.hctx]
    dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
    exact wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_retS (wp_call ((lf_tabs_wp hI h.dec hm _).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) _ rfl h hm hc

/-- **The walk of `replaceApps`.** -/
theorem go_rapp (hz : ∀ q, TbW tXO q → Z q) {names : List Name} {us : List Level} {n : Nat} (hF : F 9 = some (opRapp (nestCanonSub names us n) n)) (hI : ∀ g s Q, R g s Q → RapR names us n g s Q) : GoOk V Z R F Q0 P 9 (opRapp (nestCanonSub names us n) n) := fun h hm hc =>
  rw_go_wp hz hF (by decide) (.inr ⟨rfl, by decide⟩) (fun {N c t L s'} h hm hc => by
    haveI : Kept NoW R := hR.no
    rw [Fd_rwLf G.hctx]
    dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
    refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_retS (wp_call ((?_ : wp _ _ X _).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
    have h := h.dec
    obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, htg, v, hnm, u1, u2⟩ := h.view hm
    unfold Fd
    rw [Nm.F_rw_lf_ct G.hctx]
    show wp (Nm.l_rw_lf_ct C 9 N) _ _ _
    dsimp only [Nm.l_rw_lf_ct, Nm.s_rw_lf_ct]
    have hit : ∀ (e : ∀ t', t.appHole? (nestCanonSub names us n) 0 n = some t' → t.replaceApps (nestCanonSub names us n) 0 n = t'), wp (PM.call (Fd C Nm.prog (nm [105, 120, 95, 114, 97, 112, 112, 95, 104, 105, 116]) [N]) (fun w => PM.pure (SR.retv w)) PM.throw) (fun r s2 => ∃ w, r = SR.retv w ∧ ((w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des (opRapp (nestCanonSub names us n) n) 0 c.toNat t) ∨ (w ≠ 0 ∧ ∃ t', opRapp (nestCanonSub names us n) n c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2))) X _ :=
      fun e => wp_call ((rapp_hit_wp hI h.dec hm).imp (fun w s2 q => wp_pure ⟨w, rfl, q.imp (fun ⟨a1, a2, a3⟩ => ⟨a1, a2, opRapp_des _ _ _ _ a3⟩) fun ⟨a1, t', a2, a3⟩ => ⟨a1, t', (e t' a2).symm, a3⟩⟩) fun _ _ _ x => wp_throw x)
    have fin : ∀ {r : SR} {s2 : St σ}, (∃ w, r = SR.retv w ∧ ((w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des (opRapp (nestCanonSub names us n) n) 0 c.toNat t) ∨ (w ≠ 0 ∧ ∃ t', opRapp (nestCanonSub names us n) n c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2))) → True := fun _ => trivial
    refine wp_ev r.tg (wp_ite (fun _ => ?_) fun x => absurd rfl x)
    cases v with
    | app =>
      refine wp_ite (fun _ => wp_retS ((hit fun t' e => by rw [Expr.replaceApps, e]; rfl).imp ?_ fun _ _ _ x => x)) fun x => absurd rfl x
      rintro _ s2 ⟨w, rfl, q⟩; exact q
    | const =>
      refine wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun _ => wp_retS ((hit fun t' e => by rw [Expr.replaceApps, e]; rfl).imp ?_ fun _ _ _ x => x)) fun x => absurd rfl x
      rintro _ s2 ⟨w, rfl, q⟩; exact q
    | lit e1 e2 j1 j2 =>
      have ne : ∀ n : W, n.toNat < 8 ∨ 12 ≤ n.toNat → (nw tg : W) ≠ n := fun n hn q => by rw [← q, nw_toNat (by omega)] at hn; omega
      exact wp_ite (fun x => absurd x (ne _ (by decide))) fun _ => wp_ite (fun x => absurd x (ne _ (by decide))) fun _ => wp_pure (.inl ⟨rfl, h, opRapp_des _ _ _ _ (by cases n <;> rfl)⟩)
    | bvar | sort | fvar | lam | pi | letE | proj => exact wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure (.inl ⟨rfl, h, opRapp_des _ _ _ _ (by cases n <;> rfl)⟩)) _ rfl h hm hc
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.lf_tabs_wp
#print axioms ConPanqueque.Lift.Front.go_rapp
