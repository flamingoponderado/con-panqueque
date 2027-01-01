import ConPanqueque.Lift.Checker.BkTm
import ConPanqueque.Lift.Checker.GtLv

/-!
# levels are instantiated in a term

`linst`, `lsinst`, `inst_mk` for the state of the gates (**`Blt.linst`**, **`Blt.lsinst`**, **`Bst.instMk`**), the leaves
of `rw_go` for `instantiateLevelParams` (**`lf_lv_wp`**), and **`Kx.instlv`**: `xo_instlv(e, lps, us)`.
-/

namespace ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

/-- The substituted list is the old one, or a list of stored levels. -/
theorem addLs_lvl {a : Atoms} {ls : Nat} {U : List Level} (h : LvOK a) : (addLs a ls U).1 = ls ∨ ConPanqueque.Lift.Nd.LvL (addLs a ls U).2 (addLs a ls U).1 := by
  unfold addLs
  split
  · exact .inl rfl
  · right
    obtain ⟨-, -, h3, h4⟩ := addLvlL_spec U h
    obtain ⟨-, -, h7, h8, h9⟩ := putLvls_spec (addLvlL U a).2 U
    exact ⟨(addLvlL U a).1, by rw [h8]; exact h3, by rw [h7, h9, h4]⟩
end ConPanqueque.Lift.Lvl

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opLv opLv_des)

set_option maxRecDepth 8000

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- The instance without parameters changes nothing. -/
theorem inst_none (t : Expr) : t.instantiateLevelParams NM.Inst.id.ps NM.Inst.id.us = t := by
  have hs : ∀ u, Level.subst NM.Inst.id.ps NM.Inst.id.us u = u := subst_nil
  induction t with
  | bvar | lit => rfl
  | fvar i T h1 => rw [Expr.instantiateLevelParams, h1]
  | sort u => rw [Expr.instantiateLevelParams, hs]
  | const n us => rw [Expr.instantiateLevelParams, List.map_congr_left fun u _ => hs u, List.map_id'']; exact fun _ => rfl
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 => rw [Expr.instantiateLevelParams, h1, h2]
  | letE T v b h1 h2 h3 => rw [Expr.instantiateLevelParams, h1, h2, h3]
  | proj s i e h1 => rw [Expr.instantiateLevelParams, h1]

section
variable {g : State} {s s' : St σ}

/-- **More atoms, the same nodes**, for a step that uses the scratch stack. -/
theorem Bst.lvStep (Q : Bst G g s) {a' : Atoms} (e1 : SameF s.ffi s'.ffi) (hx : Q.fs.atoms.Ext a') (hi : a'.Inj) (hr : RepsN C Q.S s'.mem a') (hg : s'.mem GSS = Q.b) (hk : Keep C Q.b s.mem s'.mem)
    (o : ∀ q, ¬ AtA q → ¬ AreaT q → q ≠ GSS → s'.mem q = s.mem q) : ∃ Q' : Bst G g s', Q.Le NoW Q' ∧ Q'.fs.atoms = a' := by
  obtain ⟨ty', st⟩ := Q.inv.pre.atoms (envN_of G.hA) e1 hx hr hg hk o
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : GSS.toNat = 68719477760 := rfl
  have far : ∀ q, AreaGc q → ¬ AreaT q ∧ q ≠ GSS := fun q hq => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · unfold AreaT at h; unfold AreaGc at hq; omega
    · subst h; unfold AreaGc at hq; omega
  have h := Q.inv.atoms (fs' := { Q.fs with atoms := a' }) st.sf (fun q hq => o q (AreaGc.nat hq) (far q hq).1 (far q hq).2) hx hi rfl rfl rfl rfl rfl rfl rfl st.pre
  refine ⟨⟨Q.slot, Q.B, Q.S, Q.Lp, Q.Rl, Q.nn, ty', Q.b, Q.I, _, Q.l, Q.c, h⟩, ⟨e1, hx.name, fun _ _ h => h, fun w t hd => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nl, hx.lvl j hj⟩, fun q hq _ hg => o q (fun x => hq (.inr (.inl x))) (far q hg.c).1 (far q hg.c).2, Nat.le_refl _, fun _ _ => rfl, fun n hn => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nls, hx.lvls j hj⟩, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nin, hx.inst j hj⟩⟩, rfl⟩
  · exact (Nd.den_mem (fun q q1 q2 => o q (fun x => by have := x.num'; omega) (fun x => by unfold AreaT at x; omega) fun x => by subst x; omega) hd).keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact NM.L2.absN_ext Q.inv.wf.nodes hx (fun _ _ h => h) n _ (Array.getElem?_eq_getElem (by rw [Q.inv.sz]; exact hn))

/-- The id of the instance `K`. -/
def InsI (i : Nat) (K : NM.Inst) (g : State) (s : St σ) (Q : Bst G g s) : Prop := i < Q.fs.atoms.nin ∧ Q.fs.atoms.inst i = K

instance {Z : W → Prop} {i : Nat} {K : NM.Inst} : Kept Z (InsI (G := G) i K) := ⟨fun _ _ h ⟨h1, h2⟩ => ⟨(h.is _ h1).1, (h.is _ h1).2.trans h2⟩⟩

/-- The word `l` is the list of levels `us`. -/
def LdR (l : W) (us : List Level) (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∃ j, l = nw j ∧ j < Q.fs.atoms.nls ∧ Q.fs.atoms.lvls j = us

instance {Z : W → Prop} {l : W} {us : List Level} : Kept Z (LdR (G := G) l us) := ⟨fun _ _ h ⟨j, h1, h2, h3⟩ => ⟨j, h1, (h.ls j h2).1, (h.ls j h2).2.trans h3⟩⟩

/-- … a list of stored levels. -/
def LzR (l : W) (us : List Level) (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∃ j, l = nw j ∧ j < Q.fs.atoms.nls ∧ Q.fs.atoms.lvls j = us ∧ LvL Q.fs.atoms j

instance {Z : W → Prop} {l : W} {us : List Level} : Kept Z (LzR (G := G) l us) := ⟨fun _ _ h ⟨j, h1, h2, h3, xs, h4, h5⟩ => by
  have e := h.ls j h2
  exact ⟨j, h1, e.1, e.2.trans h3, xs, fun a ha => (h.lv a (h4 a ha)).1, e.2.trans (h5.trans (List.map_congr_left fun a ha => ((h.lv a (h4 a ha)).2).symm))⟩⟩

theorem nls_lt (Q : Bst G g s) : Q.fs.atoms.nls ≤ 2 ^ 26 := by
  obtain ⟨cells, hp, -⟩ := Q.inv.pre.far
  exact (Reps_ls0 hp.evm.lvl.1).1

/-- **`inst_mk`**. -/
theorem Bst.instMk (Q : Bst G g s) {p j : Nat} {ps : List Name} (hp : Q.S.nm p ps) (hj : j < Q.fs.atoms.nls) :
    wp (Nm.l_inst_mk C (nw p) (nw j)) (fun w s2 => ∃ (Q' : Bst G g s2) (i : Nat), Q.Le NoW Q' ∧ w = nw i ∧ i ≤ 2 ^ 27 ∧ InsI i (NM.Inst.mk' ps (Q.fs.atoms.lvls j)) g s2 Q' ∧ Q'.fs.atoms.inst 0 = NM.Inst.id) X s := by
  obtain ⟨cells, hq, -⟩ := Q.inv.pre.far
  have hS : RepsN C Q.S s.mem Q.fs.atoms := hq.evm.lvl
  refine (inst_mk_wp G.hA.domL (G.hE 11) (G.hE 1) hS.1 Q.inv.drop (hS.2.1 p ps hp) hj).imp ?_ fun _ _ _ x => x
  rintro w s2 ⟨e1, i, a', e2, rfl, e3, e4⟩
  obtain ⟨_, _, -, -, -, h2⟩ := hS.1.ls
  obtain ⟨x1, x2, x3, x4⟩ := addInst_ok h2.pos h2.id e2
  have hc := e3.ls.nin
  have hl : a'.lit = Q.fs.atoms.lit ∧ a'.litR = Q.fs.atoms.litR := by
    have q : (addInst Q.fs.atoms ps j).2 = a' := congrArg Prod.snd e2
    rw [← q]; unfold addInst putInst
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have hR : RepsN C Q.S s2.mem a' := hS.next e3 x1 (fun q c => e4 q fun d => d.num.1 c) (hS.2.2.frame G.hA.domL.reg hl.1 hl.2 fun q c => e4 q fun d => LvA.nlt (IcOwn.lv d) c)
  have o : ∀ q, ¬ AtA q → s2.mem q = s.mem q := fun q hq => e4 q fun c => hq (.inl (IcOwn.lv c))
  obtain ⟨ty', st⟩ := Q.inv.pre.atoms' (envN_of G.hA) e1 x1 hR o
  obtain ⟨Q', q1, q2⟩ := Q.atoms e1 x1 o (Q.inv.atoms (fs' := { Q.fs with atoms := a' }) st.sf (fun q hq => o q (AreaGc.nat hq)) x1 (x4 Q.inv.inj) rfl rfl rfl rfl rfl rfl rfl st.pre)
  exact ⟨Q', i, q1, rfl, by omega, ⟨by rw [q2]; exact x2, by rw [q2]; exact x3⟩, by rw [q2, x1.inst 0 h2.pos]; exact h2.id⟩
end

section
variable {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} {l w : W} {u : Level} {us : List Level} {i : Nat} {K : NM.Inst}

/-- **`linst`**. -/
theorem Blt.linst [hK : Kept NoW R] [hi : Has R (InsI i K)] [hl : Has R (LvR l u)] (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [l, nw i]) (fun w s2 => Blt V Z (And2 R (LvR w (Level.subst K.ps K.us u))) Q0 P L s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨i1, i2⟩ := hi.has Q hr
  obtain ⟨j, rfl, j1, j2⟩ := hl.has Q hr
  obtain ⟨cells, hp, -⟩ := Q.inv.pre.far
  refine ((lvlSvc G.hctx G.hA.domL (G.hE 11) Q.slot Q.S).linst s' Q.fs.atoms j i Q.b hp.evm.lvl j1 i1 hp.evm.hint hp.top hp.evm.ss).imp ?_ fun _ _ _ x => x
  rintro w s2 ⟨e1, l', a', e2, rfl, e4, e5, e6, e7, e8⟩
  obtain ⟨x1, x2, x3⟩ := (lvlOps_ok Q.slot).linst _ _ _ _ _ j1 i1 e2
  obtain ⟨Q', q1, q2⟩ := Q.lvStep e1 x1 ((lvlOps_keepsInj Q.slot).linst _ _ _ _ _ Q.inv.inj e2) e5 e6 e7 e8
  exact ⟨g1, sg, Q', hq, h1.trans q1.no, ⟨hK.keep _ _ q1 hr, l', rfl, by rw [q2]; exact x2, by rw [q2, x3, j2, i2]⟩, fun p hp => q1.den _ _ (h2 p hp)⟩

/-- What `lsinst` answers with: the list itself if its levels stay. -/
def LsiR (l w : W) (us us' : List Level) (g : State) (s : St σ) (Q : Bst G g s) : Prop := (w = l → us' = us) ∧ (w ≠ l → LzR w us' g s Q)

/-- **`lsinst`**. -/
theorem Blt.lsinst [hK : Kept NoW R] [hi : Has R (InsI i K)] [hl : Has R (LdR l us)] (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [108, 115, 105, 110, 115, 116]) [l, nw i]) (fun w s2 => Blt V Z (And2 R (LsiR l w us (us.map (Level.subst K.ps K.us)))) Q0 P L s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨i1, i2⟩ := hi.has Q hr
  obtain ⟨j, rfl, j1, j2⟩ := hl.has Q hr
  have j26 := nls_lt Q
  obtain ⟨cells, hp, -⟩ := Q.inv.pre.far
  refine ((lvlSvc G.hctx G.hA.domL (G.hE 11) Q.slot Q.S).lsinst s' Q.fs.atoms j i Q.b hp.evm.lvl j1 i1 hp.evm.hint hp.top hp.evm.ss).imp ?_ fun _ _ _ x => x
  rintro w s2 ⟨e1, l', a', e2, rfl, e4, e5, e6, e7, e8⟩
  obtain ⟨x1, x2, x3⟩ := (lvlOps_ok Q.slot).lsinst _ _ _ _ _ j1 i1 e2
  obtain ⟨Q', q1, q2⟩ := Q.lvStep e1 x1 ((lvlOps_keepsInj Q.slot).lsinst _ _ _ _ _ Q.inv.inj e2) e5 e6 e7 e8
  rw [j2, i2] at x3
  refine ⟨g1, sg, Q', hq, h1.trans q1.no, ⟨hK.keep _ _ q1 hr, fun e => ?_, fun e => ⟨l', rfl, by rw [q2]; exact x2, by rw [q2]; exact x3, ?_⟩⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  · obtain rfl : l' = j := nw_inj e4 (by omega) e
    rw [← x3, x1.lvls _ j1, j2]
  · rw [q2]
    dsimp only [lvlOps] at e2
    split at e2
    · rename_i hk
      have e2 := Except.ok.inj e2
      have := addLs_lvl (ls := j) (U := (Q.fs.atoms.lvls j).map (atI Q.fs.atoms i)) hk
      rw [e2] at this
      exact this.resolve_left fun x => e (congrArg nw x)
    · exact nomatch e2

/-- A list has one word. -/
theorem Blt.ldEq {l' : W} [hl : Has R (LdR l us)] [hl' : Has R (LdR l' us)] (h : Blt V Z R Q0 P L s') : l' = l := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨j, rfl, j1, j2⟩ := hl.has Q hr
  obtain ⟨j', rfl, j3, j4⟩ := hl'.has Q hr
  rw [Q.inv.inj.lvls j' j j3 j1 (j4.trans j2.symm)]

/-- The level of a sort. -/
theorem Blt.sortW {N : W} (h : Blt V Z R Q0 P L s') (hN : (N, .sort u) ∈ L) : ∃ l, ld32 C s'.mem (N <<< (4 : Nat)) = some l ∧ Blt V Z (And2 R (LvR l u)) Q0 P L s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨k, a, b, c, r, -, v⟩ := (h2 _ hN).view
  cases v with
  | sort e h3 h4 => exact ⟨a, r.a, g1, sg, Q, hq, h1, ⟨hr, _, e, h4, rfl⟩, h2⟩

/-- The name and the levels of a constant. -/
theorem Blt.constW {N : W} {n : Name} (h : Blt V Z R Q0 P L s') (hN : (N, .const n us) ∈ L) : ∃ (k : Nat) (l : W), ld32 C s'.mem (N <<< (4 : Nat)) = some (nw k) ∧ ld32 C s'.mem (N <<< (4 : Nat) + 4) = some l ∧
    k < 2 ^ 27 ∧ n = Q0.fs.atoms.name k ∧ Blt V Z (And2 R (LdR l us)) Q0 P L s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨tg, a, b, c, r, -, v⟩ := (h2 _ hN).view
  cases v with
  | const e e' h3 h4 h5 => subst e; exact ⟨_, b, r.a, r.b, h3, by rw [h1.name], g1, sg, Q, hq, h1, ⟨hr, _, e', h5, rfl⟩, h2⟩

/-- **A constant with stored levels.** -/
theorem Blt.constLs [hK : Kept NoW R] [hl : Has R (LzR l us)] (h : Blt V Z R Q0 P L s') {k : Nat} (hk : k < 2 ^ 27) :
    wp (Nm.l_nd_mk C 3 (nw k) l 0) (fun w s2 => Blt V Z R Q0 P ((w, .const (Q0.fs.atoms.name k) us) :: L) s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨j, rfl, j1, rfl, j3⟩ := hl.has Q hr
  have j26 := nls_lt Q
  have hv : View Q.fs.atoms Q.D (nw Q.B) (nw k) (nw j) 0 3 (.const (Q0.fs.atoms.name k) (Q.fs.atoms.lvls j)) := by rw [← h1.name]; exact .const rfl rfl hk (by omega) j1
  refine (Q.node (k := 3) hv (by decide) (by unfold Canon; simp) (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega) (by decide) fun _ i hi e => by
    obtain rfl : j = i := nw_inj (by omega) hi e
    exact j3).imp (fun w s2 ⟨Q', q1, q2⟩ => ?_) fun _ _ _ x => x
  exact ⟨g1, sg, Q', hq, h1.trans q1.no, hK.keep _ _ q1 hr, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact q2
      · exact q1.den _ _ (h2 p hp)⟩

variable [hR : Kept (TbW tXO) R] {F : Nat → Option (Nat → Expr → Expr → Prop)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`rw_lf_lv`**: the leaves of an instantiation of levels. -/
theorem lf_lv_wp (hI : ∀ g s Q, R g s Q → InsI i K g s Q) {N : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) (c : Nat) :
    wp (Fd C Nm.prog (nm [114, 119, 95, 108, 102, 95, 108, 118]) [N, nw i]) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des (opLv K.ps K.us) 0 c t) ∨ (w ≠ 0 ∧ ∃ t', opLv K.ps K.us c t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  haveI : Has R (InsI i K) := ⟨fun Q r => hI _ _ Q r⟩
  have old : opLv K.ps K.us c t t → (N ≠ 0 ∧ ∃ t', opLv K.ps K.us c t t' ∧ Wlt V Z R F Q0 P ((N, t') :: L) s') := fun h2 => ⟨h.ne0 hm, _, h2, h.sub (mem1 hm fun _ hp => hp)⟩
  obtain ⟨f, rg, r1, r2, lp, -, -⟩ := h.inf hm
  obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, htg, v, hnm, u1, u2⟩ := h.view hm
  unfold Fd
  rw [Nm.F_rw_lf_lv G.hctx]
  show wp (Nm.l_rw_lf_lv C N (nw i)) _ _ _
  dsimp only [Nm.l_rw_lf_lv, Nm.s_rw_lf_lv]
  refine wp_ev r1 (wp_ite (fun e1 => wp_pure (.inr (old (Expr.instantiateLevelParams_eq_self (lp e1)).symm))) fun _ => wp_ev r.tg ?_)
  cases v with
  | sort e j1 j2 =>
    obtain ⟨l, g1, g2⟩ := h.sortW hm
    refine wp_retS (wp_seqS (wp_ite (fun _ => wp_ev g1 (wp_call ((g2.dec.linst (l := l) (hi := ⟨fun Q r => hI _ _ Q r.1.1⟩) (hl := ⟨fun _ r => r.2⟩)).imp (fun w s2 g3 => ?_) fun _ _ _ x => wp_throw x))) fun x => absurd rfl x))
    refine wp_popS ?_
    rw [Fd_ndmk G.hctx]
    exact wp_call ((g3.dec.sort (l := w)).imp (fun w3 s3 g4 => wp_pure (.inr ⟨g4.ne0 (.head _), _, rfl, g4.re fun _ _ r => r.1.1⟩)) fun _ _ _ x => wp_throw x)
  | const e e' j1 j2 j3 =>
    refine wp_retS (wp_seqS (wp_ite (fun x => absurd (show (nw _ : W) = _ from x) (by decide)) fun _ => wp_pure (wp_seqS (wp_ite (fun _ => ?_) fun x => absurd rfl x))))
    obtain ⟨k, l, g0, g1, k1, k2, g2⟩ := h.constW hm
    refine wp_ev g1 (wp_call ((g2.dec.lsinst (l := l) (hi := ⟨fun Q r => hI _ _ Q r.1.1⟩) (hl := ⟨fun _ r => r.2⟩)).imp (fun w s2 g3 => ?_) fun _ _ _ x => wp_throw x))
    obtain ⟨k', l', g0', g1', k1', k2', g4⟩ := g3.constW hm
    obtain rfl : l' = l := Blt.ldEq (l := l) (l' := l') (hl := ⟨fun _ r => r.1.1.2⟩) (hl' := ⟨fun _ r => r.2⟩) g4
    refine wp_ev g1' (wp_ite (fun e => wp_pure (.inr ?_)) fun e => ?_)
    · have h9 := g3
      obtain ⟨_, _, Q, -, -, ⟨-, e1, -⟩, -⟩ := h9
      exact ⟨h.ne0 hm, _, by show _ = Expr.const _ _; rw [e1 e], g3.re (fun _ _ r => r.1.1) |>.sub (mem1 hm fun _ hp => hp)⟩
    · refine wp_ev g0' (wp_popS ?_)
      rw [Fd_ndmk G.hctx]
      have g5 : Blt V Z (And2 (And2 R (Wk F [])) (LzR w _)) Q0 P L s2 := g3.re fun _ _ r => ⟨r.1.1, r.2.2 e⟩
      exact wp_call ((g5.dec.constLs (l := w) k1').imp (fun w3 s3 g6 => wp_pure (.inr ⟨g6.ne0 (.head _), _, by rw [← k2']; rfl, g6.re fun _ _ r => r.1⟩)) fun _ _ _ x => wp_throw x)
  | fvar e j1 j2 j3 => exact wp_retS (wp_seqS (wp_ite (fun x => absurd (show (nw _ : W) = _ from x) (by decide)) fun _ => wp_pure (wp_seqS (wp_ite (fun x => absurd (show (nw _ : W) = _ from x) (by decide)) fun _ => wp_pure (wp_ite (fun _ => wp_throw (G.hE _ _)) fun x => absurd rfl x)))))
  | bvar | app | lam | pi | letE | proj =>
    exact wp_retS (wp_seqS (wp_ite (fun x => absurd (show (nw _ : W) = _ from x) (by decide)) fun _ => wp_pure (wp_seqS (wp_ite (fun x => absurd (show (nw _ : W) = _ from x) (by decide)) fun _ => wp_pure (wp_ite (fun x => absurd (show (nw _ : W) = _ from x) (by decide)) fun _ =>
      wp_pure (.inl ⟨rfl, h, opLv_des _ _ _ _ (fun _ _ e => nomatch e) (fun _ e => nomatch e) fun _ _ e => nomatch e⟩))))))
  | lit e e' j1 j2 j3 j4 =>
    have ne : ∀ n : W, n.toNat < 8 ∨ 12 ≤ n.toNat → (nw tg : W) ≠ n := fun n hn q => by rw [← q, nw_toNat (by omega)] at hn; omega
    exact wp_retS (wp_seqS (wp_ite (fun x => absurd x (ne _ (by decide))) fun _ => wp_pure (wp_seqS (wp_ite (fun x => absurd x (ne _ (by decide))) fun _ => wp_pure (wp_ite (fun x => absurd x (ne _ (by decide))) fun _ =>
      wp_pure (.inl ⟨rfl, h, opLv_des _ _ _ _ (fun _ _ e => nomatch e) (fun _ e => nomatch e) fun _ _ e => nomatch e⟩))))))

/-- **The walk.** -/
theorem go_lv (hz : ∀ q, TbW tXO q → Z q) (hF : F 4 = some (opLv K.ps K.us)) (hi : i < 2 ^ 28) (hI : ∀ g s Q, R g s Q → InsI i K g s Q) {N : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) :
    wp (rwGo C 4 N (nw i)) (fun w s2 => Wlt V Z R F Q0 P ((w, t.instantiateLevelParams K.ps K.us) :: L) s2) X s' := by
  have hn : (nw i).toNat = i := nw_toNat (by omega)
  refine (rw_go_wpC (Cc := fun n => n = i) (β := 0) (fun _ h => h) hz hF (by decide) (.inr ⟨rfl, by decide⟩) (fun {N c t L s'} h hm hc e => ?_) N.toNat rfl h hm ⟨by rw [hn]; exact hi, hn⟩).imp (fun w s2 ⟨t', h1, h2⟩ => ?_) fun _ _ _ x => x
  · obtain rfl : c = nw i := BitVec.eq_of_toNat_eq (e.trans hn.symm)
    haveI : Kept NoW R := hR.no
    rw [Fd_rwLf G.hctx]
    dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
    exact wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun _ => wp_retS (wp_call ((lf_lv_wp hI h.dec hm _).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) fun x => absurd rfl x
  · obtain rfl : t' = _ := h1
    exact h2
end

section
variable {g0 : State} {s s' : St σ}

/-- The word `w` is the list of names `ps`. -/
def Kx.Nms (x : Kx V G g0 s) (w : W) (ps : List Name) : Prop := ∃ p, w = nw p ∧ x.Q.S.nm p ps

theorem Kx.Le.nms {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {ps : List Name} (hd : x.Nms w ps) : y.Nms w ps := by
  obtain ⟨p, h1, h2⟩ := hd
  exact ⟨p, h1, h.q.nml _ _ h2⟩

/-- The word `w` is the list `us` of the store (which may be a list of names that no term shows). -/
def Kx.Lz (x : Kx V G g0 s) (w : W) (us : List Level) : Prop := ∃ j, w = nw j ∧ j < x.Q.fs.atoms.nls ∧ x.Q.fs.atoms.lvls j = us

theorem Kx.Ls.lz {x : Kx V G g0 s} {w : W} {us : List Level} (h : x.Ls w us) : x.Lz w us := by
  obtain ⟨j, h1, h2, h3, -⟩ := h
  exact ⟨j, h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- **`xo_instlv`**, at any list. -/
theorem Kx.instlvZ (x : Kx V G g0 s) {e p u : W} {t : Expr} {ps : List Name} {us : List Level} (hd : x.D e t) (hp : x.Nms p ps) (hu : x.Lz u us) (hl : us.length = ps.length) :
    wp (Nm.l_xo_instlv C e p u) (x.Ret NoW (IsN (t.instantiateLevelParams ps us))) X s := by
  obtain ⟨p, rfl, hp⟩ := hp
  obtain ⟨j, rfl, hj, rfl⟩ := hu
  dsimp only [Nm.l_xo_instlv, Nm.s_xo_instlv]
  refine wp_retS (wp_call ((x.dec.Q.instMk hp hj).imp (fun w s2 ⟨Q', i, q1, e2, i27, hI, h0⟩ => ?_) fun _ _ _ q => wp_throw q))
  subst e2
  obtain ⟨y, y1, y2, -, y3, -, y4⟩ := x.dec.backQ (Z := NoW) (R := And2 (And2 NoR XoT) (InsI i (NM.Inst.mk' ps (x.dec.Q.fs.atoms.lvls j)))) (P := fun _ => True) (L := [(e, t)])
    ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨Kept.keep _ _ q1 ⟨trivial, x.dec.tab _ (.head _)⟩, hI⟩, fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact q1.den _ _ hd⟩ (fun _ h => h.elim) fun _ _ _ h => h.1.2
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  have hinst := NM.Inst.mk'_inst t hl
  refine wp_ite (fun e0 => wp_pure ⟨y, xy _, ?_⟩) fun _ => ?_
  · obtain rfl : i = 0 := nw_inj (by omega) (by decide) e0
    have e : NM.Inst.mk' ps (x.Q.fs.atoms.lvls j) = NM.Inst.id := hI.2.symm.trans h0
    show y.D _ (t.instantiateLevelParams ps (x.Q.fs.atoms.lvls j))
    rw [← hinst, e, inst_none]
    exact y2 _ (.head _)
  refine wp_popS (wp_seqS (wp_call (y.dec.clear.imp (fun _ s3 ⟨z, z1, z2, z3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have yz : ∀ k, y.Le k NoW z := fun k => y.le_dec.trans (z1 k) (Nat.le_refl _)
  have hI2 : InsI i (NM.Inst.mk' ps (x.Q.fs.atoms.lvls j)) z.dec.g s3.dec z.dec.Q := Kept.keep (Z := VolA) _ _ ((yz 0).trans z.le_dec (Nat.le_refl _)).q y4
  refine (wp_call ((go_lv (i := i) (R := InsI i (NM.Inst.mk' ps (x.Q.fs.atoms.lvls j))) (F := fun n => if n = 4 then some (opLv (NM.Inst.mk' ps (x.Q.fs.atoms.lvls j)).ps (NM.Inst.mk' ps (x.Q.fs.atoms.lvls j)).us) else none) (fun _ q => q) rfl (by omega) (fun _ _ _ q => q)
    (z.dec.viaR hI2 _ z3 (L := [(e, t)]) (one_mem ((((xy 0).trans (yz 0) (Nat.le_refl _)).trans z.le_dec (Nat.le_refl _)).den hd))) (.head _)).imp (fun w s4 h4 => wp_pure ?_) fun _ _ _ q => wp_throw q))
  obtain ⟨v, v1, v2, v3⟩ := z.dec.backR h4
  refine ⟨v, (((xy _).trans (yz _) (Nat.le_refl _)).trans z.le_dec (Nat.le_refl _)).trans (v1 _) (Nat.le_refl _), ?_⟩
  have := v2 _ (.head _)
  rw [hinst] at this
  exact this

/-- **`xo_instlv`**. -/
theorem Kx.instlv (x : Kx V G g0 s) {e p u : W} {t : Expr} {ps : List Name} {us : List Level} (hd : x.D e t) (hp : x.Nms p ps) (hu : x.Ls u us) (hl : us.length = ps.length) :
    wp (Nm.l_xo_instlv C e p u) (x.Ret NoW (IsN (t.instantiateLevelParams ps us))) X s := x.instlvZ hd hp hu.lz hl
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.lf_lv_wp
#print axioms ConPanqueque.Lift.Front.Kx.instlv
