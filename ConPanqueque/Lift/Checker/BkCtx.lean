import ConPanqueque.Lift.Checker.BkSt
import ConPanqueque.NM.L2.CtxQ

/-!
# a judgement below telescopes, in the state of the block checker

**`Bst.ctx`**: `nm_ctx` at closed terms: the sorts of the binders are written into the arena; the answer 1
establishes `CtxRows`.  **`Kx.ctx`**: the same while a block is checked.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- What a term needs for a judgement of its own: no variable, constants of the environment. -/
def TyC (env : Env) (e : Expr) : Prop := e.looseBVarsBounded 0 = true ∧ e.hasFvar = false ∧ e.constsResolve env = true

theorem TyC.b {env : Env} {e : Expr} (h : TyC env e) : NM.tyB env e = true := by unfold NM.tyB; rw [h.1, h.2.1, h.2.2]; rfl

section
variable {G : Gx σ C X} {g : State} {s : St σ}
universe w

set_option maxHeartbeats 1000000 in
/-- **`nm_ctx`.** -/
theorem Bst.ctx (V : Type w) [ConLeche.SetTheory V] (Q : Bst G g s) (Y : Gy G) {n : Nat} {a b md out : W} {A B : Expr} (ha : Q.D a A) (hb : Q.D b B) (h1 : TyC G.env A) (h2 : TyC G.env B) (hn : n < 2 ^ 31)
    (o1 : out.toNat % 4 = 0) (o2 : 283467841536 ≤ out.toNat) (o3 : out.toNat + 4 * n ≤ 287762808832) :
    wp (Nm.l_nm_ctx C (nw n) a b md out) (fun x s' => ∃ (g' : State) (Q' : Bst G g' s') (sg : List NM.L2.Snap) (ls : List Nat) (q : Bool), Q.Le Arn Q' ∧ x = bw q ∧ ls.length = n ∧ OutM C out ls s.mem s'.mem ∧
      (∀ u ∈ ls, u < Q'.fs.atoms.nl ∧ u < 2 ^ 32) ∧ QP2 V G.env g g' [sg] fun m => (q = true ∨ md.toNat = 0) → NM.CtxRows m.M n A B md.toNat (ls.map Q'.fs.atoms.lvl)) X s := by
  haveI : DecidablePred Arn := fun _ => Classical.propDecidable _
  obtain ⟨an, hv1, rfl, e1⟩ := Q.nid ha h1.2.1
  obtain ⟨bn, hv2, rfl, e2⟩ := Q.nid hb h2.2.1
  have h := Q.inv
  refine (nm_ctx_wp (hctx := G.hctx) (hX := G.hE 11) G.hA Y.hcmp Y.hz (G.hE 1) Y.hPr (fun q q1 q2 => G.hA q q1 (by unfold Arn at q2; omega) (by unfold Arn at q2; omega)) h.pre h.lt h.inj h.stat.stat h.fr.dep.lits h.tbl0 h.tok
    hv1 hv2 hn (md := md) o1 o2 o3).imp (fun x s7 a => ?_) fun _ _ _ x => x
  obtain ⟨a1, fs0, fs', I', ty', b', c', ls, q, fe', a2, ⟨a3, a4, a5, a6⟩, ⟨N, seg, mh, mhl, a7⟩, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := a
  obtain ⟨o1', o2'⟩ := h.after (fs' := fs0) a3 a4 a5 a6
  have r : NM.L2.Ctx2R (lvlOps Q.slot) (lvlInst Q.slot) litOps lvlLo G.cmp G.env fs0 fs' n A B md.toNat (ls, q) seg :=
    ⟨h1.b, h2.b, an, bn, N, N, N, mh ++ [], o1', by rw [← e1]; exact o2' an hv1, by rw [← e2]; exact o2' bn hv2, a7 (N, N) (Nat.le_refl _) (Nat.le_refl _) []⟩
  have bg := h.near.bnd a2
  have cr := r.carry (lvlOps_ok _) (lvlOps_keepsInj _) (lvlInst_ok _) litOps_ok lvlLo_ok Y.hcmp (by
    obtain ⟨t, hc⟩ := h.car
    obtain ⟨hI0, t0, -, -, hT0⟩ := bg.rel hc
    exact ⟨t0, hI0, G.env, .refl _, hT0⟩)
  -- outside the arena nothing of the front end has changed
  have hout : ∀ q, AreaGc q → ¬ Arn q → s7.mem q = s.mem q := fun q q1 q2 => a11.rest q q1 fun j hj e => q2 (by
    have := ad4_toNat (p := out) (i := j) (by omega)
    have := align8_toNat (ad4 out j)
    subst e; unfold Arn; omega)
  -- the state with the old arena
  have hx : (cutN Q.fs.atoms Q.S.keep).Ext fs'.atoms := a12
  let s8 : St σ := ⟨fun q => if Arn q then s.mem q else s7.mem q, s7.clock, s7.ffi⟩
  have m8 : ∀ q, AreaGc q → s8.mem q = s.mem q := fun q q1 => by
    show (if _ then _ else _) = _
    split
    · rfl
    · rename_i c; exact hout q q1 c
  have m87 : ∀ q, ¬ Arn q → s8.mem q = s7.mem q := fun q q1 => by show (if _ then _ else _) = _; rw [ite_eq_right q1]
  have hL7 : LitI s7.mem Q.fs.atoms G.env := LitI_keep h.fr.dep.lits fun q q1 q2 q3 => hout q (by unfold AreaGc; omega) (by unfold Arn; omega)
  have e8 := EPre.arena G.hA (s' := s8) a17 (.refl _) m87 hL7 (by rw [a14]; exact h.tbl0) (by
    intro c0 h0 hk
    rw [a14] at hk ⊢
    rw [typeLeaf_nodes (s := Q.fs) (t := fs') a13]
    exact h.tok c0 h0 hk)
  have h8 := h.checkF (f := s8.mem) (s' := s8) a1 (fun q hq => m8 q hq.c) hx a13 a14 a15 a16 e8 cr
    (h.core.step (fun q hq => m8 q hq.c) (.refl _) ⟨hx.nl, hx.lvl, hx.nls, hx.lvls, hx.nin, hx.inst, hx.name⟩ (Nat.le_refl _) fun _ _ => h.denK (fun q hq => m8 q hq.c) hx)
  have h7 := h8.blk (s' := s7) (.refl _) (fun q hq => (m87 q fun x => hq (.arn x)).symm) (h.xo.keep G.hA fun q hq => hout q hq.g.c fun x => by unfold XoR at hq; unfold Arn at x; omega)
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s7.mem q = s.mem q := fun q q1 q2 => hout q (by unfold AreaGc; omega) (by unfold Arn; omega)
  refine ⟨fs', { Q with S := _, ty := ty', b := b', I := I', fs := fs', l := [], c := c', inv := h7 }, seg, ls, q, ⟨a1, hx.name, fun _ _ h => h, fun w t hd => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nl, hx.lvl j hj⟩, fun q _ q2 q3 => hout q q3.c q2, Nat.le_refl _,
    fun n _ => by show I'.N n = _; rw [a16], fun n hn => ((h.after hx a13 a14 a15).2 n hn).2, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nls, hx.lvls j hj⟩, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nin, hx.inst j hj⟩⟩, a8, a9, a11, a10, ?_⟩
  · -- a term of a node
    show Den C s7.mem fs'.atoms Q.B w t
    obtain ⟨k, _, _, _, rr, kk, vv⟩ := hd.view
    have lo : 2 ^ 31 < w.toNat := by
      rcases Nat.lt_or_eq_of_le rr.lo with x | x
      · exact x
      · obtain rfl : w = 2147483648 := BitVec.eq_of_toNat_eq x.symm
        have k0 : k = 0 := by
          have := rr.tg.symm.trans h.z
          have := congrArg BitVec.toNat (Option.some.inj this)
          rw [nw_toNat (by omega)] at this; exact this
        subst k0; cases vv; omega
    obtain ⟨t', ht'⟩ := h.den w lo rr.bd rr.al
    have e : t' = t := Den.uniq (ht'.keep (cutN_ext _ _) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) hd
    subst e
    exact (Nd.den_mem mn ht').keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · have q := (QP2.bnd (V := V) (env := G.env) bg).seq (QP2.ctxR (V := V) (lvlOps_ok _) (lvlOps_keepsInj _) (lvlInst_ok _) litOps_ok lvlLo_ok Y.hcmp r)
    exact q.mono fun m _ x => x.2
end

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The question while a block is checked**: the sorts of the binders are written over the words at `out`, which is an array of the arena. -/
theorem Kx.ctx (x : Kx V G g0 s) (Y : Gy G) {n k : Nat} {a b md out : W} {A B : Expr} (ha : x.D a A) (hb : x.D b B) (h1 : TyC G.env A) (h2 : TyC G.env B) (hn : n < 2 ^ 31)
    (o1 : out.toNat % 8 = 0) (o2 : 283467841536 ≤ out.toNat) (o3 : out.toNat + 4 * n ≤ x.top) (hk : k ≤ out.toNat) :
    wp (Nm.l_nm_ctx C (nw n) a b md out) (fun r s' => ∃ (y : Kx V G g0 s') (us : List Level) (ws : List W) (q : Bool), x.Le k NoW y ∧ r = bw q ∧ y.top = x.top ∧ us.length = n ∧ ws.length = n ∧ y.Ar out ws ∧
      (∀ j (h : j < ws.length) (h' : j < us.length), y.Lv ws[j] us[j]) ∧ ∀ m, y.P m → x.P m ∧ ((q = true ∨ md.toNat = 0) → NM.CtxRows m.M n A B md.toNat us)) X s := by
  have hh := x.th
  refine (x.Q.ctx V Y (md := md) ha hb h1 h2 hn (by omega) o2 (by omega)).imp (fun r s7 ⟨g', Q', sg, ls, q, q1, q2, q3, q4, q5, q6⟩ => ?_) fun _ _ _ x => x
  have hm : ∀ q, BvW q → ¬ Arn q → s7.mem q = s.mem q := fun q a1 a2 => q1.mem q a1.nqu a2 a1.g
  refine ⟨⟨g', _, _, Q', x.top, x.qp.seq q6, fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => ?_, (hm _ (by unfold BvW; decide) (by unfold Arn; decide)).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move q1.den fun a ha => hm a ha.bv fun a2 => by unfold SeA at ha; unfold Arn at a2; omega⟩,
    ls.map Q'.fs.atoms.lvl, ls.map nw, q, ⟨q1.mono fun q hq => .inl (.arn hq), fun _ p => p.1, Nat.le_refl _, fun q a1 a2 => q4.rest q a1.g.c fun j hj e => ?_, fun q a1 _ => hm q a1.bk fun a2 => by unfold Pst at a1; unfold Arn at a2; omega, fun _ => rfl⟩,
    q2, rfl, by rw [List.length_map, q3], by rw [List.length_map, q3], fun j hj => ?_, fun j hj hj' => ?_, fun _ p => p⟩
  · have := ad4_toNat (p := out) (i := j) (by omega)
    have := align8_toNat (ad4 out j)
    subst e; omega
  · rw [List.length_map] at hj ⊢
    exact ⟨⟨by omega, o2, by show _ ≤ x.top; omega⟩, by rw [List.getElem_map]; exact q4.at_ j hj⟩
  · rw [List.length_map] at hj
    rw [List.getElem_map, List.getElem_map]
    exact ⟨ls[j], rfl, (q5 _ (List.getElem_mem hj)).1, rfl⟩
  · have := mOwn ht ha; exact hm a (by unfold BvW; omega) (by unfold Arn; omega)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Bst.ctx
#print axioms ConPanqueque.Lift.Front.Kx.ctx
