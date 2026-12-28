import ConPanqueque.Lift.Trial.GtAb
import ConPanqueque.Lift.Trial.PkVal

/-!
# Trial: a closed statement is checked

`pg_check`: the two terms are tested (`pk_term_syn`), then the engine checks the proof against the statement.  **`pg_check_wp`**: the answer `1` establishes `Thm` of the statement.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- What the check of a statement needs beyond the invariant. -/
structure Gy (G : Gx σ C X) : Prop where
  hcmp : G.cmp.OK
  hz : ∀ (a b : Atoms) (l : Nat), G.cmp.zero (mix a b) l = G.cmp.zero a l
  hPr : ∀ s, X (nm [69, 114, 114]) 11 s

/-- The words of the tests of a term. -/
def ChW (q : W) : Prop := DepC q ∨ TabZ q ∨ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36)

section
variable {G : Gx σ C X} {g : State} {s s' : St σ}

/-- **After a test.** -/
theorem Bst.chk (Q : Bst G g s) (hφ : SameF s.ffi s'.ffi) (hs : ChkStep s.mem s'.mem) (hF : FrS C s'.mem Q.fs.atoms Q.B G.env) : ∃ Q' : Bst G g s', Q.Le ChW Q' ∧ Q'.fs = Q.fs ∧ Q'.B = Q.B :=
  ⟨{ Q with S := { Q.S with fe := s'.mem }, inv := Q.inv.step hφ hs.p hF }, ⟨hφ, rfl, fun _ _ h => h, fun _ _ h => (Nd.den_p G.hA hs.p).2 h, fun _ h => ⟨h, rfl⟩, fun q _ q3 _ => by
    rcases hs q (fun x => q3 (.inl x)) (fun x => q3 (.inr (.inl x))) with e | ⟨a, b, -⟩
    · exact e
    · exact absurd (.inr (.inr ⟨a, b⟩)) q3, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩, rfl, rfl⟩

theorem Bst.nid (Q : Bst G g s) {w : W} {t : Expr} (hd : Q.D w t) (hf : t.hasFvar = false) : ∃ n, n < Q.nn ∧ Q.I.N n = w ∧ absN Q.fs.atoms Q.fs.nodes n = t := Q.inv.ix hd hf

theorem Bst.litK (Q : Bst G g s) : LitK Q.fs.atoms := Q.inv.litK

/-- **The sweep.** -/
theorem Bst.sweep (Q : Bst G g s) {w : W} {t : Expr} (hd : Q.D w t) : wp (Fd C Nm.prog (nm [102, 101, 95, 111, 107, 95, 115, 119, 101, 101, 112]) [w]) (fun _ s' => ∃ Q' : Bst G g s', Q.Le ChW Q') X s := by
  unfold Fd
  rw [Nm.F_fe_ok_sweep G.hctx]
  refine (sweep_wp G.hctx G.hA Q.litK hd.lt.2 Q.inv.fr.dep fun N h1 h2 => Q.inv.dens N h1 (by have := hd.lt.1; omega)).imp (fun _ s' q => ?_) fun _ _ _ x => x
  obtain ⟨Q', h, -⟩ := Q.chk (s' := s') (by rw [q.1]; exact .refl _) q.2.1.chk (Q.inv.fr.okStep G.hA q.2.1 q.2.2.1)
  exact ⟨Q', h⟩

/-- **The test of a closed term.** -/
theorem Bst.syn (Q : Bst G g s) {w : W} {t : Expr} (hd : Q.D w t) : wp (Fd C Nm.prog (nm [112, 107, 95, 116, 101, 114, 109, 95, 115, 121, 110]) [w, 0, 0]) (fun r s' => ∃ Q' : Bst G g s', Q.Le ChW Q' ∧ (r = 0 → ClB G.env t)) X s := by
  unfold Fd
  rw [Nm.F_pk_term_syn G.hctx]
  refine (term_syn_nil G.hctx G.hA Q.litK (G.hE 11) Q.inv.drop Q.inv.fr hd).imp (fun r s' q => ?_) fun _ _ _ x => x
  obtain ⟨Q', h, -⟩ := Q.chk q.1 q.2.1 q.2.2.1
  refine ⟨Q', h, fun r0 => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := q.2.2.2 r0
  exact ⟨Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq a1), a2, a3, a4⟩

universe w
/-- **The engine's check of a closed statement.** -/
theorem Bst.check (V : Type w) [ConLeche.SetTheory V] (Q : Bst G g s) (Y : Gy G) {c0 a b : W} {stmt proof : Expr} (ha : Q.D a stmt) (hb : Q.D b proof) (h1 : ClB G.env stmt) (h2 : ClB G.env proof) :
    wp (Fd C Nm.prog (nm [110, 109, 95, 99, 104, 101, 99, 107]) [c0, a, b, 3]) (fun _ s' => ∃ (g' : State) (Q' : Bst G g' s') (sg : List NM.L2.Snap), Q.Le NoW Q' ∧ QP2 V G.env g g' [sg] fun m => NM.Thm m.M stmt) X s := by
  obtain ⟨tn, ht, rfl, e1⟩ := Q.nid ha h1.nofvar
  obtain ⟨vn, hv, rfl, e2⟩ := Q.nid hb h2.nofvar
  have h := Q.inv
  unfold Fd
  rw [Nm.F_nm_check G.hctx]
  refine (nm_check_wp (hctx := G.hctx) (hX := G.hE 11) G.hA Y.hcmp Y.hz (G.hE 1) Y.hPr h.pre h.lt h.inj h.stat.stat ht hv).imp (fun _ s7 a => ?_) fun _ _ _ x => x
  obtain ⟨a1, fs0, fs', I', ty', b', c', a2, ⟨a3, a4, a5, a6⟩, a7, a8, a9, a10, a11, a12, a13, a14⟩ := a
  obtain ⟨o1, o2⟩ := h.after (fs' := fs0) a3 a4 a5 a6
  obtain ⟨N, seg, a7⟩ := a7
  obtain ⟨nm0, hg⟩ := NM.L2.header_num h1
  have r : Rec2G (lvlOps Q.slot) (lvlInst Q.slot) litOps lvlLo G.cmp G.env fs0 fs' ⟨nm0, [], stmt⟩ proof true seg :=
    ⟨hg, ⟨h2.loose, h2.nofvar, h2.lps, h2.resolve⟩, tn, vn, N, N, N, o1, by rw [← e1]; exact o2 tn ht, by rw [← e2]; exact o2 vn hv, a7 (N, N) (Nat.le_refl _) (Nat.le_refl _)⟩
  have bg := h.near.bnd a2
  have cr := r.carry (lvlOps_ok _) (lvlOps_keepsInj _) (lvlInst_ok _) litOps_ok lvlLo_ok Y.hcmp (by
    obtain ⟨t, hc⟩ := h.car
    obtain ⟨hI0, t0, -, -, hT0⟩ := bg.rel hc
    exact ⟨t0, hI0, G.env, .refl _, hT0⟩)
  have h7 := h.check a1 a14 a8 a9 a10 a11 a12 a13 cr
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → s7.mem q = s.mem q := fun q q1 q2 => a14 q (by unfold AreaG; omega)
  refine ⟨fs', { Q with ty := ty', b := b', I := I', fs := fs', l := [], c := c', inv := h7 }, seg, ⟨a1, a8.name, fun _ _ h => h, fun w t hd => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj a8.nl, a8.lvl j hj⟩, fun q _ _ hq => a14 q hq, Nat.le_refl _,
    fun n _ => by show I'.N n = _; rw [a12], fun n hn => ((h.after a8 a9 a10 a11).2 n hn).2, fun j hj => ⟨Nat.lt_of_lt_of_le hj a8.nls, a8.lvls j hj⟩, fun j hj => ⟨Nat.lt_of_lt_of_le hj a8.nin, a8.inst j hj⟩⟩, ?_⟩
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
    obtain ⟨t', ht'⟩ := h.den w lo rr.bd
    have e : t' = t := Den.uniq (ht'.keep (cutN_ext _ _) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) hd
    subst e
    exact (Nd.den_mem mn ht').keep a8 (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · have q := (QP2.bnd (V := V) (env := G.env) bg).seq (QP2.thm (V := V) (lvlOps_ok _) (lvlOps_keepsInj _) (lvlInst_ok _) litOps_ok lvlLo_ok Y.hcmp ⟨nm0, r⟩)
    exact q.mono fun m _ x => x.2

/-- The words of the checks. -/
def GcW (q : W) : Prop := ChW q ∨ q = 68719478888

theorem Kept.sub {Z Z' : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} (h : Kept Z' R) (hz : ∀ q, Z q → Z' q) : Kept Z R := ⟨fun Q Q' q r => h.keep Q Q' (q.mono hz) r⟩

variable {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)}

set_option maxRecDepth 8000 in
/-- **`pg_check`**: the answer that is not 0 makes the statement a theorem of the model. -/
theorem pg_check_wp (Y : Gy G) [hK : Kept GcW R] (hz : ∀ q, GcW q → Z q) (h : Blt V Z R Q0 P L s') {a b : W} {stmt proof : Expr} (ha : (a, stmt) ∈ L) (hb : (b, proof) ∈ L) :
    wp (Nm.l_pg_check C a b) (fun r s2 => (r ≠ 0 → ClB G.env stmt) ∧ Blt V Z R Q0 (fun m => P m ∧ (r ≠ 0 → NM.Thm m.M stmt)) L s2) X s' := by
  have hK1 : Kept ChW R := hK.sub fun _ x => .inl x
  have hK0 : Kept NoW R := hK.no
  have step : ∀ {s1 s2 : St σ} {g1 : State} {sg : List (List NM.L2.Snap)} {Q : Bst G g1 s1}, QP2 V G.env g g1 sg P → Q0.Le Z Q → R g1 s1 Q → (∀ p ∈ L, Q.D p.1 p.2) → (∃ Q' : Bst G g1 s2, Q.Le ChW Q') → Blt V Z R Q0 P L s2 :=
    fun hq h1 hr h2 ⟨Q', q⟩ => ⟨_, _, Q', hq, h1.trans (q.mono fun _ x => hz _ (.inl x)), hK1.keep _ _ q hr, fun p hp => q.den _ _ (h2 p hp)⟩
  have weak : ∀ {s2 : St σ}, Blt V Z R Q0 P L s2 → ((0 : W) ≠ 0 → ClB G.env stmt) ∧ Blt V Z R Q0 (fun m => P m ∧ ((0 : W) ≠ 0 → NM.Thm m.M stmt)) L s2 := fun ⟨g1, sg, Q, hq, h1, hr, h2⟩ =>
    ⟨fun x => absurd rfl x, g1, sg, Q, hq.mono fun _ _ p => ⟨p, fun x => absurd rfl x⟩, h1, hr, h2⟩
  dsimp only [Nm.l_pg_check, Nm.s_pg_check]
  refine wp_retS (wp_seqI (fun vs s2 => vs = [a, b] ∧ Blt V Z R Q0 P L s2) ?_ ?_)
  · have sw : ∀ (Qf : SR → St σ → Prop) {w : W} {t : Expr}, (w, t) ∈ L → wp (PM.call (Fd C Nm.prog (nm [102, 101, 95, 111, 107, 95, 115, 119, 101, 101, 112]) [w]) (fun _ => PM.pure (SR.norm [a, b])) PM.throw) (midQ (fun vs s2 => vs = [a, b] ∧ Blt V Z R Q0 P L s2) Qf) X s' := fun Qf w t hw => by
      obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h.dec
      exact wp_call ((Q.sweep (h2 _ hw)).imp (fun _ s2 q => wp_pure ⟨rfl, step hq h1 hr h2 q⟩) fun _ _ _ x => wp_throw x)
    exact wp_ite (fun _ => sw _ hb) fun _ => sw _ ha
  rintro _ s2 ⟨rfl, h⟩
  nrm
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h.dec
  refine wp_call ((Q.syn (h2 _ ha)).imp (fun r1 s3 ⟨Q', q, c1⟩ => ?_) fun _ _ _ x => wp_throw x)
  have h3 := step hq h1 hr h2 ⟨Q', q⟩
  refine wp_ite (fun e1 => wp_popS ?_) fun _ => wp_pure (weak h3)
  have c1 := c1 e1
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h3.dec
  refine wp_seqS (wp_call ((Q.syn (h2 _ hb)).imp (fun r2 s4 ⟨Q', q, c2⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  have h4 := step hq h1 hr h2 ⟨Q', q⟩
  show wp _ _ _ _
  nrm
  refine wp_ite (fun e2 => ?_) fun _ => wp_pure (weak h4)
  have c2 := c2 e2
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_)
  have hK2 : Kept (fun q : W => q = 68719478888) R := hK.sub fun _ x => .inr x
  have h5 : Blt V Z R Q0 P L ⟨upd1 s4.mem 68719478888 (s4.mem 68719478888 + 1), s4.clock, s4.ffi⟩ :=
    h4.scr (Z' := fun q => q = 68719478888) (fun q x => hz q (.inr x)) (.refl _) (fun q hq => upd1_ne _ _ hq) fun q x => by subst x; exact .inl (by unfold RkW; decide)
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h5.dec
  refine wp_seqS (wp_call ((Q.check V Y (h2 _ ha) (h2 _ hb) c1 c2).imp (fun _ s6 ⟨g', Q', sg', q1, q2⟩ => wp_pure (wp_pure ⟨fun _ => c1, ?_⟩)) fun _ _ _ x => wp_throw x))
  exact ⟨g', _, Q', (hq.seq q2).mono fun m _ x => ⟨x.1, fun _ => x.2⟩, h1.trans q1.no, hK0.keep _ _ q1 hr, fun p hp => q1.den _ _ (h2 p hp)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pg_check_wp
