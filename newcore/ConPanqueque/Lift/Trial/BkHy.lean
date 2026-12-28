import ConPanqueque.Lift.Trial.BkHx

/-!
# Trial: the outside classes walked

**`Kx.clsSeeds`**: `ind_class_seeds` is `nestSeeds` at `classSeeds`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem WkZ.cls : ∀ q, ClsZ q → ¬ WkZ psB q := fun q h z => by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> (unfold WkZ psB at z; revert z; decide)

theorem classSeeds_snoc (ctx : NestCtx) (holes : List Expr) (Ms : List TargetMajor) (M : TargetMajor) : classSeeds ctx holes (Ms ++ [M]) = classSeeds ctx holes Ms ++ if M.member.isNone then [nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc] else [] := by
  unfold classSeeds
  rw [List.filterMap_append]
  cases h : M.member.isNone with
  | true => rw [List.filterMap_cons_some (by rw [h]; rfl)]; rfl
  | false => rw [List.filterMap_cons_none (by rw [h]; rfl)]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- The words of a class's row, read later. -/
theorem Kx.MsT.wd {r : Kx V G g0 s} {ms : W} {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (hT : r.MsT ms hi n Ms js) {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (ry : r.Le k Z y) (hk : r.top ≤ k) {i : Nat} (hi' : i < Ms.length) :
    (∀ o : W, o.toNat < 128 → o.toNat % 4 = 0 → ld32 C s'.mem (msA ms i + o) = ld32 C s.mem (msA ms i + o)) ∧ ∀ o : W, o.toNat < 128 → o.toNat % 8 = 0 → s'.mem (msA ms i + o) = s.mem (msA ms i + o) ∧ ld64 C s'.mem (msA ms i + o) = some (s.mem (msA ms i + o)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hT
  have ht := r.th
  have e := msA_nat (p := ms) (i := i) (by omega) (by omega)
  have eo : ∀ o : W, o.toNat < 128 → (msA ms i + o).toNat = ms.toNat + 128 * i + o.toNat := fun o ho => by rw [BitVec.toNat_add]; omega
  refine ⟨fun o h o4 => ry.hw hk (by have := eo o h; omega) (by have := eo o h; omega) (by have := eo o h; omega), fun o h o8 => ?_⟩
  have e1 := eo o h
  have q : s'.mem (msA ms i + o) = s.mem (msA ms i + o) := ry.ar _ (by unfold Arn; omega) (by omega)
  refine ⟨q, ?_⟩
  rw [← q]
  exact ld64_dom (G.hA _ (by omega) (by omega) (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_class_seeds` is `nestSeeds` at the outside classes.** -/
theorem Kx.clsSeeds {x : Kx V G g0 s} (h : x.Pvs pl B ns F cv tv p cap es b s0) (Y : Gy G) {f : Name → Option ConstantInfo} (hf : FndX G.env f) {st : NestState} {H : Nat → Prop} (hH : ∀ a, H a → a < x.top) (hK : x.Wks H st [] psB) {b' : Nat} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} (hT : x.ClT G.env B.tys.length b' tv sl0 sl cls Ms) :
    wp (Nm.l_ind_class_seeds C) (fun _ s' => ∃ (y : Kx V G g0 s') (st' : NestState), x.Le x.top (WkZ psB) y ∧ y.Wks H st' [] psB ∧
      ∀ m, y.P m → x.P m ∧ ∀ env' ps, Stg (qC es) (qT es) G.env env' ps → EnvX G.env env' → StoredFacts env' →
        nestSeeds (semOps V G.env m.M s0) env' (B.nctx ns cv tv s0 f) (classSeeds (B.nctx ns cv tv s0 f) (B.hls tv cv) Ms) st = .ok st') X s := by
  obtain ⟨hc1, hc2, ⟨hi, hc3, hM⟩, hc4, -⟩ := hT
  have hnt := h.ph.ph.tab.ntl
  have hnp := h.nc.np
  obtain ⟨R, hop⟩ := h.nc.op
  obtain ⟨htl, htc⟩ := opn_vars hop
  have hxt := x.th
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id hM
  have hml : Ms.length < 2 ^ 28 := by omega
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_class_seeds]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some (hc1.nc.trans (congrArg nw m5)))) (wp_retS (wp_seqS ?_))
  refine wp_count (a := 0) (b := 1) (n := Ms.length) (by omega) (fun i vs s5 => i ≤ Ms.length ∧ vs = [nw i, nw Ms.length] ∧ ∃ (y : Kx V G g0 s5) (st' : NestState), x.Le x.top (WkZ psB) y ∧ y.Wks H st' [] psB ∧
      ∀ m, y.P m → x.P m ∧ ∀ env' ps, Stg (qC es) (qT es) G.env env' ps → EnvX G.env env' → StoredFacts env' → ∀ ks,
        nestSeeds (semOps V G.env m.M s0) env' (B.nctx ns cv tv s0 f) (classSeeds (B.nctx ns cv tv s0 f) (B.hls tv cv) (Ms.take i) ++ ks) st = nestSeeds (semOps V G.env m.M s0) env' (B.nctx ns cv tv s0 f) ks st')
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, st, .refl _, hK, fun m hm => ⟨hm, fun _ _ _ _ _ _ => rfl⟩⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, st', y1, y2, y3⟩
    show wp _ _ _ _
    refine wp_pure ⟨y, st', y1, y2, fun m hm => ⟨(y3 m hm).1, fun env' ps g1 g2 g3 => ?_⟩⟩
    have := (y3 m hm).2 env' ps g1 g2 g3 []
    rw [List.take_length, List.append_nil] at this
    exact this
  rintro i vs s5 hi' ⟨-, rfl, y, st', y1, y2, y3⟩
  have yd := y.le_dec (k := y.top) (Z := NoW)
  have xd := y1.trans (yd.mono (Nat.le_refl _) fun _ q => q.elim) y1.top
  have ha : ld64 C s5.dec.mem 292057776472 = some (s.mem 292057776472) := (dm _ _ (by decide)).trans (congrArg some (xd.ps _ (by unfold Pst; decide) (by unfold WkZ psB; decide)))
  obtain ⟨r1, r2⟩ := hM.wd xd (Nat.le_refl _) hi'
  obtain ⟨⟨iw, n1, n2⟩, ⟨uw, u1, u2⟩, ⟨-, d2⟩, ⟨k1, k2⟩, ⟨p1, p2⟩, -, b1, -⟩ := m6 i hi'
  have et : Ms.take (i + 1) = Ms.take i ++ [Ms[i]] := by rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
  have ho := hc4 Ms[i] (List.getElem_mem hi')
  generalize Ms[i] = M at *
  refine wp_ev ha (wp_ev ((r1 28 (by decide) (by decide)).trans b1) (wp_seqS ?_))
  obtain ⟨o1, o2, -⟩ := ho
  cases hmb : M.member with
  | some t =>
    have ht := o1 t hmb
    refine wp_ite (fun c => ?_) fun _ => wp_pure ?_
    · exact absurd (congrArg BitVec.toNat c) (by show (nw (t + 1)).toNat ≠ 0; rw [nw_toNat (by omega)]; omega)
    show wp _ _ _ _
    refine wp_pure ⟨hi', by rw [← e1]; rfl, y.dec, st', xd, y2.no yd (Nat.le_refl _), fun m hm => ⟨(y3 m (yd.p m hm)).1, fun env' ps g1 g2 g3 ks => ?_⟩⟩
    rw [et, classSeeds_snoc, hmb]
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, List.append_nil]
    exact (y3 m (yd.p m hm)).2 env' ps g1 g2 g3 ks
  | none =>
    obtain ⟨q1, ⟨cvI, caps, q2⟩, -⟩ := o2 hmb
    refine wp_ite (fun _ => ?_) fun c => absurd rfl c
    refine wp_ev ha (wp_ev ((r1 0 (by decide) (by decide)).trans n1) (wp_ev ha (wp_ev ((r1 4 (by decide) (by decide)).trans u1) (wp_ev ha (wp_ev (r2 8 (by decide) (by decide)).2 (wp_ev ha (wp_ev ((r1 16 (by decide) (by decide)).trans k1) (wp_ev ha (wp_ev ((r1 20 (by decide) (by decide)).trans p1) ?_)))))))))
    rw [Fd_ind_nest_seed G.hctx]
    have ydd := yd.trans (y.dec.le_dec (k := y.dec.top) (Z := NoW)) yd.top
    have xdd := y1.trans (ydd.mono (Nat.le_refl _) fun _ q => q.elim) y1.top
    refine wp_call (((h.move (xdd.mono (Nat.le_refl _) fun _ q => .inl q)).seed Y hf (fun q hq => Nat.lt_of_lt_of_le (hH q hq) xdd.top) (y2.no ydd (Nat.le_refl _)) (xdd.nm n2) q2.1 (xdd.lvs u2).lz (xdd.ts d2 (Nat.le_refl _)) (fun a ha => (q1 a ha).1) (fun a ha => by have := (q1 a ha).2; omega) k2 p2).imp (fun w s6 ⟨z, st2, z1, z2, z3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    show wp _ _ _ _
    refine wp_pure ⟨hi', by rw [← e1]; rfl, z, st2, xdd.trans z1 xdd.top, z2, fun m hm => ?_⟩
    obtain ⟨k3, k4⟩ := z3 m hm
    refine ⟨(y3 m (ydd.p m k3)).1, fun env' ps g1 g2 g3 ks => ?_⟩
    rw [et, classSeeds_snoc, hmb]
    simp only [Option.isNone_none, ite_true]
    rw [List.append_assoc]
    exact ((y3 m (ydd.p m k3)).2 env' ps g1 g2 g3 _).trans (k4 env' ps g1 g2 g3 ks)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.clsSeeds
