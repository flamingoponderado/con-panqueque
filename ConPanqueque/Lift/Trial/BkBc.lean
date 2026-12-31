import ConPanqueque.Lift.Trial.BkCr

/-!
# Trial: the constructors of the block

**`Kx.Phw.ctors`**: `ind_block_ctors`: every constructor of every member passes.
**`BlE.ctorsRun`**: = `checkBlockCtors` at the environment with the formers.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ Asked Stg QHasT semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

theorem BlE.lps0 {B : BlE} (h0 : 0 < B.tys.length) (ns : List Nat) (cv : List Expr) (s : Level) : ((B.shc ns cv).withSort s).lps = B.lps := by
  unfold BlockShape.lps BlE.shc
  show (((List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i)).head?.map _).getD [] = _
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using h0), List.getElem_map, List.getElem_range]
  rfl

/-- **The stage, over the true answers.** -/
theorem BlE.ctorsRun {B : BlE} {env env' : Env} {M : Name → List Nat → V} {isp : Bool} {s0 : Level} (h0 : 0 < B.tys.length) (hE : Stg (qC es) (qT es) env env' B.lps) (hn : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, env'.find? (B.ctv j).1.name = none)
    (hr : ∀ i, i < B.tys.length → (cvZ cv i).constsResolve env' = true) (h : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk env M es B ns cv isp s0 i j) :
    checkBlockCtors (semOps V env M s0) env' env' { (B.shc ns cv).withSort s0 with isProp := isp } (B.shc ns cv).members = .ok () := by
  refine NM.Blk.blockCtors_ok fun ms hm c hc => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
  have hi := List.mem_range.1 hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
  have := h i hi j hj env' hE (hn i hi j hj) (hr i hi)
  have e : BlockShape.lps { (B.shc ns cv).withSort s0 with isProp := isp } = B.lps := BlE.lps0 h0 ns cv s0
  rw [e]; exact this

theorem Fd_sumCtor (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 117, 109, 95, 99, 116, 111, 114]) [a, b, c, d] = Nm.l_ind_sum_ctor C a b c d := by unfold Fd; rw [Nm.F_ind_sum_ctor hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_block_ctors`.** -/
theorem Kx.Phw.ctors {x : Kx V G g0 s} (h : x.Phw pl B ns F cv p cap es b) (Y : Gy G) {iw : W} {isp : Bool} (hisp : iw = 0 ↔ isp = false) {s0 : Level} (hs : x.Lv (s.mem 292057776224) s0) :
    wp (Nm.l_ind_block_ctors C iw) (fun _ s' => ∃ y : Kx V G g0 s', x.Lw b CsZ NoW y ∧ y.Phw pl B ns F cv p cap es b ∧ (∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CvS G.env (B.ctv j).1.name B.lps (B.ctv j).1.type) ∧
      ∀ m, y.P m → x.P m ∧ ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk G.env m.M es B ns cv isp s0 i j) X s := by
  have hnt := h.ph.tab.ntl
  have hnc := h.ph.tab.ncl
  have hbd := h.ph.bd
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hlw : s.mem 292057776216 = 0 ↔ B.elim.isSome = false := by
    rw [h.ph.elm.lg]; cases B.elim.isSome <;> decide
  have sc : ∀ {s2 : St σ} {y : Kx V G g0 s2}, x.Lw b CsZ NoW y → y.Lv (s2.mem 292057776224) s0 := fun {s2 y} hl => by
    rw [hl.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (fun q => by revert q; unfold CsZ QsW; decide)]; exact hl.lt.le.lv hs
  dsimp only [Nm.l_ind_block_ctors, Nm.s_ind_block_ctors]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.nt)) (wp_ev (dm _ _ (by decide)) (wp_retS (wp_seqS ?_)))
  refine wp_count (a := 1) (b := 2) (n := B.tys.length) (by omega) (fun i vs s2 => i ≤ B.tys.length ∧ ∃ y : Kx V G g0 s2, vs = [s.mem 292057776216, nw i, nw B.tys.length, iw] ∧ x.Lw b CsZ NoW y ∧ y.Phw pl B ns F cv p cap es b ∧
      (∀ i', i' < i → ∀ j ∈ B.grp i', CvS G.env (B.ctv j).1.name B.lps (B.ctv j).1.type) ∧ ∀ m, y.P m → x.P m ∧ ∀ i', i' < i → ∀ j ∈ B.grp i', CtOk G.env m.M es B ns cv isp s0 i' j)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, x, rfl, .refl _, h, fun _ q => absurd q (Nat.not_lt_zero _), fun m hm => ⟨hm, fun _ q => absurd q (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s2 hi ⟨-, y, rfl, y1, y2, y3, y4⟩
    have eg := B.grp_eq hi
    have hgl : (B.grp i).length ≤ 65536 := by
      have : (B.grp i).length ≤ (List.range B.cts.length).length := List.length_filter_le _ _
      rw [List.length_range] at this; omega
    have hgo : gpo B.gm B.cts.length i + (B.grp i).length ≤ B.cts.length := by
      rw [eg]; exact Nat.le_trans (gpo_mono (Nat.lt_succ_self i)) gpo_le
    refine wp_ev (y2.ph.of i hi) (wp_ev (y2.ph.ln i hi) (wp_popS (wp_seqS ?_)))
    dsimp only
    rw [← eg]
    have yd : y.Lw b CsZ NoW y.dec := ((y.le_dec (k := y.top)).ltN.lw (Nat.le_refl _)).mono (Z := NoW) (S := NoW) (fun _ q => q.elim) fun _ q => q
    refine wp_count (a := 0) (b := 1) (n := (B.grp i).length) (by omega) (fun k vs s3 => k ≤ (B.grp i).length ∧ ∃ z : Kx V G g0 s3, vs = [nw k, nw (B.grp i).length, 292326211584 + nw (pl + gpo B.gm B.cts.length i) <<< (2 : Nat), s.mem 292057776216, nw i, nw B.tys.length, iw] ∧
        x.Lw b CsZ NoW z ∧ z.Phw pl B ns F cv p cap es b ∧ (∀ a (ha : a < (B.grp i).length), a < k → CvS G.env (B.ctv (B.grp i)[a]).1.name B.lps (B.ctv (B.grp i)[a]).1.type) ∧
        ∀ m, z.P m → y.P m ∧ ∀ a (ha : a < (B.grp i).length), a < k → CtOk G.env m.M es B ns cv isp s0 i (B.grp i)[a])
      (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
      ⟨Nat.zero_le _, y.dec, rfl, y1.trans yd, y2.no y.le_dec, fun _ _ q => absurd q (Nat.not_lt_zero _), fun m hm => ⟨yd.lt.p m hm, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩⟩
    · rintro k vs s3 hk ⟨-, z, rfl, z1, z2, z3, z4⟩
      have hj := z2.ph.pg i hi k (by rw [← eg]; exact hk)
      have hjc : (B.grp i)[k] < B.cts.length := by
        have := (List.mem_filter.1 (List.getElem_mem hk)).1
        exact List.mem_range.1 this
      have egk : (gpu B.gm B.cts.length i)[k]'(by rw [← eg]; exact hk) = (B.grp i)[k] := by congr 1; exact eg.symm
      rw [egk] at hj
      have zd : z.Lw b CsZ NoW z.dec.dec := (((z.le_dec (k := z.top) (Z := NoW)).trans z.dec.le_dec (Nat.le_refl _)).ltN.lw (Nat.le_refl _)).mono (Z := NoW) (S := NoW) (fun _ q => q.elim) fun _ q => q
      have hz := z2.no (y := z.dec.dec) (z.le_dec.trans z.dec.le_dec (Nat.le_refl _))
      show wp (PM.ev (fun s => ld32 C s.mem (plP (pl + gpo B.gm B.cts.length i) + nw k <<< (2 : Nat))) _) _ _ _
      rw [pl_add (by omega)]
      refine wp_ev hj (wp_seqS ?_)
      show wp (PM.call (Fd C Nm.prog _ [nw i, nw (B.grp i)[k], iw, s.mem 292057776216]) _ _) _ _ _
      rw [Fd_sumCtor G.hctx]
      refine wp_call ((hz.ctor Y hi hjc hisp hlw (sc (z1.trans zd))).imp (fun _ s4 ⟨u, u1, u2, _, u3, u4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
      show wp _ _ _ _
      refine wp_pure ⟨hk, u, ?_, (z1.trans zd).trans u1, u2, fun a ha q => ?_, fun m hm => ?_⟩
      · show [nw k + 1, _, _, _, _, _, _] = _; rw [e1]
      · by_cases c : a = k
        · subst c; exact u3
        · exact z3 a ha (by omega)
      · obtain ⟨m1, m2⟩ := u4 m hm
        obtain ⟨m3, m4⟩ := z4 m (zd.lt.p m m1)
        refine ⟨m3, fun a ha q => ?_⟩
        by_cases c : a = k
        · subst c; exact m2
        · exact m4 a ha (by omega)
    · rintro vs s3 ⟨-, z, rfl, z1, z2, z3, z4⟩
      show wp _ _ _ _
      refine wp_pure ⟨hi, z, ?_, z1, z2, fun i' q j hj => ?_, fun m hm => ?_⟩
      · show [_, nw i + 1, _, _] = _; rw [e1]
      · by_cases c : i' = i
        · subst c
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hj
          exact z3 a ha ha
        · exact y3 i' (by omega) j hj
      · obtain ⟨m1, m2⟩ := z4 m hm
        obtain ⟨m3, m4⟩ := y4 m m1
        refine ⟨m3, fun i' q j hj => ?_⟩
        by_cases c : i' = i
        · subst c
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hj
          exact m2 a ha ha
        · exact m4 i' (by omega) j hj
  · rintro vs s2 ⟨-, y, rfl, y1, y2, y3, y4⟩
    exact wp_pure ⟨y, y1, y2, y3, y4⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phw.ctors
#print axioms ConPanqueque.Lift.Front.BlE.ctorsRun
