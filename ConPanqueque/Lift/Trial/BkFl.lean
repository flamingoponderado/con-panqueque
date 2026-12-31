import ConPanqueque.Lift.Trial.BkIr

/-!
# Trial: the feature flags of a member

**`Kx.Phb.flagsAt`**: `ind_flags_at` is `BlockShape.flagsAt`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The bits of a word are the flags. -/
def FlW (w : W) (f : IndFlags) : Prop := (w.getLsbD 0 = f.isImpredicative ∧ w.getLsbD 1 = f.isK) ∧ (w.getLsbD 2 = f.hasProjections ∧ w.getLsbD 3 = f.hasEta) ∧ w.getLsbD 4 = f.hasLargeElim

theorem FlW.and31 {w : W} {f : IndFlags} (h : FlW w f) : FlW (w &&& 31) f := by
  unfold FlW at h ⊢
  simp only [BitVec.getLsbD_and]
  rw [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact Bool.and_true _

theorem flagRecs_ty (l : List TyE) {r : List ConstantInfo} (h : blockFlagRecs r = []) : blockFlagRecs (l.map (·.ci) ++ r) = l.map (·.fl) := by
  induction l with
  | nil => exact h
  | cons t l ih => rw [List.map_cons, List.map_cons, ← ih]; rfl

theorem BlE.flagRecs (B : BlE) : blockFlagRecs B.block = B.tys.map (·.fl) := by
  unfold BlE.block
  rw [List.append_assoc]
  refine flagRecs_ty _ ?_
  cases B.cts with
  | cons c l => rfl
  | nil => cases B.rcs with | nil => rfl | cons c l => rfl

theorem BlE.flags_some {B : BlE} (h : ∀ t ∈ B.tys, t.fl.isSome = true) : blockFlagsOf B.block = some (B.tys.map fun t => t.fl.getD default) := by
  unfold blockFlagsOf
  rw [BlE.flagRecs]
  generalize B.tys = l at h
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h t List.mem_cons_self)
    rw [List.map_cons, List.mapM_cons, ih fun t' ht => h t' (List.mem_cons_of_mem _ ht), hf]
    simp [hf]

theorem BlE.flags_none {B : BlE} (h0 : 0 < B.tys.length) (h : ∀ t ∈ B.tys, t.fl = none) : blockFlagsOf B.block = none := by
  unfold blockFlagsOf
  rw [BlE.flagRecs]
  cases hl : B.tys with
  | nil => rw [hl] at h0; exact absurd h0 (Nat.lt_irrefl _)
  | cons t l =>
    rw [List.map_cons, List.mapM_cons, h t (by rw [hl]; exact List.mem_cons_self)]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

theorem Kx.Phs.phb {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) : x.Phb pl B ns :=
  { tab := h.tab, nt0 := h.nt0, eT := h.eT, eC := h.eC, eN := h.eN, nb := h.nb, lps := h.lps, tg := h.tg, ix := h.ix, il := h.il
    mb := h.mb, of := h.of, ln := h.ln, pg := h.pg, al := h.al, na := h.na, bd := h.bd, elm := h.elm, s0 := h.s0, wc := h.wc }

/-- The word of the derived flags. -/
def dfl (isp k sl lg : Bool) : W := ((if isp then if k then 3 else 1 else 0) ||| (if sl then 12 else 0)) ||| (if lg then 16 else 0)

theorem dfl_ok {isp k sl lg : Bool} (h : k = true → isp = true) : FlW (dfl isp k sl lg) ⟨isp, k, sl, sl, lg⟩ := by
  cases isp <;> cases k <;> cases sl <;> cases lg <;> first | exact absurd (h rfl) (by decide) | (unfold FlW; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_flags_at`** is `flagsAt`. -/
theorem Kx.Phb.flagsAt {x : Kx V G g0 s} (h : x.Phb pl B ns) {i : Nat} (hi : i < B.tys.length) {s0 : Level} (hp : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) :
    wp (Nm.l_ind_flags_at C (nw i)) (x.Rd fun w => FlW w (((B.shc ns cv).withSort s0).flagsAt i)) X s := by
  have hnt := h.tab.ntl
  have hnc := h.tab.ncl
  have hbd := h.bd
  have hil := h.il i hi
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨hb, hb1, hb2, hb3⟩ := h.tab.hf
  dsimp only [Nm.l_ind_flags_at, Nm.s_ind_flags_at]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hb1)) ?_
  cases hb with
  | true =>
    refine wp_ite (fun q => absurd q (by decide)) fun _ => ?_
    obtain ⟨w, w1, w2⟩ := (h.tab.ty i hi).fl
    refine wp_ev w1 (wp_pure ⟨?_, rfl, .refl _⟩)
    have e : ((B.shc ns cv).withSort s0).flagsAt i = B.tys[i].fl.getD default := by
      unfold BlockShape.flagsAt
      rw [show ((B.shc ns cv).withSort s0).flags = blockFlagsOf B.block from rfl, BlE.flags_some (hb2 rfl)]
      show (List.map _ _).getD i default = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hb2 rfl _ (List.getElem_mem hi))
    rw [e, hf]
    exact FlW.and31 (w2 f hf)
  | false =>
    refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    have hgl : (gpu B.gm B.cts.length i).length ≤ 65536 := by
      have : (gpu B.gm B.cts.length i).length ≤ (List.range B.cts.length).length := List.length_filter_le _ _
      rw [List.length_range] at this; omega
    have hgo : gpo B.gm B.cts.length i + (gpu B.gm B.cts.length i).length ≤ B.cts.length := Nat.le_trans (gpo_mono (Nat.lt_succ_self i)) gpo_le
    -- the reference
    let isp := Level.isEquiv s0 .zero
    let sl := (gpu B.gm B.cts.length i).length == 1 && ns.getD i 0 == 0
    let k := B.tys.length == 1 && isp && (match (gpu B.gm B.cts.length i).map B.ctv with | [c] => c.2 == 0 | _ => false)
    have e : ((B.shc ns cv).withSort s0).flagsAt i = ⟨isp, k, sl, sl, B.elim.isSome⟩ := by
      unfold BlockShape.flagsAt
      rw [show ((B.shc ns cv).withSort s0).flags = blockFlagsOf B.block from rfl, BlE.flags_none h.nt0 (hb3 rfl)]
      show BlockShape.derivedFlags _ i = _
      unfold BlockShape.derivedFlags
      have em : ((B.shc ns cv).withSort s0).members.getD i default = B.mbr ns i (cvZ cv i) := by
        show (List.map _ (List.range _)).getD i default = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
      have eg : (B.mbr ns i (cvZ cv i)).ctors = (gpu B.gm B.cts.length i).map B.ctv := by rw [← BlE.grp_eq hi]; rfl
      have el : ((B.shc ns cv).withSort s0).members.length = B.tys.length := by show (List.map _ (List.range _)).length = _; simp
      rw [em, el]
      dsimp only
      rw [eg, List.length_map]
      rfl
    rw [e]
    refine wp_ev (h.ln i hi) (wp_retS (wp_seqS ?_))
    refine (?_ : wp _ (fun r s1 => r = .norm [if sl then 1 else 0, nw (gpu B.gm B.cts.length i).length, 0, nw i] ∧ s1 = s) X s).imp ?_ fun _ _ _ q => q
    · refine wp_ite (fun q => wp_ev (h.ix i hi) (wp_ite (fun q2 => wp_pure ⟨?_, rfl⟩) fun q2 => wp_pure ⟨?_, rfl⟩)) fun q => wp_pure ⟨?_, rfl⟩
      · have a1 : (gpu B.gm B.cts.length i).length = 1 := nw_inj (a := _) (b := 1) (by omega) (by decide) q
        have a2 : ns.getD i 0 = 0 := (nwZ (by omega)).1 q2
        have : sl = true := by show ((gpu B.gm B.cts.length i).length == 1 && ns.getD i 0 == 0) = true; rw [a1, a2]; rfl
        rw [this]; rfl
      · have a2 : ns.getD i 0 ≠ 0 := fun e => q2 ((nwZ (by omega)).2 e)
        have : sl = false := by show ((gpu B.gm B.cts.length i).length == 1 && ns.getD i 0 == 0) = false; rw [beq_eq_false_iff_ne.2 a2, Bool.and_false]
        rw [this]; rfl
      · have a1 : (gpu B.gm B.cts.length i).length ≠ 1 := fun e => q (by show nw (gpu B.gm B.cts.length i).length = 1; rw [e]; rfl)
        have : sl = false := by show ((gpu B.gm B.cts.length i).length == 1 && ns.getD i 0 == 0) = false; rw [beq_eq_false_iff_ne.2 a1, Bool.false_and]
        rw [this]; rfl
    rintro _ s1 ⟨rfl, rfl⟩
    show wp (PM.ev _ _) _ _ _
    refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hp)) (wp_seqS ?_)
    refine (?_ : wp _ (fun r s2 => r = .norm [if sl then 1 else 0, nw (gpu B.gm B.cts.length i).length, if isp then if k then 3 else 1 else 0, nw i] ∧ s2 = s1) X s1).imp ?_ fun _ _ _ q => q
    · by_cases hisp : Level.isEquiv s0 .zero = true
      · have ei : isp = true := hisp
        rw [ite_eq_left hisp, ei]
        refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ev ((dm _ _ (by decide)).trans (congrArg some h.tab.nt)) ?_
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨?_, rfl⟩
        · have a0 : B.tys.length = 1 := nw_inj (a := _) (b := 1) (by omega) (by decide) q
          refine wp_ite (fun q1 => ?_) fun q1 => wp_pure ⟨?_, rfl⟩
          · have a1 : (gpu B.gm B.cts.length i).length = 1 := nw_inj (a := _) (b := 1) (by omega) (by decide) q1
            have h0 : 0 < (gpu B.gm B.cts.length i).length := by omega
            have hr := h.pg i hi 0 h0
            obtain ⟨j, hj⟩ : ∃ j, gpu B.gm B.cts.length i = [j] := List.length_eq_one_iff.1 a1
            have hjc : j < B.cts.length := List.mem_range.1 (List.mem_filter.1 (show j ∈ gpu B.gm B.cts.length i by rw [hj]; exact List.mem_singleton.2 rfl)).1
            have ej : (gpu B.gm B.cts.length i)[0] = j := by simp [hj]
            rw [ej, Nat.add_zero] at hr
            obtain ⟨n1, n2⟩ := (h.tab.ct j hjc).nf
            have en : (B.ctv j).2 = B.cts[j].nf := by show (B.cts.getD j default).nf = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc]; rfl
            have ek : k = (B.cts[j].nf == 0) := by
              show (B.tys.length == 1 && isp && (match (gpu B.gm B.cts.length i).map B.ctv with | [c] => c.2 == 0 | _ => false)) = _
              rw [a0, ei, hj, ← en]; rfl
            refine wp_ev (h.of i hi) (wp_ev hr (wp_ev n1 (wp_ite (fun q2 => wp_pure ⟨?_, rfl⟩) fun q2 => wp_pure ⟨?_, rfl⟩)))
            · rw [ek, (nwZ (by omega)).1 q2]; show SR.norm [_, _, (1 : W) ||| 2, _] = SR.norm [_, _, (3 : W), _]; rw [show (1 : W) ||| 2 = 3 by decide]
            · rw [ek, beq_eq_false_iff_ne.2 fun e => q2 ((nwZ (by omega)).2 e)]; rfl
          · have ek : k = false := by
              have a1 : (gpu B.gm B.cts.length i).length ≠ 1 := fun e => q1 (by show nw (gpu B.gm B.cts.length i).length = 1; rw [e]; rfl)
              show (B.tys.length == 1 && isp && (match (gpu B.gm B.cts.length i).map B.ctv with | [c] => c.2 == 0 | _ => false)) = _
              match hl : gpu B.gm B.cts.length i with
              | [] => simp
              | [_] => exact absurd (by rw [hl]; rfl) a1
              | _ :: _ :: _ => simp
            rw [ek]; rfl
        · have ek : k = false := by
            show (B.tys.length == 1 && isp && _) = _
            rw [beq_eq_false_iff_ne.2 fun e => q (by rw [e]; rfl)]; rfl
          rw [ek]; rfl
      · have ei : isp = false := by show Level.isEquiv s0 .zero = false; simpa using hisp
        rw [ite_eq_right hisp, ei]
        exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q
    rintro _ s2 ⟨rfl, rfl⟩
    refine wp_seqS ?_
    refine (?_ : wp _ (fun r s3 => r = .norm [if sl then 1 else 0, nw (gpu B.gm B.cts.length i).length, (if isp then if k then 3 else 1 else 0) ||| (if sl then 12 else 0), nw i] ∧ s3 = s2) X s2).imp ?_ fun _ _ _ q => q
    · cases sl with
      | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩
      | false =>
        refine wp_ite (fun _ => wp_pure ⟨?_, rfl⟩) fun q => absurd rfl q
        show _ = SR.norm [_, _, _ ||| (0 : W), _]
        rw [show ∀ a : W, a ||| 0 = a from fun a => BitVec.or_zero]
    rintro _ s3 ⟨rfl, rfl⟩
    refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.elm.lg)) (wp_seqS ?_)
    have hk : k = true → isp = true := fun q => by
      have q : (B.tys.length == 1 && isp && _) = true := q
      rw [Bool.and_eq_true, Bool.and_eq_true] at q; exact q.1.2
    have fin := dfl_ok (isp := isp) (k := k) (sl := sl) (lg := B.elim.isSome) hk
    unfold dfl at fin
    cases hlg : B.elim.isSome with
    | true =>
      rw [hlg] at fin
      exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (wp_pure ⟨fin, rfl, .refl _⟩)
    | false =>
      rw [hlg] at fin
      refine wp_ite (fun _ => wp_pure (wp_pure ⟨?_, rfl, .refl _⟩)) fun q => absurd rfl q
      have fin : FlW (((if isp then if k then 3 else 1 else 0) ||| (if sl then 12 else 0)) ||| 0) _ := fin
      rw [show ∀ a : W, a ||| 0 = a from fun a => BitVec.or_zero] at fin; exact fin
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.flagsAt
