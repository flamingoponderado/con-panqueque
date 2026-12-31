import ConPanqueque.Lift.Trial.BkKy

/-!
# Trial: the constructors join the block's constants; the nested bit

**`Kx.pushCtors`**: `ind_push_ctors` appends the constructors, in the order of the members, to the query telescope.  **`Kx.nestBit`**: `ind_nested_bit` = `blockNestedBit`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The constructors as constants of the block, in the order of the members. -/
def coE (B : BlE) (n : Nat) : List QE := ((allcN B.gm B.cts.length B.tys.length).take n).map fun j => ⟨(B.ctv j).1.name, (B.ctv j).1.type, B.lps.map .param⟩

theorem coE_succ {B : BlE} {n j : Nat} (h : (allcN B.gm B.cts.length B.tys.length)[n]? = some j) : coE B (n + 1) = coE B n ++ [⟨(B.ctv j).1.name, (B.ctv j).1.type, B.lps.map .param⟩] := by
  unfold coE; rw [List.take_add_one, h, List.map_append]; rfl

theorem coE_len {B : BlE} {n : Nat} (h : n ≤ gpo B.gm B.cts.length B.tys.length) : (coE B n).length = n := by
  unfold coE; rw [List.length_map, List.length_take, allcN_len]; omega

theorem ctv_at {B : BlE} {j : Nat} (hj : j < B.cts.length) : (B.ctv j).1.name = B.cts[j].nm ∧ (B.ctv j).1.type = B.cts[j].ty := by
  unfold BlE.ctv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact ⟨rfl, rfl⟩

theorem PuZ.phk {q : W} (h : PuZ q) : ¬ PhK q := (GzZ.sep (q := q) (h.elim (fun h => .inr (.inr h)) fun h => .inl (.inr h))).1

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_push_ctors`.** -/
theorem Kx.pushCtors (x : Kx V G g0 s) (h : x.Phs pl B ns F cv p cap es) (hes : es.length < 2 ^ 27) :
    wp (Nm.l_ind_push_ctors C) (fun _ s' => ∃ (y : Kx V G g0 s') (F' : Name → Nat → W) (p' : W) (cap' : Nat), x.Le x.top PuZ y ∧ y.Phs pl B ns F' cv p' cap' (es ++ coE B (gpo B.gm B.cts.length B.tys.length)) ∧ (∀ n t, t ≠ 8 → F' n t = F n t) ∧
      ∀ j ∈ allcN B.gm B.cts.length B.tys.length, ∀ e ∈ es, e.nm ≠ (B.ctv j).1.name) X s := by
  have hnc := h.tab.ncl
  have hgn : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  have hbd := h.bd
  generalize hN : gpo B.gm B.cts.length B.tys.length = N at *
  have xd := x.le_dec (k := x.top) (Z := NoW)
  dsimp only [Nm.l_ind_push_ctors, Nm.s_ind_push_ctors]
  refine wp_ev (a := nw pl) ((x.dm _ _ (by decide)).trans (congrArg some h.al)) (wp_ev (a := nw N) ((x.dm _ _ (by decide)).trans (congrArg some (h.na.trans (by rw [hN])))) (wp_retS (wp_seqS ?_)))
  refine wp_call ((x.dec.qMore (h.tl.move xd h.tl.pl.2.2 fun _ q => q.elim) (n := N) (by omega)).imp (fun _ s1 ⟨y, p', y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have y3 : p'.toNat = x.top := y3
  have xy : x.Le x.top TlC y := xd.no.trans y1 (Nat.le_refl _)
  have nTI : ∀ q, TlC q → ¬ ImW q := fun q z k => by
    have := ownIm k
    rcases z with rfl | rfl <;> (revert this; decide)
  have hy : y.Phs pl B ns F cv p' (es.length + N) es := h.reI xy (fun q z => ⟨PuZ.phk (.inl z), (PuZ.far (.inl z)).1⟩) (xy.im h.im nTI) (fun _ => rfl) h.f8 y2
  refine show wp _ _ _ _ from wp_seqS ?_
  refine wp_count (a := 0) (b := 1) (n := N) (by omega) (fun i vs s5 => i ≤ N ∧ vs = [nw i, nw N, plP pl] ∧ ∃ (z : Kx V G g0 s5) (F' : Name → Nat → W), y.Le p'.toNat PuZ z ∧ z.Phs pl B ns F' cv p' (es.length + N) (es ++ coE B i) ∧ (∀ n t, t ≠ 8 → F' n t = F n t) ∧
      ∀ k j, k < i → (allcN B.gm B.cts.length B.tys.length)[k]? = some j → ∀ e ∈ es, e.nm ≠ (B.ctv j).1.name)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, rfl, y, F, .refl _, by unfold coE; simpa using hy, fun _ _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, z, F', z1, z2, z3, z4⟩
    obtain ⟨m, hm, k, hk, ek⟩ := gpo_split (f := B.gm) (n := B.cts.length) (m := B.tys.length) (a := i) (by omega)
    have hr := z2.pg m hm k hk
    have hat := allcN_at hk hm
    rw [← ek] at hat
    have hj : (gpu B.gm B.cts.length m)[k] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hk)).1
    generalize (gpu B.gm B.cts.length m)[k] = j at hr hj hat
    obtain ⟨c, c1, c2, -⟩ := (z2.tab.ct j hj).nm
    obtain ⟨t, t1, t2⟩ := (z2.tab.ct j hj).ty
    obtain ⟨e1, e2⟩ := ctv_at hj
    have hln : (es ++ coE B i).length = es.length + i := by rw [List.length_append, coE_len (by omega)]
    have hpp : y.top ≤ z.top := z1.top
    show wp (PM.ev (fun s => ld32 C s.mem (plP pl + nw i <<< (2 : Nat))) _) _ _ _
    rw [pl_add (by omega), show pl + i = pl + gpo B.gm B.cts.length m + k by omega]
    refine wp_ev (a := nw j) hr (wp_ev (a := c) c1 (wp_ev (a := t) t1 (wp_ev (a := s5.mem 292057776184) (z.dm _ _ (by decide)) (wp_popS (wp_seqS ?_)))))
    have zd : z.Le z.top NoW z.dec.dec := z.le_dec.trans z.dec.le_dec (Nat.le_refl _)
    refine wp_call ((z.dec.dec.qPush (e := ⟨(B.ctv j).1.name, (B.ctv j).1.type, B.lps.map .param⟩) (z2.tl.move zd z2.tl.pl.2.2 fun _ q => q.elim) (by rw [hln]; omega) (zd.im z2.im noImW) (by rw [e1]; exact zd.nm c2) (by rw [e2]; exact zd.den t2) (zd.lvs z2.lps.lsv)).imp
      (fun _ s7 ⟨b, b1, b2, b3, b4, _, b6⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have hnm : ∀ e ∈ es ++ coE B i, e.nm ≠ (B.ctv j).1.name := qC_new (by omega) ((z2.f8 _).symm.trans b6)
    have hpt : p'.toNat ≤ z.top := by have := z2.tl.pl; omega
    have zb : z.Le p'.toNat PuZ b := (zd.no.mono hpt fun _ q => q).trans b1 (Nat.le_refl _)
    have F1 : ∀ n t, t ≠ 8 → imSet F' (B.ctv j).1.name 8 (nw ((es ++ coE B i).length + 1)) n t = F' n t := fun n t ht => by unfold imSet; rw [ite_eq_right fun q => ht q.2]
    have F8 : ∀ n, imSet F' (B.ctv j).1.name 8 (nw ((es ++ coE B i).length + 1)) n 8 = posW ((qC (es ++ coE B (i + 1))).pos n) := fun n => by
      rw [coE_succ hat, ← List.append_assoc, qC_push hnm]
      unfold imSet
      by_cases e' : n = (B.ctv j).1.name
      · rw [ite_eq_left ⟨e', rfl⟩, ite_eq_left e']; rfl
      · rw [ite_eq_right fun q => e' q.1, ite_eq_right e']; exact z2.f8 n
    refine wp_pure ⟨hi, by show [nw i + 1, _, _] = _; rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl], b, _, z1.trans zb (Nat.le_refl _),
      z2.reI zb (fun q z => ⟨z.phk, z.far.1⟩) b4 (fun n => F1 n 1 (by decide)) F8 (by rw [coE_succ hat, ← List.append_assoc]; exact b3), fun n t ht => (F1 n t ht).trans (z3 n t ht), fun k' j' hk' hj' e he => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | rfl
    · exact z4 k' j' c hj' e he
    · obtain rfl : j = j' := Option.some.inj (hat.symm.trans hj')
      exact hnm e (List.mem_append_left _ he)
  · rintro vs s5 ⟨-, rfl, z, F', z1, z2, z3, z4⟩
    refine show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ?_
    refine ⟨z, F', p', _, (xy.mono (Nat.le_refl _) fun _ => .inl).trans z1 (by omega), z2, z3, fun j hj => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    exact z4 k _ (by rw [allcN_len] at hk; omega) (List.getElem?_eq_getElem hk)

/-! ### The nested bit -/

/-- The bit after `r` recursors. -/
def nsB (B : BlE) (fl : Bool) (r : Nat) : Bool := !fl || (List.range r).any fun i => !decide (B.tgt (B.rcD i) < B.tys.length)

theorem nsB_succ (B : BlE) (fl : Bool) (r : Nat) : nsB B fl (r + 1) = (nsB B fl r || !decide (B.tgt (B.rcD r) < B.tys.length)) := by
  unfold nsB; rw [List.range_succ, List.any_append, Bool.or_assoc]; simp

/-- **It is the reference's.** -/
theorem nsB_eq {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} (_h : cv.length = B.tys.length) (kinds : List (List (List NestFieldKind))) : blockNestedBit ((B.shc ns cv).withSort s0) kinds = nsB B (nestKindsFlat kinds) B.rcs.length := by
  have hk : ((B.shc ns cv).withSort s0).k = B.tys.length := by show ((List.range B.tys.length).map _).length = _; rw [List.length_map, List.length_range]
  have hr : ((B.shc ns cv).withSort s0).recs = B.rcs.map fun r => ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := rfl
  have he : B.rcs = (List.range B.rcs.length).map fun r => B.rcD r := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, BlE.rcD_eq h1]
  unfold blockNestedBit nsB
  rw [hk, hr, List.any_map]
  congr 1
  conv => lhs; rw [he, List.any_map]
  rfl

/-- The cell. -/
def NsC (q : W) : Prop := q = 292057776352

set_option maxRecDepth 20000 in
/-- **`ind_nested_bit`.** -/
theorem Kx.nestBit (x : Kx V G g0 s) (hT : x.Tab pl B) (hg : ColF C s.mem 292059873280 52 B.rcs.length B.tgW) {fl : Bool} (hf : s.mem 292057776416 = nfW fl) :
    wp (Nm.l_ind_nested_bit C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NsC y ∧ y.top = x.top ∧ (s'.mem 292057776352 = 0 ↔ nsB B fl B.rcs.length = false)) X s := by
  have hnt := hT.ntl
  have hnr := hT.nrl
  dsimp only [Nm.l_ind_nested_bit, Nm.s_ind_nested_bit]
  refine wp_ev (a := nw B.tys.length) ((x.dm _ _ (by decide)).trans (congrArg some hT.nt)) (wp_ev (a := nw B.rcs.length) ((x.dm _ _ (by decide)).trans (congrArg some hT.nr)) (wp_ev (a := nfW fl) ((x.dm _ _ (by decide)).trans (congrArg some hf)) (wp_retS (wp_seqS ?_))))
  refine wp_count (a := 0) (b := 2) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ ∃ z : Kx V G g0 s5, (x.Le x.top NoW z ∧ z.top = x.top ∧ s5.mem = s.mem) ∧ ∃ v : W, vs = [nw i, v, nw B.rcs.length, nw B.tys.length] ∧ (v = 0 ↔ nsB B fl i = false))
    (fun i vs s2 ⟨h, _, _, _, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, ⟨.refl _, rfl, rfl⟩, _, rfl, by unfold nsB nfW; cases fl <;> simp⟩
  · rintro i vs s5 hi ⟨-, z, ⟨z1, z2, z3⟩, v, rfl, hv⟩
    have zz : x.Le x.top NoW z.dec ∧ z.dec.top = x.top ∧ s5.dec.mem = s.mem := ⟨z1.trans (z.le_dec (k := x.top)) (Nat.le_refl _), z2, z3⟩
    have htl := B.tgt_le (B.rcD i)
    have e1 : nw i + 1 = nw (i + 1) := by rw [← nwA]; rfl
    refine wp_ev (a := nw (B.tgt (B.rcD i))) (by show ld32 C s5.mem _ = _; rw [z3]; exact hg i hi) (wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_))
    · have c : nw B.tys.length ≤ nw (B.tgt (B.rcD i)) := c
      have c' : ¬ B.tgt (B.rcD i) < B.tys.length := fun q => by
        rw [BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)] at c; omega
      refine wp_pure ⟨hi, z.dec, zz, 1, by show [nw i + 1, _, _, _] = _; rw [e1], ⟨fun q => absurd q (by decide), fun q => ?_⟩⟩
      rw [nsB_succ, decide_eq_false c'] at q; simp at q
    · have c : ¬ nw B.tys.length ≤ nw (B.tgt (B.rcD i)) := c
      have c' : B.tgt (B.rcD i) < B.tys.length := by
        rw [BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)] at c; omega
      refine wp_pure ⟨hi, z.dec, zz, v, by show [nw i + 1, _, _, _] = _; rw [e1], ?_⟩
      rw [nsB_succ, decide_eq_true c', hv]; simp
  · rintro vs s5 ⟨-, z, ⟨z1, z2, z3⟩, v, rfl, hv⟩
    obtain ⟨o, y, y1, y2⟩ := z.wcel (a := 292057776352) v (by decide) (by decide)
    refine wp_upd o (wp_pure (X := X) ?_)
    refine ⟨y, z1.no.trans (y1 x.top) (Nat.le_refl _), y2.trans z2, ?_⟩
    show (upd1 s5.mem 292057776352 v) 292057776352 = 0 ↔ _
    rw [upd1_self]; exact hv

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.pushCtors
#print axioms ConPanqueque.Lift.Front.Kx.nestBit
#print axioms ConPanqueque.Lift.Front.nsB_eq
