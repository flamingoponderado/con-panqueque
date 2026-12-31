import ConPanqueque.Lift.Trial.BkKz

/-!
# Trial: `ind_no_rules`, `ind_stream_k`

**`Kx.noRules`** is `BlockShape.noRules`.  **`Kx.streamK`**: a run of `ind_stream_k` gives what `streamKCheck` asks of every recursor.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_no_rules (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 110, 111, 95, 114, 117, 108, 101, 115]) [] = Nm.l_ind_no_rules C := by unfold Fd; rw [Nm.F_ind_no_rules hctx]; rfl

/-- The bit `1` of a word. -/
theorem shr1_lsb (w : W) : (w >>> (1 : Nat)) &&& 1 = if w.getLsbD 1 = true then 1 else 0 := by
  have h := and1_lsb (w >>> (1 : Nat))
  have e : (w >>> (1 : Nat)).getLsbD 0 = w.getLsbD 1 := by rw [BitVec.getLsbD_ushiftRight]
  rw [e] at h
  cases c : w.getLsbD 1 with
  | false => rw [h.2 c]; rfl
  | true =>
    rw [ite_eq_left rfl]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and]
    cases i with
    | zero => rw [e, c]; rfl
    | succ i =>
      have : (1 : W).getLsbD (i + 1) = false := by
        show (1#64).getLsbD (i + 1) = false
        rw [BitVec.getLsbD_one]; simp
      rw [this, Bool.and_false]

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level}

/-- **`ind_no_rules`** is `noRules`. -/
theorem Kx.noRules (x : Kx V G g0 s) (h0 : 0 < B.tys.length) (hT : x.Tab pl B) (he : x.Elm B) (ns : List Nat) (cv : List Expr) (s0 : Level) :
    wp (Nm.l_ind_no_rules C) (x.Rd fun w => w = if ((B.shc ns cv).withSort s0).noRules = true then 1 else 0) X s := by
  obtain ⟨hb, hb1, hb2, hb3⟩ := hT.hf
  have hl := he.lg
  have e : ((B.shc ns cv).withSort s0).noRules = (hb && !B.elim.isSome) := by
    show ((blockFlagsOf B.block).isSome && !B.elim.isSome) = _
    cases hb with
    | true => rw [BlE.flags_some (hb2 rfl)]; rfl
    | false => rw [BlE.flags_none h0 (hb3 rfl)]; rfl
  rw [e]
  dsimp only [Nm.l_ind_no_rules, Nm.s_ind_no_rules]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hb1)) (wp_retS (wp_seqS ?_))
  cases hb with
  | false =>
    refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
    exact wp_pure (X := X) ⟨rfl, rfl, rfl⟩
  | true =>
    refine wp_ite (fun q => absurd q (by decide)) fun _ => ?_
    refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hl)) ?_
    cases B.elim.isSome with
    | true =>
      refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ?_
      exact wp_pure (X := X) ⟨rfl, rfl, rfl⟩
    | false =>
      refine wp_ite (fun _ => wp_pure (X := X) ?_) fun q => absurd rfl q
      exact ⟨rfl, rfl, rfl⟩

variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level} {cls : List Nat}

/-- The words of a class's row that the stream functions read. -/
theorem Kx.GnS.wds {x : Kx V G g0 s} (h : x.GnS Ms js ty nP el) {c : Nat} (hc : c < Ms.length) : ld64 C s.mem (msA (s.mem 292057776472) c + 32) = some (s.mem (msA (s.mem 292057776472) c + 32)) ∧ ld64 C s.mem (msA (s.mem 292057776472) c + 8) = some (s.mem (msA (s.mem 292057776472) c + 8)) := by
  obtain ⟨hi, n, hM⟩ := h.ms
  have := (hM.wd (.refl (k := x.top) (Z := NoW) x) (Nat.le_refl _) hc).2
  exact ⟨(this 32 (by decide) (by decide)).2, (this 8 (by decide) (by decide)).2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_stream_k`.** -/
theorem Kx.streamK (x : Kx V G g0 s) (hP : x.Phb pl B ns) (hS : x.GnS Ms js ty nP el) (hW : x.Wa (s.mem 292057776480) cls.length fun i => nw (cls.getD i 0)) (hcl : cls.length = B.rcs.length) (hc : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length)
    (hmb : ∀ M ∈ Ms, ∀ t, M.member = some t → t < 2 ^ 31) (hp : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) (cv : List Expr) :
    wp (Nm.l_ind_stream_k C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ y.top = x.top ∧ s'.mem = s.mem ∧ ∀ r, r < B.rcs.length → (((B.shc ns cv).withSort s0).noRules = true → (B.rcD r).rules = []) ∧ (B.rcD r).k = recKExpected ((B.shc ns cv).withSort s0) (Ms.getD (cls.getD r 0) default)) X s := by
  have hT := hP.tab
  have hnr := hT.nrl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  generalize hsh : (B.shc ns cv).withSort s0 = P at *
  dsimp only [Nm.l_ind_stream_k, Nm.s_ind_stream_k]
  refine wp_ev (a := nw B.rcs.length) ((x.dm _ _ (by decide)).trans (congrArg some hT.nr)) (wp_retS ?_)
  have xd := x.le_dec (k := x.top) (Z := NoW)
  have hPd := hP.no xd
  refine x.callR (x.dec.noRules hP.nt0 hPd.tab hPd.elm ns cv s0) fun nru s1 y y1 y2 y3 y4 => ?_
  have hPy := hP.no (y1 x.top NoW)
  refine wp_ev (a := s.mem 292057776480) ((y.dm _ _ (by decide)).trans (by rw [y3])) (wp_popS ?_)
  refine y.callR (f := Nm.l_ind_flags_at C 0) ((hPy.no (y.le_dec (k := y.top) (Z := NoW))).flagsAt (i := 0) hP.nt0 (by show s1.mem _ = _; rw [y3]; exact hp) (cv := cv)) fun fw s2 z z1 z2 z3 z4 => ?_
  rw [hsh] at y4 z4
  have hfk : (fw >>> (1 : Nat)) &&& 1 = if (P.flagsAt 0).isK = true then 1 else 0 := by rw [shr1_lsb, z4.1.2]
  rw [hfk]
  have xz : x.Le x.top NoW z := (y1 _ _).trans (z1 y.top NoW) (Nat.le_of_eq y2.symm)
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 4) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, if (P.flagsAt 0).isK = true then 1 else 0, s.mem 292057776480, nru, nw B.rcs.length] ∧ ∃ u : Kx V G g0 s5, (x.Le x.top NoW u ∧ u.top = x.top ∧ s5.mem = s.mem) ∧
      ∀ r, r < i → (P.noRules = true → (B.rcD r).rules = []) ∧ (B.rcD r).k = recKExpected P (Ms.getD (cls.getD r 0) default))
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, z, ⟨xz, z2.trans y2, z3.trans y3⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, u, ⟨u1, u2, u3⟩, u4⟩
    have eR : B.rcD i = B.rcs[i] := BlE.rcD_eq hi
    have hcc := hc i hi
    have eM : Ms.getD (cls.getD i 0) default = Ms[cls.getD i 0] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcc]; rfl
    obtain ⟨r0, -, r1, -, -⟩ := (hT.rc i hi).ru
    have hRk := (hT.rc i hi).k
    have hrl : B.rcs[i].rules.length < 2 ^ 32 := by obtain ⟨_, _, _, h, _⟩ := (hT.rc i hi).ru; omega
    -- the rules
    refine wp_seqS (wp.imp (Q := fun r s' => r = .norm [nw i, if (P.flagsAt 0).isK = true then 1 else 0, s.mem 292057776480, nru, nw B.rcs.length] ∧ s' = s5.dec ∧ (P.noRules = true → (B.rcD i).rules = [])) ?_ (fun r s6 ⟨e1, e2, h1⟩ => ?_) fun _ _ _ q => q)
    · by_cases hn : P.noRules = true
      · rw [ite_eq_left hn] at y4
        subst y4
        refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
        refine wp_ev (a := nw B.rcs[i].rules.length) (by show ld32 C s5.mem _ = _; rw [u3]; exact r1) ?_
        refine wp_ite (fun q => wp_pure ⟨rfl, rfl, fun _ => ?_⟩) fun _ => wp_throw (G.hE _ _)
        rw [eR]; exact List.length_eq_zero_iff.1 ((nwZ (by omega)).1 q)
      · rw [ite_eq_right hn] at y4
        subst y4
        exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun q => absurd q hn⟩) fun q => absurd rfl q
    subst e1 e2
    -- the class
    obtain ⟨H, rM, -, -⟩ := hS.row hcc
    obtain ⟨w32, -⟩ := hS.wds hcc
    have um : s5.dec.mem = s.mem := u3
    refine wp_ev (a := nw (cls.getD i 0)) (by rw [um]; exact hW.rd _ (by omega)) (wp_ev (a := s.mem 292057776472) ((dm _ _ (by decide)).trans (by rw [um])) (wp_ev (a := posW Ms[cls.getD i 0].member) (by rw [um]; exact rM.mb) (wp_popS (wp_seqS ?_))))
    -- the expected flag
    refine wp.imp (Q := fun r s' => r = .norm [if recKExpected P Ms[cls.getD i 0] = true then 1 else 0, nw (cls.getD i 0), nw i, if (P.flagsAt 0).isK = true then 1 else 0, s.mem 292057776480, nru, nw B.rcs.length] ∧ s' = s5.dec) ?_ (fun r s6 ⟨e1, e2⟩ => ?_) fun _ _ _ q => q
    · have hmm := hmb _ (List.getElem_mem hcc)
      have hnc := rM.nc.2
      have r40 := rM.nc.1
      have rD := rM.cd.2
      cases hm : Ms[cls.getD i 0].member with
      | none =>
        have : recKExpected P Ms[cls.getD i 0] = false := by unfold recKExpected; rw [hm]
        rw [this]
        exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q
      | some t =>
        refine wp_ite (fun q => absurd q (posW_ne0 (hmm t hm))) fun _ => ?_
        refine wp_ev (a := s.mem 292057776472) ((dm _ _ (by decide)).trans (by rw [um])) (wp_ev (a := nw Ms[cls.getD i 0].ctors.length) (by rw [um]; exact r40) ?_)
        cases hcs : Ms[cls.getD i 0].ctors with
        | nil =>
          have : recKExpected P Ms[cls.getD i 0] = false := by unfold recKExpected; rw [hm, hcs]
          rw [this]
          exact wp_ite (fun q => absurd (show nw 0 = 1 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩
        | cons c cs =>
          cases cs with
          | cons c' cs' =>
            have : recKExpected P Ms[cls.getD i 0] = false := by unfold recKExpected; rw [hm, hcs]
            rw [this]
            rw [hcs] at hnc
            refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
            have q : nw (c :: c' :: cs').length = nw 1 := q
            have := nw_inj (by simp only [List.length_cons] at hnc ⊢; omega) (by omega) q
            simp at this
          | nil =>
            have eK : recKExpected P Ms[cls.getD i 0] = ((P.flagsAt 0).isK && c.2 == 0) := by unfold recKExpected; rw [hm, hcs]
            rw [eK]
            refine wp_ite (fun _ => ?_) fun q => absurd rfl q
            cases (P.flagsAt 0).isK with
            | false => exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q
            | true =>
              refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
              obtain ⟨_, _, _, -, -, -, -, d1, d2, -⟩ := rD 0 c (by rw [hcs]; rfl)
              refine wp_ev (a := s.mem 292057776472) ((dm _ _ (by decide)).trans (by rw [um])) (wp_ev (a := s.mem (msA (s.mem 292057776472) (cls.getD i 0) + 32)) (by rw [um]; exact w32) (wp_ev (a := nw c.2) (by rw [um]; rw [show ∀ p : W, p + nw 0 <<< (4 : Nat) = p from fun p => BitVec.add_zero p] at d1; exact d1) ?_))
              refine wp_ite (fun q => ?_) fun q => ?_
              · have : c.2 = 0 := (nwZ (by omega)).1 q
                rw [this]; exact wp_pure ⟨rfl, rfl⟩
              · have : (c.2 == 0) = false := beq_eq_false_iff_ne.2 fun h => q (by rw [h]; rfl)
                rw [this]; exact wp_pure ⟨rfl, rfl⟩
    subst e1 e2
    obtain ⟨w, w1, w2⟩ := hRk
    refine wp_ev (a := w) (by rw [um]; exact w1) (wp_popS (wp_seqS ?_))
    refine wp.imp (Q := fun r s' => r = .norm [if B.rcs[i].k = true then 1 else 0, if recKExpected P Ms[cls.getD i 0] = true then 1 else 0, nw (cls.getD i 0), nw i, if (P.flagsAt 0).isK = true then 1 else 0, s.mem 292057776480, nru, nw B.rcs.length] ∧ s' = s5.dec) ?_ (fun r s6 ⟨e1, e2⟩ => ?_) fun _ _ _ q => q
    · rw [w2]
      cases B.rcs[i].k with
      | true => exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩
      | false => exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q
    subst e1 e2
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ?_
    have q : (if B.rcs[i].k = true then (1 : W) else 0) = if recKExpected P Ms[cls.getD i 0] = true then 1 else 0 := Classical.not_not.1 q
    refine ⟨hi, ?_, u.dec, ⟨u1.trans (u.le_dec (k := x.top)) (Nat.le_refl _), u2, u3⟩, fun r hr => ?_⟩
    · show [nw i + 1, _, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with c | rfl
      · exact u4 r c
      · refine ⟨h1, ?_⟩
        rw [eR, eM]
        revert q
        cases B.rcs[r].k <;> cases recKExpected P Ms[cls.getD r 0] <;> simp
  · rintro vs s5 ⟨-, rfl, u, ⟨u1, u2, u3⟩, u4⟩
    exact wp_pure (X := X) ⟨u, u1, u2, u3, u4⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.noRules
#print axioms ConPanqueque.Lift.Front.Kx.streamK
