import ConPanqueque.Lift.Checker.ShDrop

/-!
# the entry: `sc_try`

**`sc_try_wp`**: an answer that is not 0 says that the first term is a type (for a theorem: a proposition) and that the second one has it.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- No variable is open, and the top of the scratch stack is `t`. -/
def R0 (t : Nat) (m : W → W) (g : Gs) : Prop := g.op = [] ∧ ssp m = t

theorem R0.cg {t : Nat} (ht : t % 8 = 0 ∧ 143881404416 ≤ t ∧ t ≤ 148176367616) : Cg (R0 t) [] t :=
  ⟨fun _ _ _ _ h1 h2 => ⟨h2.op.trans h1.1, (congrArg BitVec.toNat h2.top).trans h1.2⟩, fun _ _ h => ⟨h.1, fun _ _ c => nomatch c⟩, fun _ _ h => h.2, ht⟩

section
variable {σ : Type} {p : Pm} {φ : HolFfiState σ} {X : MlS → W → St σ → Prop}

/-- The cell with the amount of work that is left is no part of the invariant. -/
theorem Inv.fuel (hP : Fr p.P) (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) (v : W) : Inv p (upd1 m (nw 68720001048) v) g := by
  have ev : ∀ k, k < 2 ^ 64 → k ≠ 68720001048 → upd1 m (nw 68720001048) v (nw k) = m (nw k) := fun k hk h => upd1_ne _ _ (nw_ne hk (by decide) h)
  exact h.quiet hP hC fun k hk hn => ev k hk fun c => hn (by unfold Qt; omega)

/-- **The entry of the core.** -/
theorem sc_try_wp (K : Kx p φ X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hf : SameF φ s.ffi) (hD : ∀ n e, p.D0 n = some e → n < N1) (ht : s.mem (nw 68719477760) = nw 143881404416)
    {a b k : Nat} {T V : Expr} (ha : p.D0 a = some T) (hb : p.D0 b = some V) (hk : k < 2 ^ 64) :
    wp (Nm.l_sc_try p.C (nw a) (nw b) (nw k)) (fun w s' => SameF φ s'.ffi ∧ (∃ g', Inv p s'.mem g') ∧ (w ≠ 0 → ∃ l, Der p.env (.ty true T (.sort l)) ∧ (k = 3 → LZero l) ∧ Der p.env (.chk V T))) X s := by
  have hC := K.hY.dm
  show wp (Nm.s_sc_try p.C (nw a) (nw b) (nw k)).1 _ _ _
  dsimp only [Nm.s_sc_try]
  fds K.ctx
  -- the budget, whatever it is
  refine wp_ev (ld64_nw hC (k := 68719476736) (by decide) (by decide) (by decide)) (wp_retS (wp_seqS (wp_popS (wp_seqS ?_))))
  generalize s.mem (nw 68719476736) = ln
  suffices H : ∀ f v : W, wp (PM.pure (SR.norm [f, v, nw a, nw b, nw k])) _ X s from wp_ite (fun _ => H _ _) fun _ => H _ _
  intro f v
  refine wp_pure (wp_upd (st64_nw hC (k := 68720001048) _ (by decide) (by decide) (by decide)) (wp_pure ?_))
  have i1 : Inv p ({ s with mem := upd1 s.mem (nw 68720001048) f } : St σ).mem g := h.fuel K.hY.fr hC f
  have t1 : ({ s with mem := upd1 s.mem (nw 68720001048) f } : St σ).mem (nw 68719477760) = nw 143881404416 := (upd1_ne s.mem f (nw_ne (a := 68719477760) (b := 68720001048) (by decide) (by decide) (by decide))).trans ht
  have g1 : SameF φ ({ s with mem := upd1 s.mem (nw 68720001048) f } : St σ).ffi := hf
  show wp _ _ _ ({ s with mem := upd1 s.mem (nw 68720001048) f } : St σ)
  generalize ({ s with mem := upd1 s.mem (nw 68720001048) f } : St σ) = s1 at i1 t1 g1 ⊢
  clear ht h hf
  refine wp_ev (ld64_nw hC (k := 68720001120) (by decide) (by decide) (by decide)) (wp_seqS ?_)
  rw [i1.opn.len.1]
  -- the variables left open are closed
  refine wp_call ((sc_close_wp K.hY K.hS K.hφ (s := s1.dec) i1 g1 (Nat.le_refl _) (Nat.le_refl _)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨g2, A2, o2, -⟩
  rw [Nat.sub_self, List.take_zero] at o2
  have t2 : s2.mem (nw 68719477760) = nw 143881404416 := A2.r.top.trans t1
  have i2 := A2.inv
  have e2 := A2.ffi
  clear A2 i1 g1 t1
  -- the room for new terms, whatever it is
  refine wp_pure (wp_ev (ld64_nw hC (k := 68719476736) (by decide) (by decide) (by decide)) (wp_popS (wp_seqS (wp_popS (wp_seqS ?_)))))
  generalize ((8192 : W) + s2.mem (nw 68719476736) >>> (5 : Nat) + 0) >>> (2 : Nat) = rm
  have R1 : ∀ (x : List W) (s3 : St σ) (Q : SR → St σ → Prop), SameF φ s3.ffi → s3.mem (nw 68719477760) = nw 143881404416 → ∀ g3, Inv p s3.mem g3 → g3.op = [] → (∀ s4 : St σ, SameF φ s4.ffi → s4.mem (nw 68719477760) = nw 143881404416 → ∀ g4, Inv p s4.mem g4 → g4.op = [] → Q (.norm x) s4) →
      wp ((Nm.l_sk_reset p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw) Q X s3 ∧ wp ((Nm.l_sn_reset p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw) Q X s3 := fun x s3 Q f3 t3 g3 i3 o3 hQ => by
    constructor
    · refine wp_call ((sk_reset_wp K.hY (s := s3.dec) i3 (K.hφ.same f3) hD o3).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s4 ⟨q1, q2, g4, q3, q4, -⟩
      exact wp_pure (hQ s4 (f3.trans q1) (q2.trans t3) g4 q3 q4)
    · refine wp_call ((sn_reset_wp K.hY (s := s3.dec) i3 (K.hφ.same f3) hD o3).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s4 ⟨q1, q2, g4, q3, q4, -⟩
      exact wp_pure (hQ s4 (f3.trans q1) (q2.trans t3) g4 q3 q4)
  -- the main part, from any state with the invariant
  suffices main : ∀ s4 : St σ, SameF φ s4.ffi → s4.mem (nw 68719477760) = nw 143881404416 → ∀ g4, Inv p s4.mem g4 → g4.op = [] → _ from by
    refine wp_ite (fun _ => wp_pure (wp_ev (ld64_nw hC (k := 68720001144) (by decide) (by decide) (by decide)) ?_)) fun _ => wp_pure (wp_ev (ld64_nw hC (k := 68720001144) (by decide) (by decide) (by decide)) ?_)
    all_goals refine wp_ite (fun _ => (R1 _ s2 _ e2 t2 g2 i2 o2 fun s3 f3 t3 g3 i3 o3 => ?_).1) fun _ => wp_pure ?_
    all_goals refine wp_seqS (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ?_)))
    all_goals refine wp_ev (ld64_nw hC (k := 68720001080) (by decide) (by decide) (by decide)) ?_
    all_goals refine wp_ite (fun _ => ?_) fun _ => wp_pure ?_
    all_goals first
      | refine (R1 _ _ _ (by assumption) (by assumption) _ (by assumption) (by assumption) fun s4 q1 q2 g4 q3 q4 => ?_).2
        exact main s4 q1 q2 g4 q3 q4
      | exact main _ (by assumption) (by assumption) _ (by assumption) (by assumption)
  intro s4 f4 t4 g4 i4 o4
  have hG : Cg (R0 143881404416) [] 143881404416 := R0.cg (by decide)
  have A4 : At p (R0 143881404416) φ s4.clock s4 g4 := ⟨i4, ⟨o4, by unfold ssp; rw [t4]; rfl⟩, f4, Nat.le_refl _⟩
  have a4 := i4.perm a T ha
  have b4 := i4.perm b V hb
  have cl : ∀ n e, p.D0 n = some e → g4.D n = some e → NM.rng e = 0 → Sb [] e := fun n e h1 h2 h3 => ⟨h3, by
    have := hD n e h1
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar (by have q := mt (i4.rows.fv n e h2).2 (by omega); simpa using q)]; exact fun _ c => nomatch c⟩
  obtain ⟨wa, ra, ha'⟩ := i4.hw hC a4
  obtain ⟨wb, rb, hb'⟩ := i4.hw hC b4
  have big : ∀ {E : Expr} {n : Nat} {w : W}, Hw n E w → ¬ w >>> (16 : Nat) ≠ 0 → NM.rng E = 0 := fun q c => by
    have c := Classical.not_not.1 c
    rw [q.r] at c; exact (nw_iff (b := 0) (by have := NM.rng_le ‹Expr›; omega) (by decide)).1 c
  refine wp_ev ra (wp_ite (fun _ => wp_throw (K.hY.ex _ _ g4 i4 (K.hφ.same f4))) fun q1 => wp_ev rb (wp_ite (fun _ => wp_throw (K.hY.ex _ _ g4 i4 (K.hφ.same f4))) fun q2 => ?_))
  have sT := cl a T ha a4 (big ha' q1)
  have sV := cl b V hb b4 (big hb' q2)
  refine cSrt A4 (fun hc => (grp K _).sort _ _ _ hG s4.dec g4 a T true A4.dc a4 sT) fun l s5 g5 h5 u5 l5 d5 => wp_popS (wp_seqS ?_)
  have fin : (k = 3 → LZero (g5.A.lvl l)) → ∀ s6, At p (R0 143881404416) φ s4.clock s6 g5 → wp ((Nm.l_sc_chk p.C (nw b) (nw a)).call (fun w => PM.pure (SR.retv w)) PM.throw) (popQ List.tail (popQ List.tail (retQ fun w s' => SameF φ s'.ffi ∧ (∃ g', Inv p s'.mem g') ∧
      (w ≠ 0 → ∃ l, Der p.env (.ty true T (.sort l)) ∧ (k = 3 → LZero l) ∧ Der p.env (.chk V T))))) X s6 := fun hz s6 h6 =>
    cBo h6 (fun hc => (grp K _).chk _ _ _ hG s6.dec g5 b a V T h6.dc (u5.D _ _ b4) (u5.D _ _ a4) sV sT) fun w s7 g7 h7 _ d7 => wp_pure ⟨h7.ffi, ⟨g7, h7.inv⟩, fun q => ⟨_, d5, hz, d7 q⟩⟩
  refine wp_ite (fun _ => ?_) fun q => wp_pure (fin (fun c => absurd (by show nw k = 3; rw [c]; rfl) q) s5 h5)
  refine wp_callN h5.clk (fun _ => sc_lz_wp K.ctx K.hS s5.dec.clock s5.dec l h5.inv (Nat.le_refl _) l5) ?_
  rintro w s6 hc ⟨x1, x2, x3⟩
  have h6 : At p (R0 143881404416) φ s4.clock s6 g5 := ⟨by rw [x1]; exact h5.inv, by rw [x1]; exact h5.r, by rw [x2]; exact h5.ffi, hc⟩
  exact wp_ite (fun _ => wp_throw (K.hY.ex _ _ g5 h6.inv (K.hφ.same h6.ffi))) fun q => wp_pure (fin (fun _ => x3.1 q) s6 h6)
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_try_wp
