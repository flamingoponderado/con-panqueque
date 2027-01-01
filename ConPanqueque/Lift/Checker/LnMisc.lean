import ConPanqueque.Lift.Checker.LnInv
import ConPanqueque.Lift.Checker.LnLetn

/-!
# the other expression lines, after decoding

**`fe_misc_wp`**: `fe_misc` makes a node with `nd_mk`; at a node that was there already it sets `NF_OK` if the constant or the literal has become usable since.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN absNRow NodesOK CtOK kindOf Bnd typeLeaf2 nodeRow)

variable {σ : Type}

theorem Fd_ndmk {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [110, 100, 95, 109, 107]) [a0, a1, a2, a3] = Nm.l_nd_mk C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_nd_mk h]; rfl

/-- The counter of the hits, the flags of the literals, and `NF_OK` of the node `w`. -/
structure FgS (C : Ctx) (A : Atoms) (B : Nat) (env : Env) (s s' : St σ) : Prop where
  ffi : SameF s.ffi s'.ffi
  st : PStep s.mem s'.mem
  fr : FrS C s'.mem A B env
  prs : ∀ q, Prs q → q ≠ 68719483192 → s'.mem q = s.mem q
  out : ∀ q, ¬ Prs q → ¬ LitC q → ¬ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 32) → s'.mem q = s.mem q

section
variable {C : Ctx} {A : Atoms} {B : Nat} {env : Env} {s s1 s2 : St σ}

theorem FgS.refl (h : FrS C s.mem A B env) : FgS C A B env s s := ⟨.refl _, fun _ _ _ _ => .inl rfl, h, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem FgS.trans (h : FgS C A B env s s1) (k : FgS C A B env s1 s2) : FgS C A B env s s2 :=
  ⟨h.ffi.trans k.ffi, h.st.trans k.st, k.fr, fun q a b => (k.prs q a b).trans (h.prs q a b), fun q a b c => (k.out q a b c).trans (h.out q a b c)⟩

/-- A literal's need. -/
theorem lits_fg (hA : DomAll C) (hF : FrS C s.mem A B env) {X : MlS → W → St σ → Prop} (k : W) :
    wp (Nm.l_fe_lits C k) (fun w s' => FgS C A B env s s' ∧ (w ≠ 0 → litNeed env k = true)) X s :=
  (lits_wp hA hF.dep.kinds hF.dep.lits k).imp (fun _ s' ⟨a1, a2, a3, a4⟩ => by
    obtain ⟨b1, b2⟩ := hF.lits hA a2 a3
    refine ⟨⟨by rw [a1]; exact .refl _, b1.p, b2, fun q q1 _ => a2 q fun c => ?_, fun q _ q2 _ => a2 q q2⟩, a4⟩
    unfold Prs at q1
    rcases c with rfl | rfl | rfl <;> revert q1 <;> decide) fun _ _ _ x => x

/-- The flag of a node whose constants are there. -/
theorem flag_fg (hA : DomAll C) (hF : FrS C s.mem A B env) {N : W} {t : Expr} (hd : Den C s.mem A B N t) (ht : t.constsResolve env = true) :
    FgS C A B env s { s with mem := upd1 s.mem (w1A N) (s.mem (w1A N) ||| okB) } := by
  obtain ⟨h1, h2⟩ := hF.dep.set hA hd ht
  obtain ⟨_, _, _, _, r, -⟩ := hd.view
  have e := w1A_toNat r.hi
  have := r.lo; have := r.hi; have := r.al
  refine ⟨.refl _, h1.chk.p, hF.okStep hA h1 h2, fun q q1 _ => upd1_ne _ _ fun c => ?_, fun q _ _ q3 => upd1_ne _ _ fun c => q3 (by rw [c]; omega)⟩
  unfold Prs at q1; rw [c] at q1; omega

/-- The counter. -/
theorem hits_fg (hA : DomAll C) (hB : B ≤ 4026531840) (hF : FrS C s.mem A B env) (v : W) : FgS C A B env s { s with mem := upd1 s.mem 68719483192 v } := by
  have hp : Prs 68719483192 := by unfold Prs; decide
  have hs : ∀ q, ¬ Scr q → upd1 s.mem 68719483192 v q = s.mem q := fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; exact .inr (.inr (.inr hp)))
  exact ⟨.refl _, .scr hs, hF.scr hA hB hs, fun q _ c => upd1_ne _ _ c, fun q c _ _ => upd1_ne _ _ fun e => c (by rw [e]; exact hp)⟩

end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

set_option maxHeartbeats 3200000 in
/-- **`fe_misc`.** -/
theorem fe_misc_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {k : Nat} {a b1 c1 : W} {t : Expr} (hv : View fs.atoms (Den C s.mem fs.atoms B) (nw B) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (ha : a.toNat < 2 ^ 32) (hb : b1.toNat < 2 ^ 32) (hc : c1.toNat < 2 ^ 32) (hls : k = 3 → ∀ j, j < 2 ^ 32 → b1 = nw j → LvL fs.atoms j) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnNew hctx hA hX cmp B nnm env S Lp Rl nn b s I fs g l c t i s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_misc C q (nw i) (nw k) a b1 c1) Q X s := by
  dsimp only [Nm.l_fe_misc, Nm.s_fe_misc]
  obtain ⟨B0, B27⟩ := h.bnd
  refine wp_ev (a := s.mem 68719476744) (glb hA s.mem 68719476744 (by decide) (by decide) (by decide)) ?_
  rw [Fd_ndmk hctx]
  have hd := h.step (s' := s.dec) (.refl _) (fun _ _ _ _ => .inl rfl) h.fr
  refine wp_retS ?_
  refine wp_call ((node_wp hd hv hk hcn ha hb hc hls).imp (fun w s1 hw => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨slot', B', K, nn', ty', N', ns', r1, r2, r3, r4, r5, r6, r7, r8⟩ := hw
  obtain ⟨B0', B27'⟩ := r1.bnd
  have F1 : FrS C s1.mem fs.atoms B' env := r1.fr
  have hB' : B' ≤ 4026531840 := by omega
  obtain ⟨_, _, _, _, rw1, -⟩ := r7.view
  have w1 := rw1.lo; have w2 := rw1.hi; have w3 := rw1.al
  have dw := (dom_w1 (C := C) hA w1 w2 w3).1
  refine wp_popS (wp_seqI (fun vs s2 => vs = [w, s.mem 68719476744, q, nw i, nw k, a, b1, c1] ∧ FgS C fs.atoms B' env s1 s2) ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, .refl F1⟩
    refine wp_ev (a := s1.mem 68719483192) (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
    have G2 := hits_fg (s := s1) hA hB' F1 (s1.mem 68719483192 + 1)
    revert G2
    generalize ({ s1 with mem := upd1 s1.mem 68719483192 (s1.mem 68719483192 + 1) } : St σ) = s2
    intro G2
    refine wp_ev (row_rd (C := C) s2.mem w2 w3 dw).2.1 ?_
    refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, G2⟩
    -- the last part
    have fin : ∀ (o : W) (s3 : St σ), FgS C fs.atoms B' env s1 s3 → (o ≠ 0 → t.constsResolve env = true) →
        wp (if o = 0 then PM.pure (SR.norm [o, w, s.mem 68719476744, q, nw i, nw k, a, b1, c1]) else
          PM.ev (fun s => ld8 C s.mem (w + 13)) fun y => PM.upd (fun x_1 => st8 C x_1 (w + 13) (y ||| 2)) (PM.pure (SR.norm [o, w, s.mem 68719476744, q, nw i, nw k, a, b1, c1])))
          (popQ List.tail (midQ (fun vs s2 => vs = [w, s.mem 68719476744, q, nw i, nw k, a, b1, c1] ∧ FgS C fs.atoms B' env s1 s2) (popQ List.tail (retQ Q)))) X s3 := fun o s3 G3 ho => by
      refine wp_ite (fun _ => wp_pure ⟨rfl, G3⟩) fun ho' => wp_ev (row_rd (C := C) s3.mem w2 w3 dw).2.1 (wp_upd (flag_st s3.mem w2 w3 dw (row_rd (C := C) s3.mem w2 w3 dw).2.1) (wp_pure ⟨rfl, G3.trans (flag_fg hA G3.fr (N := w) (t := t) ?_ (ho ho'))⟩))
      exact (den_p hA G3.st).2 r7
    have hlk := h.litK
    refine wp_popS ?_
    cases hv with
    | @const j ls e e' h1 h2 h3 =>
      subst e e'
      obtain ⟨y, kd, k1, k2, k3, -⟩ := G2.fr.dep.kinds _ h1
      nrm
      refine wp_seqS (wp_ev k1 (wp_ev k2 (wp_ite (fun z => wp_pure ?_) fun z => wp_pure ?_))) <;> refine (show wp _ _ _ _ from ?_) <;> nrm <;> skp
      · exact fin 0 s2 G2 fun x => absurd rfl x
      · exact fin 1 s2 G2 fun _ => by rw [Expr.constsResolve]; exact k3.1 z
    | @lit _ j x e e' h1 h2 h3 h4 =>
      subst e e'
      obtain ⟨l1, l2, l3⟩ := hlk j x h4
      have lt : ∀ {q : W} {k : W → PM σ SR} {Q' : SR → St σ → Prop}, (litNeed env q = true → Expr.constsResolve env (.lit (fs.atoms.lit j x)) = true) →
          (∀ w s3, FgS C fs.atoms B' env s1 s3 → (w ≠ 0 → Expr.constsResolve env (.lit (fs.atoms.lit j x)) = true) → wp (k w) Q' X s3) → wp (PM.call (Nm.l_fe_lits C q) k PM.throw) Q' X s2 := fun {q k Q'} hq hQ =>
        wp_call ((lits_fg (s := s2.dec) hA G2.fr q).imp (fun w s3 ⟨a1, a2⟩ => hQ w s3 (G2.trans ⟨a1.ffi, a1.st, a1.fr, a1.prs, a1.out⟩) fun z => hq (a2 z)) fun _ _ _ x => wp_throw x)
      have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      all_goals nrm; skp; refine wp_seqS (wp_popS ?_); skp; skp
      · obtain ⟨n1, e1⟩ := l1 (by decide)
        refine lt (fun h => ?_) fun w' s3 a1 a2 => wp_pure (show wp _ _ _ _ from ?_)
        · rw [e1]; exact h
        · nrm; exact fin w' s3 a1 a2
      · obtain ⟨n1, e1⟩ := l1 (by decide)
        refine lt (fun h => ?_) fun w' s3 a1 a2 => wp_pure (show wp _ _ _ _ from ?_)
        · rw [e1]; exact h
        · nrm; exact fin w' s3 a1 a2
      · obtain ⟨n1, e1⟩ := l2 (by decide)
        refine lt (fun h => ?_) fun w' s3 a1 a2 => wp_pure (show wp _ _ _ _ from ?_)
        · rw [e1]; exact h
        · nrm; exact fin w' s3 a1 a2
      · obtain ⟨n1, e1⟩ := l3 (by decide)
        refine lt (fun h => ?_) fun w' s3 a1 a2 => wp_pure (show wp _ _ _ _ from ?_)
        · rw [e1]; exact h
        · nrm; exact fin w' s3 a1 a2
    | _ =>
      nrm; skp; skp
      exact fin 0 s2 G2 fun x => absurd rfl x
  · rintro _ s2 ⟨rfl, G⟩
    nrm
    have xn := xiA_nat hi; have xa := align8_toNat (xiA i)
    obtain ⟨m3, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s2.mem) (a := xiA i) w (by omega) (hA _ (by omega) (by omega) (by omega))
    refine wp_upd (m := m3) (by exact v1) (xnext_wp hA hi fun m5 hx5 => ?_)
    show wp _ _ _ _
    have e136 : (68719483136 : W).toNat = 68719483136 := rfl
    have e184 : (68719483184 : W).toNat = 68719483184 := rfl
    have pr : PrF s2.mem m5 := fun q hq => by
      unfold Prs at hq
      exact (hx5.out _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans (v4 _ (ne_of_toNat (by omega)))
    have ps : ∀ x, Prs x → s1.mem x = s.mem x := fun x hx => mkF_prs B0 B27 r8 hx
    refine line_call (Q' := popQ List.tail (popQ List.tail (retQ Q))) (Q := Q) (hK _ ?_) fun _ _ q => q
    have r1' := (r1.step (s' := s2) G.ffi G.st G.fr).prs (s' := St.dec ⟨m5, s2.clock, s2.ffi⟩) (.refl _) pr
    refine ⟨w, slot', B', K, nn', ty', N', ns', r1', r2, r3, r4, r5, fun N t d => ((den_p hA G.st).2 (r6 N t d)).prs pr, ((den_p hA G.st).2 r7).prs pr, fun x x1 x2 x3 x4 x5 x6 x7 => ?_, ?_, fun N hN hN2 => ?_, fun x x1 x2 x3 x3' x4 x5 => ?_⟩
    · exact (pr x x1).trans ((G.out x x1 (fun c => x2 (.inr (.inl c))) x7).trans (r8 x x2 (fun z => x3 z.1) x4 x5 x6))
    · intro j hj
      have a5 := xiA_nat hj; have a6 := align8_toNat (xiA j)
      refine (ld32_congr (m := m3) (by omega) (hx5.out _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))).trans ?_
      by_cases c : j = i
      · subst c; rw [ite_eq_left rfl, v2, lo32_of (by omega)]
      · rw [ite_eq_right c, v3 _ (by omega) (ne_of_toNat (by omega))]
        have pj : Prs (align8 (xiA j)) := by unfold Prs; omega
        exact ld32_congr (by omega) ((G.prs _ pj (ne_of_toNat (by rw [show (68719483192 : W).toNat = 68719483192 from rfl]; omega))).trans (ps _ pj))
    · have p36 : Prs (68719483136 : W) := by unfold Prs; decide
      exact hx5.cnt N hN ((v4 _ (ne_of_toNat (by omega))).trans ((G.prs _ p36 (by decide)).trans ((ps _ p36).trans hN2)))
    · exact (hx5.out _ x3 x3').trans ((v4 _ (ne_of_toNat (by omega))).trans ((G.prs x x1 x4).trans (ps x x1)))

/-- **The application lines**, for the driver. -/
theorem app_line (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {f a : W} {F E : Expr} (hF : Den C s.mem fs.atoms B f F) (hE : Den C s.mem fs.atoms B a E) (cF : F.hasFvar = false) (cE : E.hasFvar = false)
    {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop} (hK : ∀ s', LnNew hctx hA hX cmp B nnm env S Lp Rl nn b s I fs g l c (.app F E) i s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_app C q f a (nw i)) Q X s := by
  obtain ⟨cnt, ps, n, P, sl, hn, rfl, hM⟩ := h.ndm
  obtain ⟨_, _, _, _, rf, -⟩ := hF.view
  obtain ⟨_, _, _, _, ra, -⟩ := hE.view
  have := h.bnd
  have eB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  exact fe_app_wp hctx hA hX h.drop hM hF hE cF cE hi fun s' p => hK s' (lnPost_finv h hM.t.pos (.app (by rw [eB]; exact rf.bd) (by rw [eB]; exact ra.bd) hF hE) (by decide) ⟨by omega, fun q => absurd rfl q⟩ p)

/-- **The binder lines**, for the driver. -/
theorem bind_line (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {k : Nat} (hk : IsB k) {f a : W} {F E : Expr} (hF : Den C s.mem fs.atoms B f F) (hE : Den C s.mem fs.atoms B a E) (cF : F.hasFvar = false) (cE : E.hasFvar = false)
    {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop} (hK : ∀ s', LnNew hctx hA hX cmp B nnm env S Lp Rl nn b s I fs g l c (bdT k F E) i s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_bind C q (nw k) f a (nw i)) Q X s := by
  obtain ⟨cnt, ps, n, P, sl, hn, rfl, hM⟩ := h.ndm
  obtain ⟨_, _, _, _, rf, -⟩ := hF.view
  obtain ⟨_, _, _, _, ra, -⟩ := hE.view
  have := h.bnd
  have eB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  refine fe_bind_wp hctx hA hX h.drop hk hM hF hE cF cE hi fun s' p => hK s' (lnPost_finv h hM.t.pos (view_bind hk (by rw [eB]; exact rf.bd) (by rw [eB]; exact ra.bd) hF hE) ?_ ⟨fun _ => ?_, fun _ _ _ => rfl⟩ p)
  · rcases hk with rfl | rfl <;> decide
  · rcases hk with rfl | rfl <;> omega

/-- **The let lines**, for the driver. -/
theorem let_line (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {t v e : W} {T V E : Expr} (hT : Den C s.mem fs.atoms B t T) (hV : Den C s.mem fs.atoms B v V) (hE : Den C s.mem fs.atoms B e E)
    (cT : T.hasFvar = false) (cV : V.hasFvar = false) (cE : E.hasFvar = false) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnNew hctx hA hX cmp B nnm env S Lp Rl nn b s I fs g l c (.letE T V E) i s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_letn C q (nw i) t v e) Q X s := by
  obtain ⟨cnt, ps, n, P, sl, hn, rfl, hM⟩ := h.ndm
  obtain ⟨_, _, _, _, rt, -⟩ := hT.view
  obtain ⟨_, _, _, _, rv, -⟩ := hV.view
  obtain ⟨_, _, _, _, re, -⟩ := hE.view
  have := h.bnd
  have eB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  have hv : View fs.atoms (Den C s.mem fs.atoms (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) t v e 7 (.letE T V E) := .letE (by rw [eB]; exact rt.bd) (by rw [eB]; exact rv.bd) (by rw [eB]; exact re.bd) hT hV hE
  have hcn : Canon 7 v e := ⟨fun q => absurd q (by decide), fun _ q => absurd rfl q⟩
  refine fe_letn_wp hctx hA hX h.drop hM hT hV hE cT cV cE hi (fun s' p => hK s' (lnPost_finv h hM.t.pos hv (by decide) hcn p)) fun s' ⟨m', g'⟩ => ?_
  have h' := h.step (s' := s') (by rw [g']; exact .refl _) (fun _ _ _ _ => .inl (by rw [m'])) (by rw [m']; exact h.fr)
  refine fe_misc_wp h' (k := 7) (by rw [m']; exact hv) (by decide) hcn rt.hi rv.hi re.hi (fun q => absurd q (by decide)) hi fun s2 hs => hK s2 ?_
  unfold LnNew at hs ⊢; rw [m'] at hs; exact hs

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.let_line
#print axioms ConPanqueque.Lift.Front.app_line
#print axioms ConPanqueque.Lift.Front.bind_line
#print axioms ConPanqueque.Lift.Front.fe_misc_wp
