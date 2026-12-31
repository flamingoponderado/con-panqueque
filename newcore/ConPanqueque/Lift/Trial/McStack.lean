import ConPanqueque.Lift.Trial.McForce

/-!
# Trial: the stack of the head machine

**`state_wp`** (`m_state`): the head and the references above `base` as a value. **`litref_wp`** (`m_litref`), **`general_wp`** (`m_general`): the general engine on a state. **`mpush_wp`** (`m_push`): words that lie
one after the other, on the stack.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD frLookup)
open NM (MRed Eqv clo slot uses)

variable {σ : Type}

theorem Fd_mstate {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 115, 116, 97, 116, 101]) [a, b] = Nm.l_m_state C a b := by unfold Fd; rw [Nm.F_m_state h]; rfl
theorem Fd_mgeneral {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 103, 101, 110, 101, 114, 97, 108]) [a, b] = Nm.l_m_general C a b := by unfold Fd; rw [Nm.F_m_general h]; rfl
theorem Fd_whnfg {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102, 95, 103]) [a] = Nm.l_whnf_g C a := by unfold Fd; rw [Nm.F_whnf_g h]; rfl

/-! ## Words of the stack -/

theorem stA_sub {sp : W} {j : Nat} (h : 4 * (j + 1) ≤ sp.toNat) (hj : j < 2 ^ 32) : sp - 4 - nw j <<< (2 : Nat) = stA sp j := by
  have hs := sp.isLt
  apply BitVec.eq_of_toNat_eq
  have e4 : (4 : W).toNat = 4 := rfl
  have e : (nw j <<< (2 : Nat)).toNat = 4 * j := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [stA_toNat h, BitVec.toNat_sub, BitVec.toNat_sub, e, e4]; omega

/-- The number of the words above `base`. -/
theorem stk_cnt {b base : W} {n : Nat} (h : b.toNat = base.toNat + 4 * n) (hn : n < 2 ^ 32) : (b - base) >>> (2 : Nat) = nw n := by
  have hs := b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, nw_toNat (by omega), Nat.shiftRight_eq_div_pow]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 base kb kb' : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {Lp : Nat → Nat} {Rl : Nat → W}

/-- Fewer words are known to have stayed. -/
theorem MStep.low {m : W → W} {φ : HolFfiState σ} (h : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb' ty m φ I fs ty1 b1 s1 I1 fs1) (hb : kb.toNat ≤ kb'.toNat) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1 := { h with keep := fun a a1 a2 a3 => h.keep a a1 a2 (by omega) }

/-- **`m_state`** -/
theorem state_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {ws : List W} {f : Nat} {F : NM.Val} {Ds : List NM.Val}
    (hf : VOK fs f) (hF : FEqv fs F (absV fs f)) (hS : Stk C s.mem b ws) (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) (hrea : ∀ D ∈ Ds, Rea v0 fs D) :
    wp (Nm.l_m_state C (I.V f) base) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty s I fs base (ValR (.app F Ds))) X s := by
  have hN : s.clock ≤ N := Nat.le_of_lt h.clk
  have hwf := h.wf
  have hlen : ws.length = Ds.length := hR.1
  have ho := h.pre.pre.ss
  have ht := h.pre.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hbb : base.toNat ≤ b.toNat := by omega
  unfold Nm.l_m_state
  show wp (Nm.s_m_state C _ _).1 _ _ _
  dsimp only [Nm.s_m_state]
  refine wp_ev (by exact ho.1) ?_
  have hl30 : ws.length < 2 ^ 32 := by have := ht.hi; have := hbt.lo; omega
  rw [stk_cnt hb hl30]
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q0 : ws.length = 0 := by have := congrArg BitVec.toNat q; rw [nw_toNat (by omega)] at this; exact this
    have q1 : Ds = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : b = base := BitVec.eq_of_toNat_eq (by omega)
    exact wp_pure ⟨ty, I, fs, h.pre.refl _, f, hf, rfl, by rw [q1]; exact FEqv.trans (fun env _ => NM.eqv_mkApp _ []) hF⟩
  have hfit : b.toNat + 4 * ws.length < 2 ^ 64 := by have := ht.hi; omega
  have hsn := slot4_toNat (b := b) (j := ws.length) (n := ws.length) hfit (Nat.le_refl _)
  rw [slot4_nw]
  refine wp_ite (fun _ => wp_throw (hX _)) fun hg => wp_st64 ho.2 (wp_retS (wp_seqS ?_))
  have hg' : (slot4 b ws.length).toNat ≤ SSE := by
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hg; omega
  have ht' : TopOK (slot4 b ws.length) := ⟨by have := ht.lo; omega, by omega, by have := ht.al; omega⟩
  obtain ⟨hs1, -⟩ := h.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s with mem := upd1 s.mem GSS (slot4 b ws.length) }) H.env ht' rfl rfl
  refine wp_while (fun vs s2 => ∃ (j : Nat) (P : List Nat) (ty2 : Gh) (I2 : IdMap) (fs2 : State), vs = [nw j, nw ws.length, b, I2.V f, base] ∧ j ≤ ws.length ∧ P.length = j ∧
    s2.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty2 (slot4 b ws.length) s2 I2 fs2 ∧
    (∀ (t x : Nat) (D : NM.Val), P[t]? = some x → Ds[t]? = some D → VOK fs2 x ∧ FEqv fs2 D (absV fs2 x)) ∧
    ArgsAt C s2.mem b (P.map I2.V)) ?_ ⟨0, [], ty, I, fs, rfl, Nat.zero_le _, rfl, hN, hs1,
      fun t x D q _ => by simp at q, ⟨ht.al, by show _ + 4 * 0 < _; omega, fun j x q => by simp at q⟩⟩
  rintro vs s2 ⟨j, P, ty2, I2, fs2, rfl, hj, hPl, hc2, hm2, hP, hA⟩
  have hf2 := hm2.vok hf
  have he2 : FEqv fs2 F (absV fs2 f) := by rw [hm2.later.absV hwf hf.2]; exact hm2.feqv hF
  refine ⟨if nw j < nw ws.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · -- the end of the loop
    have q : ¬ nw j < nw ws.length := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    obtain rfl : j = ws.length := by omega
    have ho2 := hm2.pre.pre.ss
    refine wp_st64 ho2.2 (wp_call ?_)
    obtain ⟨hs3, k3⟩ := hm2.pre.top (Sx := Sx) (v0 := v0) (kb := base) (s' := ({ s2 with mem := upd1 s2.mem GSS base } : St σ).dec) H.env hbt rfl rfl
    have hA3 : ArgsAt C (upd1 s2.mem GSS base) b (P.map I2.V) := hA.congr fun a a1 a2 _ => k3 a a1 (by have := ht.lo; omega)
    have hr := app_rb (Sx := Sx) (v0 := v0) H hs3.pre (P := P) (Ds := Ds) hf2 he2 (by omega) hP hA3 ht.lo
    rw [show BitVec.ofNat 64 P.length = nw ws.length by rw [hPl]; rfl] at hr
    exact hr.imp (fun w s4 hw => wp_pure (MRes.after ((hm2.low hbb).trans hs3 (Nat.le_refl _)) (Nat.le_refl _) hw)) fun _ _ _ x => wp_throw x
  · have q : nw j < nw ws.length := by by_cases c : nw j < nw ws.length; · exact c
                                       · rw [ite_eq_right c] at q; exact absurd rfl q
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    have hj1 : ws[j]? = some ws[j] := List.getElem?_eq_getElem (by omega)
    have hj2 : Ds[j]? = some Ds[j] := List.getElem?_eq_getElem (by omega)
    have hS2 : Stk C s2.mem b ws := hS.keep ht.al hm2.keep (Nat.le_refl _)
    refine wp_ev (a := ws[j]) (by show ld32 C s2.mem (b - 4 - nw j <<< (2 : Nat)) = _; rw [stA_sub (by have := ht.lo; have := hS.len; omega) (by omega)]; exact hS2.rd j _ hj1) ?_
    rw [Fd_mrb hctx]
    refine wp_callC (Nat.le_trans (Nat.sub_le _ _) hc2) (fun hc => M.rb v0 _ _ s2.dec.dec I2 fs2 ws[j] Ds[j] ⟨hc, hm2.pre.dec.dec, hm2.vok h.v0⟩ (hm2.ref hwf (hR.2 j _ _ hj1 hj2))
      (hm2.rea hwf h.v0 (hrea _ (List.getElem_mem _)))) fun w s4 hc4 hw => ?_
    obtain ⟨ty4, I4, fs4, hm4, v, hv, rfl, hve⟩ := hw
    have hsj := slot4_toNat (b := b) (j := j) (n := ws.length) hfit hj
    obtain ⟨m', g1, g2, g3, -, g5⟩ := hm4.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := slot4 b j) H.env (by have := ht.al; omega) (by have := ht.lo; omega) (by omega) (by omega) (I4.V v)
    refine wp_upd (by show st32 C s4.mem (b + nw j <<< (2 : Nat)) _ = _; rw [slot4_nw]; exact g1) (wp_pure ?_)
    have hm5 := (hm2.trans hm4 (by omega)).trans (g5 { s4 with mem := m' } rfl rfl) (Nat.le_refl _)
    have eV : ∀ x, VOK fs2 x → I4.V x = I2.V x := fun x hx => hm4.ext.V x hx.2
    refine ⟨j + 1, P ++ [v], ty4, I4, fs4, ?_, q, by rw [List.length_append, List.length_singleton, hPl], hc4, hm5, ?_, ?_⟩
    · show [nw j + 1, _, b, I2.V f, _] = _
      rw [eV f hf2, show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]
    · intro t x D a1 a2
      by_cases ht : t < P.length
      · rw [List.getElem?_append_left ht] at a1
        obtain ⟨k1, k2⟩ := hP t x D a1 a2
        exact ⟨hm4.vok k1, by rw [hm4.later.absV hm2.pre.pre.wf k1.2]; exact hm4.feqv k2⟩
      · have hj' := (List.getElem?_eq_some_iff.mp a1).1
        rw [List.length_append, List.length_singleton] at hj'
        obtain rfl : t = P.length := by omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at a1
        obtain rfl : v = x := Option.some.inj a1
        rw [hPl, hj2] at a2
        obtain rfl := Option.some.inj a2
        exact ⟨hv, hve⟩
    · have hA4 : ArgsAt C s4.mem b (P.map I4.V) := by
        have := argsAt_keep hA hm4.keep ht.lo (by rw [List.length_map]; omega)
        rwa [show P.map I4.V = P.map I2.V from List.map_congr_left fun x hx => ?_]
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
        exact eV _ (hP t _ _ (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem (by omega))).1
      rw [List.map_append]
      have hvl := (hm4.pre.pre.v28 hv).2
      rw [lo32_small (by omega)] at g2
      refine argsAt_push hA4 (by rw [List.length_map]; omega) (by rw [List.length_map, hPl]; exact g2) fun c a1 a2 => g3 c a1 (by rw [List.length_map, hPl] at a2; exact a2)

/-- **`m_litref`** -/
theorem litref_wp (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {r : Nat} (hr : VOK fs r) {V : NM.Val} (hf : Fact fs V (absV fs r)) :
    wp (Nm.l_m_litref C (I.V r)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR V)) X s := by
  have hrow : fs.vals[r]? = some (fs.vals[r]'hr.2) := Array.getElem?_eq_getElem hr.2
  generalize fs.vals[r]'hr.2 = rr at hrow
  obtain ⟨g1, g2⟩ := h.pre.vtag hr.1 hrow
  unfold Nm.l_m_litref
  show wp (Nm.s_m_litref C _).1 _ _ _
  dsimp only [Nm.s_m_litref]
  have dflt : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR V) (I.V r) s := ⟨ty, I, fs, h.refl b, _, .val hr rfl, hf⟩
  refine wp_ev (a := tagW rr) (by exact g1) (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure dflt))))
  obtain ⟨x, rfl⟩ := Lit.tagW_num (k := 2) g2 (.inl rfl) q
  have hx : x < 2 ^ 32 := g2.2.2
  obtain ⟨r1, -, -⟩ := h.pre.vrow hr.1 hrow rfl
  refine wp_ev (a := nw x) (by exact r1) (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure dflt))
  rw [BitVec.lt_def, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 from rfl] at q
  refine wp_ev (a := nw x) (by exact r1) (wp_pure ?_)
  have e : (nw x ||| 2147483648).toNat = x + 2 ^ 31 := by
    rw [BitVec.toNat_or, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt q]; omega
  refine ⟨ty, I, fs, h.refl b, _, .lit (by omega) (by omega), ?_⟩
  rw [e, Nat.add_sub_cancel, ← lit_val h.pre hx hrow]; exact hf

/-- A value reduced by `whnf_g`. -/
theorem whnfg_step (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) (hW : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) {v : Nat} (hv : VOK fs v) (hr : Rea v0 fs (absV fs v)) :
    wp (Nm.l_whnf_g C (I.V v)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b fun x _ I' fs' => ∃ r, VOK fs' r ∧ x = I'.V r ∧ Fact fs' (absV fs v) (absV fs' r)) X s := by
  refine (hW ty b s I fs v h.clk h.pre.pre hv).imp ?_ fun _ _ _ x => x
  rintro x s1 ⟨r, fs1, I1, ty1, ⟨⟨e1, -⟩, e2, e3⟩, e4⟩
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 := .eng h.pre e4 (.red (hr.met ⟨hv, rfl⟩) e1)
  refine ⟨ty1, I1, fs1, hm, r, e2, e3, ?_⟩
  rcases wn_row e1 with q | q
  · subst q; rw [hm.later.absV h.pre.pre.wf hv.2]; exact .refl _ _
  · exact fun env _ => .hyp ⟨v, r, hm.vok hv, e2, q, hm.later.absV h.pre.pre.wf hv.2, rfl⟩

/-- **`m_general`**: the general engine on a state. -/
theorem general_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (hW : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs)
    {ws : List W} {f : Nat} {F : NM.Val} {Ds : List NM.Val} (hf : VOK fs f) (hF : FEqv fs F (absV fs f)) (hS : Stk C s.mem b ws) (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base)
    (hR : RefsM ty.pool.ms.at_ I fs ws Ds) (hrea : Rea v0 fs (.app F Ds)) :
    wp (Nm.l_m_general C (I.V f) base) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty s I fs base (RedR (.app F Ds))) X s := by
  have hN : s.clock ≤ N := Nat.le_of_lt h.clk
  have hwf := h.wf
  unfold Nm.l_m_general
  show wp (Nm.s_m_general C _ _).1 _ _ _
  dsimp only [Nm.s_m_general]
  rw [Fd_mstate hctx]
  refine wp_retS (wp_callC hN (fun hc => state_wp (Sx := Sx) H M (h.dec hc) hf hF hS hb hbt hR fun D hD => hrea.arg hD) fun w s1 hc1 hw => ?_)
  obtain ⟨ty1, I1, fs1, hm1, x, hx, rfl, hxe⟩ := hw
  rw [Fd_whnfg hctx]
  refine wp_popS (wp_seqS ?_)
  refine wp_callC hc1 (fun hc => whnfg_step (Sx := Sx) ((hm1.ini h.v0 (N' := N + 1) (Nat.lt_succ_of_le hc1)).dec hc) hW hx ((hm1.rea hwf h.v0 hrea).feqv hxe)) fun w s2 hc2 hw => ?_
  obtain ⟨ty2, I2, fs2, hm2, r, hr, rfl, hrf⟩ := hw
  refine wp_pure (wp_seqS (wp_call ?_))
  have hm3 := hm1.trans hm2 (Nat.le_refl _)
  refine (litref_wp (Sx := Sx) (v0 := v0) (s := s2.dec) hm2.pre.dec hr (((hm2.feqv hxe).fact).trans hrf)).imp (fun y s3 hy => ?_) fun _ _ _ x => wp_throw x
  exact wp_pure (wp_pure (MRes.after hm3 (Nat.le_refl _) hy))

/-- **`m_push`**: the words `vs` that lie at `a`, one after the other, are put on the stack; the first one is the new top. -/
theorem mpush_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {ws vs : List W} {a : W} (hS : Stk C s.mem b ws)
    (hsrc : ∀ m' : W → W, (∀ c, ¬ AreaT c → c ≠ GSS → m' c = s.mem c) → ∀ (j : Nat) (w : W), vs[j]? = some w → ld32 C m' (a + nw j <<< (2 : Nat)) = some w) (hn : vs.length < 2 ^ 32) (hv : ∀ w ∈ vs, w.toNat < 2 ^ 32) :
    wp (Nm.l_m_push C a (nw vs.length)) (fun _ s' => ∃ b' : W, b'.toNat = b.toNat + 4 * vs.length ∧ Stk C s'.mem b' (vs ++ ws) ∧ s'.clock ≤ s.clock ∧ (∀ c, ¬ AreaT c → c ≠ GSS → s'.mem c = s.mem c) ∧
      MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty b' s' I fs) X s := by
  have ho := h.pre.ss
  have ht := h.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have e4 : (4 : W).toNat = 4 := rfl
  unfold Nm.l_m_push
  show wp (Nm.s_m_push C _ _).1 _ _ _
  dsimp only [Nm.s_m_push]
  refine wp_ev (by exact ho.1) ?_
  rw [slot4_nw]
  have hsn := slot4_toNat (b := b) (j := vs.length) (n := vs.length) (by have := ht.hi; omega) (Nat.le_refl _)
  refine wp_ite (fun _ => wp_throw (hX _)) fun hg => wp_retS (wp_seqS ?_)
  have hg' : b.toNat + 4 * vs.length ≤ SSE := by
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hg; omega
  refine wp_while (fun xs s2 => ∃ (k : Nat) (t : W), k ≤ vs.length ∧ xs = [t, a, nw k] ∧ t.toNat = b.toNat + 4 * (vs.length - k) ∧ s2.clock ≤ s.clock ∧ Stk C s2.mem t (vs.drop k ++ ws) ∧
      (∀ c, ¬ AreaT c → s2.mem c = s.mem c) ∧ s2.ffi = s.ffi ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty b s2 I fs) ?_
    ⟨vs.length, b, Nat.le_refl _, rfl, by omega, Nat.le_refl _, by rw [List.drop_length]; exact hS, fun _ _ => rfl, rfl, h.refl _⟩
  rintro xs s2 ⟨k, t, hk, rfl, htn, hc, hS2, hu, hf, hm⟩
  refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
  · have k0 : k = 0 := by have := congrArg BitVec.toNat q; rw [nw_toNat (by omega)] at this; exact this
    subst k0
    have ht' : TopOK t := ⟨by have := ht.lo; omega, by omega, by have := ht.al; omega⟩
    refine wp_st64 hm.pre.pre.ss.2 (wp_pure ?_)
    obtain ⟨hs, k3⟩ := hm.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s2 with mem := upd1 s2.mem GSS t }) H.env ht' rfl rfl
    refine ⟨t, by omega, ⟨hS2.len, fun j w q => ?_⟩, hc, fun c c1 c2 => (upd1_ne _ _ c2).trans (hu c c1), hm.trans hs (Nat.le_refl _)⟩
    have hj : j < (vs.drop 0 ++ ws).length := (List.getElem?_eq_some_iff.mp q).1
    have hl := hS2.len
    have e := stA_toNat (sp := t) (j := j) (by omega)
    exact (k3 _ (by have := ht'.al; omega) (by omega)).trans (hS2.rd j w q)
  · have k0 : k ≠ 0 := fun c => q (by rw [c]; rfl)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have ek : (nw (k + 1) - 1 : W) = nw k := by
      have : nw (k + 1) = nw k + 1 := BitVec.ofNat_add _ _
      rw [this, BitVec.add_sub_cancel]
    have hj1 : vs[k]? = some vs[k] := List.getElem?_eq_getElem (by omega)
    refine wp_ev (a := vs[k]) (by
      show ld32 C s2.mem (a + (nw (k + 1) - 1) <<< (2 : Nat)) = _
      rw [ek]; exact hsrc _ (fun c c1 _ => hu c c1) k _ hj1) ?_
    have hv32 : (vs[k]).toNat < 2 ^ 32 := hv _ (List.getElem_mem _)
    obtain ⟨m', g1, g2, g3, g4, g5⟩ := hm.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := t) H.env (by have := ht.al; omega) (by have := ht.lo; omega) (by omega) (by omega) vs[k]
    rw [lo32_small hv32] at g2
    have e5 : (t + 4).toNat = t.toNat + 4 := by rw [BitVec.toNat_add, e4]; omega
    refine wp_upd (by exact g1) (wp_pure ⟨k, t + 4, by omega, ?_, by rw [e5]; omega, Nat.le_trans (Nat.sub_le _ _) hc, ?_, fun c c1 => (g4 c c1).trans (hu c c1), hf, hm.trans (g5 { s2.dec with mem := m' } rfl rfl) (Nat.le_refl _)⟩)
    · show [t + 4, a, nw (k + 1) - 1] = _; rw [ek]
    · rw [show vs.drop k ++ ws = vs[k] :: (vs.drop (k + 1) ++ ws) by rw [List.drop_eq_getElem_cons (by omega)]; rfl]
      exact hS2.push (by have := ht.al; omega) (fun c c1 c2 c3 => g3 c c2 (ne_of_toNat (by omega))) g2 e5

/-- **`m_obj`**: a constant and the references above `base` as an object. -/
theorem mobj_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hl32 : ls < 2 ^ 32)
    {ws : List W} {Ds : List NM.Val} (hS : Stk C s.mem b ws) (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) :
    wp (Nm.l_m_obj C (nw c) (nw ls) base) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty s I fs base
      (fun x σm I' fs' => RefM σm I' fs' x (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds))) X s := by
  have hwf := h.pre.wf
  have ho := h.pre.ss
  have ht := h.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have e4 : (4 : W).toNat = 4 := rfl
  have g0 := GSS_nat
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hhi := hW.hi
  have hl30 : 4 * ws.length < 2 ^ 32 := by have := ht.hi; have := hbt.lo; omega
  unfold Nm.l_m_obj
  show wp (Nm.s_m_obj C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_obj]
  refine wp_ev (by exact ho.1) (wp_retS ?_)
  rw [stk_cnt hb (by omega)]
  have ea : ((20 : W) + nw ws.length <<< (2 : Nat)).toNat = 20 + 4 * ws.length := by
    have e : (nw ws.length <<< (2 : Nat)).toNat = 4 * ws.length := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_add, e, show (20 : W).toNat = 20 from rfl]; omega
  refine wp_call ((m_new_wp (s := s.dec) h.pre.evc.hX hmp hhi (by rw [ea]; omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s1 ⟨z, hz, rfl, hz2, hm1, hf1⟩
  rw [ea] at hz
  have hi : mp < 2 ^ 29 := by omega
  have hz5 : 5 + ws.length ≤ 2 * z := by omega
  rw [madr hi, MA4 hi, MA8 hi, MA12 hi, MA16 hi, MA20 hi]
  -- a word of the object is written
  have wr : ∀ {m : W → W} {k : Nat} (x : W), k < 2 * z → ∃ m', st32 C m (MA mp k) x = some m' ∧ ld32 C m' (MA mp k) = some (lo32 x) ∧ (∀ j, j < 2 * z → j ≠ k → ld32 C m' (MA mp j) = ld32 C m (MA mp j)) ∧
      ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m' q = m q := fun {m k} x hk => by
    obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) H.dom hi hk (by omega) x
    exact ⟨m', a1, a2, a3, fun q hq => a4 q (by omega)⟩
  obtain ⟨m2, a1, a2, a3, a4⟩ := wr (m := s1.mem) 2 (show 0 < 2 * z by omega)
  obtain ⟨m3, b1, b2, b3, b4⟩ := wr (m := m2) (nw c) (show 1 < 2 * z by omega)
  obtain ⟨m4, c1, c2, c3, c4⟩ := wr (m := m3) (nw ls) (show 2 < 2 * z by omega)
  obtain ⟨m5, d1, d2, d3, d4⟩ := wr (m := m4) 0 (show 3 < 2 * z by omega)
  obtain ⟨m6, f1, f2, f3, f4⟩ := wr (m := m5) (nw ws.length) (show 4 < 2 * z by omega)
  refine wp_upd (by exact a1) (wp_upd (by exact b1) (wp_upd (by exact c1) (wp_upd (by exact d1) (wp_upd (by exact f1) (wp_popS (wp_seqS ?_))))))
  have r0 : ld32 C m6 (MA mp 0) = some 2 := by rw [f3 0 (by omega) (by omega), d3 0 (by omega) (by omega), c3 0 (by omega) (by omega), b3 0 (by omega) (by omega)]; exact a2
  have r1 : ld32 C m6 (MA mp 1) = some (nw c) := by
    rw [f3 1 (by omega) (by omega), d3 1 (by omega) (by omega), c3 1 (by omega) (by omega), b2, lo32_small (by rw [nw_toNat (by omega)]; omega)]
  have r2 : ld32 C m6 (MA mp 2) = some (nw ls) := by
    rw [f3 2 (by omega) (by omega), d3 2 (by omega) (by omega), c2, lo32_small (by rw [nw_toNat (by omega)]; omega)]
  have r3 : ld32 C m6 (MA mp 3) = some 0 := by rw [f3 3 (by omega) (by omega)]; exact d2
  have r4 : ld32 C m6 (MA mp 4) = some (nw ws.length) := by rw [f2, lo32_small (by rw [nw_toNat (by omega)]; omega)]
  have hu6 : ∀ q : W, ¬ MFreeW mp q → m6 q = s.mem q := fun q hq => by
    have hq' : ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) := fun c => hq (.inl c)
    rw [f4 q hq', d4 q hq', c4 q hq', b4 q hq', a4 q hq', hm1]
    exact upd1_ne _ _ fun c => hq (.inr (.inl c))
  have hk6 : ∀ {m : W → W}, (∀ q : W, ¬ MFreeW mp q → m q = s.mem q) → Stk C m b ws := fun hm =>
    hS.keep ht.al (Keep.own (by have := ht.hi; omega) fun q hq => hm q fun c => hq c.own) (Nat.le_refl _)
  have hMP : m6 MPc = nw (mp + z) := by
    have hq' : ¬ (265214230528 + 8 * mp ≤ MPc.toNat ∧ MPc.toNat < 269509197824) := by rw [MPc_nat]; omega
    rw [f4 _ hq', d4 _ hq', c4 _ hq', b4 _ hq', a4 _ hq', hm1]; exact upd1_self _ _ _
  refine wp_while (fun xs s2 => ∃ (j : Nat) (t : W), j ≤ ws.length ∧ xs = [MA mp (5 + j), cref mp, nw ws.length, t, nw c, nw ls, base] ∧ t.toNat + 4 * j = b.toNat ∧ s2.ffi = s.ffi ∧ s2.mem MPc = nw (mp + z) ∧
      (∀ q : W, ¬ MFreeW mp q → s2.mem q = s.mem q) ∧ (∀ k, k < 5 → ld32 C s2.mem (MA mp k) = ld32 C m6 (MA mp k)) ∧ ∀ (i : Nat) (w : W), i < j → ws[i]? = some w → ld32 C s2.mem (MA mp (5 + i)) = some w) ?_
    ⟨0, b, Nat.zero_le _, rfl, by omega, hf1, hMP, hu6, fun _ _ => rfl, fun i w q => absurd q (Nat.not_lt_zero _)⟩
  rintro xs s2 ⟨j, t, hj, rfl, htn, hf2, hP2, hu2, hr2, hrd⟩
  have tb : t = base ↔ j = ws.length := ⟨fun e => by rw [e] at htn; omega, fun e => BitVec.eq_of_toNat_eq (by omega)⟩
  refine ⟨if t ≠ base then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : t = base := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    have hjl := tb.mp q
    have hd : C.dom GSS = true := ho.2
    refine wp_st64 hd (wp_pure ?_)
    have hP3 : ld64 C (upd1 s2.mem GSS base) MPc = some (nw (mp + z)) := by
      have hd : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
      unfold ld64; rw [ite_eq_left hd, upd1_ne _ _ (by decide), hP2]
    have hG : ∀ q : W, q ≠ GSS → upd1 s2.mem GSS base q = s2.mem q := fun q hq => upd1_ne _ _ hq
    have hu3 : ∀ q : W, ¬ MFreeW mp q → q ≠ GSS → upd1 s2.mem GSS base q = s.mem q := fun q hq hg => (hG q hg).trans (hu2 q hq)
    have rk : ∀ k, k < 2 * z → ld32 C (upd1 s2.mem GSS base) (MA mp k) = ld32 C s2.mem (MA mp k) := fun k hk => by
      have := MA_toNat (i := mp) (k := k) (by omega); have := Memo.align8_toNat (MA mp k)
      exact ld32_congr (by omega) (hG _ (ne_of_toNat (by omega)))
    have hW1 : MW C σm mp ep sh (upd1 s2.mem GSS base) I fs := hW.frame hwf fun q hq => hu3 q (fun c => c.not_use hq hhi) fun c => by
      have e1 := MEPc_nat; have e2 := MDc_nat; have e3 := MSHc_nat; have e4 := MTNc_nat
      rw [c] at hq; unfold MUse at hq
      rcases hq with q | q | q | q | q | q | q <;> first | omega | (have := congrArg BitVec.toNat q; omega)
    have hRm : RefsM (σm.set mp ⟨.cell (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds), z⟩) I fs ws Ds :=
      hR.mono (hle.trans (hW1.leSet _)) (fun _ _ => rfl) (.refl fs) hwf
    have hW2 := hW1.add hwf (e := ⟨.cell (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds), z⟩) (by show 0 < z; omega) (mp' := mp + z) (Nat.le_refl _) (by omega)
      (.inr ⟨c, ls, 0, ws, Ds, by rw [rk 0 (by omega), hr2 0 (by omega)]; exact r0, by rw [rk 1 (by omega), hr2 1 (by omega)]; exact r1, by rw [rk 2 (by omega), hr2 2 (by omega)]; exact r2,
        by rw [rk 3 (by omega), hr2 3 (by omega)]; exact r3, by rw [rk 4 (by omega), hr2 4 (by omega)]; exact r4,
        fun i w q => by have := (List.getElem?_eq_some_iff.mp q).1; rw [rk _ (by omega)]; exact hrd i w (by omega) q, hc, hls, hl32, hz5, hRm, rfl, .inl rfl⟩)
    have hk : Keep C base s.mem (upd1 s2.mem GSS base) := fun a a1 a2 a3 => by
      have h8 := Memo.align8_toNat a
      have := hbt.hi
      refine ld32_congr a2 (hu3 _ (fun c => ?_) (ne_of_toNat (by omega)))
      have := c.own; unfold MaOwn at this; omega
    have hst := h.put (Sx := Sx) (v0 := v0) (kb := base) (s' := { s2 with mem := upd1 s2.mem GSS base }) H.env H.ma (by show SameF s.ffi s2.ffi; rw [hf2]; exact .refl _)
      (fun q q1 _ q3 => hu3 q (fun c => q1 c.own) q3) (show upd1 s2.mem GSS base GSS = base from upd1_self _ _ _) hbt hk hW2 hP3 (hle.trans (hW1.leSet _))
    exact ⟨_, I, fs, hst, .cell hi rfl (MSt.set_self _ _ _)⟩
  · have q : t ≠ base := fun c => q (by rw [ite_eq_right (fun x => x c)])
    have hj' : j < ws.length := by have := mt tb.mpr q; omega
    have ej1 : ws[j]? = some ws[j] := List.getElem?_eq_getElem hj'
    have et : t - 4 = stA b j := by
      apply BitVec.eq_of_toNat_eq
      have := t.isLt; have := hbt.lo
      rw [stA_toNat (by omega), BitVec.toNat_sub, e4]; omega
    refine wp_ev (a := ws[j]) (by show ld32 C s2.mem (t - 4) = _; rw [et]; exact (hk6 hu2).rd j _ ej1) ?_
    obtain ⟨m', g1, g2, g3, g4⟩ := wr (m := s2.mem) (k := 5 + j) ws[j] (by omega)
    have h32 : (ws[j]).toNat < 2 ^ 32 := (h.pre.ref32 (hR.2 j _ _ ej1 (List.getElem?_eq_getElem (by have := hR.1; omega)))).1
    rw [lo32_small h32] at g2
    refine wp_upd (by exact g1) (wp_pure ⟨j + 1, t - 4, hj', ?_, by rw [et, stA_toNat (by have := hbt.lo; omega)]; have := hbt.lo; omega, hf2, ?_, fun q hq => (g4 q fun c => hq (.inl c)).trans (hu2 q hq),
      fun k hk => (g3 k (by omega) (by omega)).trans (hr2 k hk), fun i w hi' q => ?_⟩)
    · show [MA mp (5 + j) + 4, cref mp, _, t - 4, _, _, _] = _
      rw [show MA mp (5 + j) + 4 = MA mp (5 + (j + 1)) from MA_add (d := 1) (by omega)]
    · exact (g4 _ (by rw [MPc_nat]; omega)).trans hP2
    · by_cases e : i = j
      · subst e; rw [ej1] at q; obtain rfl := Option.some.inj q; exact g2
      · rw [g3 _ (by have := (List.getElem?_eq_some_iff.mp q).1; omega) (by omega)]; exact hrd i w (by omega) q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.mobj_wp
