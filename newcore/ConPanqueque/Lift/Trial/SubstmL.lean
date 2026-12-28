import ConPanqueque.Lift.Trial.SubstmA

/-!
# Trial: the substitution in a list

`SubAt`: what `substm_go` does.  **`substm_list_wp`**: `substm_list` puts the substituted values into the places of the values (`Gos`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FW FCell FRep FarOK farL internF AtomOps State VOK VRec Memo SigOK MemoOK NoTrail vdOf fvdOf)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {g : Nat} {ps : W} {τ : List (Nat × Nat)} {lm : Nat}

/-- What a substitution in `v` leaves. -/
def SubRes (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (g : Nat) (ps : W) (τ : List (Nat × Nat)) (lm nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap)
    (fs : State) (v : Nat) (mm : Memo) (x : W) (s' : St σ) : Prop :=
  ∃ r mm' fs' I' ty', EStep (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm') nn ty b m φ I fs ty' s' I' fs' ∧ Go τ lm v mm fs r mm' fs' ∧ VOK fs' r ∧ x = I'.V r

/-- `substm_go`. -/
def SubAt (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (g : Nat) (ps : W) (τ : List (Nat × Nat)) (lm nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (mm : Memo) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs →
    MemoOK fs τ mm → VOK fs v →
    wp (Fd C Nm.prog (nm [115, 117, 98, 115, 116, 109, 95, 103, 111]) [I.V v, ps, nw τ.length, nw lm]) (SubRes T g ps τ lm nn ty b s.mem s.ffi I fs v mm) X s

/-- **`substm_list`.** -/
theorem substm_list_wp (hlm : ∀ p ∈ τ, lm ≤ p.1) (hV : EnvN (lvlSvc hctx hD hX slot S)) {N : Nat} (hG : SubAt T g ps τ lm nn N) {ty ty1 : Gh} {b b2 : W} {m : W → W} {φ : HolFfiState σ} {I I1 : IdMap}
    {fs fs1 : State} {s : St σ} {mm : Memo} (hN : s.clock ≤ N) (h : EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b b2 m φ I fs ty1 s I1 fs1) (hb : TopOK b)
    (hm : MemoOK fs1 τ mm) {xs : List Nat} (hx : ∀ x ∈ xs, x < fs1.vals.size) (hr : b.toNat + 4 * xs.length ≤ b2.toNat) (hat : ArgsAt C s.mem b (xs.map I1.V)) :
    wp (Nm.l_substm_list C b (nw xs.length) ps (nw τ.length) (nw lm)) (fun _ s' => ∃ ys mm' fs' I' ty',
      EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm') nn ty b b2 m φ I fs ty' s' I' fs' ∧ Gos τ lm xs mm fs1 ys mm' fs' ∧ ArgsAt C s'.mem b (ys.map I'.V)) X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hl := hb.lo; have ht := h.pre.top.hi; have hba := hb.al
  have hσ : SigOK fs1 τ := h.pre.tab.2.sig
  have hwf := h.pre.wf
  have el : (nw xs.length).toNat = xs.length := nw_toNat (by omega)
  unfold Nm.l_substm_list
  show wp (Nm.s_substm_list C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_substm_list]
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ j ys mm' fs' I' ty', j ≤ xs.length ∧ vs = [nw j, b, nw xs.length, ps, nw τ.length, nw lm] ∧ s'.clock ≤ N ∧
    EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm') nn ty b b2 m φ I fs ty' s' I' fs' ∧ Gos τ lm (xs.take j) mm fs1 ys mm' fs' ∧
    ArgsAt C s'.mem b ((ys ++ xs.drop j).map I'.V)) ?_ ⟨0, [], mm, fs1, I1, ty1, Nat.zero_le _, rfl, hN, h, .nil, hat⟩))
  rintro vs s1 ⟨j, ys, m1, fs', I', ty', hj, rfl, hk, h1, h2, h3⟩
  have ej : (nw j).toNat = j := nw_toNat (by omega)
  have clt : (nw j < nw xs.length) ↔ j < xs.length := by rw [BitVec.lt_def, ej, el]
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have : ¬ j < xs.length := fun d => by
      have c : (if nw j < nw xs.length then (1 : W) else 0) = 0 := c
      rw [ite_eq_left (clt.mpr d)] at c; exact absurd c (by decide)
    obtain rfl : j = xs.length := by omega
    rw [List.take_length] at h2
    rw [List.drop_length, List.append_nil] at h3
    exact wp_pure ⟨ys, m1, fs', I', ty', h1, h2, h3⟩
  have hj' : j < xs.length := Decidable.byContradiction fun d => c (ite_eq_right fun q => d (clt.mp q))
  clear c
  have hk : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hk
  have h1 := h1.dec
  obtain ⟨m2, hle, hwf1, hys⟩ := h2.facts hlm hwf hσ (fun x q => hx x (List.mem_of_mem_take q)) hm
  have hyl : ys.length = j := by rw [h2.len, List.length_take]; omega
  obtain ⟨x, hxj⟩ : ∃ x, xs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj'⟩
  have hdr : xs.drop j = x :: xs.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hj']; congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hxj)
  have htk : xs.take (j + 1) = xs.take j ++ [x] := by rw [List.take_add_one, hxj]; rfl
  have hxv := hx x (List.mem_of_getElem? hxj)
  have hall : ((ys ++ xs.drop j).map I'.V).length = xs.length := by rw [List.length_map, List.length_append, hyl, List.length_drop]; omega
  have hgx : ((ys ++ xs.drop j).map I'.V)[j]? = some (I'.V x) := by
    rw [List.getElem?_map, List.getElem?_append_right (by omega), hyl, Nat.sub_self, hdr]; rfl
  have ea : b + nw j <<< (2 : Nat) = slot4 b j := by rw [slot4_shift, ej]
  have esj : nw j + 1 = nw (j + 1) := (BitVec.ofNat_add _ _).symm
  refine wp_ev (a := I'.V x) (by show ld32 C s1.mem (b + nw j <<< (2 : Nat)) = _; rw [ea]; exact h3.rd j _ hgx) (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => ?_)))
  · have hx0 : x = 0 := Decidable.byContradiction fun c => h1.pre.V_ne ⟨Nat.pos_of_ne_zero c, hle.vlt hxv⟩ q
    subst hx0
    refine wp_pure (wp_pure ⟨j + 1, ys ++ [0], m1, fs', I', ty', hj', by rw [← esj]; rfl, hk, h1, by rw [htk]; exact h2.app (.zero .nil), ?_⟩)
    rw [List.append_assoc, List.singleton_append, ← hdr]; exact h3
  · have hx0 : x ≠ 0 := fun c => q (by rw [c]; exact h1.pre.v0)
    refine wp_seqS (wp_callC (N := N) hk (fun hc => hG _ _ _ _ _ _ x hc h1.pre.dec m2 ⟨Nat.pos_of_ne_zero hx0, hle.vlt hxv⟩) ?_)
    rintro _ s2 hk2 ⟨r, mm2, fs2, I2, ty2, e1, e2, e3, rfl⟩
    have h4 := h1.dec.step' e1
    have h5 := argsAt_keep h3 e1.keep hl (by rw [hall]; exact hr)
    have hmp : (ys ++ xs.drop j).map I'.V = (ys ++ xs.drop j).map I2.V := List.map_congr_left fun y hy => (e1.ext.V y (by
      rcases List.mem_append.mp hy with hy | hy
      · exact hys y hy
      · exact hle.vlt (hx y (List.mem_of_mem_drop hy)))).symm
    rw [hmp] at h5
    have hall2 : ((ys ++ xs.drop j).map I2.V).length = xs.length := by rw [← hmp]; exact hall
    have hsj := h5.toNat (j := j) (by omega)
    obtain ⟨m3, w1, w2, w3, w4⟩ := h4.wr hV (p := slot4 b j) (w := I2.V r) (by omega) (by omega) hl (by omega) (h4.pre.V_lt e3)
    refine wp_pure (wp_upd (m := m3) (by show st32 C s2.mem (b + nw j <<< (2 : Nat)) (I2.V r) = _; rw [ea]; exact w1) (wp_pure (wp_pure
      ⟨j + 1, ys ++ [r], mm2, fs2, I2, ty2, hj', by rw [← esj]; rfl, hk2, w2, by rw [htk]; exact h2.app (.cons hx0 (Nat.pos_iff_ne_zero.mp e3.1) e2 .nil), ?_⟩)))
    have h6 := argsAt_set h5 (by omega) w3 w4
    have e : ((ys ++ xs.drop j).map I2.V).set j (I2.V r) = (ys ++ [r] ++ xs.drop (j + 1)).map I2.V := by
      rw [← List.map_set, List.set_append_right _ _ (by omega), hyl, Nat.sub_self, hdr, List.set_cons_zero, List.append_assoc]; rfl
    rw [← e]; exact h6
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.substm_list_wp
