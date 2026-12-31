import ConPanqueque.Lift.Trial.McRow
import ConPanqueque.Lift.Trial.McClose

/-!
# Trial: `m_stab`

**`stab_loop`**: the references of the variables that a node uses are made stable and pushed on the scratch stack.  **`stab_succ`** (`m_stab`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo uses Val)

variable {σ : Type}

/-- The variables below `j` that `e` uses. -/
def usedTo (e : Expr) (j : Nat) : List Nat := (List.range j).filter (uses e)

theorem usedTo_succ (e : Expr) (j : Nat) : usedTo e (j + 1) = usedTo e j ++ if uses e j = true then [j] else [] := by
  unfold usedTo; rw [List.range_succ, List.filter_append]; congr 1
  by_cases c : uses e j = true
  · rw [ite_eq_left c, List.filter_cons_of_pos c]; rfl
  · rw [ite_eq_right c, List.filter_cons_of_neg c]; rfl

theorem usedTo_all {e : Expr} {j : Nat} (hj : j ≤ 63) (h : ∀ k, j ≤ k → k < 63 → uses e k = false) : usedTo e j = usedL e := by
  have : ∀ d, j + d ≤ 63 → usedTo e (j + d) = usedTo e j := fun d => by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, usedTo_succ, ih (by omega), h (j + d) (by omega) (by omega), ite_eq_right (by decide), List.append_nil]
  have q := this (63 - j) (by omega)
  rw [show j + (63 - j) = 63 by omega] at q
  exact q.symm

theorem usedTo_len (e : Expr) (j : Nat) : (usedTo e j).length ≤ j := by
  unfold usedTo; exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

theorem RefsM.snoc {p : MSt} {ws : List W} {Vs : List Val} (h : RefsM p I fs ws Vs) {w : W} {V : Val} (q : RefM p I fs w V) : RefsM p I fs (ws ++ [w]) (Vs ++ [V]) := by
  refine ⟨by rw [List.length_append, List.length_append, h.1]; rfl, fun j w' V' a c => ?_⟩
  by_cases hj : j < ws.length
  · rw [List.getElem?_append_left hj] at a
    rw [List.getElem?_append_left (by rw [← h.1]; exact hj)] at c
    exact h.2 j w' V' a c
  · have h1 := (List.getElem?_eq_some_iff.mp a).1
    rw [List.length_append, List.length_singleton] at h1
    obtain rfl : j = ws.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at a
    rw [h.1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at c
    obtain rfl := Option.some.inj a
    obtain rfl := Option.some.inj c
    exact q

/-- **The references of the variables that `e` uses**, stable, in order, on the scratch stack; or one of them has no stable one and the answer is 0. -/
theorem stab_loop (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) {y inst Mw xn kk p r : W} {ii : Nat} {e : Expr} {l : List Val}
    (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hv0 : VOK fs v0) (hN : s.clock ≤ N) (hy : EnvM ty.pool.ms.at_ I fs y ii l) (hov : Mw.toNat < 2 ^ 63)
    (hbit : ∀ j : Nat, j < 63 → (Mw >>> j &&& 1 = 0 ↔ uses e j = false)) {Q : SR → St σ → Prop}
    (hQ : ∀ ty' I' fs' s' (R : List W) (mm jj : W), MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' (slot4 b R.length) s' I' fs' → s'.clock ≤ N → R.length ≤ 63 →
      RefsM ty'.pool.ms.at_ I' fs' R ((usedL e).map (NM.slot l)) → (∀ (t : Nat) w, R[t]? = some w → ld32 C s'.mem (slot4 b t) = some w) → Q (.norm [slot4 b R.length, b, mm, jj, inst, Mw, y, xn, kk, p, r]) s')
    (hQ0 : ∀ ty' I' fs' s', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I' fs' → Q (.retv 0) s') :
    wp (PM.while (fun x1 _ => some (x1.getD 2 0)) (fun x => (if x.getD 2 0 &&& 1 = 0 then PM.pure (SR.norm x) else (Nm.l_m_look C (x.getD 3 0) (x.getD 6 0)).call (fun w => PM.popS List.tail
        ((if w >>> (30 : Nat) = 1 then PM.ev (fun s : St σ => ld32 C s.mem (265214230528 + (w &&& 1073741823) <<< (3 : Nat))) fun v => if v = 5 then PM.ev (fun s : St σ => ld32 C s.mem (265214230528 + (w &&& 1073741823) <<< (3 : Nat) + 12)) fun v =>
          PM.pure (SR.norm (v :: x)) else PM.pure (SR.norm (w :: x)) else PM.pure (SR.norm (w :: x))).seqS fun x => ((Fd C Nm.prog (nm [109, 95, 115, 116, 97, 98]) [x.getD 0 0]).call (fun w => PM.pure (SR.norm (x.set 0 w))) PM.throw).seqS fun x =>
          if x.getD 0 0 = 0 then PM.upd (fun m => st64 C m 68719477760 (x.getD 2 0)) (PM.pure (SR.retv 0)) else if 148176367616 ≤ x.getD 1 0 then PM.throw (nm [69, 114, 114]) 11 else
            PM.upd (fun m => st32 C m (x.getD 1 0) (x.getD 0 0)) (PM.upd (fun m => st64 C m 68719477760 ((x.set 1 (x.getD 1 0 + 4)).getD 1 0)) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4))))))) PM.throw).seqS
          fun x => PM.pure (SR.norm ((x.set 2 (x.getD 2 0 >>> (1 : Nat))).set 3 (x.getD 3 0 + 1))))
      [b, b, Mw, 0, inst, Mw, y, xn, kk, p, r]) Q X s := by
  have hb := h.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have sn : ∀ j, j ≤ 64 → (slot4 b j).toNat = b.toNat + 4 * j := fun j hj => slot4_toNat (n := 64) (by omega) hj
  have s0 : slot4 b 0 = b := BitVec.eq_of_toNat_eq (by rw [sn 0 (by omega)]; omega)
  refine wp_while (fun xs s1 => ∃ (j : Nat) (R : List W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), xs = [slot4 b R.length, b, Mw >>> j, nw j, inst, Mw, y, xn, kk, p, r] ∧ j ≤ 63 ∧ s1.clock ≤ N ∧
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 (slot4 b R.length) s1 I1 fs1 ∧ RefsM ty1.pool.ms.at_ I1 fs1 R ((usedTo e j).map (NM.slot l)) ∧
    ∀ (t : Nat) w, R[t]? = some w → ld32 C s1.mem (slot4 b t) = some w) ?_
    ⟨0, [], ty, I, fs, by show _ = [slot4 b 0, _, _, _, _, _, _, _, _, _, _]; rw [s0, BitVec.ushiftRight_zero]; rfl, by omega, hN, by show MStep _ _ _ _ _ _ _ _ _ _ _ _ (slot4 b 0) _ _ _; rw [s0]; exact h.refl b,
      ⟨rfl, fun j w V q => by simp at q⟩, fun t w q => by simp at q⟩
  rintro xs s1 ⟨j, R, ty1, I1, fs1, rfl, hj, hc1, hm, hR, hW⟩
  have hwf := h.pre.wf
  have hwf1 := hm.pre.pre.wf
  have hRl : R.length ≤ j := by have := usedTo_len e j; have := hR.1; rw [List.length_map] at this; omega
  refine ⟨Mw >>> j, rfl, fun q => ?_, fun q => ?_⟩
  · refine hQ ty1 I1 fs1 s1 R _ _ hm hc1 (by omega) ?_ hW
    rw [← usedTo_all hj fun k k1 k2 => (hbit k k2).mp (bit_word.mpr (shr_zero q k1))]; exact hR
  · have hj' : j < 63 := by
      rcases Nat.lt_or_ge j 63 with c | c
      · exact c
      · obtain rfl : j = 63 := by omega
        refine absurd (BitVec.eq_of_toNat_eq ?_) q
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0 : W).toNat = 0 from rfl]; omega
    have hjn : (nw j).toNat = j := nw_toNat (by omega)
    have e2 : ∀ sp : W, (([sp, b, Mw >>> j, nw j, inst, Mw, y, xn, kk, p, r].set 2 (Mw >>> j >>> (1 : Nat))).set 3 (nw j + 1)) = [sp, b, Mw >>> (j + 1), nw (j + 1), inst, Mw, y, xn, kk, p, r] := fun sp => by
      show [sp, b, Mw >>> j >>> (1 : Nat), nw j + 1, inst, Mw, y, xn, kk, p, r] = _
      rw [← BitVec.shiftRight_add, show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]
    refine wp_seqS (wp_ite (fun q0 => wp_pure (wp_pure ?_)) fun q0 => ?_)
    · -- not used
      have hu := (hbit j hj').mp q0
      refine ⟨j + 1, R, ty1, I1, fs1, e2 _, hj', Nat.le_trans (Nat.sub_le _ _) hc1, hm.trans (hm.pre.same (Sx := Sx) (v0 := v0) (slot4 b R.length) (s' := s1.dec) rfl rfl) (by rw [sn _ (by omega)]; omega), ?_, hW⟩
      rw [usedTo_succ, hu, ite_eq_right (by decide), List.append_nil]; exact hR
    have hu : uses e j = true := by
      cases c : uses e j with
      | true => rfl
      | false => exact absurd ((hbit j hj').mpr c) q0
    obtain ⟨σm, mp, ep, sh, hle, hMW, hmp⟩ := hm.pre.open H.ma
    have hy1 := (hm.env hwf hy).up hle hwf1
    refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hc1) (fun _ => m_look_wp (s := s1.dec.dec) hm.pre.pre.dec.dec hMW (k := nw j) (by omega) hy1) fun w s2 hc2 hw => ?_
    obtain ⟨a1, a2, a3⟩ := hw
    rw [hjn] at a3
    have a1 : s2.mem = s1.mem := a1
    have hp2 := hm.pre.pin (Sx := Sx) (v0 := v0) (s' := s2) H.env H.ma hle hMW hmp a1 a2
    have hwf2 := hp2.pre.pre.wf
    have hsp := sn R.length (by omega)
    -- the stable reference of an evaluated cell is followed
    refine wp_popS (wp_seqI (fun ys s3 => s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ N ∧ ∃ w', ys = [w', slot4 b R.length, b, Mw >>> j, nw j, inst, Mw, y, xn, kk, p, r] ∧ RefM σm I1 fs1 w' (NM.slot l j)) ?_ ?_)
    · refine wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl, hc2, w, rfl, a3⟩
      have q1 := is_cell.mp q1
      generalize NM.slot l j = V at a3 ⊢
      cases a3 with
      | lit h1 h2 => omega
      | val hv hx => have := hm.pre.pre.v28 hv; subst hx; omega
      | @cell i _ z hi hx hσ =>
      subst hx
      obtain ⟨hob, -⟩ := hMW.at hσ
      rw [madr hi, MA12 hi]
      have a3 : RefM σm I1 fs1 (cref i) V := .cell hi rfl hσ
      rcases hob with ⟨-, k1, x, y', r0, n, ii', l', b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ | ⟨c, ls, r0, as, Ds, b0, -⟩
      · refine wp_ev (by show ld32 C s2.mem _ = _; rw [a1]; exact b0) (wp_ite (fun c5 => wp_ev (by show ld32 C s2.mem _ = _; rw [a1]; exact b3) (wp_pure ⟨rfl, rfl, hc2, r0, rfl, ?_⟩)) fun _ => wp_pure ⟨rfl, rfl, hc2, _, rfl, a3⟩)
        subst c5
        rcases b8 with ⟨c | c, -⟩ | ⟨-, c⟩ | ⟨c | c | c, -⟩
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact c
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
      · exact wp_ev (by show ld32 C s2.mem _ = _; rw [a1]; exact b0) (wp_ite (fun c5 => absurd c5 (by decide)) fun _ => wp_pure ⟨rfl, rfl, hc2, _, rfl, a3⟩)
    rintro ys s3 ⟨f1, f2, hc3, w', rfl, hw'⟩
    have hp3 := hp2.trans (hp2.pre.same (Sx := Sx) (v0 := v0) (slot4 b R.length) (s' := s3) f1 f2) (Nat.le_refl _)
    refine wp_seqS ?_
    rw [Fd_mstab hctx]
    refine wp_callC hc3 (fun hc => M.stab v0 _ _ s3.dec I1 fs1 w' _ ⟨hc, hp3.pre.dec, hm.vok hv0⟩ hw') fun w2 s4 hc4 hw2 => wp_pure ?_
    obtain ⟨ty4, I4, fs4, hm4, hw2⟩ := hw2
    have hm4 := hp3.trans hm4 (Nat.le_refl _)
    have ho := hm4.pre.pre.ss
    have hm5 := hm.trans hm4 (by omega)
    refine wp_ite (fun q2 => ?_) fun q2 => ?_
    · -- one without
      refine wp_st64 (by exact ho.2) (wp_pure ?_)
      obtain ⟨hs2, -⟩ := hm4.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s4 with mem := upd1 s4.mem GSS b }) H.env hb rfl rfl
      exact hQ0 _ _ _ _ (hm5.trans hs2 (Nat.le_refl _))
    have hw2 := hw2.resolve_left q2
    have h32 := (hm4.pre.pre.ref32 hw2).1
    refine wp_ite (fun _ => wp_throw (hX _)) fun q3 => ?_
    have q3 : ¬ (148176367616 : W).toNat ≤ (slot4 b R.length).toNat := q3
    rw [show (148176367616 : W).toNat = 148176367616 from rfl] at q3
    obtain ⟨m', g1, g2, g3, -, g5⟩ := hm4.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := slot4 b R.length) H.env (by omega) (by omega) (by omega) (by omega) w2
    rw [lo32_small h32] at g2
    have e4 : slot4 b R.length + 4 = slot4 b (R ++ [w2]).length := by rw [List.length_append]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hsp, sn _ (by simp only [List.length_singleton]; omega), show (4 : W).toNat = 4 from rfl, List.length_singleton]; omega)
    have hs' := sn (R ++ [w2]).length (by rw [List.length_append, List.length_singleton]; omega)
    have hlen' : (R ++ [w2]).length = R.length + 1 := by rw [List.length_append]; rfl
    have hp6 := g5 { s4 with mem := m' } rfl rfl
    obtain ⟨hs7, hr7⟩ := hp6.pre.top (Sx := Sx) (v0 := v0) (kb := b) (b' := slot4 b (R ++ [w2]).length) (s' := { s4 with mem := upd1 m' GSS (slot4 b (R ++ [w2]).length) }) H.env ⟨by omega, by omega, by omega⟩ rfl rfl
    have hm7 := (hm5.trans hp6 (Nat.le_refl _)).trans hs7 (Nat.le_refl _)
    refine wp_upd (by exact g1) (wp_st64 (by exact ho.2) (wp_pure ?_))
    refine wp_pure (X := X) ?_
    show loopQ _ _ (.norm (([slot4 b R.length + 4, b, Mw >>> j, nw j, inst, Mw, y, xn, kk, p, r].set 2 (Mw >>> j >>> (1 : Nat))).set 3 (nw j + 1))) (⟨upd1 m' GSS (slot4 b R.length + 4), s4.clock, s4.ffi⟩ : St σ)
    rw [e2, e4]
    refine ⟨j + 1, R ++ [w2], ty4, I4, fs4, rfl, hj', hc4, hm7, ?_, fun t w q => ?_⟩
    · rw [usedTo_succ, ite_eq_left hu, List.map_append]
      exact RefsM.snoc (hm4.refs hwf1 hR) hw2
    · have ht := (List.getElem?_eq_some_iff.mp q).1
      have et := sn t (by omega)
      rw [hr7 _ (by omega) (by omega)]
      by_cases c : t < R.length
      · rw [List.getElem?_append_left c] at q
        rw [show ld32 C ({ s4 with mem := m' } : St σ).mem _ = _ from g3 _ (by omega) (ne_of_toNat (by omega)), hm4.keep _ (by omega) (by omega) (by omega)]; exact hW t w q
      · obtain rfl : t = R.length := by omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at q
        obtain rfl := Option.some.inj q
        exact g2

/-- A cell with a node under an environment gets another kind. -/
theorem CloM.re {p : MSt} {m m' : W → W} {i : Nat} {V : Val} (h : CloM C p m I fs i V) {k r : W} (h0 : ld32 C m' (MA i 0) = some k) (h1 : ld32 C m' (MA i 1) = ld32 C m (MA i 1)) (h2 : ld32 C m' (MA i 2) = ld32 C m (MA i 2))
    (h3 : ld32 C m' (MA i 3) = some r) (hd : (k = 3 ∨ k = 7) ∧ (∃ R, RefM p I fs r R ∧ Fact fs V R) ∨ k = 5 ∧ RefM p I fs r V ∨ (k = 0 ∨ k = 1 ∨ k = 4) ∧ (r = 0 ∨ ∃ v, VOK fs v ∧ r = I.V v ∧ FEqv fs V (absV fs v))) :
    CloM C p m' I fs i V := by
  obtain ⟨k1, x, y, r1, n, ii, l, -, a1, a2, -, a4, a5, a6, a7, -⟩ := h
  exact ⟨k, x, y, r, n, ii, l, h0, h1.trans a1, h2.trans a2, h3, a4, a5, a6, a7, hd⟩

/-- A cell of two units is no constant. -/
theorem ObjOK.clo2 {p : MSt} {m : W → W} {i : Nat} {V : Val} (h : ObjOK C p m I fs i ⟨.cell V, 2⟩) : CloM C p m I fs i V := by
  rcases h with ⟨-, h⟩ | ⟨c, ls, r, as, Ds, -, -, -, -, -, -, -, -, -, a9, -⟩
  · exact h
  · omega

/-- The words of a kind that has a result or none. -/
theorem CloM.kinds {p : MSt} {m : W → W} {i : Nat} {V : Val} (h : CloM C p m I fs i V) : ∃ k r, ld32 C m (MA i 0) = some k ∧ ld32 C m (MA i 3) = some r ∧
    ((k = 3 ∨ k = 7) ∧ (∃ R, RefM p I fs r R ∧ Fact fs V R) ∨ k = 5 ∧ RefM p I fs r V ∨ (k = 0 ∨ k = 1 ∨ k = 4) ∧ (r = 0 ∨ ∃ v, VOK fs v ∧ r = I.V v ∧ FEqv fs V (absV fs v))) := by
  obtain ⟨k1, x, y, r1, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨k1, r1, a0, a3, a8⟩

/-- **A row of a closure that has the key** denotes the same. -/
theorem crow_det (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {p : MSt} {m : W → W} {i : Nat} {E : MEnt} (ho : ObjOK C p m I fs i E) (hk : (∃ S tr, E.obj = .row S tr) ∨ ∃ V, E.obj = .crow V)
    {a ii : Nat} {l : List Val} {w tr' : W} {R : List W} (ha : a < fs.nodes.size) (haN : 2 ^ 31 ≤ (I.N a).toNat) (hii : ii < 2 ^ 32) (hRl : R.length < 2 ^ 32) (hw : RowW C m i w tr' (I.N a) (nw ii) R)
    (hR : RefsM p I fs R ((usedL (absN fs.atoms fs.nodes a)).map (NM.slot l))) (huse : ∀ k, uses (absN fs.atoms fs.nodes a) k = true → k < 63) (h0 : w ≠ 0) :
    RefM p I fs w (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) ∧ ∃ j, j < 2 ^ 29 ∧ w = cref j := by
  obtain ⟨o, z⟩ := E
  rcases hk with ⟨S, tr, rfl⟩ | ⟨V, rfl⟩
  · obtain ⟨c, ls, r, as, Ds, a1, a2, a3, a4, a5, a6, a7, -⟩ := ho
    have := congrArg BitVec.toNat (Option.some.inj (a3.symm.trans hw.r2))
    rw [nw_toNat (by omega)] at this; omega
  · obtain ⟨n, ii', l', r, as, a1, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ := ho
    obtain rfl := h.N_inj (by rw [← h.nsz.1]; exact a7) (by rw [← h.nsz.1]; exact ha) (Option.some.inj (a3.symm.trans hw.r2))
    obtain rfl := nw_inj a9 hii (Option.some.inj (a4.symm.trans hw.r3))
    have hl : as.length = R.length := by
      have e1 := b2.1
      rw [List.length_map] at e1
      have e2 : (usedL (absN fs.atoms fs.nodes n)).length ≤ 63 := usedTo_len _ 63
      exact nw_inj (by omega) hRl (Option.some.inj (a5.symm.trans hw.r4))
    have he : as = R := by
      refine List.ext_getElem? fun j => ?_
      by_cases c : j < as.length
      · have x1 : as[j]? = some as[j] := List.getElem?_eq_getElem c
        have x2 : R[j]? = some (R[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [x1, x2]; exact (a6 j _ x1).symm.trans (hw.r5 j _ x2)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst he
    obtain rfl := Option.some.inj (a1.symm.trans hw.r0)
    have hs := h.refs_det b2 hR
    have hV : V = clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii') l := by
      rw [b3]
      refine NM.clo_congr (fun _ => rfl) fun k hk => ?_
      exact List.map_inj_left.mp hs k (List.mem_filter.mpr ⟨List.mem_range.mpr (huse k hk), hk⟩)
    rw [← hV]
    exact b4.resolve_left h0

/-- **The key words are copied** from the scratch stack to the free end of the heap (word 5 on), and their hash is made. -/
theorem stab_copy (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) {mp : Nat} (hmp : mp + 64 ≤ 520093696) (hb : TopOK b) {R : List W} (hR : R.length ≤ 63)
    (hbh : b.toNat + 4 * R.length ≤ SSE + 128) (h0 : W) (rest : List W) (hrd : ∀ (t : Nat) w, R[t]? = some w → ld32 C s.mem (slot4 b t) = some w) {Q : SR → St σ → Prop}
    (hQ : ∀ (h' : W) (s' : St σ), s'.ffi = s.ffi → s'.clock ≤ s.clock → WordsM C s'.mem mp 5 R → (∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → s'.mem q = s.mem q) → Q (.norm (slot4 b R.length :: MA mp (5 + R.length) :: h' :: slot4 b R.length :: b :: rest)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 ≠ x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s : St σ => ld32 C s.mem (x.getD 0 0)) fun v => PM.upd (fun m => st32 C m (x.getD 1 0) v)
        (PM.pure (SR.norm (((x.set 2 ((x.getD 2 0 ^^^ v) * 14029467366897019727)).set 0 (x.getD 0 0 + 4)).set 1 (x.getD 1 0 + 4)))))
      (b :: MA mp 5 :: h0 :: slot4 b R.length :: b :: rest)) Q X s := by
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hbl := hb.lo; have hba := hb.al
  have sn : ∀ j, j ≤ 64 → (slot4 b j).toNat = b.toNat + 4 * j := fun j hj => slot4_toNat (n := 64) (by omega) hj
  have s0 : slot4 b 0 = b := BitVec.eq_of_toNat_eq (by rw [sn 0 (by omega)]; omega)
  refine wp_while (fun xs s1 => ∃ (j : Nat) (h' : W), xs = slot4 b j :: MA mp (5 + j) :: h' :: slot4 b R.length :: b :: rest ∧ j ≤ R.length ∧ s1.ffi = s.ffi ∧ s1.clock ≤ s.clock ∧
    WordsM C s1.mem mp 5 (R.take j) ∧ ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → s1.mem q = s.mem q) ?_
    ⟨0, h0, by rw [s0], Nat.zero_le _, rfl, Nat.le_refl _, fun t w q => by simp at q, fun _ _ => rfl⟩
  rintro xs s1 ⟨j, h', rfl, hj, hf, hc, hw, hs⟩
  refine ⟨if slot4 b j ≠ slot4 b R.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have e : slot4 b j = slot4 b R.length := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    have e := congrArg BitVec.toNat e
    rw [sn _ (by omega), sn _ (by omega)] at e
    obtain rfl : j = R.length := by omega
    rw [List.take_length] at hw
    exact hQ h' s1 hf hc hw hs
  · have hj' : j < R.length := by
      rcases Nat.lt_or_ge j R.length with c | c
      · exact c
      · obtain rfl : j = R.length := by omega
        rw [ite_eq_right (fun c => c rfl)] at q; exact absurd rfl q
    have hx : R[j]? = some R[j] := List.getElem?_eq_getElem hj'
    have hr : ld32 C s1.mem (slot4 b j) = some R[j] := by
      rw [← hrd j _ hx]
      have := sn j (by omega)
      exact ld32_congr (by omega) (hs _ (by rw [Memo.align8_toNat]; omega))
    obtain ⟨m', g1, g2, g3, g4⟩ := st32_obj (m := s1.mem) hdom (i := mp) (k := 5 + j) (z := 64) (by omega) (by omega) (by omega) R[j]
    refine wp_ev (by exact hr) (wp_upd (by exact g1) (wp_pure (?_ : ∃ _, _)))
    refine ⟨j + 1, (h' ^^^ R[j]) * 14029467366897019727, ?_, hj', hf, Nat.le_trans (Nat.sub_le _ _) hc, fun t w qt => ?_, fun q hq => ?_⟩
    · show (slot4 b j + 4) :: (MA mp (5 + j) + 4) :: (h' ^^^ R[j]) * 14029467366897019727 :: slot4 b R.length :: b :: rest = _
      rw [show slot4 b j + 4 = slot4 b (j + 1) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, sn _ (by omega), sn _ (by omega), show (4 : W).toNat = 4 from rfl]; omega), show MA mp (5 + j) + 4 = MA mp (5 + (j + 1)) from MA_add (d := 1) (by omega)]
    · have ht := (List.getElem?_eq_some_iff.mp qt).1
      rw [List.length_take] at ht
      rw [List.getElem?_take_of_lt (by omega)] at qt
      by_cases c : t = j
      · subst c
        obtain rfl := Option.some.inj (hx.symm.trans qt)
        rw [show ld32 C ({ s1 with mem := m' } : St σ).mem _ = _ from g2, lo32_small (ld32_lt (by have := sn t (by omega); omega) hr)]
      · rw [show ld32 C ({ s1 with mem := m' } : St σ).mem _ = _ from g3 (5 + t) (by omega) (by omega)]
        exact hw t w (by rw [List.getElem?_take_of_lt (by omega)]; exact qt)
    · exact (g4 q fun c => hq ⟨c.1, by omega⟩).trans (hs q hq)

/-- **A cell gets another kind and another result.** -/
theorem cell_set (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) {p : MSt} {mp i : Nat} {ep sh : W} {m : W → W} {V : Val} (hW : MW C p mp ep sh m I fs) (hwf : fs.WF)
    (hi : i < 2 ^ 29) (hp : p i = some ⟨.cell V, 2⟩) {k r : W} (h32 : k.toNat < 2 ^ 32 ∧ r.toNat < 2 ^ 32)
    (hd : (k = 3 ∨ k = 7) ∧ (∃ R, RefM p I fs r R ∧ Fact fs V R) ∨ k = 5 ∧ RefM p I fs r V ∨ (k = 0 ∨ k = 1 ∨ k = 4) ∧ (r = 0 ∨ ∃ v, VOK fs v ∧ r = I.V v ∧ FEqv fs V (absV fs v))) :
    ∃ m1 m2, st32 C m (MA i 0) k = some m1 ∧ st32 C m1 (MA i 3) r = some m2 ∧ MW C p mp ep sh m2 I fs ∧ (∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + 2)) → m1 q = m q) ∧
      (∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + 2)) → m2 q = m q) := by
  obtain ⟨ho, r1, r2, r3⟩ := hW.at hp
  have hhi := hW.hi
  have r3 : i + 2 ≤ mp := r3
  obtain ⟨m1, g1, g2, g3, g4⟩ := st32_obj (m := m) hdom hi (show 0 < 2 * 2 by decide) (by omega) k
  obtain ⟨m2, f1, f2, f3, f4⟩ := st32_obj (m := m1) hdom hi (show 3 < 2 * 2 by decide) (by omega) r
  rw [lo32_small h32.1] at g2
  rw [lo32_small h32.2] at f2
  have hs : ∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + 2)) → m2 q = m q := fun q hq => (f4 q hq).trans (g4 q hq)
  refine ⟨m1, m2, g1, f1, hW.poke hwf hp hs (.inl ⟨rfl, ho.clo2.re (k := k) (r := r) ((f3 0 (by decide) (by decide)).trans g2) ((f3 1 (by decide) (by decide)).trans (g3 1 (by decide) (by decide)))
    ((f3 2 (by decide) (by decide)).trans (g3 2 (by decide) (by decide))) f2 hd⟩), g4, hs⟩

/-- **A cell gets another kind.** -/
theorem cell_kind (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) {p : MSt} {mp i : Nat} {ep sh : W} {m : W → W} {V : Val} (hW : MW C p mp ep sh m I fs) (hwf : fs.WF)
    (hi : i < 2 ^ 29) (hp : p i = some ⟨.cell V, 2⟩) {k r : W} (h32 : k.toNat < 2 ^ 32) (h3 : ld32 C m (MA i 3) = some r)
    (hd : (k = 3 ∨ k = 7) ∧ (∃ R, RefM p I fs r R ∧ Fact fs V R) ∨ k = 5 ∧ RefM p I fs r V ∨ (k = 0 ∨ k = 1 ∨ k = 4) ∧ (r = 0 ∨ ∃ v, VOK fs v ∧ r = I.V v ∧ FEqv fs V (absV fs v))) :
    ∃ m1, st32 C m (MA i 0) k = some m1 ∧ MW C p mp ep sh m1 I fs ∧ (∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + 2)) → m1 q = m q) := by
  obtain ⟨ho, r1, r2, r3⟩ := hW.at hp
  have hhi := hW.hi
  have r3 : i + 2 ≤ mp := r3
  obtain ⟨m1, g1, g2, g3, g4⟩ := st32_obj (m := m) hdom hi (show 0 < 2 * 2 by decide) (by omega) k
  rw [lo32_small h32] at g2
  exact ⟨m1, g1, hW.poke hwf hp g4 (.inl ⟨rfl, ho.clo2.re (k := k) (r := r) g2 (g3 1 (by decide) (by decide)) (g3 2 (by decide) (by decide)) ((g3 3 (by decide) (by decide)).trans h3) hd⟩), g4⟩

/-- **The row of a closure gets its reference.** -/
theorem crow_set (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) {p : MSt} {mp i j z : Nat} {ep sh : W} {m : W → W} {V : Val} (hW : MW C p mp ep sh m I fs) (hwf : fs.WF)
    (hi : i < 2 ^ 29) (hp : p i = some ⟨.crow V, z⟩) (hj : j < 2 ^ 29) (hr : RefM p I fs (cref j) V) :
    ∃ m1, st32 C m (MA i 0) (cref j) = some m1 ∧ MW C p mp ep sh m1 I fs ∧ (∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + z)) → m1 q = m q) := by
  obtain ⟨ho, r1, r2, r3⟩ := hW.at hp
  have hhi := hW.hi
  have r3 : i + z ≤ mp := r3
  have r2 : 0 < z := r2
  obtain ⟨m1, g1, g2, g3, g4⟩ := st32_obj (m := m) (z := z) hdom hi (show 0 < 2 * z by omega) (by omega) (cref j)
  rw [lo32_small (by rw [cref_toNat (by omega)]; omega)] at g2
  refine ⟨m1, g1, hW.poke hwf hp g4 ?_, g4⟩
  obtain ⟨n, ii, l, r, as, a1, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ := ho
  refine ⟨n, ii, l, cref j, as, g2, (g3 2 (by omega) (by decide)).trans a3, (g3 3 (by omega) (by decide)).trans a4, (g3 4 (by omega) (by decide)).trans a5, fun t w q => ?_, a7, a8, a9, b1, b2, b3, .inr ⟨hr, j, hj, rfl⟩⟩
  have := (List.getElem?_eq_some_iff.mp q).1
  exact (g3 (5 + t) (by omega) (by omega)).trans (a6 t w q)

theorem or31 {x : W} (h : 2 ^ 31 ≤ x.toNat) (h' : x.toNat < 2 ^ 32) : x ||| 2147483648 = x := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_or, show (2147483648 : W).toNat = 2 ^ 31 from rfl]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or]
  by_cases c : j = 31
  · subst c
    have : x.toNat.testBit 31 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; omega
    rw [this, Bool.true_or]
  · rw [Nat.testBit_two_pow_of_ne (fun e => c e.symm), Bool.or_false]

theorem RefM.cell_inv (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {p : MSt} {j : Nat} {V : Val} (hj : j < 2 ^ 29) (q : RefM p I fs (cref j) V) : ∃ z, p j = some ⟨.cell V, z⟩ := by
  have cj := cref_toNat (i := j) (by omega)
  generalize hr : cref j = r at q cj
  cases q with
  | lit h1 h2 => omega
  | val hv hx => have := h.v28 hv; subst hx; omega
  | @cell i _ z hi hx hσ =>
    have ci := cref_toNat (i := i) (by omega)
    rw [hx] at cj
    obtain rfl : i = j := by omega
    exact ⟨z, hσ⟩

/-- **`m_stab`** at the next clock. -/
theorem stab_succ (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) : StabAt (lvlSvc hctx hD hX slot S) T Sx nn (N + 1) := by
  intro v0 ty b s I fs r V h hr
  have hN : s.clock ≤ N := Nat.lt_succ_iff.mp h.clk
  have hwf := h.wf
  have hP := h.pre.pre
  unfold Nm.l_m_stab
  show wp (Nm.s_m_stab C _).1 _ _ _
  dsimp only [Nm.s_m_stab]
  have self : ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (fun x σm I' fs' => x = 0 ∨ RefM σm I' fs' x V) r s1 :=
    fun s1 e1 e2 => ⟨ty, I, fs, h.pre.same (Sx := Sx) (v0 := v0) b e1 e2, .inr hr⟩
  refine wp_ite (fun _ => wp_pure (self _ rfl rfl)) fun q => ?_
  have q := is_cell.mp (Decidable.byContradiction q)
  have hr0 := hr
  cases hr with
  | lit h1 h2 => omega
  | val hv hx => have := hP.v28 hv; subst hx; omega
  | @cell i _ z hi hx hσ =>
  subst hx
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  have hσ' := hle _ _ hσ
  have hpin := fun (s' : St σ) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) => h.pre.pin (Sx := Sx) (v0 := v0) (s' := s') H.env H.ma hle hW hmp e1 e2
  obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ'
  have r2 : 0 < z := r2
  have r3 : i + z ≤ mp := r3
  have hhi := hW.hi
  rw [madr hi]
  rcases hob with ⟨rfl, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, rfl, a6, hV, a8⟩ | ⟨c, ls, r0, as, Ds, a0, -⟩
  rotate_left
  · exact wp_ev (by exact a0) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS (wp_seqS (wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => wp_pure (self _ rfl rfl)) fun q => absurd (by decide) q)))
  refine wp_ev (by exact a0) (wp_ite (fun q5 => ?_) fun q5 => ?_)
  · subst q5
    refine wp_ev (by show ld32 C _ (MA i 0 + 12) = _; rw [MA12 hi]; exact a3) (wp_pure ⟨_, I, fs, hpin s rfl rfl, .inr ?_⟩)
    rcases a8 with ⟨c | c, -⟩ | ⟨-, c⟩ | ⟨c | c | c, -⟩
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact c
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
  refine wp_retS (wp_seqI (fun ys s3 => s3 = s ∧ ys = [k, MA i 0, cref i]) ?_ ?_)
  · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ite (fun _ => wp_pure (self _ rfl rfl)) fun _ => wp_pure ⟨rfl, rfl⟩
  rintro ys s3 ⟨rfl, rfl⟩
  -- the node, its environment, its mask
  obtain ⟨w, Mw, w1, hMw, w2⟩ := hP.maskW a4
  obtain ⟨_, fl, -, l1, -, l2⟩ := hP.maskRd a4
  have hNa := hP.N32 (n := n) (by rw [← hP.nsz.1]; exact a4)
  have hNl : 2 ^ 31 ≤ (I.N n).toNat := by obtain ⟨cells, hp, -⟩ := hP.far; exact hp.evm.nod.lo n (by rw [← hp.evm.nod.sz]; exact a4)
  have hin : ii < fs.atoms.nin := a6.nin hwf
  refine wp_ev (by show ld32 C _ (MA i 0 + 4) = _; rw [MA4 hi]; exact a1) (wp_ev (by show ld32 C _ (MA i 0 + 8) = _; rw [MA8 hi]; exact a2) (wp_ev (by exact w1) (wp_popS (wp_seqS ?_))))
  refine mask_rd (A := fun v => PM.pure (SR.norm [v, y, I.N n, k, MA i 0, cref i])) w2 (ld32_lt (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) w1) (fun hov => wp_pure ?_) fun c => wp_pure ⟨ty, I, fs, h.pre.refl b, .inl rfl⟩
  obtain ⟨hkeep, hbit⟩ := hMw.narrow hov
  have huse : ∀ j, uses (absN fs.atoms fs.nodes n) j = true → j < 63 := fun j hj => (hkeep j (NM.uses_iff'.mp hj).1.1).1
  refine wp_ev (by exact l1) (wp_popS (wp_seqI (fun ys s4 => s4.mem = s3.mem ∧ s4.ffi = s3.ffi ∧ s4.clock ≤ N ∧ ∃ ii', ys = [nw ii', Mw, y, I.N n, k, MA i 0, cref i] ∧ ii' < fs.atoms.nin ∧ ii' < 2 ^ 32 ∧ V = clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii') l) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨rfl, rfl, hN, 0, rfl, by omega, by decide, ?_⟩) fun _ => ?_
    · rw [hV]; exact NM.clo_congr (fun c => by rw [l2.mp q] at c; exact nomatch c) fun _ _ => rfl
    · refine wp_callC (N := N) hN (fun _ => m_inst_wp (s := s3.dec) hP.dec hW a6) fun w s4 hc4 hw => ?_
      obtain ⟨e1, e2, rfl, e3⟩ := hw
      exact wp_pure ⟨e1, e2, hc4, ii, rfl, hin, e3, hV⟩
  rintro ys s4 ⟨e1, e2, hc4, ii', rfl, hin', hii', hV'⟩
  have hp4 := hpin s4 e1 e2
  have ho := hp4.pre.pre.ss
  refine wp_ev (by exact ho.1) (wp_popS (wp_seqS ?_))
  refine stab_loop (N := N) H M hp4.pre h.v0 hc4 (a6 : EnvM σm I fs y ii l) (top_word.mp hov) hbit (fun ty5 I5 fs5 s5 R mm jj hm5 hc5 hRl hR hRw => ?_) fun ty5 I5 fs5 s5 hm5 => ⟨ty5, I5, fs5, hp4.trans hm5 (Nat.le_refl _), .inl rfl⟩
  -- the key is copied
  have hm5 := hp4.trans hm5 (Nat.le_refl _)
  have h5 := hm5.pre
  have hwf5 := h5.pre.wf
  have hb := hP.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hth := h5.pre.top.hi
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have sn : (slot4 b R.length).toNat = b.toNat + 4 * R.length := slot4_toNat (n := R.length) (by omega) (Nat.le_refl _)
  obtain ⟨p5, mp5, ep5, sh5, hle5, hW5, hmp5⟩ := h5.open H.ma
  have hhi5 := hW5.hi
  have hσ5 : p5 i = some ⟨.cell V, 2⟩ := hle5 _ _ (hm5.pm _ _ hσ)
  have hlt := hm5.later
  have eN : absN fs5.atoms fs5.nodes n = absN fs.atoms fs.nodes n := hlt.absN hwf a4
  have eI : fs5.atoms.inst ii' = fs.atoms.inst ii' := hlt.atoms.inst ii' hin'
  have hn5 : n < fs5.nodes.size := by rw [hm5.nodes]; exact a4
  have eNn : I5.N n = I.N n := congrFun hm5.ext.N n
  have hmp5' : (nw mp5).toNat = mp5 := nw_toNat (by omega)
  refine wp_ev (by exact hmp5) (wp_ev (by exact hmp5) (wp_ite (fun _ => wp_throw (hX _)) fun qm => wp_popS (wp_seqS ?_)))
  have hm64 : mp5 + 64 ≤ 520093696 := by
    have qm : ¬ (520093696 : W) < nw mp5 + 64 := qm
    rw [BitVec.lt_def, BitVec.toNat_add, hmp5', show (520093696 : W).toNat = 520093696 from rfl, show (64 : W).toNat = 64 from rfl] at qm; omega
  have eD : (265214230528 : W) + nw mp5 <<< (3 : Nat) + 20 = MA mp5 5 := by rw [MA_zero (by omega), MA20 (by omega)]
  dsimp only [List.set, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rw [eD, or31 hNl hNa]
  refine stab_copy H.dom hm64 hb hRl (by omega) _ _ hRw fun h' s6 f6 c6 hw6 hs6 => ?_
  have hG : ∀ (m : W → W) (q : W), q ≠ GSS → upd1 m GSS b q = m q := fun m q hq => upd1_ne m b hq
  have gn := GSS_nat
  refine wp_st64 (by exact ho.2) ?_
  have eR : (slot4 b R.length - b) >>> (2 : Nat) = nw R.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, sn, Nat.shiftRight_eq_div_pow, nw_toNat (by omega)]; have := b.isLt; omega
  show wp _ _ X (⟨upd1 s6.mem GSS b, s6.clock, s6.ffi⟩ : St σ)
  generalize hs7 : (⟨upd1 s6.mem GSS b, s6.clock, s6.ffi⟩ : St σ) = s7
  have m7 : s7.mem = upd1 s6.mem GSS b := by rw [← hs7]
  have f7 : s7.ffi = s5.ffi := by rw [← hs7]; exact f6
  have hs57 : ∀ q : W, ¬ (265214230528 + 8 * mp5 ≤ q.toNat ∧ q.toNat < 269509197824) → q ≠ GSS → s7.mem q = s5.mem q := fun q h1 h2 => by rw [m7, hG _ _ h2]; exact hs6 q h1
  have hW7 : MW C p5 mp5 ep5 sh5 s7.mem I5 fs5 := hW5.frame hwf5 fun q hq => hs57 q (fun c => MFreeW.not_use (.inl c) hq hhi5) (by
    rintro rfl; rcases hq with c | c | c | c | c | c | c
    · omega
    · omega
    · omega
    · have := congrArg BitVec.toNat c; have := MEPc_nat; omega
    · have := congrArg BitVec.toNat c; have := MDc_nat; omega
    · have := congrArg BitVec.toNat c; have := MSHc_nat; omega
    · have := congrArg BitVec.toNat c; have := MTNc_nat; omega)
  have hmp7 : ld64 C s7.mem MPc = some (nw mp5) := by
    unfold ld64 at hmp5 ⊢; rw [hs57 MPc (by have := MPc_nat; omega) (ne_of_toNat (by have := MPc_nat; omega))]; exact hmp5
  have hw7 : WordsM C s7.mem mp5 5 R := fun t w q => by
    have := (List.getElem?_eq_some_iff.mp q).1
    obtain ⟨u1, u2, u3, -⟩ := MA_in (i := mp5) (k := 5 + t) (z := 64) (by omega) (by omega) (by omega)
    rw [m7, ld32_congr u1 (hG _ _ (ne_of_toNat (by omega)))]; exact hw6 t w q
  have hR5 : RefsM p5 I5 fs5 R ((usedL (absN fs5.atoms fs5.nodes n)).map (NM.slot l)) := by
    rw [eN]; exact hR.mono hle5 (fun _ _ => rfl) (.refl _) hwf5
  have hV5 : V = clo (absN fs5.atoms fs5.nodes n) (fs5.atoms.inst ii') l := by rw [eN, eI]; exact hV'
  have hkeep : KeepOk s7.ffi hugeName := by rw [f7]; obtain ⟨cells, hp, -⟩ := h5.pre.far; exact hp.evm.hint.hint.2
  show wp ((Nm.l_m_row C (I.N n) (nw ii') ((slot4 b R.length - b) >>> (2 : Nat)) h' 0).call _ _) _ _ _
  rw [eR, ← eNn]
  have hz1 : (27 + 4 * R.length) / 8 ≤ 40 := by omega
  refine wp_call ((mrow_wp (s := s7.dec) (E := ⟨.crow V, (27 + 4 * R.length) / 8⟩) H.dom hwf5 hW7 hkeep hmp7 hm64 (by omega) hw7 (by rw [eNn]; exact hNa) (by rw [nw_toNat (by omega)]; exact hii') h' 0 rfl (.inr ⟨V, rfl⟩) fun m' hr' =>
    ⟨n, ii', l, 0, R, hr'.r0, hr'.r2, hr'.r3, hr'.r4, hr'.r5, hn5, Nat.lt_of_lt_of_le hin' hm5.later.atoms.nin, hii', by show 5 + R.length ≤ 2 * ((27 + 4 * R.length) / 8); omega, hR5.mono (hW7.leSet _) (fun _ _ => rfl) (.refl _) hwf5, hV5, .inl rfl⟩).imp ?_ fun _ _ _ x => wp_throw x)
  have fin : ∀ (w' : W) (s' : St σ) (p' : MSt) (mp' : Nat) (ep' sh' : W), p5.Le p' → MW C p' mp' ep' sh' s'.mem I5 fs5 → ld64 C s'.mem MPc = some (nw mp') → (∀ q, ¬ MaOwn q → s'.mem q = s7.mem q) → SameF s5.ffi s'.ffi →
      RefM p' I5 fs5 w' V → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s3 I fs b (fun x σm I' fs' => x = 0 ∨ RefM σm I' fs' x V) w' s' := fun w' s' p' mp' ep' sh' l1 l2 l3 l4 l5 l6 => by
    have ho : ∀ q, ¬ MaOwn q → q ≠ GSS → s'.mem q = s5.mem q := fun q h1 h2 => (l4 q h1).trans (hs57 q (fun c => h1 (MFreeW.own (.inl c))) h2)
    have h9 := h5.put (Sx := Sx) (v0 := v0) (kb := b) (b' := b) (s' := s') H.env H.ma l5 (fun q h1 _ h2 => ho q h1 h2) (by rw [l4 GSS (by unfold MaOwn; omega), m7]; exact upd1_self _ _ _) hb
      (fun a a1 a2 a3 => ld32_congr a2 (ho _ (by unfold MaOwn; rw [Memo.align8_toNat]; omega) (ne_of_toNat (by rw [Memo.align8_toNat]; omega)))) l2 l3 (hle5.trans l1)
    exact ⟨_, I5, fs5, hm5.trans h9 (Nat.le_refl _), .inr l6⟩
  have nG : ∀ q, ¬ MaOwn q → ¬ GrowW q := fun q h1 c => h1 (by
    unfold MaOwn; rcases c with c | rfl
    · omega
    · have := MSHc_nat; omega)
  have nP : ∀ (i z mp : Nat), i + z ≤ mp → mp ≤ 520093760 → ∀ q, ¬ MaOwn q → ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + z)) := fun i z mp h1 h2 q h3 c => h3 (by unfold MaOwn; omega)
  have nGP : ¬ GrowW MPc := by
    have e1 := MPc_nat; have e2 := MSHc_nat
    rintro (c | c)
    · omega
    · have c := congrArg BitVec.toNat c; omega
  have nPc : ∀ (i z : Nat), ¬ (265214230528 + 8 * i ≤ MPc.toNat ∧ MPc.toNat < 265214230528 + 8 * (i + z)) := fun i z => by have := MPc_nat; omega
  have l64 : ∀ {m m' : W → W} {a : W}, m' a = m a → ld64 C m' a = ld64 C m a := fun e => by unfold ld64; rw [e]
  rintro w s8 ⟨hφ8, ⟨hw0, j, e', tr', hj, hpj, hkj, hrw, hW8, hs8⟩ | ⟨rfl, sh8, hW8, hmp8, hx8, hs8⟩⟩
  · -- a row that has the key
    obtain ⟨hwV, j', hj', rfl⟩ := crow_det h5.pre (hW7.at hpj).1 hkj hn5 (by rw [eNn]; exact hNl) hii' (by omega) hrw hR5 (by rw [eN]; exact huse) hw0
    rw [← hV5] at hwV
    have hmp8 : ld64 C s8.mem MPc = some (nw mp5) := (l64 (hs8 MPc nGP)).trans hmp7
    obtain ⟨-, -, -, i3⟩ := hW8.at hσ5
    have i3 : i + 2 ≤ mp5 := i3
    obtain ⟨k8, r8, b0, b3, bd⟩ := (hW8.at hσ5).1.clo2.kinds
    have h8 : r8.toNat < 2 ^ 32 := ld32_lt (MA_al (by omega)) b3
    refine wp_popS (wp_seqS (wp_ite (fun c => absurd c hw0) fun _ => wp_ev (by exact b0) (wp_seqI (fun ys s9 => ys = [cref j', slot4 b R.length, MA mp5 (5 + R.length), h', slot4 b R.length, b, mm, jj, nw ii', Mw, y, I5.N n, k, MA i 0, cref i] ∧ s9.ffi = s8.ffi ∧
      MW C p5 mp5 ep5 sh5 s9.mem I5 fs5 ∧ ld64 C s9.mem MPc = some (nw mp5) ∧ ∀ q, ¬ MaOwn q → s9.mem q = s8.mem q) ?_ ?_)))
    · refine wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨rfl, rfl, hW8, hmp8, fun _ _ => rfl⟩
      subst q3
      obtain ⟨z', hpj'⟩ := hwV.cell_inv h5.pre hj'
      rw [madr hj']
      obtain ⟨-, -, -, j3⟩ := hW8.at hpj'
      have j3 : j' + z' ≤ mp5 := j3
      rcases (hW8.at hpj').1 with ⟨rfl, hcl⟩ | ⟨c, ls, r0, as, Ds, c0, -⟩
      rotate_left
      · exact wp_ev (by exact c0) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl, hW8, hmp8, fun _ _ => rfl⟩)
      obtain ⟨k9, r9, c0, c3, -⟩ := hcl.kinds
      refine wp_ev (by exact c0) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl, hW8, hmp8, fun _ _ => rfl⟩)
      subst q
      have hij : i ≠ j' := by rintro rfl; exact absurd (Option.some.inj (b0.symm.trans c0)) (by decide)
      have hR8 : ∃ R, RefM p5 I5 fs5 r8 R ∧ Fact fs5 V R := by
        rcases bd with ⟨-, c⟩ | ⟨c, -⟩ | ⟨c | c | c, -⟩
        · exact c
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
      obtain ⟨m1, m2, g1, g2, g3, g4, g5⟩ := cell_set H.dom hW8 hwf5 hj' hpj' (k := 7) (r := r8) ⟨by decide, h8⟩ (.inl ⟨.inr rfl, hR8⟩)
      have hr1 : ld32 C m1 (MA i 3) = some r8 := by
        rw [← b3]
        obtain ⟨u1, u2, u3, -⟩ := MA_in (i := i) (k := 3) (z := 2) (by omega) (by omega) (by omega)
        refine ld32_congr u1 (g4 _ fun c => ?_)
        rcases Nat.lt_or_gt_of_ne hij with c' | c'
        · have := hW8.obj.sep i j' _ _ hσ5 hpj' c'; have : i + 2 ≤ j' := this; omega
        · have := hW8.obj.sep j' i _ _ hpj' hσ5 c'; have : j' + 2 ≤ i := this; omega
      refine wp_upd (by exact g1) (wp_ev (a := r8) (by show ld32 C m1 (MA i 0 + 12) = _; rw [MA12 hi]; exact hr1) (wp_upd (m := m2) (by show st32 C m1 (MA j' 0 + 12) r8 = some m2; rw [MA12 hj']; exact g2) (wp_pure ⟨rfl, rfl, g3, (l64 (g5 MPc (nPc _ _))).trans hmp8, fun q hq => g5 q (nP _ _ mp5 j3 hhi5 q hq)⟩)))
    rintro ys s9 ⟨rfl, d1, d2, d3, d4⟩
    obtain ⟨m1, m2, g1, g2, g3, g4, g5⟩ := cell_set H.dom d2 hwf5 hi hσ5 (k := 5) (r := cref j') ⟨by decide, by rw [cref_toNat (by omega)]; omega⟩ (.inr (.inl ⟨rfl, hwV⟩))
    refine wp_upd (by exact g1) (wp_upd (m := m2) (by show st32 C m1 (MA i 0 + 12) (cref j') = some m2; rw [MA12 hi]; exact g2) (wp_pure ?_))
    refine fin (cref j') ⟨m2, s9.clock, s9.ffi⟩ p5 mp5 _ _ (.refl _) g3 ((l64 (g5 MPc (nPc _ _))).trans d3) (fun q hq => (g5 q (nP _ _ mp5 i3 hhi5 q hq)).trans ((d4 q hq).trans (hs8 q (nG q hq)))) ?_ hwV
    show SameF _ s9.ffi
    rw [d1, ← f7]; exact hφ8
  · -- a new row
    have hhi8 := hW8.hi
    have hEs : p5.Le (p5.set mp5 ⟨.crow V, (27 + 4 * R.length) / 8⟩) := hW7.leSet _
    have hσ8 := hEs _ _ hσ5
    obtain ⟨-, -, -, i3⟩ := hW5.at hσ5
    have i3 : i + 2 ≤ mp5 := i3
    have hrV : RefM (p5.set mp5 ⟨.crow V, (27 + 4 * R.length) / 8⟩) I5 fs5 (cref i) V := .cell hi rfl hσ8
    obtain ⟨m1, g1, g2, g3⟩ := crow_set H.dom hW8 hwf5 (i := mp5) (by omega) (MSt.set_self _ _ _) hi hrV
    have x8 : ld64 C s8.mem MXc = some (cref mp5) := by have := MXc_nat; rw [ld64, ite_eq_left (H.dom _ (by omega) (by omega) (by omega)), hx8]
    have p8 : ld64 C s8.mem MPc = some (nw (mp5 + (27 + 4 * R.length) / 8)) := by have := MPc_nat; rw [ld64, ite_eq_left (H.dom _ (by omega) (by omega) (by omega)), hmp8]
    have hq8 : ∀ q, ¬ MaOwn q → m1 q = s7.mem q := fun q hq => (g3 q (nP _ _ _ (Nat.le_refl _) hhi8 q hq)).trans (hs8 q (nG q hq) fun c => hq c.own)
    have p9 : ld64 C m1 MPc = some (nw (mp5 + (27 + 4 * R.length) / 8)) := (l64 (g3 MPc (nPc _ _))).trans p8
    refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => absurd rfl c))
    refine wp_ev (a := cref mp5) (by exact x8) ?_
    rw [madr (i := mp5) (by omega)]
    refine wp_upd (by exact g1) ?_
    obtain ⟨k8, r8, b0, b3, bd⟩ := (g2.at hσ8).1.clo2.kinds
    have fin' := fun (s' : St σ) (hf : s'.ffi = s8.ffi) (l2 : MW C (p5.set mp5 ⟨.crow V, (27 + 4 * R.length) / 8⟩) (mp5 + (27 + 4 * R.length) / 8) ep5 sh8 s'.mem I5 fs5) l3 l4 =>
      fin (cref i) s' _ _ _ _ hEs l2 l3 l4 (by rw [hf, ← f7]; exact hφ8) hrV
    refine wp_ev (by exact b0) (wp_seqS (wp_ite (fun q3 => ?_) fun q3 => wp_ite (fun q0 => ?_) fun q0 => wp_pure (wp_pure (fin' _ rfl g2 p9 hq8))))
    · have q3 : k8 = 3 := q3
      subst q3
      have hR8 : ∃ R', RefM (p5.set mp5 ⟨.crow V, (27 + 4 * R.length) / 8⟩) I5 fs5 r8 R' ∧ Fact fs5 V R' := by
        rcases bd with ⟨-, c⟩ | ⟨c, -⟩ | ⟨c | c | c, -⟩
        · exact c
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
      obtain ⟨m2, f1, f2, f3⟩ := cell_kind H.dom g2 hwf5 hi hσ8 (k := 7) (by decide) b3 (.inl ⟨.inr rfl, hR8⟩)
      exact wp_upd (m := m2) (by exact f1) (wp_pure (wp_pure (fin' ⟨m2, s8.clock, s8.ffi⟩ rfl f2 ((l64 (f3 MPc (nPc _ _))).trans p9) fun q hq => (f3 q (nP _ _ mp5 i3 hhi5 q hq)).trans (hq8 q hq))))
    · have q0 : k8 = 0 := q0
      subst q0
      have hR8 : r8 = 0 ∨ ∃ v, VOK fs5 v ∧ r8 = I5.V v ∧ FEqv fs5 V (absV fs5 v) := by
        rcases bd with ⟨c | c, -⟩ | ⟨c, -⟩ | ⟨-, c⟩
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact c
      obtain ⟨m2, f1, f2, f3⟩ := cell_kind H.dom g2 hwf5 hi hσ8 (k := 4) (by decide) b3 (.inr (.inr ⟨.inr (.inr rfl), hR8⟩))
      exact wp_upd (m := m2) (by exact f1) (wp_pure (wp_pure (fin' ⟨m2, s8.clock, s8.ffi⟩ rfl f2 ((l64 (f3 MPc (nPc _ _))).trans p9) fun q hq => (f3 q (nP _ _ mp5 i3 hhi5 q hq)).trans (hq8 q hq))))

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.stab_loop
#print axioms ConPanqueque.Lift.Stores.crow_det
#print axioms ConPanqueque.Lift.Stores.stab_copy
#print axioms ConPanqueque.Lift.Stores.stab_succ
