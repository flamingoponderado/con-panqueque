import ConPanqueque.Lift.Checker.McRb

/-!
# the value of a node under an environment

The mask of a node as the machine reads it, `eval` in a frame that was made for the node, and **`close_succ`**: `m_close`, from the functions that it calls below its clock.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small slot4 slot4_shift slot4_succ ne_of_toNat slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met frMake trimGoI)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

/-! ## Masks -/

theorem bit_word {M : W} {i : Nat} : M >>> i &&& 1 = 0 ↔ M.toNat.testBit i = false := by
  have e : (M >>> i &&& 1).toNat = M.toNat / 2 ^ i % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  constructor
  · intro q; rw [q, show (0 : W).toNat = 0 from rfl] at e; omega
  · intro q; exact BitVec.eq_of_toNat_eq (by rw [e, show (0 : W).toNat = 0 from rfl]; omega)

theorem top_word {M : W} : M &&& 9223372036854775808 = 0 ↔ M.toNat < 2 ^ 63 := by
  have e : (M &&& 9223372036854775808).toNat = M.toNat &&& 2 ^ 63 := by rw [BitVec.toNat_and]; rfl
  have hM := M.isLt
  constructor
  · intro q
    rw [q, show (0 : W).toNat = 0 from rfl] at e
    have t := congrArg (Nat.testBit · 63) e
    simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at t
    have t := t.symm
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at t; omega
  · intro q
    refine BitVec.eq_of_toNat_eq ?_
    rw [e]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, show (0 : W).toNat = 0 from rfl, Nat.zero_testBit]
    by_cases c : j = 63
    · subst c; rw [Nat.testBit_lt_two_pow q]; rfl
    · rw [Nat.testBit_two_pow_of_ne (fun e => c e.symm), Bool.and_false]

theorem shr_zero {M : W} {i j : Nat} (h : M >>> i = 0) (hj : i ≤ j) : M.toNat.testBit j = false := by
  have e : (M >>> i).toNat = M.toNat / 2 ^ i := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h, show (0 : W).toNat = 0 from rfl] at e
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have : M.toNat < 2 ^ i := by
    rcases Nat.lt_or_ge M.toNat (2 ^ i) with q | q
    · exact q
    · have := Nat.div_pos q hp; omega
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hj))

/-- **The mask of `e` as the word `M`.** -/
def MskW (e : ConLeche.Expr) (M : W) : Prop := ∀ i, (nmask e).keep i = (NM.L2.Mask.ofWord M.toNat).keep i

theorem MskW.lo {e : ConLeche.Expr} {M : W} (h : MskW e M) {i : Nat} (hi : i < 63) : (nmask e).keep i = M.toNat.testBit i := by
  rw [h i, NM.Mask.keep, ite_eq_left hi]
  show (M.toNat % 2 ^ 63).testBit i = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
theorem MskW.hi {e : ConLeche.Expr} {M : W} (h : MskW e M) {i : Nat} (hi : 63 ≤ i) : (nmask e).keep i = decide (2 ^ 63 ≤ M.toNat) := by
  rw [h i, NM.Mask.keep, ite_eq_right (by omega)]; rfl
theorem MskW.ovf {e : ConLeche.Expr} {M : W} (h : MskW e M) : (nmask e).ovf = decide (2 ^ 63 ≤ M.toNat) := by
  rw [← h.hi (Nat.le_refl 63), NM.Mask.keep, ite_eq_right (by decide)]

/-- **Without the overflow bit, the bits are the indices that are used.** -/
theorem MskW.narrow {e : ConLeche.Expr} {M : W} (h : MskW e M) (hM : M &&& 9223372036854775808 = 0) :
    (∀ k, (nmask e).keep k = true → k < 63 ∧ uses e k = true) ∧ (∀ k : Nat, k < 63 → (M >>> k &&& 1 = 0 ↔ uses e k = false)) := by
  have h1 := top_word.mp hM
  have a : ∀ k, (nmask e).keep k = true → k < 63 ∧ uses e k = true := fun k hk => by
    have h63 : k < 63 := by
      rcases Nat.lt_or_ge k 63 with q | q
      · exact q
      · rw [h.hi q, decide_eq_true_iff] at hk; omega
    refine ⟨h63, NM.uses_iff'.mpr ⟨⟨hk, .inl h63⟩, ?_⟩⟩
    by_cases q : NM.rng e ≤ 63
    · exact .inl (NM.keep_rng hk q)
    · exact .inl (by omega)
  refine ⟨a, fun k hk => bit_word.trans ?_⟩
  rw [← h.lo hk]
  constructor
  · intro q
    cases hu : uses e k with
    | false => rfl
    | true => rw [(NM.uses_iff'.mp hu).1.1] at q; exact nomatch q
  · intro q
    cases hu : (nmask e).keep k with
    | false => rfl
    | true => rw [(a k hu).2] at q; exact nomatch q

/-! ## `eval` in a frame that was made for the node -/

theorem slot_trimGo (m : NM.Mask) (S : List NM.Val) (k : Nat) : NM.slot (NM.trimGo m 0 S) k = if m.keep k = true then NM.slot S k else .dummy := by
  rw [NM.trimGo_eq, NM.slot_pick, Nat.zero_add]

theorem instFor_trim (e : ConLeche.Expr) (fr : NM.Frame) : instFor e (NM.trimFor e fr).inst = instFor e fr.inst := by
  unfold NM.trimFor instFor; cases e.hasLevelParam <;> rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 b' kb : W} {s s1 s' : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- The mask word of a node is at a multiple of 4. -/
theorem EPre.mask4 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) : (I.N a >>> (2 : Nat) + 536870912).toNat % 4 = 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  have h1 : a < nn := by rw [← hp.evm.nod.sz]; exact ha
  have h2 := hp.evm.nod.al a h1
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have h3 := hM.st.vf.ids.N_lt a h1
  rw [(node_addr h3).1]; omega

/-- **The mask word of a node**, as it is read. -/
theorem EPre.maskW (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ w M, ld32 C s.mem (I.N a >>> (2 : Nat) + 536870912) = some w ∧ MskW (absN fs.atoms fs.nodes a) M ∧ ((¬ 2147483647 < w ∧ M = w) ∨
      (2147483647 < w ∧ ld64 C s.mem (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat)) = some M)) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[a]? = some e := ⟨_, Array.getElem?_eq_getElem ha⟩
  obtain ⟨-, -, M, ⟨w, w1, w2⟩, hM⟩ := hp.evm.nod.row a e he
  refine ⟨w, M, w1, fun i => by rw [← h.wf.nodes.mask a e he]; exact hM i, ?_⟩
  rcases w2 with ⟨q1, q2⟩ | ⟨q1, -, q2, -⟩
  · exact .inl ⟨q1, q2⟩
  · exact .inr ⟨q1, q2⟩

/-- **`eval` in a frame that was trimmed for the node.** -/
theorem eval_trim (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {a f : Nat} {fr : FRec} (ha : a < fs.nodes.size) (hf : fs.frames[f]? = some fr)
    {i : NM.Inst} {l : List NM.Val} (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) i l)) {F : NM.Frame} (hF : absF fs f = NM.trimFor (absN fs.atoms fs.nodes a) F) (hi : F.inst = i)
    (hs : ∀ k, uses (absN fs.atoms fs.nodes a) k = true → (NM.slot l k = .dummy → NM.slot F.slots k = .dummy) ∧ FEqv fs (NM.slot l k) (NM.slot F.slots k))
    (ho : ∀ k, (nmask (absN fs.atoms fs.nodes a)).keep k = true → uses (absN fs.atoms fs.nodes a) k = false → NM.slot F.slots k = .dummy) :
    wp (Nm.l_evalw C (I.N a) (I.F f)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) i l))) X s := by
  have e : ∀ k, NM.slot (absF fs f).slots k = if (nmask (absN fs.atoms fs.nodes a)).keep k = true then NM.slot F.slots k else .dummy := fun k => by rw [hF]; exact slot_trimGo _ _ k
  refine eval_mc (wr := true) H h ha hf hr (by rw [hF, instFor_trim, hi]) (fun k hk => ?_) fun k hk hu => ?_
  · rw [e, ite_eq_left (NM.uses_iff'.mp hk).1.1]; exact hs k hk
  · rw [e, ite_eq_left hk]; exact ho k hk hu

theorem Fd_meval {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 119]) [a, b] = Nm.l_evalw C a b := by unfold Fd; rw [Nm.F_evalw h]; rfl

/-- **The end of `m_close`**: the values on the scratch stack become the inner slots of a frame, and the node is evaluated in it.  `Z` are the values, the outermost first. -/
theorem close_end (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b1 s I fs) (hv0 : VOK fs v0) {a f : Nat} {fr : FRec} (ha : a < fs.nodes.size)
    (hf : fs.frames[f]? = some fr) {i : NM.Inst} {l : List NM.Val} (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) i l)) (hi : fs.atoms.inst fr.inst = i) {Z : List Nat} (hZl : Z.length ≤ 63)
    (hA : ArgsAt C s.mem b (Z.map I.V)) (hb : TopOK b) (hkeep : ∀ k, (nmask (absN fs.atoms fs.nodes a)).keep k = true → uses (absN fs.atoms fs.nodes a) k = true)
    (hZ : ∀ k, k < Z.length → SV fs (absN fs.atoms fs.nodes a) (NM.slot l k) k (Z.getD (Z.length - 1 - k) 0))
    (hS : ∀ k, Z.length ≤ k → uses (absN fs.atoms fs.nodes a) k = true → NM.slot l k = NM.slot (absF fs f).slots (k - Z.length)) (hbb : b.toNat ≤ b1.toNat) {Q : SR → St σ → Prop}
    (hQ : ∀ w s', MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) i l)) w s' → Q (.retv w) s') :
    wp ((Nm.l_fr_make_n C (I.F f) (I.N a) b (nw Z.length)).call (fun w => PM.upd (fun m => st64 C m 68719477760 b) (PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108, 119]) [I.N a, w]).call
      (fun w => PM.pure (SR.retv w)) PM.throw))) PM.throw) Q X s := by
  have hwf := h.pre.wf
  have hZv : ∀ x ∈ Z, x < fs.vals.size := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    have q := hZ (Z.length - 1 - t) (by omega)
    rw [show Z.length - 1 - (Z.length - 1 - t) = t by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at q
    rcases q with ⟨q, -⟩ | ⟨q, -⟩
    · exact q.2
    · rw [show Z[t] = 0 from q]; exact NM.L2.lt_of_get hwf.v0
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hbl := hb.lo
  have hd := h.dec
  have hfm := fr_make_n_eng (X := X) (s := s.dec) H.env hd.pre hf ha (p := b) (P := Z) hZv (by omega) hA (.inr (by omega))
  refine wp_call (hfm.imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s1 ⟨f', fs1, I1, ty1, ⟨e1, e2⟩, e4⟩
  subst e2
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[a]? = some e := ⟨_, Array.getElem?_eq_getElem ha⟩
  obtain ⟨c1, c2, ⟨fr', c3⟩, c4, c5⟩ := NM.L2.frMake_spec hwf he hf hZv e1
  have c6 := NM.L2.frMake_c e1
  have c7 := NM.L2.frMake_atoms e1
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b1 ty s.mem s.ffi I fs ty1 b1 s1 I1 fs1 :=
    .eng h e4 (.move (Mv.plain c1 c2 (h.pre.cok.mono hwf c1 c6) (fun q => by rw [c7]; exact q) (by rw [c6]) (by rw [c6]) (.of_vals c4)))
  have ho := hm.pre.pre.ss
  obtain ⟨hs2, -⟩ := hm.pre.top (Sx := Sx) (v0 := v0) (kb := b1) (s' := ({ s1 with mem := upd1 s1.mem GSS b } : St σ).dec) H.env hb rfl rfl
  have hm2 := hm.trans hs2 (Nat.le_refl _)
  have ea : absN fs1.atoms fs1.nodes a = absN fs.atoms fs.nodes a := by rw [c7, hm.nodes]
  refine wp_st64 ho.2 (wp_popS ?_)
  rw [Fd_meval hctx, ← hm.ext.N]
  have hr1 := hm2.rea hwf hv0 hr
  rw [← ea] at hr1
  have h1 : MIni (lvlSvc hctx hD hX slot S) T nn _ v0 ty1 b ({ s1 with mem := upd1 s1.mem GSS b } : St σ).dec I1 fs1 := hm2.ini hv0 (Nat.lt_succ_self _)
  have hl := hm2.later
  have hsl : ∀ k, uses (absN fs.atoms fs.nodes a) k = true → (NM.slot l k = .dummy → NM.slot ((Z.map (absV fs)).reverse ++ (absF fs f).slots) k = .dummy) ∧
      FEqv fs1 (NM.slot l k) (NM.slot ((Z.map (absV fs)).reverse ++ (absF fs f).slots) k) := fun k hk => by
    have hlen : ((Z.map (absV fs)).reverse).length = Z.length := by rw [List.length_reverse, List.length_map]
    by_cases q : k < Z.length
    · rw [slot_append_left (by omega), slot_rev (by rw [List.length_map]; exact q), List.length_map]
      have e0 : (Z.map (absV fs)).getD (Z.length - 1 - k) .dummy = absV fs (Z.getD (Z.length - 1 - k) 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show Z.length - 1 - k < Z.length by omega)]; rfl
      rw [e0]
      rcases hZ k q with ⟨-, q2, q3, -⟩ | ⟨q1, q2⟩
      · exact ⟨fun c => absurd c q2, q3.later hl⟩
      · rw [q1, NM.L2.absV_zero hwf, q2 hk]; exact ⟨fun _ => rfl, .refl _ _⟩
    · rw [slot_append_right (by omega), hlen, ← hS k (by omega) hk]; exact ⟨fun c => c, .refl _ _⟩
  refine wp_call ((eval_trim (Sx := Sx) H h1 (by rw [hm.nodes]; exact ha) c3 hr1 (by rw [ea]; exact c5) ?_ (by rw [ea]; exact hsl) (by rw [ea]; intro k q1 q2; rw [hkeep k q1] at q2; exact nomatch q2)).imp ?_ fun _ _ _ x => wp_throw x)
  · rw [NM.L2.absF_of hf]; exact hi
  · intro w s2 hw
    rw [ea] at hw
    exact wp_pure (hQ _ _ (MRes.after ((h.refl b).trans hm2 hbb) (Nat.le_refl _) hw))

theorem absV_nd {fs : State} (hwf : fs.WF) {v : Nat} (hv : VOK fs v) : absV fs v ≠ .dummy := fun q => by
  have := hwf.absV_ne_dummy hv.1 hv.2; rw [q] at this; exact nomatch this

theorem not_dummy {V : NM.Val} (h : V ≠ .dummy) : V.isDummy = false := by cases V <;> first | rfl | exact absurd rfl h

/-- **The values of the entries that the node uses** are collected on the scratch stack. -/
theorem collect (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) {b1 y n src inst Mw : W} {k ii : Nat} {e : ConLeche.Expr} {l : List NM.Val}
    (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b1 s I fs) (hv0 : VOK fs v0) (hN : s.clock ≤ N) (hb1 : b1 = slot4 b k) (hb : TopOK b) (hk : k ≤ 63) (hy : EnvM ty.pool.ms.at_ I fs y ii l)
    (hr : Rea v0 fs (clo e (fs.atoms.inst ii) l)) (hbit : ∀ j : Nat, j < 63 → (Mw >>> j &&& 1 = 0 ↔ uses e j = false)) {Q : SR → St σ → Prop}
    (hQ : ∀ ty' I' fs' s' (R : List Nat), MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b1 s' I' fs' → R.length = k → s'.clock ≤ N → ArgsAt C s'.mem b (R.reverse.map I'.V) →
      (∀ t, t < k → SV fs' e (NM.slot l t) t (R.getD t 0)) → Q (.norm [nw k, b, nw k, src, inst, Mw, n, y]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => if BitVec.toNat (x.getD 0 0) < 64 then PM.popS List.tail
        ((if x.getD 5 0 >>> BitVec.toNat (x.getD 0 0) &&& 1 = 0 then PM.pure (SR.norm (0 :: x)) else
          (Nm.l_m_look C (x.getD 0 0) (x.getD 7 0)).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [109, 95, 114, 98]) [w]).call (fun w_1 => PM.pure (SR.norm (w :: w_1 :: x))) PM.throw)) PM.throw).seqS
          fun x => PM.upd (fun m => st32 C m (x.getD 2 0 + (x.getD 3 0 - 1 - x.getD 1 0) <<< (2 : Nat)) (x.getD 0 0)) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1))))) else PM.fault)
      [0, b, nw k, src, inst, Mw, n, y]) Q X s := by
  subst hb1
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have sn : ∀ j, j ≤ k → (slot4 b j).toNat = b.toNat + 4 * j := fun j hj => slot4_toNat (n := k) (by omega) hj
  have hs1 := h.pre.top.hi
  rw [sn k (Nat.le_refl _)] at hs1
  refine wp_while (fun vs s1 => ∃ (j : Nat) (R : List Nat) (ty1 : Gh) (I1 : IdMap) (fs1 : State), vs = [nw j, b, nw k, src, inst, Mw, n, y] ∧ j ≤ k ∧ R.length = j ∧ s1.clock ≤ N ∧
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 (slot4 b k) s1 I1 fs1 ∧ (∀ t, t < j → SV fs1 e (NM.slot l t) t (R.getD t 0)) ∧
    ∀ t, t < j → ld32 C s1.mem (slot4 b (k - 1 - t)) = some (I1.V (R.getD t 0))) ?_ ⟨0, [], ty, I, fs, rfl, Nat.zero_le _, rfl, hN, h.refl b, fun t q => absurd q (Nat.not_lt_zero _), fun t q => absurd q (Nat.not_lt_zero _)⟩
  rintro vs s1 ⟨j, R, ty1, I1, fs1, rfl, hj, hRl, hc1, hm, hSV, hW⟩
  refine ⟨if nw j < nw k then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : ¬ nw j < nw k := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    obtain rfl : j = k := by omega
    refine hQ ty1 I1 fs1 s1 R hm hRl hc1 ⟨hba, by rw [List.length_map, List.length_reverse, hRl]; omega, fun t x hx => ?_⟩ hSV
    rw [List.getElem?_map] at hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    have ht := (List.getElem?_eq_some_iff.mp hv).1
    rw [List.length_reverse, hRl] at ht
    have q := hW (j - 1 - t) (by omega)
    rw [show j - 1 - (j - 1 - t) = t by omega] at q
    rw [q, List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega), hRl] at hv
    rw [hv]; rfl
  · have q : nw j < nw k := Decidable.byContradiction fun c => by rw [ite_eq_right c] at q; exact absurd rfl q
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    have hjn : (nw j).toNat = j := nw_toNat (by omega)
    have hwf := h.pre.wf
    have hwf1 := hm.pre.pre.wf
    refine wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun c => absurd (show (nw j).toNat < 64 by omega) c
    -- the word of the new value, once it is there
    have fin : ∀ {s2 : St σ} {ty2 : Gh} {I2 : IdMap} {fs2 : State} {v : Nat}, s2.clock ≤ N → MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 (slot4 b k) ty1 s1.mem s1.ffi I1 fs1 ty2 (slot4 b k) s2 I2 fs2 →
        SV fs2 e (NM.slot l j) j v → (I2.V v).toNat < 2 ^ 32 →
        wp (PM.upd (fun m => st32 C m (b + (nw k - 1 - nw j) <<< (2 : Nat)) (I2.V v)) (PM.pure (SR.norm [I2.V v, nw j + 1, b, nw k, src, inst, Mw, n, y])))
          (popQ List.tail (loopQ (fun vs s1 => ∃ (j : Nat) (R : List Nat) (ty1 : Gh) (I1 : IdMap) (fs1 : State), vs = [nw j, b, nw k, src, inst, Mw, n, y] ∧ j ≤ k ∧ R.length = j ∧ s1.clock ≤ N ∧
            MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 (slot4 b k) s1 I1 fs1 ∧ (∀ t, t < j → SV fs1 e (NM.slot l t) t (R.getD t 0)) ∧
            ∀ t, t < j → ld32 C s1.mem (slot4 b (k - 1 - t)) = some (I1.V (R.getD t 0))) Q)) X s2 := by
      intro s2 ty2 I2 fs2 v hc2 hm2 hv h32
      have e1 : (nw k - 1 - nw j : W) = nw (k - 1 - j) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hjn, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
      have ea := sn (k - 1 - j) (by omega)
      have ek := sn k (Nat.le_refl _)
      obtain ⟨m', g1, g2, g3, -, g5⟩ := hm2.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := slot4 b (k - 1 - j)) H.env (by omega) (by omega) (by omega) (by omega) (I2.V v)
      rw [lo32_small h32] at g2
      refine wp_upd (by rw [e1, slot4_nw]; exact g1) (wp_pure ?_)
      have hm3 := (hm.trans hm2 (by omega)).trans (g5 { s2 with mem := m' } rfl rfl) (Nat.le_refl _)
      refine ⟨j + 1, R ++ [v], ty2, I2, fs2, ?_, q, by rw [List.length_append, hRl]; rfl, hc2, hm3, fun t ht => ?_, fun t ht => ?_⟩
      · show [nw j + 1, b, _, _, _, _, _, _] = _
        rw [show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]
      · by_cases c : t < j
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact (hSV t c).later hm2.later hwf1
        · obtain rfl : t = j := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hRl, Nat.sub_self]; exact hv
      · by_cases c : t < j
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          have et := sn (k - 1 - t) (by omega)
          rw [g3 _ (by omega) (ne_of_toNat (by omega)), hm2.keep _ (by omega) (by omega) (by omega), hW t c]
          congr 1
          rcases hSV t c with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact (hm2.ext.V _ h1.2).symm
          · rw [h1]; exact (hm2.ext.V 0 (NM.L2.lt_of_get hwf1.v0)).symm
        · obtain rfl : t = j := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hRl, Nat.sub_self]; exact g2
    refine wp_ite (fun q0 => ?_) fun q0 => ?_
    · -- not used
      have q0 : Mw >>> j &&& 1 = 0 := by rw [← hjn]; exact q0
      have hu := (hbit j (by omega)).mp q0
      have h00 : I1.V 0 = 0 := hm.pre.pre.V00
      refine wp_pure ?_
      have := fin (s2 := s1.dec) (Nat.le_trans (Nat.sub_le _ _) hc1) (hm.pre.same (Sx := Sx) (v0 := v0) (slot4 b k) (s' := s1.dec) rfl rfl) (v := 0) (.inr ⟨rfl, fun c => by rw [hu] at c; exact nomatch c⟩) (by rw [h00]; decide)
      rw [h00] at this
      exact this
    · -- its value
      have q0 : ¬ Mw >>> j &&& 1 = 0 := by rw [← hjn]; exact q0
      have hu : uses e j = true := by
        cases c : uses e j with
        | true => rfl
        | false => exact absurd ((hbit j (by omega)).mpr c) q0
      obtain ⟨σm, mp, ep, sh, hle, hMW, hmp⟩ := hm.pre.open H.ma
      have hy1 := (hm.env hwf hy).up hle hwf1
      refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hc1) (fun _ => m_look_wp (s := s1.dec.dec) hm.pre.pre.dec.dec hMW (k := nw j) (by omega) hy1) fun w s2 hc2 hw => ?_
      obtain ⟨a1, a2, a3⟩ := hw
      rw [hjn] at a3
      have hp2 := hm.pre.pin (Sx := Sx) (v0 := v0) (s' := s2.dec) H.env H.ma hle hMW hmp a1 a2
      have hr1 : Rea v0 fs1 (clo e (fs.atoms.inst ii) l) := hm.rea hwf hv0 hr
      have hnd : NM.slot l j ≠ .dummy := a3.ne_dummy hMW hwf1 (fun v hv => absV_nd hwf1 hv)
      have hrs := hr1.slot hu (not_dummy hnd)
      refine wp_popS ?_
      rw [Fd_mrb hctx]
      refine wp_callC hc2 (fun hc => M.rb v0 _ _ s2.dec I1 fs1 w _ ⟨hc, hp2.pre, hm.vok hv0⟩ a3 hrs) fun w2 s3 hc3 hw2 => ?_
      obtain ⟨ty3, I3, fs3, hm3, v, hv, rfl, hve⟩ := hw2
      refine wp_pure ?_
      have hvl := (hm3.pre.pre.v28 hv).2
      exact fin hc3 (hp2.trans hm3 (Nat.le_refl _)) (.inl ⟨hv, hnd, hve, hu⟩) (by omega)

/-- **The walk over the chunks** that the node reaches into: how many entries they have, and the frame below them (0: nothing below is used). -/
theorem walk (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hW : MW C σm mp ep sh s.mem I fs)
    {y n inst Mw : W} {ii : Nat} {e : ConLeche.Expr} {l : List NM.Val} (hN : s.clock ≤ N) (hy : EnvM σm I fs y ii l)
    (hbit : ∀ j : Nat, j < 63 → (Mw >>> j &&& 1 = 0 ↔ uses e j = false)) (hu : ∀ j, uses e j = true → j < 63) {Q : SR → St σ → Prop}
    (hQ : ∀ s' k src, s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ N → k ≤ 63 →
      ((∃ f fr, src = I.F f ∧ src ≠ 0 ∧ fs.frames[f]? = some fr ∧ fr.inst = ii ∧ ∀ i, NM.slot l (k + i) = NM.slot (absF fs f).slots i) ∨ (src = 0 ∧ ∀ i, k ≤ i → uses e i = true → NM.slot l i = .dummy)) →
      Q (.norm [nw k, src, inst, Mw, n, y]) s') :
    wp (PM.popS List.tail (PM.while (fun _ _ => some 1) (fun x => (if 2147483648 ≤ x.getD 0 0 then PM.pure (SR.brk (x.set 2 (x.getD 0 0))) else PM.pure (SR.norm x)).seqS fun x =>
      (if x.getD 0 0 = 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x => PM.ev (fun s => ld32 C s.mem (265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat) + 4)) fun v =>
        PM.ev (fun s => ld32 C s.mem (265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat) + 8)) fun v_1 => PM.popS List.tail
          ((if 63 ≤ (x.set 1 (x.getD 1 0 + v)).getD 1 0 then PM.pure (SR.brk ((265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat)) :: ((x.set 1 (x.getD 1 0 + v)).set 0 v_1).set 1 63))
            else PM.pure (SR.norm ((265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat)) :: (x.set 1 (x.getD 1 0 + v)).set 0 v_1))).seqS fun x =>
              if BitVec.toNat (x.getD 2 0) < 64 then if x.getD 5 0 >>> BitVec.toNat (x.getD 2 0) = 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x) else PM.fault))
      [y, 0, 0, inst, Mw, n, y])) Q X s := by
  have eF : (2147483648 : W).toNat = 2147483648 := rfl
  have e0 : (0 : W).toNat = 0 := rfl
  have hhi := hW.hi
  refine wp_popS (wp_while (fun vs s1 => ∃ (c : W) (k jj : Nat) (l' : List NM.Val), vs = [c, nw k, 0, inst, Mw, n, y] ∧ k < 63 ∧ EnvM σm I fs c jj l' ∧ (c = 0 ∨ jj = ii) ∧ (∀ i, NM.slot l (k + i) = NM.slot l' i) ∧
    s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ s1.clock ≤ N) ?_ ⟨y, 0, ii, l, rfl, by decide, hy, .inr rfl, fun i => by rw [Nat.zero_add], rfl, rfl, hN⟩)
  rintro vs s1 ⟨c, k, jj, l', rfl, hk, hc, hj, hs, m1, f1, hN1⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => wp_seqS ?_⟩
  have hN2 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hN1
  cases hc with
  | nil hc0 =>
    subst hc0
    refine wp_ite (fun q => absurd (show (2147483648 : W) ≤ 0 from q) (by decide)) fun _ => wp_pure (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q))
    exact hQ s1.dec k 0 m1 f1 hN2 (by omega) (.inr ⟨rfl, fun i hi _ => by have := hs (i - k); rw [show k + (i - k) = i by omega] at this; rw [this]; rfl⟩)
  | @frame f fr hfr hc0 =>
    subst hc0
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S1, F1, hMa⟩ := hp.evm.mach
    obtain ⟨-, i1, i2, i3⟩ := hMa.st.fr_id (Array.getElem?_eq_some_iff.mp hfr).1
    have hne : I.F f ≠ 0 := fun q => by have q := congrArg BitVec.toNat q; rw [e0] at q; omega
    refine wp_ite (fun _ => wp_pure ?_) fun q => absurd (show (2147483648 : W).toNat ≤ (I.F f).toNat by rw [eF]; omega) q
    exact hQ s1.dec k _ m1 f1 hN2 (by omega) (.inl ⟨f, fr, rfl, hne, hfr, hj.resolve_left hne, hs⟩)
  | @chunk i _ _ z hi hc0 hin hσ =>
    subst hc0
    have ci := cref_toNat (i := i) (by omega)
    have hne : cref i ≠ 0 := fun q => by rw [q, e0] at ci; omega
    obtain ⟨⟨es, p, jj', l0, Es, a0, a1, a2, a3, b1', b2, b3, b4, b5, b6, b7⟩, r1, r2, r3⟩ := hW.at hσ
    have r3 : i + z ≤ mp := r3
    have hEl : es.length = Es.length := b4.1
    refine wp_ite (fun q => absurd (show (2147483648 : W).toNat ≤ (cref i).toNat from q) (by rw [eF, ci]; omega)) fun _ => wp_pure (wp_seqS (wp_ite (fun q => absurd q hne) fun _ => wp_pure ?_))
    dsimp only [seqQ, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.set]
    rw [madr hi, MA4 hi, MA8 hi]
    refine wp_ev (a := nw es.length) (by show ld32 C s1.mem _ = _; rw [m1]; exact a1) (wp_ev (a := p) (by show ld32 C s1.mem _ = _; rw [m1]; exact a2) (wp_popS (wp_seqS ?_)))
    have ek : nw k + nw es.length = nw (k + es.length) := (BitVec.ofNat_add _ _).symm
    simp only [ek]
    have hkn : (nw (k + es.length)).toNat = k + es.length := nw_toNat (by omega)
    refine wp_ite (fun _ => wp_pure ?_) fun q => wp_pure ?_
    · exact hQ s1.dec 63 0 m1 f1 hN2 (by omega) (.inr ⟨rfl, fun i hi hu' => absurd (hu i hu') (by omega)⟩)
    · have q : k + es.length < 63 := by rw [BitVec.le_def, hkn, show (63 : W).toNat = 63 from rfl] at q; omega
      refine wp_ite (fun _ => ?_) fun q => absurd (show (nw (k + es.length)).toNat < 64 by omega) q
      refine wp_ite (fun q0 => wp_pure ?_) fun _ => wp_pure ?_
      · have q0 : Mw >>> (k + es.length) = 0 := by rw [← hkn]; exact q0
        refine hQ s1.dec (k + es.length) 0 m1 f1 hN2 (by omega) (.inr ⟨rfl, fun i hi hu' => ?_⟩)
        have := (hbit i (hu i hu')).mp (bit_word.mpr (shr_zero q0 hi))
        rw [this] at hu'; exact nomatch hu'
      · refine ⟨p, k + es.length, jj', l0, rfl, q, b5, ?_, fun i => ?_, m1, f1, hN2⟩
        · rcases b7 with e | e
          · exact .inl e
          · exact .inr (e.trans (hj.resolve_left hne))
        · rw [Nat.add_assoc, hs, b6, slot_append_right (by rw [List.length_reverse]; omega), List.length_reverse]; congr 1; omega

/-- **`eval` of a node without entries**, in a new frame with the instance. -/
theorem eval_root (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hv0 : VOK fs v0) {a ii : Nat} (ha : a < fs.nodes.size) (hii : ii < 2 ^ 32)
    (hin : ii < fs.atoms.nin) {l : List NM.Val} (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l))
    (hu : ∀ k, uses (absN fs.atoms fs.nodes a) k = false) {Q : SR → St σ → Prop}
    (hQ : ∀ w s', MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)) w s' → Q (.retv w) s') :
    wp ((Nm.l_fr_root C (nw ii)).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108, 119]) [I.N a, w]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw) Q X s := by
  have hwf := h.pre.wf
  refine wp_call ((fr_root_wp H.env h.pre.dec hii hin).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s1 ⟨f, fs1, I1, ty1, ⟨e1, rfl, e3⟩, e4⟩
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 :=
    .eng h e4 (.move (Mv.internF hwf h.pre.cok hin (by intro _ q; simp at q) NM.L2.NoTrail.nil e1))
  obtain ⟨n1, n2⟩ := internF_all e1
  have ha1 : a < fs1.nodes.size := by rw [n1]; exact ha
  have ea : absN fs1.atoms fs1.nodes a = absN fs.atoms fs.nodes a := by rw [n1, n2]
  have hF : ∀ k, NM.slot (absF fs1 f).slots k = .dummy := fun k => by rw [NM.L2.absF_of e3]; exact slot_nil k
  have hr1 := hm.rea hwf hv0 hr
  refine wp_popS ?_
  rw [Fd_meval hctx, ← hm.ext.N]
  rw [← ea] at hr1
  refine wp_call ((eval_mc (wr := true) (Sx := Sx) H ((hm.ini hv0 (N' := s1.clock + 1) (Nat.lt_succ_self _)).dec (N' := s1.clock + 1) (Nat.lt_succ_of_le (Nat.sub_le _ _))) ha1 e3 hr1 (by rw [NM.L2.absF_of e3, n2])
    (fun k hk => by rw [ea, hu k] at hk; exact nomatch hk) fun k _ _ => hF k).imp ?_ fun _ _ _ x => wp_throw x)
  intro w s2 hw
  rw [ea] at hw
  exact wp_pure (hQ _ _ (MRes.after hm (Nat.le_refl _) hw))

theorem trim_all {z : Nat} {zs : List Nat} {m : W} (h : m = 18446744073709551615 ∨ (m = 18446744073709551614 ∧ z = 0)) (i : Nat) :
    (trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: zs)).getD i 0 = (z :: zs).getD i 0 := by
  rw [NM.L2.trimGoI_getD, Nat.zero_add]
  have hk : ∀ j, j < 63 → (NM.L2.Mask.ofWord m.toNat).keep j = m.toNat.testBit j := fun j hj => by
    rw [NM.Mask.keep, ite_eq_left hj]
    show (m.toNat % 2 ^ 63).testBit j = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  have hh : ∀ j, 63 ≤ j → (NM.L2.Mask.ofWord m.toNat).keep j = decide (2 ^ 63 ≤ m.toNat) := fun j hj => by
    rw [NM.Mask.keep, ite_eq_right (by omega)]; rfl
  rcases h with rfl | ⟨rfl, rfl⟩
  · refine ite_eq_left ?_
    rcases Nat.lt_or_ge i 63 with q | q
    · rw [hk i q, show (18446744073709551615 : W).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
    · rw [hh i q]; decide
  · cases i with
    | zero => split <;> rfl
    | succ i =>
      refine ite_eq_left ?_
      rcases Nat.lt_or_ge (i + 1) 63 with q | q
      · rw [hk _ q, show (18446744073709551614 : W).toNat = (2 ^ 63 - 1) * 2 from rfl, Nat.testBit_succ, Nat.mul_div_cancel _ (by decide), Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
      · rw [hh _ q]; decide

/-- One slot more, at the inside of the frame. -/
theorem closew_step (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hv0 : VOK fs v0) (hN : s.clock ≤ N)
    {k ii g : Nat} {gr : FRec} {e : ConLeche.Expr} {l : List NM.Val} {r Mw wf n y : W} (hr : Rea v0 fs (clo e (fs.atoms.inst ii) l)) (hg : fs.frames[g]? = some gr) (hgi : gr.inst = ii)
    (hSV : ∀ i, SV fs e (NM.slot l (k + 1 + i)) (k + 1 + i) (gr.slots.getD i 0)) (hw : (r = 0 ∧ (uses e k = true → NM.slot l k = .dummy)) ∨ (RefM ty.pool.ms.at_ I fs r (NM.slot l k) ∧ uses e k = true))
    {Q : SR → St σ → Prop}
    (hQ : ∀ (ty' : Gh) (I' : IdMap) (fs' : State) (s' : St σ) (g' : Nat) (gr' : FRec), MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I' fs' → s'.clock ≤ N → fs'.frames[g']? = some gr' →
      gr'.inst = ii → (∀ i, SV fs' e (NM.slot l (k + i)) (k + i) (gr'.slots.getD i 0)) → Q (.norm [Mw, wf, I'.F g', nw ii, nw k, n, y]) s') :
    wp (if r = 0 then (Nm.l_fr_make_c C (I.F g) 18446744073709551614 1 2 0).call (fun w => PM.pure (SR.norm [r, Mw, wf, w, nw ii, nw k, n, y])) PM.throw
      else (Fd C Nm.prog (nm [109, 95, 114, 98]) [r]).call (fun w => PM.popS List.tail ((Nm.l_fr_make_c C (I.F g) 18446744073709551615 1 1 w).call
        (fun w_3 => PM.pure (SR.norm (w :: [r, Mw, wf, w_3, nw ii, nw k, n, y]))) PM.throw)) PM.throw) (popQ List.tail Q) X s := by
  have hwf := h.pre.wf
  -- the frame with the slot `z`
  have mk : ∀ {ty1 : Gh} {s1 : St σ} {I1 : IdMap} {fs1 : State} {m : W} {kk z : Nat}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 → s1.clock ≤ N →
      ((kk = 1 ∧ z ≠ 0) ∨ (kk = 2 ∧ z = 0)) → (m = 18446744073709551615 ∨ (m = 18446744073709551614 ∧ z = 0)) → SV fs1 e (NM.slot l k) k z →
      ∀ {R : SR → St σ → Prop} {f : W → SR}, (∀ (g' : Nat) (I' : IdMap) (s' : St σ), Q (.norm [Mw, wf, I'.F g', nw ii, nw k, n, y]) s' → R (f (I'.F g')) s') →
      wp ((Nm.l_fr_make_c C (I1.F g) m 1 (nw kk) (I1.V z)).call (fun w => PM.pure (f w)) PM.throw) R X s1 := by
    intro ty1 s1 I1 fs1 m kk z hm hc hk hm1 hz R f hR
    have hg1 : fs1.frames[g]? = some gr := hm.later.frames _ _ hg
    have hz1 : z < fs1.vals.size := by
      rcases hz with ⟨q, -⟩ | ⟨rfl, -⟩
      · exact q.2
      · exact NM.L2.lt_of_get hm.pre.pre.wf.v0
    refine wp_callC (N := N) hc (fun _ => fr_make_c1_eng (s := s1.dec) H.env hm.pre.pre.dec hg1 m hz1 hk) fun x s2 hc2 hw => ?_
    obtain ⟨g', fs2, I2, ty2, ⟨e1, rfl⟩, e4⟩ := hw
    have hwf1 := hm.pre.pre.wf
    have hw := hwf1.frames g gr hg1
    have hs : ∀ x ∈ trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: gr.slots), x < fs1.vals.size := by
      intro x hx
      rcases NM.L2.trimGoI_mem hx with rfl | hx
      · exact NM.L2.lt_of_get hwf1.v0
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hz1
        · exact hw.2 x hx
    obtain ⟨-, -, c3, -⟩ := NM.L2.internF_spec hwf1 (by exact hw.1) hs (NM.L2.trimGoI_noTrail _ _ _) e1
    have hm2 := hm.trans (.eng hm.pre e4 (.move (Mv.internF hwf1 hm.pre.pre.cok (by exact hw.1) hs (NM.L2.trimGoI_noTrail _ _ _) e1))) (Nat.le_refl _)
    refine wp_pure (hR _ _ _ (hQ ty2 I2 fs2 s2 g' _ hm2 hc2 c3 hgi fun i => ?_))
    have hl := e4.le
    show SV fs2 e _ _ ((trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: gr.slots)).getD i 0)
    rw [trim_all hm1]
    cases i with
    | zero => exact hz.later (.of_le hl) hwf1
    | succ i =>
      have := ((hSV i).later hm.later hwf).later (.of_le hl) hwf1
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this
  have h0 : I.V 0 = 0 := h.pre.V00
  rcases hw with ⟨rfl, hd⟩ | ⟨hR, hu⟩
  · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    have := mk (m := 18446744073709551614) (kk := 2) (z := 0) (h.refl b) hN (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, hd⟩) (R := popQ List.tail Q) (f := fun w => SR.norm [0, Mw, wf, w, nw ii, nw k, n, y]) fun _ _ _ q => q
    rw [h0] at this
    exact this
  · refine wp_ite (fun q => absurd q (h.pre.ref32 hR).2) fun _ => ?_
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
    have hnd : NM.slot l k ≠ .dummy := (hR.mono hle (fun _ _ => rfl) (.refl _) hwf).ne_dummy hW hwf (fun v hv => absV_nd hwf hv)
    rw [Fd_mrb hctx]
    refine wp_callC hN (fun hc => M.rb v0 _ _ s.dec I fs r _ ⟨hc, h.dec, hv0⟩ hR (hr.slot hu (not_dummy hnd))) fun w2 s3 hc3 hw2 => ?_
    obtain ⟨ty3, I3, fs3, hm3, v, hv, rfl, hve⟩ := hw2
    refine wp_popS ?_
    rw [← hm3.ext.F g (Array.getElem?_eq_some_iff.mp hg).1]
    exact mk (m := 18446744073709551615) (kk := 1) (z := v) hm3 hc3 (.inl ⟨rfl, by have := hv.1; omega⟩) (.inl rfl) (.inl ⟨hv, hnd, hve, hu⟩) (f := fun w => SR.norm (I3.V v :: [r, Mw, wf, w, nw ii, nw k, n, y])) fun _ _ _ q => q

/-- **`m_close_w`**: the value of a node that reaches further than the mask's bits. -/
theorem close_w (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {a ii : Nat} {y : W} {l : List NM.Val}
    (ha : a < fs.nodes.size) (hy : EnvM ty.pool.ms.at_ I fs y ii l) (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)) (ho : (nmask (absN fs.atoms fs.nodes a)).ovf = true) :
    wp (Nm.l_m_close_w C (I.N a) y) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l))) X s := by
  have hwf := h.wf
  have hP := h.pre.pre
  have hN : s.clock ≤ N := Nat.le_of_lt h.clk
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  have hy' : EnvM σm I fs y ii l := hy.up hle hwf
  have hin : ii < fs.atoms.nin := hy'.nin hwf
  have hsz : a < nn := by rw [← hP.nsz.1]; exact ha
  have hNa := hP.N32 (n := a) hsz
  obtain ⟨wr, wr1, wr2⟩ : ∃ w, ld32 C s.mem (I.N a + 12) = some w ∧ w >>> (16 : Nat) = nw (NM.rng (absN fs.atoms fs.nodes a)) := by
    obtain ⟨cells, hp, -⟩ := hP.far
    obtain ⟨w, w1, w2⟩ := hp.evm.nod.rng a hsz
    exact ⟨w, w1, w2 _⟩
  have hrl := NM.rng_le (absN fs.atoms fs.nodes a)
  unfold Nm.l_m_close_w
  show wp (Nm.s_m_close_w C _ _).1 _ _ _
  dsimp only [Nm.s_m_close_w]
  refine wp_ev (by exact wr1) (wp_ite (fun _ => wp_throw (hX _)) fun q => ?_)
  rw [wr2] at q ⊢
  have hrg : NM.rng (absN fs.atoms fs.nodes a) < 65535 := by
    rcases Nat.lt_or_ge (NM.rng (absN fs.atoms fs.nodes a)) 65535 with c | c
    · exact c
    · exact absurd (by rw [show NM.rng (absN fs.atoms fs.nodes a) = 65535 by omega]; rfl) q
  refine wp_retS (wp_callC hN (fun _ => m_inst_wp (s := s.dec) hP.dec hW hy') fun w s1 hc1 hw => ?_)
  obtain ⟨a1, a2, rfl, hii⟩ := hw
  have hp1 := h.pre.pin (Sx := Sx) (v0 := v0) (s' := s1.dec) H.env H.ma hle hW hmp a1 a2
  refine wp_popS (wp_callC hc1 (fun _ => fr_root_wp H.env hp1.pre.pre hii hin) fun x s2 hc2 hw => ?_)
  obtain ⟨f, fs2, I2, ty2, ⟨e1, rfl, e3⟩, e4⟩ := hw
  have hm2 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty2 b s2 I2 fs2 := hp1.trans
    (.eng hp1.pre e4 (.move (Mv.internF hwf hP.cok hin (by intro _ q; simp at q) NM.L2.NoTrail.nil e1))) (Nat.le_refl _)
  have ea : absN fs2.atoms fs2.nodes a = absN fs.atoms fs.nodes a := hm2.later.absN hwf ha
  have ha2 : a < fs2.nodes.size := by rw [hm2.nodes]; exact ha
  refine wp_popS ?_
  rw [← hm2.ext.N]
  refine wp_callC hc2 (fun _ => nd_far_eng (s := s2.dec) hm2.pre.pre.dec ha2) fun wf s3 hc3 hw => ?_
  obtain ⟨m3, f3, far1, -⟩ := hw
  have hfar := far1 (by rw [ea]; exact ho)
  rw [ea] at hfar
  have hm3 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty2 b s3 I2 fs2 := hm2.trans (hm2.pre.same b m3 f3) (Nat.le_refl _)
  obtain ⟨w, Mw, w1, hMw, w2⟩ := hm3.pre.pre.maskW ha2
  rw [ea] at hMw
  have w2 : ld64 C s3.mem (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat)) = some Mw := by
    rcases w2 with ⟨q1, rfl⟩ | ⟨-, q2⟩
    · have := hMw.ovf; rw [ho] at this
      have := decide_eq_true_iff.mp this.symm
      have h32 := ld32_lt (hm3.pre.pre.mask4 ha2) w1; omega
    · exact q2
  refine wp_ev (by exact w1) (wp_ev (by exact w2) (wp_popS (wp_seqS ?_)))
  refine wp_while (fun vs s4 => ∃ (k : Nat) (ty4 : Gh) (I4 : IdMap) (fs4 : State) (g : Nat) (gr : FRec), vs = [Mw, wf, I4.F g, nw ii, nw k, I.N a, y] ∧ k < 65535 ∧ k ≤ NM.rng (absN fs.atoms fs.nodes a) ∧ s4.clock ≤ N ∧
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty4 b s4 I4 fs4 ∧ fs4.frames[g]? = some gr ∧ gr.inst = ii ∧
    ∀ i, SV fs4 (absN fs.atoms fs.nodes a) (NM.slot l (k + i)) (k + i) (gr.slots.getD i 0)) ?_
    ⟨NM.rng (absN fs.atoms fs.nodes a), ty2, I2, fs2, f, _, by rw [hm2.ext.N], hrg, Nat.le_refl _, hc3, hm3, e3, rfl, fun i => .inr ⟨by simp, fun q => by
      have := (NM.uses_iff'.mp q).2; omega⟩⟩
  rintro vs s4 ⟨k, ty4, I4, fs4, g, gr, rfl, hk, hk2, hc4, hm4, hg, hgi, hSV⟩
  refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
  · -- the frame is there
    have hk0 : k = 0 := by have := congrArg BitVec.toNat q; rw [nw_toNat (by omega)] at this; exact this
    subst hk0
    have ea4 : absN fs4.atoms fs4.nodes a = absN fs.atoms fs.nodes a := hm4.later.absN hwf ha
    have ei4 : fs4.atoms.inst ii = fs.atoms.inst ii := hm4.later.atoms.inst ii hin
    show wp ((Fd C Nm.prog (nm [101, 118, 97, 108, 119]) [I.N a, I4.F g]).call _ _) _ _ _
    rw [Fd_meval hctx, ← hm4.ext.N]
    have hr4 := hm4.rea hwf h.v0 hr
    rw [← ea4] at hr4
    refine wp_callC hc4 (fun hc => eval_env (Sx := Sx) H ((hm4.ini h.v0 (N' := s4.clock + 1) (Nat.lt_succ_self _)).dec hc) (by rw [hm4.nodes]; exact ha) hg hr4 (by rw [hgi, ei4]) fun k => by
      have := hSV k; rw [Nat.zero_add] at this; rw [ea4]; exact this) fun w s5 _ hw => ?_
    rw [ea4] at hw
    exact wp_pure (MRes.after hm4 (Nat.le_refl _) hw)
  · have hk0 : k ≠ 0 := fun c => q (by rw [c]; rfl)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have ek : (nw (k + 1) - 1 : W) = nw k := by
      have : nw (k + 1) = nw k + 1 := BitVec.ofNat_add _ _
      rw [this, BitVec.add_sub_cancel]
    have hkn : (nw k).toNat = k := nw_toNat (by omega)
    have hwf4 := hm4.pre.pre.wf
    obtain ⟨σ4, mp4, ep4, sh4, hle4, hW4, hmp4⟩ := hm4.pre.open H.ma
    have hy4 := (hm4.env hwf hy).up hle4 hwf4
    have hr4 := hm4.rea hwf h.v0 hr
    have ei4 : fs4.atoms.inst ii = fs.atoms.inst ii := hm4.later.atoms.inst ii hin
    rw [← ei4] at hr4
    have hkr : k < NM.rng (absN fs.atoms fs.nodes a) := by omega
    have fin : ∀ {s5 : St σ} {r : W} {R : SR → St σ → Prop}, s5.mem = s4.mem → s5.ffi = s4.ffi → s5.clock ≤ N →
        ((r = 0 ∧ (uses (absN fs.atoms fs.nodes a) k = true → NM.slot l k = .dummy)) ∨ (RefM σ4 I4 fs4 r (NM.slot l k) ∧ uses (absN fs.atoms fs.nodes a) k = true)) →
        (∀ vs s', (∃ (k : Nat) (ty4 : Gh) (I4 : IdMap) (fs4 : State) (g : Nat) (gr : FRec), vs = [Mw, wf, I4.F g, nw ii, nw k, I.N a, y] ∧ k < 65535 ∧ k ≤ NM.rng (absN fs.atoms fs.nodes a) ∧ s'.clock ≤ N ∧
          MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty4 b s' I4 fs4 ∧ fs4.frames[g]? = some gr ∧ gr.inst = ii ∧
          ∀ i, SV fs4 (absN fs.atoms fs.nodes a) (NM.slot l (k + i)) (k + i) (gr.slots.getD i 0)) → R (.norm vs) s') →
        wp (if r = 0 then (Nm.l_fr_make_c C (I4.F g) 18446744073709551614 1 2 0).call (fun w => PM.pure (SR.norm [r, Mw, wf, w, nw ii, nw k, I.N a, y])) PM.throw
          else (Fd C Nm.prog (nm [109, 95, 114, 98]) [r]).call (fun w => PM.popS List.tail ((Nm.l_fr_make_c C (I4.F g) 18446744073709551615 1 1 w).call
            (fun w_3 => PM.pure (SR.norm (w :: [r, Mw, wf, w_3, nw ii, nw k, I.N a, y]))) PM.throw)) PM.throw) (popQ List.tail R) X s5 :=
      fun {s5 r R} m5 f5 c5 hr5 hR =>
        have hp5 := hm4.pre.pin (Sx := Sx) (v0 := v0) (s' := s5) H.env H.ma hle4 hW4 hmp4 m5 f5
        closew_step (Sx := Sx) (v0 := v0) H M hp5.pre (hm4.vok h.v0) c5 hr4 hg hgi hSV hr5 fun ty' I' fs' s' g' gr' q1 q2 q3 q4 q5 =>
          hR _ _ ⟨k, ty', I', fs', g', gr', rfl, by omega, by omega, q2, (hm4.trans hp5 (Nat.le_refl _)).trans q1 (Nat.le_refl _), q3, q4, q5⟩
    -- the entry is read
    have rd : ∀ {R : SR → St σ → Prop} {f : W → SR}, uses (absN fs.atoms fs.nodes a) k = true → (∀ r s5, s5.mem = s4.mem → s5.ffi = s4.ffi → s5.clock ≤ N →
        ((r = 0 ∧ (uses (absN fs.atoms fs.nodes a) k = true → NM.slot l k = .dummy)) ∨ (RefM σ4 I4 fs4 r (NM.slot l k) ∧ uses (absN fs.atoms fs.nodes a) k = true)) → R (f r) s5) →
        wp ((Nm.l_m_peek C (nw k) y).call (fun w => PM.pure (f w)) PM.throw) R X s4.dec := fun hu hR => by
      refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hc4) (fun _ => m_peek_wp (s := s4.dec.dec) hm4.pre.pre.dec.dec hW4 (k := nw k) (by omega) hy4) fun w s5 hc5 hw => ?_
      obtain ⟨b1, b2, b3⟩ := hw
      rw [hkn] at b3
      refine wp_pure (hR _ _ b1 b2 hc5 ?_)
      rcases b3 with ⟨c1, c2⟩ | c
      · exact .inl ⟨c1, fun _ => c2⟩
      · exact .inr ⟨c, hu⟩
    have hk63 : (nw k : W) < 63 ↔ k < 63 := by rw [BitVec.lt_def, hkn]; rfl
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.set]
    simp only [ek]
    refine wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => ?_))
    · have q := hk63.mp q
      refine wp_ite (fun _ => ?_) fun c => absurd (show (nw k).toNat < 64 by omega) c
      have hb : Mw >>> (nw k).toNat &&& 1 = 0 ↔ (nmask (absN fs.atoms fs.nodes a)).keep k = false := by rw [hkn, bit_word, hMw.lo q]
      refine wp_ite (fun c => wp_pure (fin rfl rfl (Nat.le_trans (Nat.sub_le _ _) hc4) (.inl ⟨rfl, fun u => ?_⟩) fun _ _ q => q)) fun c => ?_
      · have u' := (NM.uses_iff'.mp u).1.1; rw [hb.mp c] at u'; exact nomatch u'
      · refine rd (NM.uses_iff'.mpr ⟨⟨?_, .inl q⟩, .inl hkr⟩) fun r s5 c1 c2 c3 c4 => fin c1 c2 c3 c4 fun _ _ q => q
        cases d : (nmask (absN fs.atoms fs.nodes a)).keep k with
        | true => rfl
        | false => exact absurd (hb.mpr d) c
    · have q : 63 ≤ k := by have := mt hk63.mpr q; omega
      have hf32 : NM.nfar (absN fs.atoms fs.nodes a) ≤ 4294967295 := (NM.nfar_ge _).2
      have hfk : wf ≤ nw k ↔ NM.nfar (absN fs.atoms fs.nodes a) ≤ k := by rw [hfar, BitVec.le_def, hkn, nw_toNat (by omega)]
      refine wp_ite (fun c => ?_) fun c => wp_pure (fin rfl rfl (Nat.le_trans (Nat.sub_le _ _) hc4) (.inl ⟨rfl, fun u => ?_⟩) fun _ _ q => q)
      · refine rd (NM.uses_iff'.mpr ⟨⟨?_, .inr (hfk.mp c)⟩, .inl hkr⟩) fun r s5 c1 c2 c3 c4 => fin c1 c2 c3 c4 fun _ _ q => q
        rw [NM.Mask.keep, ite_eq_right (by omega)]; exact ho
      · rcases (NM.uses_iff'.mp u).1.2 with d | d
        · omega
        · exact absurd (hfk.mpr d) c

/-- **The mask is read**: with the overflow bit the other way is taken. -/
theorem mask_rd {α : Type} {A : W → PM σ α} {B : PM σ α} {Q : α → St σ → Prop} {w Mw p : W} (hw : (¬ 2147483647 < w ∧ Mw = w) ∨ (2147483647 < w ∧ ld64 C s.mem p = some Mw)) (h32 : w.toNat < 2 ^ 32)
    (hA : Mw &&& 9223372036854775808 = 0 → wp (A Mw) Q X s) (hB : Mw &&& 9223372036854775808 ≠ 0 → wp B Q X s) :
    wp (if 2147483647 < w then PM.ev (fun s => ld64 C s.mem p) fun v => if v &&& 9223372036854775808 = 0 then A v else B else A w) Q X s := by
  rcases hw with ⟨q, rfl⟩ | ⟨q, q2⟩
  · exact wp_ite (fun c => absurd c q) fun _ => hA (top_word.mpr (by omega))
  · exact wp_ite (fun _ => wp_ev (by exact q2) (wp_ite hA hB)) fun c => absurd q c

/-- **The frame below the chunks**: the one that was met, or a new one without entries. -/
theorem src_rd (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hN : s.clock ≤ N) {n Mw y src : W} {k ii : Nat} {e : ConLeche.Expr} {l : List NM.Val}
    (hii : ii < 2 ^ 32) (hin : ii < fs.atoms.nin)
    (hs : (∃ f fr, src = I.F f ∧ src ≠ 0 ∧ fs.frames[f]? = some fr ∧ fr.inst = ii ∧ ∀ i, NM.slot l (k + i) = NM.slot (absF fs f).slots i) ∨ (src = 0 ∧ ∀ i, k ≤ i → uses e i = true → NM.slot l i = .dummy))
    {Q : SR → St σ → Prop}
    (hQ : ∀ {s3 : St σ} {ty3 : Gh} {I3 : IdMap} {fs3 : State} {f : Nat} {fr : FRec}, s3.clock ≤ N → MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty3 b s3 I3 fs3 →
      fs3.frames[f]? = some fr → fr.inst = ii → (∀ i, k ≤ i → uses e i = true → NM.slot l i = NM.slot (absF fs3 f).slots (i - k)) → Q (.norm [nw k, I3.F f, nw ii, Mw, n, y]) s3) :
    wp (if src = 0 then (Nm.l_fr_root C (nw ii)).call (fun w => PM.pure (SR.norm [nw k, w, nw ii, Mw, n, y])) PM.throw else PM.pure (SR.norm [nw k, src, nw ii, Mw, n, y])) Q X s := by
  have hwf := h.pre.wf
  rcases hs with ⟨f, fr, rfl, h1, h2, h3, h4⟩ | ⟨rfl, h4⟩
  · refine wp_ite (fun q => absurd q h1) fun _ => wp_pure (hQ hN (h.refl b) h2 h3 fun i hi _ => ?_)
    have := h4 (i - k); rwa [show k + (i - k) = i by omega] at this
  · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_callC (N := N) hN (fun _ => fr_root_wp H.env h.pre.dec hii hin) fun x s1 hc1 hw => ?_
    obtain ⟨f, fs1, I1, ty1, ⟨e1, rfl, e3⟩, e4⟩ := hw
    have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 :=
      .eng h e4 (.move (Mv.internF hwf h.pre.cok hin (by intro _ q; simp at q) NM.L2.NoTrail.nil e1))
    refine wp_pure (hQ hc1 hm e3 rfl fun i hi hu => ?_)
    rw [h4 i hi hu, NM.L2.absF_of e3]; exact (slot_nil _).symm

theorem close_succ (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) : CloseAt (lvlSvc hctx hD hX slot S) T Sx nn (N + 1) := by
  intro v0 ty b s I fs x y V h hcl hrea
  obtain ⟨a, ii, l, ha, rfl, hy, rfl⟩ := hcl
  have hN : s.clock ≤ N := Nat.lt_succ_iff.mp h.clk
  have hwf := h.wf
  have hP := h.pre.pre
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  have hy' : EnvM σm I fs y ii l := hy.up hle hwf
  obtain ⟨r, hrow, hab, -, hat, -⟩ := hP.nodeR ha
  obtain ⟨t, ht, t1, -, -⟩ := hrow.tags
  have eS : SSE = 148176367616 := rfl
  unfold Nm.l_m_close
  show wp (Nm.s_m_close C _ _).1 _ _ _
  dsimp only [Nm.s_m_close]
  refine wp_ev (by exact ht) (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure ?_)))
  · -- a variable
    obtain ⟨i, rfl⟩ := t1 q
    obtain ⟨-, h2, h3⟩ := hrow
    refine wp_ev h2 (wp_callC hN (fun _ => m_look_wp (s := s.dec) hP.dec hW (k := nw i) (by rw [nw_toNat h3]; exact h3) hy') fun w s1 hc1 hw => ?_)
    obtain ⟨a1, a2, a3⟩ := hw
    rw [nw_toNat h3] at a3
    have hp := h.pre.pin (Sx := Sx) (v0 := v0) (s' := s1.dec) H.env H.ma hle hW hmp a1 a2
    have e : FEqv fs (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) (NM.slot l i) := fun env _ => by rw [hab]; exact NM.clo_bvar i _ _
    refine wp_popS ?_
    rw [Fd_mrb hctx]
    refine wp_callC hc1 (fun hc => M.rb v0 _ _ s1.dec I fs w _ ⟨hc, hp.pre, h.v0⟩ a3 (hrea.feqv e)) fun w2 s2 _ hw2 => wp_pure ?_
    exact MRes.after hp (Nat.le_refl _) (hw2.imp fun _ _ _ hm q => q.feqv (hm.feqv e))
  -- the mask
  obtain ⟨w, Mw, w1, hMw, w2⟩ := hP.maskW ha
  dsimp only [seqQ, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine wp_ev (by exact w1) (wp_popS (wp_seqS ?_))
  have hNa := hP.N32 (n := a) (by rw [← hP.nsz.1]; exact ha)
  refine mask_rd (A := fun v => PM.pure (SR.norm [v, I.N a, y])) w2 (ld32_lt (hP.mask4 ha) w1) (fun hov => wp_pure ?_) fun c => ?_
  rotate_left
  · rw [Fd_mclosew hctx]
    have ho : (nmask (absN fs.atoms fs.nodes a)).ovf = true := by
      rw [hMw.ovf, decide_eq_true_iff]; have := mt top_word.mpr c; omega
    exact wp_callC hN (fun hc => close_w H M (h.dec hc) ha hy hrea ho) fun w s1 _ hw => wp_pure hw
  obtain ⟨hkeep, hbit⟩ := hMw.narrow hov
  have huse : ∀ j, uses (absN fs.atoms fs.nodes a) j = true → j < 63 := fun j hj => (hkeep j (NM.uses_iff'.mp hj).1.1).1
  refine wp_ite (fun q => ?_) fun q => ?_
  · -- a frame
    cases hy' with
    | nil h0 => subst h0; exact absurd (show (2147483648 : W) ≤ 0 from q) (by decide)
    | @chunk i _ _ z hi h0 _ _ => subst h0; have ci := cref_toNat (i := i) (by omega); exact absurd (show (2147483648 : W).toNat ≤ (cref i).toNat from q) (by rw [ci, show (2147483648 : W).toNat = 2147483648 from rfl]; omega)
    | @frame f fr hfr h0 =>
      subst h0
      rw [Fd_meval hctx]
      refine wp_callC hN (fun hc => eval_mc (wr := true) (Sx := Sx) H (h.dec hc) ha hfr hrea (by rw [NM.L2.absF_of hfr]) (fun k _ => ⟨fun c => c, .refl _ _⟩) fun k k1 k2 => ?_) fun w s1 _ hw => wp_pure hw
      rw [(hkeep k k1).2] at k2; exact nomatch k2
  -- chunks
  have hin : ii < fs.atoms.nin := hy'.nin hwf
  refine wp_callC hN (fun _ => m_inst_wp (s := s.dec) hP.dec hW hy') fun w s1 hc1 hw => ?_
  obtain ⟨a1, a2, rfl, hii⟩ := hw
  have hp1 := h.pre.pin (Sx := Sx) (v0 := v0) (s' := s1) H.env H.ma hle hW hmp a1 a2
  refine wp_popS (wp_seqS (wp_ite (fun q0 => ?_) fun q0 => wp_pure ?_))
  · have q0 : Mw = 0 := q0
    have hu : ∀ k, uses (absN fs.atoms fs.nodes a) k = false := fun k => by
      by_cases c : k < 63
      · exact (hbit k c).mp (by rw [q0]; simp)
      · cases d : uses (absN fs.atoms fs.nodes a) k with
        | false => rfl
        | true => exact absurd (huse k d) c
    exact eval_root (Sx := Sx) H hp1.pre h.v0 ha hii hin hrea hu fun _ _ hr => MRes.after hp1 (Nat.le_refl _) hr
  refine wp_popS (wp_seqS ?_)
  refine walk (N := N) H hp1.pre.pre (by rw [a1]; exact hW) hc1 hy' hbit huse fun s2 k src m2 f2 hc2 hk hsrc => ?_
  have hp2 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s2 I fs := h.pre.pin H.env H.ma hle hW hmp (m2.trans a1) (f2.trans a2)
  -- the frame below the chunks
  refine wp_seqS (src_rd (Sx := Sx) (v0 := v0) H hp2.pre hc2 hii hin hsrc fun {s3 ty3 I3 fs3 f fr} hc3 hm3 hf hi hbelow => ?_)
  have hm4 := hp2.trans hm3 (Nat.le_refl _)
  have ho := hm4.pre.pre.ss
  have hb := hm4.pre.pre.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  have hsn := slot4_toNat (b := b) (j := k) (n := k) (by omega) (Nat.le_refl _)
  refine wp_ev (by exact ho.1) (wp_ite (fun _ => wp_throw (hX _)) fun hg => wp_st64 ho.2 (wp_popS (wp_seqS ?_)))
  have hg' : (slot4 b k).toNat ≤ SSE := by
    have : ¬ (148176367616 : W) < b + nw k <<< (2 : Nat) := hg
    rw [slot4_nw, BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at this; omega
  have ht' : TopOK (slot4 b k) := ⟨by omega, by omega, by omega⟩
  obtain ⟨hs5, -⟩ := hm4.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s3 with mem := upd1 s3.mem GSS (slot4 b k) }) H.env ht' rfl rfl
  have hm5 := hm4.trans hs5 (Nat.le_refl _)
  have hr5 := hm5.rea hwf h.v0 hrea
  have ei : fs3.atoms.inst ii = fs.atoms.inst ii := hm4.later.atoms.inst ii hin
  rw [← ei] at hr5
  have e0 : b + nw k <<< (2 : Nat) = slot4 b k := slot4_nw
  show wp _ _ X { s3 with mem := upd1 s3.mem GSS (b + nw k <<< (2 : Nat)) }
  rw [e0]
  refine collect (N := N) H M hm5.pre (hm5.vok h.v0) hc3 rfl hb hk (hm5.env hwf hy) hr5 hbit fun ty6 I6 fs6 s6 R hm6 hRl hc6 hA hSV => ?_
  have hm7 := hm5.trans hm6 (Nat.le_refl _)
  have hl36 := hs5.later.trans hm6.later
  have ea : absN fs6.atoms fs6.nodes a = absN fs.atoms fs.nodes a := hm7.later.absN hwf ha
  have ei6 : fs6.atoms.inst ii = fs.atoms.inst ii := hm7.later.atoms.inst ii hin
  have hr6 := hm7.rea hwf h.v0 hrea
  have hRr : R.reverse.length = k := by rw [List.length_reverse, hRl]
  have hf6 : fs6.frames[f]? = some fr := hl36.frames _ _ hf
  have eF : I6.F f = I3.F f := (hs5.trans hm6 (Nat.le_refl _)).ext.F f (Array.getElem?_eq_some_iff.mp hf).1
  have eN : I6.N = I.N := hm7.ext.N
  have eA : absF fs6 f = absF fs3 f := hl36.absF hm4.pre.pre.wf hf
  rw [← eF, ← eN]
  have := close_end (Sx := Sx) (b := b) H hm6.pre (hm7.vok h.v0) (a := a) (by rw [hm7.nodes]; exact ha) hf6 (i := fs.atoms.inst ii) (l := l) (by rw [ea]; exact hr6) (by rw [hi]; exact ei6) (Z := R.reverse) (by omega)
    hA hb (by rw [ea]; exact fun j hj => (hkeep j hj).2) (by
      rw [ea, hRr]
      intro t ht
      have q := hSV t ht
      rwa [show R.reverse.getD (k - 1 - t) 0 = R.getD t 0 by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), hRl, show k - 1 - (k - 1 - t) = t by omega, ← List.getD_eq_getElem?_getD]]) (by
      rw [ea, hRr, eA]; exact hbelow) (by omega) (Q := popQ (fun vs => vs.tail.tail) (popQ (fun vs => vs.tail.tail) (popQ List.tail (popQ List.tail (retQ (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l))))))))
    fun w s7 hw => by rw [ea] at hw; exact MRes.after hm7 (Nat.le_refl _) hw
  rw [hRr] at this
  exact this
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.close_succ
