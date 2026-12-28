import ConPanqueque.Lift.Trial.NatDivmod

/-!
# Trial: operations on small numbers

**`smallB_wp`**: the part of `reduce_nat` after both operands are numbers: small ones are computed inline, the others go to `nat_big_op`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms VOK K natRes2 bools2)

variable {σ : Type}

/-- The end of `reduce_nat`. -/
noncomputable def smallB (C : Ctx) (x : List W) (w w1 w2 w3 : W) : PM σ SR :=
  ((if w1 ||| w3 < 4294967296 then if x.getD 1 0 = 0 then (Nm.l_mk_small C (w1 + w3)).call (fun w => PM.pure (SR.retv w)) PM.throw else if x.getD 1 0 = 1 then if w1 ≤ w3
  then (Nm.l_mk_small C 0).call (fun w => PM.pure (SR.retv w)) PM.throw else (Nm.l_mk_small C (w1 - w3)).call (fun w => PM.pure (SR.retv w)) PM.throw else if x.getD 1 0 = 2
  then (Nm.l_mk_small C (w1 * w3)).call (fun w => PM.pure (SR.retv w)) PM.throw else if x.getD 1 0 = 4 then if w1 = w3 then PM.ev (fun s => ld64 C s.mem 68719477384) fun y
  => (Nm.l_mk_const C y 0).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.ev (fun s => ld64 C s.mem 68719477392) fun y => (Nm.l_mk_const C y 0).call (fun w => PM.pure
  (SR.retv w)) PM.throw else if x.getD 1 0 = 5 then if w1 ≤ w3 then PM.ev (fun s => ld64 C s.mem 68719477384) fun y => (Nm.l_mk_const C y 0).call (fun w => PM.pure (SR.retv
  w)) PM.throw else PM.ev (fun s => ld64 C s.mem 68719477392) fun y => (Nm.l_mk_const C y 0).call (fun w => PM.pure (SR.retv w)) PM.throw else (if x.getD 1 0 = 3 then if w3
  = 0 then (Nm.l_mk_small C 1).call (fun w => PM.pure (SR.retv w)) PM.throw else if w1 ≤ 1 then (Nm.l_mk_small C w1).call (fun w => PM.pure (SR.retv w)) PM.throw else
  PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _ => some (x1.getD 0 0)) (fun x => (if 4294967296 ≤ (x.set 1 (x.getD 1 0 * x.getD 4 0)).getD 1 0 then PM.pure (SR.brk
  (x.set 1 (x.getD 1 0 * x.getD 4 0))) else PM.pure (SR.norm (x.set 1 (x.getD 1 0 * x.getD 4 0)))).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 - 1)))) (w3 :: 1 ::
  w3 :: w2 :: w1 :: w :: x)).seqS fun x => if x.getD 0 0 = 0 then (Nm.l_mk_small C (x.getD 1 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm x)) else
  PM.pure (SR.norm (w3 :: w2 :: w1 :: w :: x))).seqS fun x => (if x.getD 5 0 = 6 then if x.getD 0 0 = 0 then (Nm.l_mk_small C 0).call (fun w => PM.pure (SR.retv w))
  PM.throw else (Nm.l_nat_divmod C (x.getD 2 0) (x.getD 0 0)).call (fun v => PM.popS List.tail ((Nm.l_mk_small C v).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw
  else PM.pure (SR.norm x)).seqS fun x => (if x.getD 5 0 = 7 then if x.getD 0 0 = 0 then (Nm.l_mk_small C (x.getD 2 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else
  ((Nm.l_nat_divmod C (x.getD 2 0) (x.getD 0 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.ev (fun s => ld64 C s.mem (149253259264 + 32)) fun y =>
  (Nm.l_mk_small C y).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm x)).seqS fun x => (if x.getD 5 0 = 8 then (PM.while (fun x1 _ => some (x1.getD 0
  0)) (fun x => ((Nm.l_nat_divmod C (x.getD 2 0) (x.getD 0 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.ev (fun s => ld64 C s.mem (149253259264 + 32))
  fun v => PM.pure (SR.norm ((x.set 2 (x.getD 0 0)).set 0 v))) x).seqS fun x => (Nm.l_mk_small C (x.getD 2 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure
  (SR.norm x)).seqS fun x => (if x.getD 5 0 = 12 then if x.getD 2 0 = 0 then (Nm.l_mk_small C 0).call (fun w => PM.pure (SR.retv w)) PM.throw else if x.getD 0 0 < 32 then
  if BitVec.toNat (x.getD 0 0) < 64 then (Nm.l_mk_small C (x.getD 2 0 <<< BitVec.toNat (x.getD 0 0))).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.fault else
  PM.pure (SR.norm x) else PM.pure (SR.norm x)).seqS fun x => if x.getD 5 0 = 9 then (Nm.l_mk_small C (x.getD 2 0 &&& x.getD 0 0)).call (fun w => PM.pure (SR.retv w))
  PM.throw else if x.getD 5 0 = 10 then (Nm.l_mk_small C (x.getD 2 0 ||| x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else if x.getD 5 0 = 11 then
  (Nm.l_mk_small C (x.getD 2 0 ^^^ x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else if x.getD 5 0 = 13 then if 64 ≤ x.getD 0 0 then (Nm.l_mk_small C 0).call
  (fun w => PM.pure (SR.retv w)) PM.throw else if BitVec.toNat (x.getD 0 0) < 64 then (Nm.l_mk_small C (x.getD 2 0 >>> BitVec.toNat (x.getD 0 0))).call (fun w => PM.pure
  (SR.retv w)) PM.throw else PM.fault else PM.pure (SR.norm x) else PM.pure (SR.norm (w3 :: w2 :: w1 :: w :: x))).seqS fun x => (Nm.l_nat_big_op C (x.getD 5 0) (x.getD 2 0)
  (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- A write of the scratch words of the numbers, or of the lists of parameters, is no step of the model. -/
theorem EPre.scratch (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {s' : St σ} (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ (SOwn q ∨ (149251162112 ≤ q.toNat ∧ q.toNat < 149253259328) ∨ (149254307840 ≤ q.toNat ∧ q.toNat < 149258502144)) → s'.mem q = s.mem q) :
    ∃ ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I fs := by
  have hr := h.rep
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := hr.2.2
  have o1 : ∀ q, LvA q → s'.mem q = s.mem q := fun q c => hm q fun d => LvA.nlt c (by
    rcases d with d | d | d
    · exact .inr (.inl d)
    · exact .inr (.inr (.inr (.inl d)))
    · exact .inr (.inr (.inr (.inr d))))
  have o2 : ∀ q, BlOwn q → s'.mem q = s.mem q := fun q c => hm q fun d => by
    have c : q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352) ∨ (68719483008 ≤ q.toNat ∧ q.toNat < 68719483072) ∨
        (176901062656 ≤ q.toNat ∧ q.toNat < 179048546304) := by
      rcases c with c | c | c | c
      · exact .inl c
      · exact .inr (.inl c)
      · have := ownL c; omega
      · omega
    unfold SOwn at d; omega
  have o3 : ∀ q, BigOwn q → s'.mem q = s.mem q := fun q c => hm q fun d => by
    rcases d with d | d
    · exact d.out c
    · have := bigOwn_range c; omega
  obtain ⟨ty', q⟩ := h.atoms' hV hφ (.refl _) (a' := fs.atoms) (hr.next (hr.1.frame hD o1) (.refl _) (fun q c => o1 q (.inr (.inl c.ls)))
      ⟨N, off, L, nb, P, F, B, e, h1.frame hD.reg o3, h2.frame hD.reg o2, h3⟩)
    fun q c => hm q fun d => c (.inr (by
      rcases d with d | d | d
      · exact .inr (.inl d)
      · exact .inr (.inr (.inr (.inl d)))
      · exact .inr (.inr (.inr (.inr d)))))
  exact ⟨ty', q⟩

/-- A word that is a number: below 2^32 it is the number itself. -/
theorem EPre.numV (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {w : W} {n : Nat} (hw : NumL fs.atoms w n) :
    (w.toNat < 2 ^ 32 ∧ w = nw n ∧ n < 2 ^ 32) ∨ (2 ^ 32 ≤ w.toNat ∧ 2 ^ 32 ≤ n) := by
  obtain ⟨N, off, L, keep, h1, h2, -⟩ := EPre.numL hV h
  have hN := h1.rep.n1
  rcases h2 _ _ hw with ⟨a1, a2⟩ | ⟨i, i0, i1, a2, a3⟩
  · exact .inl ⟨by rw [a2, nw_toNat a1]; exact a1, a2, a1⟩
  · exact .inr ⟨by rw [a2, big_nat (by omega)]; omega, by rw [← a3]; exact h1.val_ge i0 i1⟩

theorem or_lt {x y : W} : x ||| y < 4294967296 ↔ x.toNat < 2 ^ 32 ∧ y.toNat < 2 ^ 32 := by
  rw [BitVec.lt_def, BitVec.toNat_or, show (4294967296 : W).toNat = 2 ^ 32 from rfl]
  exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩

set_option maxHeartbeats 8000000 in
/-- **The end of `reduce_nat`.** -/
theorem smallB_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {op : Nat} {N : Name}
    (hN : opNs[op]? = some N) {w1 w3 : W} {a c : Nat} (hx : NumL fs.atoms w1 a) (hy : NumL fs.atoms w3 c) (hb : op = 4 ∨ op = 5 → bools2 fs = true) {va cc hh na e w w2 : W} :
    wp (smallB C [va, nw op, cc, hh, na, e] w w1 w2 w3) (retQ fun z s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (OpP fs N a c z) s') X s := by
  have ho : op < 14 := (List.getElem?_eq_some_iff.mp hN).1
  have eo : ∀ {k : Nat}, k < 14 → (nw op = nw k ↔ op = k) := fun hk => ⟨fun e => nw_inj (by omega) (by omega) e, fun e => by rw [e]⟩
  let M0 : List W → St σ → Prop := fun vs s' => vs = [w3, w2, w1, w, va, nw op, cc, hh, na, e] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi
  let R : W → St σ → Prop := fun z s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (OpP fs N a c z) s'
  unfold smallB
  refine wp_seqI M0 ?_ ?_
  case refine_2 =>
    rintro _ s' ⟨rfl, e1, e2⟩
    refine wp_call ((nat_big_op_eng (s := s'.dec) hV hG hB hS (h.at e1 e2) hN hx hy hb).imp (fun z s2 hr => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have hr : ERes _ _ _ _ _ s'.mem s'.ffi _ _ _ _ := hr
    rw [e1, e2] at hr; exact hr
  refine wp_ite (fun q0 => ?_) fun _ => wp_pure ⟨rfl, rfl, rfl⟩
  obtain ⟨l1, l3⟩ := or_lt.mp q0
  obtain ⟨-, rfl, ha⟩ := (EPre.numV hV h hx).resolve_right (by omega)
  obtain ⟨-, rfl, hc⟩ := (EPre.numV hV h hy).resolve_right (by omega)
  clear l1 l3 q0
  have na1 : (nw a).toNat = a := nw_toNat ha
  have nc1 : (nw c).toNat = c := nw_toNat hc
  have z0 : ∀ {n : Nat}, n < 2 ^ 32 → (nw n = 0 ↔ n = 0) := fun hn => ⟨fun e => nw_inj hn (by decide) e, fun e => by rw [e]; rfl⟩
  -- a machine word that is the answer
  have sm : ∀ {Q : SR → St σ → Prop} {s' : St σ} {ty' : Gh} (z : W), EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I fs → ¬ (op = 4 ∨ op = 5) → z.toNat = binF op a c →
      (∀ y s2, R y s2 → Q (.retv y) s2) → wp ((Nm.l_mk_small C z).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s' := fun {Q s' ty'} z hst h45 hz hQ => by
    refine wp_call ((mk_small_eng (s := s'.dec) hV hB hS hst.pre.dec z).imp (fun y s2 hr => wp_pure (hQ _ _ ?_)) fun _ _ _ q => wp_throw q)
    refine ERes.after hst (hr.imp fun v fs' I' r => ?_)
    rw [hz] at r
    exact r.op hN h45
  have st : ∀ {s' : St σ}, s'.mem = s.mem → s'.ffi = s.ffi → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs := fun e1 e2 => (EStep.refl h).at e1 e2
  have bl : ∀ {Q : SR → St σ → Prop} {q : W}, op = 4 ∨ op = 5 → ld64 C s.mem q = some (nw (if binF op a c = 0 then fs.cfg.boolFalse else fs.cfg.boolTrue)) →
      (∀ y s2, R y s2 → Q (.retv y) s2) → wp (PM.ev (fun s => ld64 C s.mem q) fun y => (Nm.l_mk_const C y 0).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s := fun {Q q} h45 hq hQ => by
    refine (bool_eng hV hG h hN h45 (hb h45) (binF op a c = 0) Iff.rfl hq).imp ?_ fun _ _ _ q => q
    rintro (_ | _ | _ | z) s' hr
    · exact hr.elim
    · exact hr.elim
    · exact hr.elim
    · exact hQ _ _ hr
  obtain ⟨⟨t1, -⟩, -⟩ := (hG h.tab).tru
  obtain ⟨⟨f1, -⟩, -⟩ := (hG h.tab).fls
  refine wp_ite (fun q => ?_) fun n0 => wp_ite (fun q => ?_) fun n1 => wp_ite (fun q => ?_) fun n2 => wp_ite (fun q => ?_) fun n4 => wp_ite (fun q => ?_) fun n5 => ?_
  · obtain rfl : op = 0 := (eo (k := 0) (by decide)).mp q
    exact sm _ (st rfl rfl) (by decide) (by rw [BitVec.toNat_add, na1, nc1]; show _ = a + c; omega) fun _ _ h => h
  · obtain rfl : op = 1 := (eo (k := 1) (by decide)).mp q
    refine wp_ite (fun q => ?_) fun q => ?_
    · rw [BitVec.le_def, na1, nc1] at q
      exact sm _ (st rfl rfl) (by decide) (by show 0 = a - c; omega) fun _ _ h => h
    · rw [BitVec.le_def, na1, nc1] at q
      exact sm _ (st rfl rfl) (by decide) (by rw [BitVec.toNat_sub, na1, nc1]; show _ = a - c; omega) fun _ _ h => h
  · obtain rfl : op = 2 := (eo (k := 2) (by decide)).mp q
    have : a * c < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hc
    exact sm _ (st rfl rfl) (by decide) (by rw [BitVec.toNat_mul, na1, nc1]; exact Nat.mod_eq_of_lt this) fun _ _ h => h
  · obtain rfl : op = 4 := (eo (k := 4) (by decide)).mp q
    have hb4 : binF 4 a c = if a = c then 1 else 0 := rfl
    refine wp_ite (fun q => bl (.inl rfl) ?_ fun _ _ h => h) fun q => bl (.inl rfl) ?_ fun _ _ h => h
    · rw [hb4, ite_eq_left (nw_inj ha hc q), ite_eq_right (by decide)]; exact t1
    · have e0 : binF 4 a c = 0 := by rw [hb4]; exact ite_eq_right fun e => q (by rw [e])
      rw [ite_eq_left e0]; exact f1
  · obtain rfl : op = 5 := (eo (k := 5) (by decide)).mp q
    have hb5 : binF 5 a c = if a ≤ c then 1 else 0 := rfl
    refine wp_ite (fun q => bl (.inr rfl) ?_ fun _ _ h => h) fun q => bl (.inr rfl) ?_ fun _ _ h => h
    · rw [BitVec.le_def, na1, nc1] at q
      rw [hb5, ite_eq_left q, ite_eq_right (by decide)]; exact t1
    · rw [BitVec.le_def, na1, nc1] at q
      rw [hb5, ite_eq_right q, ite_eq_left rfl]; exact f1
  have h45 : ¬ (op = 4 ∨ op = 5) := fun c => c.elim (fun e => n4 ((eo (k := 4) (by decide)).mpr e)) fun e => n5 ((eo (k := 5) (by decide)).mpr e)
  clear n0 n1 n2 n4 n5
  have base : ∀ {Q : List W → St σ → Prop} {s' : St σ}, s'.mem = s.mem → s'.ffi = s.ffi → M0 [nw c, w2, nw a, w, va, nw op, cc, hh, na, e] s' := fun e1 e2 => ⟨rfl, e1, e2⟩
  -- pow
  refine wp_seqI M0 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl, rfl⟩) ?_
  · obtain rfl : op = 3 := (eo (k := 3) (by decide)).mp q
    refine wp_ite (fun q => ?_) fun c0 => wp_ite (fun q => ?_) fun a1 => ?_
    · have e0 := (z0 hc).mp q
      exact sm _ (st rfl rfl) h45 (by show 1 = a ^ c; rw [e0, Nat.pow_zero]) fun _ _ h => h
    · have c0 : c ≠ 0 := fun e => c0 ((z0 hc).mpr e)
      rw [BitVec.le_def, na1, show (1 : W).toNat = 1 from rfl] at q
      refine sm _ (st rfl rfl) h45 ?_ fun _ _ h => h
      rw [na1]; show a = a ^ c
      rcases (by omega : a = 0 ∨ a = 1) with e | e <;> subst e
      · rw [Nat.zero_pow (by omega)]
      · rw [Nat.one_pow]
    · refine wp_popS (wp_seqI (fun vs s' => ∃ k r, k ≤ c ∧ vs = [nw k, r, nw c, w2, nw a, w, va, nw 3, cc, hh, na, e] ∧ (k = 0 → r.toNat = a ^ c) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
      · refine wp_while (fun vs s' => ∃ k r, k ≤ c ∧ r < 2 ^ 32 ∧ vs = [nw k, nw r, nw c, w2, nw a, w, va, nw 3, cc, hh, na, e] ∧ r * a ^ k = a ^ c ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
          ⟨c, 1, Nat.le_refl _, by decide, rfl, Nat.one_mul _, rfl, rfl⟩
        rintro _ s' ⟨k, r, hk, hr, rfl, e1, e2, e3⟩
        refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
        · obtain rfl : k = 0 := (z0 (by omega)).mp q
          exact ⟨0, nw r, hk, rfl, fun _ => by rw [nw_toNat hr, ← e1, Nat.pow_zero, Nat.mul_one], e2, e3⟩
        · have k0 : k ≠ 0 := fun e => q ((z0 (by omega)).mpr e)
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have ej : nw (j + 1) - 1 = nw j := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
          have hra : r * a < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hr ha
          have em : nw r * nw a = nw (r * a) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, nw_toNat hr, na1, nwT64 (by omega)]; exact Nat.mod_eq_of_lt hra
          refine wp_seqI (fun vs s' => r * a < 2 ^ 32 ∧ vs = [nw (j + 1), nw (r * a), nw c, w2, nw a, w, va, nw 3, cc, hh, na, e] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
          · show wp (if 4294967296 ≤ nw r * nw a then PM.pure (SR.brk [nw (j + 1), nw r * nw a, nw c, w2, nw a, w, va, nw 3, cc, hh, na, e])
              else PM.pure (SR.norm [nw (j + 1), nw r * nw a, nw c, w2, nw a, w, va, nw 3, cc, hh, na, e])) _ _ _
            rw [em]
            refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨?_, rfl, e2, e3⟩
            · exact ⟨j + 1, nw (r * a), hk, rfl, fun e => absurd e (Nat.succ_ne_zero j), e2, e3⟩
            · rw [BitVec.le_def, nwT64 (by omega), show (4294967296 : W).toNat = 2 ^ 32 from rfl] at q; omega
          · rintro _ s2 ⟨b1, rfl, b2, b3⟩
            show wp (PM.pure (SR.norm [nw (j + 1) - 1, nw (r * a), nw c, w2, nw a, w, va, nw 3, cc, hh, na, e])) _ _ _
            rw [ej]
            exact wp_pure ⟨j, r * a, by omega, b1, rfl, by rw [← e1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (a ^ j) a], b2, b3⟩
      · rintro _ s' ⟨k, r, hk, rfl, e1, e2, e3⟩
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, e2, e3⟩
        exact sm _ (st e2 e3) h45 (e1 ((z0 (by omega)).mp q)) fun _ _ h => h
  rintro _ s1 ⟨rfl, m1, f1'⟩
  -- div
  refine wp_seqI M0 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, f1'⟩) ?_
  · obtain rfl : op = 6 := (eo (k := 6) (by decide)).mp q
    refine wp_ite (fun q => ?_) fun q => ?_
    · have e0 := (z0 hc).mp q
      exact sm _ (st m1 f1') h45 (by show 0 = a / c; rw [e0, Nat.div_zero]) fun _ _ h => h
    · have c0 : c ≠ 0 := fun e => q ((z0 hc).mpr e)
      refine wp_call ((nat_divmod_wp (s := s1.dec) hD.reg ha (by omega) hc).imp ?_ fun _ _ _ q => wp_throw q)
      rintro z s2 ⟨rfl, g1, g2, -, g3⟩
      obtain ⟨ty', hst⟩ := EPre.scratch hV h (s' := s2) (by rw [g1]; show SameF _ s1.ffi; rw [f1']; exact .refl _) fun q hq => (g3 q fun e => hq (.inr (.inl (by rw [e]; decide)))).trans (congrFun m1 q)
      refine wp_popS (sm _ hst h45 ?_ fun _ _ h => h)
      rw [nw_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]; rfl
  rintro _ s1 ⟨rfl, m1, f1'⟩
  -- mod
  refine wp_seqI M0 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, f1'⟩) ?_
  · obtain rfl : op = 7 := (eo (k := 7) (by decide)).mp q
    refine wp_ite (fun q => ?_) fun q => ?_
    · have e0 := (z0 hc).mp q
      exact sm _ (st m1 f1') h45 (by rw [e0]; show (nw a).toNat = a % 0; rw [na1, Nat.mod_zero]) fun _ _ h => h
    · have c0 : c ≠ 0 := fun e => q ((z0 hc).mpr e)
      refine wp_seqI (fun _ s2 => ∃ ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s2 I fs ∧ ld64 C s2.mem 149253259296 = some (nw (a % c))) ?_ ?_
      · refine wp_call ((nat_divmod_wp (s := s1.dec) hD.reg ha (by omega) hc).imp ?_ fun _ _ _ q => wp_throw q)
        rintro z s2 ⟨rfl, g1, g2, g4, g3⟩
        obtain ⟨ty', hst⟩ := EPre.scratch hV h (s' := s2) (by rw [g1]; show SameF _ s1.ffi; rw [f1']; exact .refl _) fun q hq => (g3 q fun e => hq (.inr (.inl (by rw [e]; decide)))).trans (congrFun m1 q)
        exact wp_pure ⟨ty', hst, by rw [ld64, g4, g2]; rfl⟩
      · rintro _ s2 ⟨ty', hst, g⟩
        refine wp_ev (a := nw (a % c)) (by exact g) (sm _ hst h45 ?_ fun _ _ h => h)
        rw [nw_toNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]; rfl
  rintro _ s1 ⟨rfl, m1, f1'⟩
  -- gcd
  refine wp_seqI M0 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, f1'⟩) ?_
  · obtain rfl : op = 8 := (eo (k := 8) (by decide)).mp q
    refine wp_seqI (fun vs s2 => ∃ ty' x, x < 2 ^ 32 ∧ vs.getD 2 0 = nw x ∧ x = Nat.gcd a c ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s2 I fs) ?_ ?_
    · refine wp_while (fun vs s2 => ∃ ty' x y, x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ vs = [nw y, w2, nw x, w, va, nw 8, cc, hh, na, e] ∧ Nat.gcd x y = Nat.gcd a c ∧
        EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s2 I fs) ?_ ⟨ty, a, c, ha, hc, rfl, rfl, st m1 f1'⟩
      rintro _ s2 ⟨ty', x, y, x1, y1, rfl, hg, hst⟩
      refine ⟨nw y, rfl, fun q => ?_, fun q => ?_⟩
      · obtain rfl : y = 0 := (z0 y1).mp q
        exact ⟨ty', x, x1, rfl, by rw [← hg, Nat.gcd_zero_right], hst⟩
      · have y0 : y ≠ 0 := fun e => q ((z0 y1).mpr e)
        refine wp_seqI (fun vs s3 => vs = [nw y, w2, nw x, w, va, nw 8, cc, hh, na, e] ∧ ld64 C s3.mem 149253259296 = some (nw (x % y)) ∧
          ∃ ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s3 I fs) ?_ ?_
        · refine wp_call ((nat_divmod_wp (s := s2.dec.dec) hD.reg x1 (by omega) y1).imp ?_ fun _ _ _ q => wp_throw q)
          rintro z s3 ⟨rfl, g1, g2, g4, g3⟩
          obtain ⟨ty2, hst2⟩ := EPre.scratch hV hst.pre (s' := s3) (by rw [g1]; exact .refl _) fun q hq => g3 q fun e => hq (.inr (.inl (by rw [e]; decide)))
          exact wp_pure ⟨rfl, by rw [ld64, g4, g2]; rfl, ty2, hst.trans hst2⟩
        · rintro _ s3 ⟨rfl, g, ty2, hst2⟩
          refine wp_ev (a := nw (x % y)) (by exact g) (wp_pure ⟨ty2, y, x % y, y1, Nat.lt_of_le_of_lt (Nat.mod_le _ _) x1, rfl, ?_, hst2⟩)
          rw [← hg, Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]
    · rintro vs s2 ⟨ty', x, x1, v2, hg, hst⟩
      rw [v2]
      exact sm _ hst h45 (by rw [nw_toNat x1, hg]; rfl) fun _ _ h => h
  rintro _ s1 ⟨rfl, m1, f1'⟩
  -- shiftLeft
  refine wp_seqI M0 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, f1'⟩) ?_
  · obtain rfl : op = 12 := (eo (k := 12) (by decide)).mp q
    refine wp_ite (fun q => ?_) fun _ => wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, f1'⟩
    · have e0 := (z0 ha).mp q
      exact sm _ (st m1 f1') h45 (by show 0 = a * 2 ^ c; rw [e0, Nat.zero_mul]) fun _ _ h => h
    · have q : (nw c).toNat < 32 := q
      rw [nc1] at q
      refine wp_ite (fun _ => ?_) fun q' => absurd (show (nw c).toNat < 64 by omega) q'
      refine sm _ (st m1 f1') h45 ?_ fun _ _ h => h
      show (nw a <<< (nw c).toNat).toNat = a * 2 ^ c
      rw [nc1, BitVec.toNat_shiftLeft, na1, Nat.shiftLeft_eq]
      refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt q)) (Nat.two_pow_pos _)) (by decide))
  rintro _ s1 ⟨rfl, m1, f1'⟩
  refine wp_ite (fun q => ?_) fun _ => wp_ite (fun q => ?_) fun _ => wp_ite (fun q => ?_) fun _ => wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, f1'⟩
  · obtain rfl : op = 9 := (eo (k := 9) (by decide)).mp q
    exact sm _ (st m1 f1') h45 (by show (nw a &&& nw c).toNat = _; rw [BitVec.toNat_and, na1, nc1]; rfl) fun _ _ h => h
  · obtain rfl : op = 10 := (eo (k := 10) (by decide)).mp q
    exact sm _ (st m1 f1') h45 (by show (nw a ||| nw c).toNat = _; rw [BitVec.toNat_or, na1, nc1]; rfl) fun _ _ h => h
  · obtain rfl : op = 11 := (eo (k := 11) (by decide)).mp q
    exact sm _ (st m1 f1') h45 (by show (nw a ^^^ nw c).toNat = _; rw [BitVec.toNat_xor, na1, nc1]; rfl) fun _ _ h => h
  · obtain rfl : op = 13 := (eo (k := 13) (by decide)).mp q
    refine wp_ite (fun q => ?_) fun q => ?_
    · have q : 64 ≤ (nw c).toNat := q
      rw [nc1] at q
      refine sm _ (st m1 f1') h45 ?_ fun _ _ h => h
      show 0 = a / 2 ^ c
      have : 2 ^ 32 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]
    · have q : ¬ 64 ≤ (nw c).toNat := q
      refine wp_ite (fun _ => ?_) fun q' => absurd (show (nw c).toNat < 64 by omega) q'
      refine sm _ (st m1 f1') h45 ?_ fun _ _ h => h
      show (nw a >>> (nw c).toNat).toNat = a / 2 ^ c
      rw [BitVec.toNat_ushiftRight, na1, nc1, Nat.shiftRight_eq_div_pow]
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.smallB_wp
