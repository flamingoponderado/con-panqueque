import ConPanqueque.Lift.Trial.LitNum
import ConPanqueque.Lift.Trial.Major

/-!
# Trial: the value of a number

**`mk_num_eng`**: the value row of a literal; **`EPre.mkNum`**: after an operation on numbers, `mk_num` of its answer is `mkNatM`;
**`mk_small_eng`**: the same for a machine word.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps VRec VOK internV rowD mkNatM rawNat2)

variable {σ : Type}

/-- The word `w` is a literal in use, the number `n`. -/
def NumL (a : Atoms) (w : W) (n : Nat) : Prop := ∃ k x, NumW w k x ∧ a.litR k x ∧ a.lit k x = .natVal n

theorem NumL.mono {a a' : Atoms} {w : W} {n : Nat} (h : NumL a w n) (hx : a.Ext a') : NumL a' w n := by
  obtain ⟨k, x, h1, h2, h3⟩ := h
  exact ⟨k, x, h1, (hx.lit k x h2).1, (hx.lit k x h2).2.trans h3⟩

theorem litG {s s' : NM.L2.State} {k x v : Nat} (hwf : s.WF) (hc : s.COK) (hl : s.atoms.litR k x) (h : internV (.lit k x) s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ s'.c = s.c ∧ VOK s' v := by
  obtain ⟨hle, hwf', hrow, hpos, ha, -, -⟩ := NM.L2.internV_spec (r := .lit k x) hwf hl (fun h => nomatch h) h
  exact ⟨hle, hwf', hc.mono hwf hle (NM.L2.internV_c h), NM.L2.internV_c h, hpos, (Array.getElem?_eq_some_iff.mp hrow).1⟩

section
variable {C : Ctx} {ops : NM.L2.AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap}
  {fs : NM.L2.State}

/-- `intern` of a literal's row. -/
theorem intern_lit_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {k x : Nat} (hk : 2 ≤ k ∧ k ≤ 5) (hx : x < 2 ^ 32) (hl : fs.atoms.litR k x) :
    wp (Nm.l_intern C (nw k) (nw x) 0 0) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV (.lit k x) fs = .ok (v, fs') ∧ VOK fs' v ∧ fs'.vals[v]? = some (.lit k x) ∧ y = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  have ht : ∀ {c : W}, c.toNat < 2 ∨ 5 < c.toNat → nw k ≠ c := fun hc q => by rw [← q, hkn] at hc; omega
  refine (hp.evm.intern hp.evc hp.top (r := .lit k x) (tag := nw k) (a := nw x) (c := 0) (k := 0) (vd := 0) ⟨hk.1, hk.2, hx⟩ rfl
    ⟨fun q => absurd q (ht (by decide)), fun q => absurd q (ht (by decide)), fun q => absurd q (by rw [BitVec.le_def, hkn, show (8 : W).toNat = 8 from rfl]; omega), fun _ _ => rfl⟩).imp ?_
    fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g1, g2, g3, g4, -⟩ := litG hp.wf hp.cok hl q1
    exact ⟨g1, g2, g3, by rw [g4]⟩
  · rintro v fs' I' ⟨q1, q2, q3⟩
    exact ⟨q1, (litG hp.wf hp.cok hl q1).2.2.2.2, q3, q2⟩

theorem low32 {x : Nat} (hx : x < 2 ^ 32) : ((4294967296 : W) ||| nw x) &&& 4294967295 = nw x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, big_nat hx, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat hx]; omega

/-- **`mk_num`**: the row of a literal. -/
theorem mk_num_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {w : W} {k x : Nat} (hw : NumW w k x) (hl : fs.atoms.litR k x) :
    wp (Nm.l_mk_num C w) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV (.lit k x) fs = .ok (v, fs') ∧ VOK fs' v ∧ fs'.vals[v]? = some (.lit k x) ∧ y = I'.V v) s') X s := by
  dsimp only [Nm.l_mk_num, Nm.s_mk_num]
  rcases hw with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩
  · refine wp_ite (fun _ => wp_retS (wp_call ((intern_lit_eng (s := s.dec) hV h.dec (k := 2) (by decide) hx hl).imp (fun _ _ q => wp_pure q) fun _ _ _ q => wp_throw q))) fun q => absurd ?_ q
    rw [BitVec.lt_def, nw_toNat (by omega)]; exact hx
  · refine wp_ite (fun q => absurd q ?_) fun _ => ?_
    · rw [BitVec.lt_def, big_nat (by omega), show (4294967296 : W).toNat = 2 ^ 32 from rfl]; omega
    · rw [low32 (by omega)]
      exact wp_retS (wp_call ((intern_lit_eng (s := s.dec) hV h.dec (k := 3) (by decide) (by omega) hl).imp (fun _ _ q => wp_pure q) fun _ _ _ q => wp_throw q))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The value of a number: what the engine's functions that make one leave. -/
def MkP (I0 : NM.L2.State) (n : Nat) (y : W) : Nat → NM.L2.State → IdMap → Prop := fun v fs' I' => mkNatM litOps n I0 = .ok (v, fs') ∧ VOK fs' v ∧ y = I'.V v

/-- `EPre.num`, with the numbers as words. -/
theorem EPre.numL (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    ∃ N off L keep, BigC C s.mem N off L keep ∧ (∀ w n, NumL fs.atoms w n → NRep N L w n) ∧
      ∀ n w s', NPost C N off L keep n s w s' →
        wp (Nm.l_mk_num C w) (fun y s2 => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (MkP fs n y) s2) X s' := by
  obtain ⟨N, off, L, keep, h1, h2, h3⟩ := EPre.num hV h
  refine ⟨N, off, L, keep, h1, fun w n ⟨k, x, q1, q2, q3⟩ => ?_, fun n w s' hp => ?_⟩
  · rcases h2 k x n q2 q3 with ⟨rfl, rfl, -, q⟩ | ⟨rfl, -, q⟩ <;> rcases q1 with ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ <;> first | exact q | omega
  · obtain ⟨k, x, a', ty', g1, g2, g3⟩ := h3 n w s' hp
    refine (mk_num_eng hV g3.pre g2 (litOps_ok.mkNat _ _ _ _ _ g1).2.1).imp ?_ fun _ _ _ q => q
    intro y s2 hr
    refine ERes.after g3 (hr.imp ?_)
    rintro v fs' I' ⟨r1, r2, -, r4⟩
    refine ⟨?_, r2, r4⟩
    show (match litOps.mkNat fs.atoms n with | .ok ((k, x), a') => internV (.lit k x) { fs with atoms := a' } | .error e => .error e) = _
    rw [g1]; exact r1

/-- A number below 2^32 needs no operation. -/
theorem NPost.small {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (h : BigC C s.mem N off L keep) {n : Nat} (hn : n < 2 ^ 32) : NPost C N off L keep n s (nw n) s :=
  ⟨.refl _, fun _ _ _ => rfl, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h, .inl ⟨hn, rfl⟩⟩

/-- **`mk_small`**: the value of a machine word. -/
theorem mk_small_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hB : DomB C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (w : W) :
    wp (Nm.l_mk_small C w) (fun y s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (MkP fs w.toNat y) s') X s := by
  have hN : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  dsimp only [Nm.l_mk_small, Nm.s_mk_small]
  obtain ⟨N, off, L, keep, h1, -, h3⟩ := EPre.numL hV h
  refine wp_ite (fun q => ?_) fun _ => wp_retS (wp_call ((bg_from_u64_wp (s := s.dec) hD.reg hB hS hX h1 hN w).imp ?_ fun _ _ _ q => wp_throw q))
  · have hw : w.toNat < 2 ^ 32 := q
    have e : (w : W) = nw w.toNat := BitVec.eq_of_toNat_eq (by rw [nw_toNat hw])
    have hm := h3 _ _ _ (NPost.small h1 hw)
    rw [← e] at hm
    have hm2 : wp (Nm.l_mk_num C w) _ _ _ := hm
    dsimp only [Nm.l_mk_num, Nm.s_mk_num] at hm2
    rw [ite_eq_left q] at hm2
    exact hm2
  · intro y s' hp
    exact wp_popS (wp_call ((h3 w.toNat y s'.dec hp).imp (fun _ _ q => wp_pure q) fun _ _ _ q => wp_throw q))
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.mk_small_eng
