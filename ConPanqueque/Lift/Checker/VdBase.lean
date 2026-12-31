import ConPanqueque.Lift.Checker.IbBl
import ConPanqueque.Lift.Checker.VInd

/-!
# what the checks of a block are built from

**`wp_for`**: a loop that counts.  **`RowK.copy`**: a row copied.  **`flags_ok`**: the flags of the types agree when their marks do.  **`SameN`**: two indices of one name.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem cnt_lt {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) : (nw i < nw n) ↔ i < n := by rw [BitVec.lt_def, nw64 hi, nw64 hn]
theorem nw_inj {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (h : nw i = nw n) : i = n := by rw [← nw64 hi, ← nw64 hn, h]

/-- **A loop that counts** from 0 to `n`. -/
theorem wp_for {cond : List W → St σ → Option W} {body : List W → PM σ SR} {Q : SR → St σ → Prop} (I : Nat → List W → St σ → Prop) (n : Nat) (hn : n < 2 ^ 64)
    (hc : ∀ i vs s, I i vs s → cond vs s = some (if nw i < nw n then 1 else 0)) (hb : ∀ i vs s, i < n → I i vs s → wp (body vs) (loopQ (fun vs s => I (i + 1) vs s) Q) X s.dec) (he : ∀ vs s, I n vs s → Q (.norm vs) s)
    {vs : List W} {s : St σ} (h0 : I 0 vs s) : wp (PM.while cond body vs) Q X s := by
  refine wp_while (fun vs s => ∃ i, i ≤ n ∧ I i vs s) ?_ ⟨0, Nat.zero_le _, h0⟩
  rintro vs s ⟨i, hi, h⟩
  refine ⟨_, hc i vs s h, fun e => ?_, fun e => ?_⟩
  · by_cases c : i < n
    · rw [ite_eq_left ((cnt_lt (by omega) hn).2 c)] at e; exact absurd e (by decide)
    · obtain rfl : i = n := by omega
      exact he _ _ h
  · have c : i < n := by
      by_cases c : i < n
      · exact c
      · rw [ite_eq_right fun c' => c ((cnt_lt (by omega) hn).1 c')] at e; exact absurd rfl e
    exact (hb i vs s c h).imp (fun r s' hr => match r, hr with
      | .norm _, hr => ⟨i + 1, c, hr⟩
      | .cont _, hr => ⟨i + 1, c, hr⟩
      | .brk _, hr => hr
      | .retv _, hr => hr) (fun _ _ _ x => x)

/-- The state's words and the world are those of `s`. -/
def Sme (s s' : St σ) : Prop := s'.mem = s.mem ∧ s'.ffi = s.ffi
theorem Sme.rfl' (s : St σ) : Sme s s := ⟨rfl, rfl⟩
theorem Sme.dec {s s' : St σ} (h : Sme s s') : Sme s s'.dec := h

/-! ### Names -/

theorem TabL.get {m : W → W} {T : W} : ∀ {us : List Nat} {vs : List W}, TabL C m T us vs → ∀ j (h : j < us.length), ∃ w, vs[j]? = some w ∧ ld32 C m (T + nw us[j] <<< (2 : Nat)) = some w ∧ w ≠ 0
  | _, _, .nil, j, h => absurd h (Nat.not_lt_zero _)
  | _, _, .cons a _, 0, _ => ⟨_, rfl, a⟩
  | _, _, .cons _ b, j + 1, h => b.get j (Nat.lt_of_succ_lt_succ h)

/-- A name of a list, read from the pool. -/
theorem LsR.get {m0 m : W → W} {pl o : Nat} {us : List Nat} (h : LsR C m0 m pl o us) {j : Nat} (hj : j < us.length) : ∃ w, ld32 C m (292326211584 + nw o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ NidR C m0 us[j] w := by
  obtain ⟨ws, t, a⟩ := h.ex
  obtain ⟨w, e1, e2⟩ := t.get j hj
  refine ⟨w, ?_, h.lt _ (List.getElem_mem hj), e2.1, e2.2⟩
  have := a.rd j w e1
  rwa [← slot4_shl] at this

/-- **Two indices of one name.** -/
def SameN (C : Ctx) (m0 : W → W) (u v : Nat) : Prop := ∃ w, NidR C m0 u w ∧ NidR C m0 v w

theorem NidR.eq {m0 : W → W} {u : Nat} {w w' : W} (h : NidR C m0 u w) (h' : NidR C m0 u w') : w = w' := Option.some.inj (h.rd.symm.trans h'.rd)

/-! ### Rows -/

theorem RowK.r0 {m : W → W} {a : W} {f : Nat → W} (h : RowK C m a f) : ld32 C m a = some (f 0) := by
  have := h 0 (by decide); rwa [show a + nw (4 * 0) = a from BitVec.add_zero a] at this

/-- **A row copied.** -/
theorem RowK.copy (hA : DomAll C) {m m' : W → W} {a b : W} {f : Nat → W} (h : RowK C m a f) (a8 : a.toNat % 8 = 0) (h2 : a.toNat < 2 ^ 41) (b8 : b.toNat % 8 = 0) (b1 : 2 ^ 30 ≤ b.toNat) (b2 : b.toNat + 64 ≤ 335007449088)
    (o : ∀ k, k < 8 → m' (b + nw (8 * k)) = m (a + nw (8 * k))) : RowK C m' b f := fun i hi => by
  have key : ∀ {x : W}, x.toNat % 8 = 0 → x.toNat < 2 ^ 41 → align8 (x + nw (4 * i)) = x + nw (8 * (i / 2)) := fun {x} x8 x2 => BitVec.eq_of_toNat_eq (by
    rw [align8_toNat, fld_nat x2 hi, BitVec.toNat_add, nw64 (by omega)]; omega)
  have ea := fld_nat h2 hi; have eb := fld_nat (a := b) (by omega) hi
  have ha := h i hi
  rw [ld32_eq C m (by omega), key a8 h2] at ha
  rw [ld32_eq C m' (by omega), key b8 (by omega), ite_eq_left (hA _ (by rw [BitVec.toNat_add, nw64 (by omega)]; omega) (by rw [BitVec.toNat_add, nw64 (by omega)]; omega) (by rw [BitVec.toNat_add, nw64 (by omega)]; omega)), o _ (by omega)]
  split at ha
  · rw [← ha, ea, eb, show (b.toNat + 4 * i) % 8 = (a.toNat + 4 * i) % 8 by omega]
  · exact absurd ha (by simp)

/-- `n` words of the row at `a` are copied to `d`. -/
structure Cp (m0 : W → W) (a d : W) (n : Nat) (m : W → W) : Prop where
  on : ∀ k, k < n → m (d + nw (8 * k)) = m0 (a + nw (8 * k))
  off : ∀ q : W, (∀ k, k < n → q ≠ d + nw (8 * k)) → m q = m0 q

theorem Cp.step {m0 m : W → W} {a d : W} {n : Nat} (h : Cp m0 a d n m) (hn : n < 8) (a2 : a.toNat + 64 ≤ d.toNat) (d2 : d.toNat < 2 ^ 41) : Cp m0 a d (n + 1) (upd1 m (d + nw (8 * n)) (m (a + nw (8 * n)))) := by
  have ed : ∀ k, k < 8 → (d + nw (8 * k)).toNat = d.toNat + 8 * k := fun k hk => by rw [BitVec.toNat_add, nw64 (by omega)]; omega
  have ea : ∀ k, k < 8 → (a + nw (8 * k)).toNat = a.toNat + 8 * k := fun k hk => by rw [BitVec.toNat_add, nw64 (by omega)]; omega
  refine ⟨fun k hk => ?_, fun q hq => ?_⟩
  · by_cases c : k = n
    · subst c
      rw [upd1_self]; exact h.off _ fun j hj => ne_of_toNat (by rw [ea _ hn, ed _ (by omega)]; omega)
    · rw [upd1_ne _ _ (ne_of_toNat (by rw [ed _ (by omega), ed _ hn]; omega))]; exact h.on k (by omega)
  · rw [upd1_ne _ _ (hq n (Nat.lt_succ_self _))]; exact h.off q fun k hk => hq k (by omega)

theorem wp_cp1 {α : Type} {m0 : W → W} (hA : DomAll C) {a d : W} (a8 : a.toNat % 8 = 0) (a1 : 2 ^ 30 ≤ a.toNat) (a2 : a.toNat + 64 ≤ d.toNat) (d8 : d.toNat % 8 = 0) (d2 : d.toNat + 64 ≤ 335007449088) {n : Nat} (hn : n < 8) {b c : W} (hb : b = a + nw (8 * n)) (hc : c = d + nw (8 * n))
    {k : PM σ α} {Q : α → St σ → Prop} {s : St σ} (h : Cp m0 a d n s.mem) (hk : ∀ s' : St σ, s'.ffi = s.ffi → Cp m0 a d (n + 1) s'.mem → wp k Q X s') : wp (PM.ev (fun x => ld64 C x.mem b) fun v => PM.upd (fun x => st64 C x c v) k) Q X s := by
  subst hb hc
  have ed : (d + nw (8 * n)).toNat = d.toNat + 8 * n := by rw [BitVec.toNat_add, nw64 (by omega)]; omega
  have ea : (a + nw (8 * n)).toNat = a.toNat + 8 * n := by rw [BitVec.toNat_add, nw64 (by omega)]; omega
  exact wp_ev (ld64_dom (hA _ (by omega) (by omega) (by omega))) (wp_st64 (hA _ (by omega) (by omega) (by omega)) (hk _ rfl (h.step hn a2 (by omega))))

/-- **The copy**, in the text of the program. -/
theorem wp_cpy {α : Type} (hA : DomAll C) {a d : W} (a8 : a.toNat % 8 = 0) (a1 : 2 ^ 30 ≤ a.toNat) (a2 : a.toNat + 64 ≤ d.toNat) (d8 : d.toNat % 8 = 0) (d2 : d.toNat + 64 ≤ 335007449088) {k : PM σ α} {Q : α → St σ → Prop} {s : St σ}
    (h : ∀ s' : St σ, s'.ffi = s.ffi → Cp s.mem a d 8 s'.mem → wp k Q X s') :
    wp (PM.ev (fun x => ld64 C x.mem a) fun v => PM.upd (fun x => st64 C x d v) (PM.ev (fun x => ld64 C x.mem (a + 8)) fun v => PM.upd (fun x => st64 C x (d + 8) v) (PM.ev (fun x => ld64 C x.mem (a + 16)) fun v => PM.upd (fun x => st64 C x (d + 16) v)
      (PM.ev (fun x => ld64 C x.mem (a + 24)) fun v => PM.upd (fun x => st64 C x (d + 24) v) (PM.ev (fun x => ld64 C x.mem (a + 32)) fun v => PM.upd (fun x => st64 C x (d + 32) v) (PM.ev (fun x => ld64 C x.mem (a + 40)) fun v => PM.upd (fun x => st64 C x (d + 40) v)
      (PM.ev (fun x => ld64 C x.mem (a + 48)) fun v => PM.upd (fun x => st64 C x (d + 48) v) (PM.ev (fun x => ld64 C x.mem (a + 56)) fun v => PM.upd (fun x => st64 C x (d + 56) v) k)))))))) Q X s := by
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 0) (by decide) (BitVec.add_zero a).symm (BitVec.add_zero d).symm ⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl⟩ fun s1 f1 h1 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 1) (by decide) rfl rfl h1 fun s2 f2 h2 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 2) (by decide) rfl rfl h2 fun s3 f3 h3 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 3) (by decide) rfl rfl h3 fun s4 f4 h4 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 4) (by decide) rfl rfl h4 fun s5 f5 h5 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 5) (by decide) rfl rfl h5 fun s6 f6 h6 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 6) (by decide) rfl rfl h6 fun s7 f7 h7 => ?_
  refine wp_cp1 hA a8 a1 a2 d8 d2 (n := 7) (by decide) rfl rfl h7 fun s8 f8 h8 => ?_
  exact h s8 (by rw [f8, f7, f6, f5, f4, f3, f2, f1]) h8

/-! ### The flags -/

/-- A type's record with nothing but its flags. -/
def flRec (f0 f1 f2 f3 f4 : Option Bool) : IndTypeRec := ⟨⟨0, [], 0⟩, [], false, false, 0, 0, 0, [], f0, f1, f2, f3, f4⟩

theorem flRec_marks : ∀ f0 f1 f2 f3 f4 : Option Bool, ((flW (flRec f0 f1 f2 f3 f4) >>> 8 &&& 31 = 31) ↔ (flRec f0 f1 f2 f3 f4).flags.isSome = true) ∧ ((flW (flRec f0 f1 f2 f3 f4) >>> 8 &&& 31 = 0) → (flRec f0 f1 f2 f3 f4).flags.isNone = true ∧ (flRec f0 f1 f2 f3 f4).flagsPartial = false) ∧
    ((flRec f0 f1 f2 f3 f4).flags.isSome = true → (flRec f0 f1 f2 f3 f4).flagsPartial = false) := by
  intro f0 f1 f2 f3 f4
  rcases f0 with _ | _ | _ <;> rcases f1 with _ | _ | _ <;> rcases f2 with _ | _ | _ <;> rcases f3 with _ | _ | _ <;> rcases f4 with _ | _ | _ <;> decide

theorem flW_marks (t : IndTypeRec) : ((flW t >>> 8 &&& 31 = 31) ↔ t.flags.isSome = true) ∧ ((flW t >>> 8 &&& 31 = 0) → t.flags.isNone = true ∧ t.flagsPartial = false) ∧ (t.flags.isSome = true → t.flagsPartial = false) :=
  flRec_marks t.isImpredicative t.isK t.hasProjections t.hasEta t.hasLargeElim

/-- **The flags agree.** -/
theorem flags_ok {tys : List IndTypeRec} (h : (∀ t ∈ tys, flW t >>> 8 &&& 31 = 31) ∨ ∀ t ∈ tys, flW t >>> 8 &&& 31 = 0) : blockFlagsErr tys = none := by
  have hp : tys.any (·.flagsPartial) = false := by
    rw [List.any_eq_false]; intro t ht c
    rcases h with h | h
    · rw [(flW_marks t).2.2 ((flW_marks t).1.1 (h t ht))] at c; exact absurd c (by decide)
    · rw [((flW_marks t).2.1 (h t ht)).2] at c; exact absurd c (by decide)
  have ha : (tys.all (·.flags.isSome) || tys.all (·.flags.isNone)) = true := by
    rw [Bool.or_eq_true, List.all_eq_true, List.all_eq_true]
    exact h.imp (fun h t ht => (flW_marks t).1.1 (h t ht)) fun h t ht => ((flW_marks t).2.1 (h t ht)).1
  unfold blockFlagsErr; rw [hp, ha]; rfl
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.wp_for
#print axioms ConPanqueque.Lift.Txt.wp_cpy
#print axioms ConPanqueque.Lift.Txt.RowK.copy
#print axioms ConPanqueque.Lift.Txt.LsR.get
#print axioms ConPanqueque.Lift.Txt.flags_ok
