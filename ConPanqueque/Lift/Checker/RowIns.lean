import ConPanqueque.Lift.Checker.RowMany

/-!
# the memory while a block is installed

**`InsM`**: the memory between two rows of a block. The table of constants, the counters of the pool and of the rules, and what has stayed since the installation began.
`InsM.start` begins it, **`InsM.put`** writes one row (a new one, or a stored one again), and **`InsM.fin`** ends in the invariant between records.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt EnvLe absN CtOK CtOK' typeLeaf2 peelN)

variable {σ : Type}

theorem _root_.ConPanqueque.Lift.Stores.MoreLs.refl (a : Atoms) : MoreLs a a := ⟨.refl a, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem _root_.ConPanqueque.Lift.Stores.MoreLs.trans {a b c : Atoms} (h : MoreLs a b) (h' : MoreLs b c) : MoreLs a c :=
  ⟨h.ext.trans h'.ext, h'.nl.trans h.nl, h'.nin.trans h.nin, h'.inst.trans h.inst, h'.lvl.trans h.lvl, h'.lit.trans h.lit, h'.litR.trans h.litR, fun x => h'.inj (h.inj x)⟩

theorem RepsN.same {C : Ctx} (hD : DomL C) {S : SPar} {m m' : W → W} {a : Atoms} (h : RepsN C S m a) (e : ∀ q, AtA q → m' q = m q) : RepsN C S m' a :=
  ⟨h.1.frame hD fun q hq => e q (.inl hq), fun p ps q => (h.2.1 p ps q).frame h.1.n26 (.refl _) fun x hx => e x (.inl (.inr (.inl hx.ls))), h.2.2.frame hD.reg rfl rfl fun q hq => e q (.inr hq)⟩

/-- The words of the installation without the flags of the literals. -/
def InsW (q : W) : Prop := q.toNat = 68719476848 ∨ q.toNat = 68719477984 ∨ q.toNat = 68719476816 ∨ q.toNat = 68719476824 ∨ (94489280512 ≤ q.toNat ∧ q.toNat < 105226698752)

/-- While a block is installed the counter of the pool moves, and the table asks for its limit only. -/
def topP (S : SPar) : SPar := { S with fe := fun _ => 268435456 }

theorem _root_.ConPanqueque.Lift.Stores.CtW.toTop {C : Ctx} {S : SPar} {nn p : Nat} {rl w : W} {m : W → W} {I : IdMap} {a : Atoms} {e : NM.L2.CEnt} (q : CtW C S m I nn a p rl w e) : CtW C (topP S) m I nn a p rl w e :=
  { q with pool := q.pl28 }

/-- **The memory `m` while a block is installed**, begun at `m0` with the engine's state `fs`: the pool is filled up to `pb`, the rules up to `rb`. -/
structure InsM (C : Ctx) (S0 : SPar) (I : IdMap) (nn : Nat) (fs : State) (m0 m : W → W) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (a : Atoms) (ct : CTab) (pb rb : Nat) : Prop where
  more : MoreLs fs.atoms a
  rep : RepsN C S m a
  skp : S.keep = S0.keep
  nml : ∀ p ps, S0 p ps → S p ps
  ctt : CtTab C (topP S) Lp Rl nn m I a ct
  lplt : ∀ c, c < 2 ^ 27 → Lp c < 2 ^ 32
  out : ∀ q, ¬ InsW q → ¬ LlOwn q → m q = m0 q
  cin : CinC C m
  up : ∀ c, (fs.ct c).kind ≠ 0 → (ct c).kind ≠ 0
  tbn : ∀ c, (ct c).kind = 0 → ct c = fs.ct c ∧ (ct c).tbl = none
  pl : ∀ c w, c < 2 ^ 27 → (ct c).kind ≠ 0 → ld32 C m (cxC c) = some w → w ≠ 0 ∧ RowPl C m (Rl c) w (ct c) pb
  cls : ∀ c w, c < 2 ^ 27 → (ct c).kind ≠ 0 → (fs.ct c).kind = 0 → ld32 C m (cxC c) = some w → ld8 C m (94489280512 + w <<< (7 : Nat) + 2) = some 0
  old : ∀ c w, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → ld32 C m0 (cxC c) = some w → ct c = fs.ct c ∧ ld32 C m (cxC c) = some w ∧
    ld8 C m (94489280512 + w <<< (7 : Nat) + 2) = ld8 C m0 (94489280512 + w <<< (7 : Nat) + 2)
  inj : ∀ c c' w, c < 2 ^ 27 → c' < 2 ^ 27 → (ct c).kind ≠ 0 → (ct c').kind ≠ 0 → ld32 C m (cxC c) = some w → ld32 C m (cxC c') = some w → c = c'
  ar : ∀ c, c < 2 ^ 27 → (ct c).kind ≠ 0 → ∀ n, n ≤ (ct c).arity → ∃ t, peelN fs n (ct c).ty = some t
  cxn : ld64 C m 68719476816 = some (nw pb)
  pbl : pb ≤ 2 ^ 28
  rln : ld64 C m 68719476824 = some (nw rb)
  rbl : rb ≤ 2 ^ 25
  rul : ∀ c, c < 2 ^ 27 → (ct c).kind = 6 → (Rl c).toNat + (ct c).rules.length ≤ rb

section
variable {C : Ctx} {S0 S S' : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 m m' : W → W} {Lp : Nat → Nat} {Rl : Nat → W} {a a' : Atoms} {ct : CTab} {pb rb pb' rb' : Nat}

/-- **One row more**, or a stored row written again: the constant `c` in the row `i`, with the entry `E`. -/
theorem InsM.put (hD : DomL C) (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) {c i pl : Nat} {r : W} {E : NM.L2.CEnt} (hc : c < 2 ^ 27) (hnew : (fs.ct c).kind = 0)
    (hmo : MoreLs a a') (hrep : RepsN C S' m' a') (hSk : S'.keep = S.keep) (hSS : ∀ p ps, S p ps → S' p ps) (h0 : 0 < i) (hi : i < 2 ^ 25)
    (own : ld32 C m' (cxC c) = some (nw i))
    (oth : ∀ c', c' < 2 ^ 27 → c' ≠ c → ld32 C m' (cxC c') = ld32 C m (cxC c') ∧ ∀ j, j < 2 ^ 25 → ld32 C m (cxC c') = some (nw j) → j ≠ i)
    (e0 : ∀ q, ¬ InsW q → ¬ LlOwn q → m' q = m q)
    (e1 : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 98784247808 → ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → m' q = m q)
    (e2 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C m' b = ld32 C m b)
    (e3 : ∀ q : W, 104152956928 ≤ q.toNat → q.toNat < 104152956928 + 32 * rb → m' q = m q) (hcin : CinC C m')
    (hw : CtW C (topP S') m' I nn a' pl r (nw i) E) (hpl : pl < 2 ^ 32) (hk : E.kind ≠ 0) (hP : RowPl C m' r (nw i) E pb') (hcl : ld8 C m' (94489280512 + nw i <<< (7 : Nat) + 2) = some 0)
    (har : ∀ n, n ≤ E.arity → ∃ t, peelN fs n E.ty = some t) (hpb : pb ≤ pb') (hpl' : pb' ≤ 2 ^ 28) (hcx : ld64 C m' 68719476816 = some (nw pb'))
    (hrb : rb ≤ rb') (hrl' : rb' ≤ 2 ^ 25) (hrn : ld64 C m' 68719476824 = some (nw rb')) (hE6 : E.kind = 6 → r.toNat + E.rules.length ≤ rb') :
    InsM C S0 I nn fs m0 m' S' (updN Lp c pl) (updN Rl c r) a' (updN ct c E) pb' rb' := by
  have rb2 := h.rbl
  -- the words of another constant's row
  have keep : ∀ {c' w}, c' < 2 ^ 27 → c' ≠ c → ld32 C m (cxC c') = some w → w.toNat < 2 ^ 25 →
      (∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k)) ∧
      (∀ k : W, k.toNat < 128 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k)) ∧
      ld64 C m' (94489280512 + w <<< (7 : Nat) + 56) = ld64 C m (94489280512 + w <<< (7 : Nat) + 56) := fun {c' w} h' hne w1 hwt => by
    have e' : nw w.toNat = w := by simp [nw]
    have wi : w.toNat ≠ i := (oth c' h' hne).2 w.toNat hwt (by rw [e']; exact w1)
    refine ⟨fun k k1 k2 _ => ?_, fun k k1 => ?_, ld64_congr' ?_⟩
    · have := ctA hwt k1; have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
      exact ld32_congr (by omega) (e1 _ (by omega) (by omega) (by omega))
    · have := ctA hwt k1; have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
      exact ld8_congr (e1 _ (by omega) (by omega) (by omega))
    · have := ctA hwt (k := 56) (by decide); have e56 : (56 : W).toNat = 56 := rfl
      exact e1 _ (by omega) (by omega) (by omega)
  have ru : ∀ {c'}, c' < 2 ^ 27 → (ct c').kind = 6 → ∀ (j : Nat) (k : W), j < (ct c').rules.length → k.toNat < 32 → k.toNat % 4 = 0 →
      ld32 C m' (104152956928 + (Rl c' + BitVec.ofNat 64 j) <<< (5 : Nat) + k) = ld32 C m (104152956928 + (Rl c' + BitVec.ofNat 64 j) <<< (5 : Nat) + k) := fun {c'} h' k6 j k hj k1 k2 => by
    have hb := h.rul c' h' k6
    have hr : (Rl c' + BitVec.ofNat 64 j).toNat = (Rl c').toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := rlA (r := Rl c' + BitVec.ofNat 64 j) (by omega) k1
    have := align8_toNat (104152956928 + (Rl c' + BitVec.ofNat 64 j) <<< (5 : Nat) + k)
    exact ld32_congr (by omega) (e3 _ (by omega) (by omega))
  have pls : ∀ {c' w}, c' < 2 ^ 27 → (ct c').kind ≠ 0 → ld32 C m (cxC c') = some w → w.toNat < 2 ^ 25 := fun {c' w} h' _ w1 => by
    obtain ⟨w', w1', q⟩ := h.ctt c' h'
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
    exact q.lt
  have rpl : ∀ {c' w}, c' < 2 ^ 27 → c' ≠ c → (ct c').kind ≠ 0 → ld32 C m (cxC c') = some w → RowPl C m' (Rl c') w (ct c') pb' := fun {c' w} h' hne hk' w1 =>
    ((h.pl c' w h' hk' w1).2).keep hpb (keep h' hne w1 (pls h' hk' w1)).1 fun k6 j hj => ru h' k6 j 20 hj (by decide) (by decide)
  exact {
    more := h.more.trans hmo
    rep := hrep
    skp := hSk.trans h.skp
    nml := fun p ps q => hSS p ps (h.nml p ps q)
    ctt := fun c' h' => by
      by_cases hne : c' = c
      · subst hne
        refine ⟨nw i, own, ?_⟩
        rw [updN_self, updN_self, updN_self]; exact hw
      · obtain ⟨w, w1, q⟩ := h.ctt c' h'
        obtain ⟨k1, k2, k3⟩ := keep h' hne w1 q.lt
        refine ⟨w, (oth c' h' hne).1.trans w1, ?_⟩
        rw [updN_ne _ _ hne, updN_ne _ _ hne, updN_ne _ _ hne]
        have hp0 : RowPl C m (Rl c') w (ct c') pb := by
          by_cases hk' : (ct c').kind = 0
          · exact ⟨fun x => by omega, fun x => absurd (h.tbn c' hk').2 x, fun x => by omega⟩
          · exact (h.pl c' w h' hk' w1).2
        exact q.keepP hp0 (Nat.le_refl _) hSS hmo.ext k1 (fun k hk => k2 k (by omega)) e2 (fun k6 j k hj _ => ru h' k6 j k hj) k3
    lplt := fun c' h' => by
      by_cases hne : c' = c
      · rw [hne, updN_self]; exact hpl
      · rw [updN_ne _ _ hne]; exact h.lplt c' h'
    out := fun q q1 q2 => (e0 q q1 q2).trans (h.out q q1 q2)
    cin := hcin
    up := fun c' hk' => by
      by_cases hne : c' = c
      · rw [hne, updN_self]; exact hk
      · rw [updN_ne _ _ hne]; exact h.up c' hk'
    tbn := fun c' hk' => by
      by_cases hne : c' = c
      · rw [hne, updN_self] at hk'; exact absurd hk' hk
      · rw [updN_ne _ _ hne] at hk' ⊢; exact h.tbn c' hk'
    pl := fun c' w h' hk' w1 => by
      by_cases hne : c' = c
      · subst hne
        obtain rfl : nw i = w := Option.some.inj (own.symm.trans w1)
        rw [updN_self, updN_self]
        exact ⟨fun x => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) x; omega, hP⟩
      · rw [updN_ne _ _ hne] at hk' ⊢; rw [updN_ne _ _ hne]
        have w2 := (oth c' h' hne).1.symm.trans w1
        exact ⟨(h.pl c' w h' hk' w2).1, rpl h' hne hk' w2⟩
    cls := fun c' w h' hk' hf w1 => by
      by_cases hne : c' = c
      · subst hne
        obtain rfl : nw i = w := Option.some.inj (own.symm.trans w1)
        exact hcl
      · rw [updN_ne _ _ hne] at hk'
        have w2 := (oth c' h' hne).1.symm.trans w1
        exact ((keep h' hne w2 (pls h' hk' w2)).2.1 2 (by decide)).trans (h.cls c' w h' hk' hf w2)
    old := fun c' w h' hk' w1 => by
      have hne : c' ≠ c := fun e => hk' (by rw [e]; exact hnew)
      obtain ⟨o1, o2, o3⟩ := h.old c' w h' hk' w1
      rw [updN_ne _ _ hne]
      exact ⟨o1, (oth c' h' hne).1.trans o2, ((keep h' hne o2 (pls h' (h.up c' hk') o2)).2.1 2 (by decide)).trans o3⟩
    inj := fun x y w hx hy z1 z2 w1 w2 => by
      have hod : ∀ x w, x < 2 ^ 27 → x ≠ c → ld32 C m' (cxC x) = some w → ld32 C m' (cxC c) = some w → False := fun x w hx hne g1 g2 =>
        (oth x hx hne).2 i hi (((oth x hx hne).1.symm.trans g1).trans (g2.symm.trans own)) rfl
      by_cases d1 : x = c <;> by_cases d2 : y = c
      · rw [d1, d2]
      · subst d1; exact (hod y w hy d2 w2 w1).elim
      · subst d2; exact (hod x w hx d1 w1 w2).elim
      · rw [updN_ne _ _ d1] at z1; rw [updN_ne _ _ d2] at z2
        exact h.inj x y w hx hy z1 z2 ((oth x hx d1).1.symm.trans w1) ((oth y hy d2).1.symm.trans w2)
    ar := fun c' h' hk' n hn => by
      by_cases hne : c' = c
      · rw [hne, updN_self] at hn ⊢; exact har n hn
      · rw [updN_ne _ _ hne] at hk' hn ⊢; exact h.ar c' h' hk' n hn
    cxn := hcx
    pbl := hpl'
    rln := hrn
    rbl := hrl'
    rul := fun c' h' hk' => by
      by_cases hne : c' = c
      · rw [hne, updN_self] at hk' ⊢; rw [updN_self]; exact hE6 hk'
      · rw [updN_ne _ _ hne] at hk' ⊢; rw [updN_ne _ _ hne]; exact Nat.le_trans (h.rul c' h' hk') hrb }

/-- What was stored before, against a memory that differs from the first one in the flags of the literals only. -/
theorem InsM.oldAt (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) {m1 : W → W} (hm : ∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m1 q = m0 q) :
    ∀ c w, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → ld32 C m1 (cxC c) = some w → ct c = fs.ct c ∧ ld32 C m (cxC c) = some w ∧
      ld8 C m (94489280512 + w <<< (7 : Nat) + 2) = ld8 C m1 (94489280512 + w <<< (7 : Nat) + 2) := fun c w hc hk w1 => by
  have a1 := cxC_nat hc; have a2 := align8_toNat (cxC c)
  obtain ⟨o1, o2, o3⟩ := h.old c w hc hk ((ld32_congr (by omega) (hm _ (by omega))).symm.trans w1)
  obtain ⟨w', w1', q⟩ := h.ctt c hc
  obtain rfl : w = w' := Option.some.inj (o2.symm.trans w1')
  have a3 := ctA q.lt (k := 2) (by decide); have a4 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
  exact ⟨o1, o2, o3.trans (ld8_congr (hm _ (by omega))).symm⟩

/-- The flags of the literals are none of its words. -/
theorem InsM.lits (hD : DomL C) (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) (e : ∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m' q = m q) :
    ∃ m1 : W → W, (∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m1 q = m0 q) ∧ InsM C S0 I nn fs m1 m' S Lp Rl a ct pb rb := by
  have e32 : ∀ b : W, b.toNat % 4 = 0 → 94489280512 ≤ b.toNat → ld32 C m' b = ld32 C m b := fun b b1 b2 => by
    have := align8_toNat b; exact ld32_congr b1 (e _ (by omega))
  have e8 : ∀ b : W, 94489280512 ≤ b.toNat → ld8 C m' b = ld8 C m b := fun b b2 => by
    have := align8_toNat b; exact ld8_congr (e _ (by omega))
  have cx : ∀ {c}, c < 2 ^ 27 → ld32 C m' (cxC c) = ld32 C m (cxC c) := fun {c} hc => by have := cxC_nat hc; exact e32 _ (by omega) (by omega)
  have wl : ∀ {c w}, c < 2 ^ 27 → ld32 C m (cxC c) = some w → w.toNat < 2 ^ 25 := fun {c w} hc w1 => by
    obtain ⟨w', w1', q⟩ := h.ctt c hc
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
    exact q.lt
  have at' : ∀ q, AtA q → m' q = m q := fun q hq => e q (by have := hq.imp LvA.num LtA.num; omega)
  have r8 : ∀ {w : W}, w.toNat < 2 ^ 25 → ld8 C m' (94489280512 + w <<< (7 : Nat) + 2) = ld8 C m (94489280512 + w <<< (7 : Nat) + 2) := fun {w} hw => by
    have := ctA hw (k := 2) (by decide); exact e8 _ (by omega)
  refine ⟨fun q => if 68719476792 ≤ q.toNat ∧ q.toNat < 68719476816 then m' q else m0 q, fun q x => ite_eq_right x, ?_⟩
  exact { h with
    rep := RepsN.same hD h.rep at'
    ctt := h.ctt.keep rfl (.refl _) fun q hq => e q (by unfold AreaCt at hq; omega)
    out := fun q q1 q2 => by
      by_cases x : 68719476792 ≤ q.toNat ∧ q.toNat < 68719476816
      · exact (ite_eq_left x).symm
      · exact ((e q x).trans (h.out q q1 q2)).trans (ite_eq_right x).symm
    cin := h.cin.keep (e _ (by decide)) fun q q1 q2 => e q (by omega)
    pl := fun c w hc hk w1 => by
      have w2 := (cx hc).symm.trans w1
      refine ⟨(h.pl c w hc hk w2).1, (h.pl c w hc hk w2).2.keep (Nat.le_refl _) (fun k k1 k2 _ => ?_) fun k6 j hj => ?_⟩
      · have := ctA (wl hc w2) k1; exact e32 _ (by omega) (by omega)
      · have hb := h.rul c hc k6; have := h.rbl
        have hr : (Rl c + BitVec.ofNat 64 j).toNat = (Rl c).toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have := rlA (r := Rl c + BitVec.ofNat 64 j) (k := 20) (by omega) (by decide)
        have e20 : (20 : W).toNat = 20 := rfl
        exact e32 _ (by omega) (by omega)
    cls := fun c w hc hk hf w1 => by
      have w2 := (cx hc).symm.trans w1
      exact (r8 (wl hc w2)).trans (h.cls c w hc hk hf w2)
    old := fun c w hc hk w1 => by
      obtain ⟨o1, o2, o3⟩ := h.oldAt (fun q x => ite_eq_right x) c w hc hk w1
      exact ⟨o1, (cx hc).trans o2, (r8 (wl hc o2)).trans o3⟩
    inj := fun x y w hx hy z1 z2 w1 w2 => h.inj x y w hx hy z1 z2 ((cx hx).symm.trans w1) ((cx hy).symm.trans w2)
    cxn := (ld64_congr' (e _ (by decide))).trans h.cxn
    rln := (ld64_congr' (e _ (by decide))).trans h.rln }
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env env' : Env} {S0 S : SPar}
  {Lp0 Lp : Nat → Nat} {Rl0 Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp} {a : Atoms} {ct : CTab} {pb rb : Nat}

/-- **The installation begins.** -/
theorem InsM.start (h : FInv hctx hA hX slot cmp B nnm env S0 Lp0 Rl0 nn ty b s I fs g l c0) :
    ∃ pb rb, InsM C S0 I nn fs s.mem s.mem S0 Lp0 Rl0 fs.atoms fs.ct pb rb := by
  obtain ⟨cells, hp, -⟩ := h.pre.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := h.pre.tab
  obtain ⟨r0, z1, z2, z3, -⟩ := h.rul
  have e0 : poolE S0 = (s.mem 68719476816).toNat := congrArg BitVec.toNat (hcfg.fe _ (by unfold AreaGc; decide)).symm
  refine ⟨(s.mem 68719476816).toNat, r0, {
                more := .refl _, rep := hp.evm.lvl, skp := rfl, nml := fun _ _ q => q, ctt := fun c hc => let ⟨w, w1, q⟩ := hct c hc; ⟨w, w1, q.toTop⟩, lplt := hmo.lpLt, out := fun _ _ _ => rfl, cin := h.cin, up := fun _ x => x, tbn := fun c x => ⟨rfl, h.tbl0 c x⟩,
                pl := fun c w hc hk w1 => ⟨?_, by
                  obtain ⟨w', w1', q⟩ := hct c hc
                  obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
                  rw [← e0]; exact q.pool⟩, cls := fun _ _ _ x y => absurd y x, old := fun _ _ _ _ x => ⟨rfl, x, rfl⟩, inj := hcls.ci, ar := hcls.ar,
                cxn := (glb hA _ _ (by decide) (by decide) (by decide)).trans (by simp [nw]), pbl := h.cxn, rln := z1, rbl := z2, rul := z3 }⟩
  obtain ⟨w', _, q1, q2, -⟩ := hcls.c c hc hk
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans q1)
  exact q2

/-- **The installation ends**: the table is the new environment's. -/
theorem InsM.fin (h : FInv hctx hA hX slot cmp B nnm env S0 Lp0 Rl0 nn ty b s I fs g l c0) (hM : InsM C S0 I nn fs m0 s'.mem S Lp Rl a ct pb rb) (hm0 : ∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m0 q = s.mem q) (hφ : SameF s.ffi s'.ffi) {cfg' : LitCfg}
    (h0 : (ct 0).kind = 0) (hcnt : ∀ T tc np nf nl, (ct T).tbl = some (tc, np, nf, nl) → (ct tc).kind ≠ 0 ∧ ((ct tc).kind = 5 → (ct tc).cnp = np ∧ (ct tc).cnf = nf))
    (hbig : ∀ c, 2 ^ 27 ≤ c → ct c = fs.ct c)
    (ok : CtOK' env' ct cfg' fs.atoms fs.nodes) (hcfg : CfgTab C s'.mem s'.ffi a cfg' ct) (hL : LitI s'.mem fs.atoms env') (hle : EnvLe env env') (hlt : NM.EnvLeT env env') :
    FInv hctx hA hX slot cmp B nnm env' ⟨S.nm, S.keep, s'.mem⟩ Lp Rl nn ty b s' I (feSt ct cfg' a fs) g l c0 := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct0⟩, -⟩, -⟩, hcls⟩, -⟩, -⟩ := h.pre.tab
  have hnm := hM.more.ext.name
  have hpo : ∀ c w, c < 2 ^ 27 → ld32 C s'.mem (cxC c) = some w → RowPl C s'.mem (Rl c) w (ct c) (poolE ⟨S.nm, S.keep, s'.mem⟩) := fun c w hc w1 => by
    rw [show poolE ⟨S.nm, S.keep, s'.mem⟩ = pb from by
      have e : s'.mem 68719476816 = nw pb := Option.some.inj ((glb hA _ _ (by decide) (by decide) (by decide)).symm.trans hM.cxn)
      show (s'.mem 68719476816).toNat = pb; rw [e, nw_toNat (by have := hM.pbl; omega)]]
    by_cases hk : (ct c).kind = 0
    · exact ⟨fun x => by omega, fun x => absurd (hM.tbn c hk).2 x, fun x => by omega⟩
    · exact (hM.pl c w hc hk w1).2
  have hold := hM.oldAt (m1 := s.mem) fun q x => (hm0 q x).symm
  refine h.many hφ (fun q x1 x2 => (hM.out q (fun x => x1 (by unfold InsW at x; unfold InsV; omega)) x2).trans (hm0 q fun x => x1 (by unfold InsV; omega))) hM.more hM.rep hM.skp rfl (fun c hc => let ⟨w, w1, q⟩ := hM.ctt c hc; ⟨w, w1, { q with pool := hpo c w hc w1 }⟩) ⟨fun T tc np nf nl z1 z2 => (hcnt T tc np nf nl z1).2 z2, fun x y hx hy => ?_, hM.lplt, h0⟩ ?_ ok hcfg hL hM.cin hle hlt
    ⟨rb, hM.rln, hM.rbl, hM.rul, fun T tc np nf nl z => (hcnt T tc np nf nl z).1⟩
    (by rw [Option.some.inj ((glb hA _ _ (by decide) (by decide) (by decide)).symm.trans hM.cxn), nw_toNat (by have := hM.pbl; omega)]; exact hM.pbl)
  · obtain ⟨_, _, g1⟩ := hM.ctt x hx
    obtain ⟨_, _, g2⟩ := hM.ctt y hy
    exact names_iff hM.rep.1 (by rw [hnm]; exact h.inj.name) (hM.rep.2.1 _ _ g1.lps.2) (hM.rep.2.1 _ _ g2.lps.2)
  · refine ⟨⟨fun c hk => ?_, h.tbl0⟩, h.tok, fun c w hc hk w1 => (hold c w hc hk w1).2, fun c hc z1 z2 => ?_, hM.inj, fun c hc hk n hn => ?_⟩
    · by_cases hc : c < 2 ^ 27
      · obtain ⟨w, w1, -⟩ := hct0 c hc
        exact (hold c w hc hk w1).1
      · exact hbig c (by omega)
    · obtain ⟨w, w1, q⟩ := hM.ctt c hc
      exact ⟨w, w1, (hM.pl c w hc z2 w1).1, q.lt, hM.cls c w hc z2 z1 w1⟩
    · obtain ⟨t, ht⟩ := hM.ar c hc hk n hn
      exact ⟨t, (peelN_nodes (s := fs) (t := NM.L2.setCt ct fs.cfg fs) rfl _ _).trans ht⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.InsM.put
#print axioms ConPanqueque.Lift.Front.InsM.lits
#print axioms ConPanqueque.Lift.Front.InsM.start
#print axioms ConPanqueque.Lift.Front.InsM.fin
