import ConPanqueque.Lift.Checker.RdLvl

/-!
# the level lines in the loop

**`RdI.rest`**: what a line that names nothing leaves for the next.  **`RdI.level`**: `fe_level`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The words of the loop that are not of the expressions and the levels. -/
def RdO (q : W) : Prop := (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ q.toNat = 68719476784 ∨ q.toNat = 68719483416 ∨ (68719482880 ≤ q.toNat ∧ q.toNat < 68719482944) ∨ (172603998208 ≤ q.toNat ∧ q.toNat < 176898965504) ∨
  (114890375168 ≤ q.toNat ∧ q.toNat < 119185342464) ∨ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483480 ∨ q.toNat = 68719483488 ∨
  (68719478368 ≤ q.toNat ∧ q.toNat < 68719478480) ∨ (68719479040 ≤ q.toNat ∧ q.toNat < 68719479248) ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 317827579904) ∨ q.toNat = 68719478816 ∨ q.toNat = 68719477960 ∨ q.toNat = 68719483616 ∨
  (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ q.toNat = 68719478864 ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647711232) ∨ (300647841792 ≤ q.toNat ∧ q.toNat < 302795194368) ∨
  (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∨ q.toNat = 68719484776 ∨ q.toNat = 68719476736 ∨ q.toNat = 68719478848 ∨ q.toNat = 68719478856 ∨ (68719482496 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 s' : St σ}
  {slot slot' : Nat → Nat → Nat} {B B' : Nat} {P P' : SPar} {nn nn' : Nat} {ty ty' : Gh} {I I' : IdMap} {fs fs' : State} {NE NL NE' NL' n : Nat} {Q : W → St σ → Prop}

/-- **After a line that names nothing.** -/
theorem RdI.rest (h : RdI R S l st p s slot B P nn ty I fs NE NL) {ln : List UInt8} {r : LineRec} (hl : LnAt s.mem p ln r) (hS : S.step r = S) {st' : StateD} (e1 : st'.names = st.names) (e2 : st'.decls = st.decls) (e3 : StLe st st')
    (o : ∀ q, RdO q → s'.mem q = s.mem q) (hi : FInv R.hctx R.hA R.hX slot' R.cmp B' S.nn R.env P' R.Lp R.Rl nn' ty' R.b s' I' fs' R.g R.lz R.c) (hn : fs.atoms.Ext fs'.atoms) (hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs'.atoms B' w e)
    (hx : ExRd C s'.mem fs'.atoms B' NE' st'.exprs) (hv : LvRd C s'.mem fs'.atoms NL' st'.levels) (hl' : P'.nm = P.nm := by rfl) :
    ∃ l', l = ln ++ 10 :: l' ∧ RdI R S l' st' (p + nw (ln.length + 1)) s' slot' B' P' nn' ty' I' fs' NE' NL' := by
  obtain ⟨l', rfl, hT⟩ := h.txt.line hl
  refine ⟨l', rfl, hi, hn.name.trans h.name, ?_, hx, hv, clsT_congr h.cls fun q q1 q2 => o q (by unfold RdO; omega), hT.congr fun q hq => o q ?_, R.hZ hn e3 hd e2 (fun q hq => o q (by unfold ZW SvW at hq; unfold RdO; omega)) h.z, fun q hq => (o q (by unfold KpW at hq; unfold RdO; omega)).trans (h.kw q hq), hl'.trans h.nl, hi_congr h.hi fun q q1 q2 => o q (by unfold RdO; omega), h.le, by rw [o _ (by unfold RdO; decide)]; exact h.rl, fun q q1 q2 => (o q (by have := h.rl; have := h.txt.rel.2; have := h.txt.hi; unfold RdO; omega)).trans (h.kt q q1 q2), by have := R.hGd _ _ _ _ h.gd hl.rc hl.nl; rwa [hS] at this⟩
  · have hN : NmRd C s'.mem S R.f (ln ++ 10 :: l') st' := h.nms.congr R.hA e1 fun q hq => o q (by
      unfold RdO
      rcases hq with ⟨x, x1, x2⟩ | rfl
      · rcases x with x | x | x | x | x
        · rcases x with x | x | x | x
          · omega
          · omega
          · have := ownN x; omega
          · omega
        · omega
        · omega
        · exact absurd (BitVec.eq_of_toNat_eq x) x1
        · exact absurd x x2
      · rw [show (68719483488 : W).toNat = 68719483488 from rfl]; omega)
    exact { hN with good := by have := hN.good.step hl.rc hl.nl; rwa [hS] at this }
  · unfold RdO
    rcases hq with hq | rfl | rfl
    · omega
    · rw [show (68719483480 : W).toNat = 68719483480 from rfl]; omega
    · rw [show (68719483616 : W).toNat = 68719483616 from rfl]; omega

/-- A step inside a line; the levels' table on its own. -/
theorem RdI.move' (h : RdI R S l st p s slot B P nn ty I fs NE NL) (o : ∀ q, RdO q → s'.mem q = s.mem q) (ox : ∀ q : W, (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q = 68719483136 → s'.mem q = s.mem q)
    (hv : LvRd C s'.mem fs'.atoms NL' st.levels) (hi : FInv R.hctx R.hA R.hX slot' R.cmp B' S.nn R.env P' R.Lp R.Rl nn' ty' R.b s' I' fs' R.g R.lz R.c)
    (hn : fs.atoms.Ext fs'.atoms) (hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs'.atoms B' w e) (hl' : P'.nm = P.nm := by rfl) : RdI R S l st p s' slot' B' P' nn' ty' I' fs' NE NL' := by
  have hT : TxtA s'.mem p l := h.txt.congr fun q hq => o q (by
    unfold RdO
    rcases hq with hq | rfl | rfl
    · omega
    · rw [show (68719483480 : W).toNat = 68719483480 from rfl]; omega
    · rw [show (68719483616 : W).toNat = 68719483616 from rfl]; omega)
  refine ⟨hi, hn.name.trans h.name, h.nms.congr R.hA rfl fun q hq => o q ?_, h.ex.congr hd ox, hv, clsT_congr h.cls fun q q1 q2 => o q (by unfold RdO; omega), hT,
    R.hZ hn (.refl _) hd rfl (fun q hq => o q (by unfold ZW SvW at hq; unfold RdO; omega)) h.z, fun q hq => (o q (by unfold KpW at hq; unfold RdO; omega)).trans (h.kw q hq), hl'.trans h.nl, hi_congr h.hi fun q q1 q2 => o q (by unfold RdO; omega), h.le, by rw [o _ (by unfold RdO; decide)]; exact h.rl, fun q q1 q2 => (o q (by have := h.rl; have := h.txt.rel.2; have := h.txt.hi; unfold RdO; omega)).trans (h.kt q q1 q2), h.gd⟩
  unfold RdO
  rcases hq with ⟨x, x1, x2⟩ | rfl
  · rcases x with x | x | x | x | x
    · rcases x with x | x | x | x
      · omega
      · omega
      · have := ownN x; omega
      · omega
    · omega
    · omega
    · exact absurd (BitVec.eq_of_toNat_eq x) x1
    · exact absurd x x2
  · rw [show (68719483488 : W).toNat = 68719483488 from rfl]; omega

theorem RdI.nl28 (h : RdI R S l st p s slot B P nn ty I fs NE NL) : fs.atoms.nl ≤ 2 ^ 28 := by
  obtain ⟨cells, hp0, -⟩ := h.inv.pre.far
  exact hp0.evm.lvl.1.lv.cap

/-- **One more level**, with the number `n`; the state before is that after the gap. -/
theorem LvRd.ins {m m1 m' : W → W} {A A' : Atoms} {N n : Nat} {t : IdTable Level} (h : LvRd C m A N t) (hA : DomAll C) (hN : n < 134217728) (n0 : n ≠ 0) (hle : n ≤ N) (hf : t.get? n = none) (hx : A.Ext A') {d : Nat} (h32 : d < 2 ^ 32) (hd : d < A'.nl) (d0 : d ≠ 0)
    (o : ∀ q : W, 112742891520 ≤ q.toNat → q.toNat < 114890375168 → m1 q = m q) (oc : m1 68719483152 = m 68719483152) (hs : st32 C m1 (112742891520 + nw n <<< (2 : Nat)) (nw d) = some m') :
    LvRd C (cntL n m') A' (nxN N n) (t.insert n (A'.lvl d)) := by
  have hl := h.lim
  have hN1 := lvxA_nat (i := n) (by omega)
  have ha := align8_toNat (lvxA n)
  have k0 : (68719483152 : W).toNat = 68719483152 := rfl
  obtain ⟨m2, e0, f1, f2, f3⟩ := st32_frame (C := C) (m := m1) (a := lvxA n) (nw d) (by omega) (hA _ (by rw [ha]; omega) (by omega) (by omega))
  obtain rfl : m2 = m' := Option.some.inj (e0.symm.trans hs)
  have c2 : m2 68719483152 = nw N := (f3 _ (ne_of_toNat (by omega))).trans (oc.trans h.cnt)
  have u : ∀ q : W, 112742891520 ≤ q.toNat → q.toNat < 114890375168 → cntL n m2 q = m2 q := fun q q1 q2 => by
    unfold cntL; split
    · exact upd1_ne _ _ (ne_of_toNat (by omega))
    · rfl
  have o1 : ∀ i, i < 134217728 → i ≠ n → ld32 C (cntL n m2) (lvxA i) = ld32 C m (lvxA i) := fun i hi c => by
    have e := lvxA_nat (i := i) (by omega); have a := align8_toNat (lvxA i)
    exact ((ld32_congr (by omega) (u _ (by omega) (by omega))).trans (f2 _ (by omega) (ne_of_toNat (by omega)))).trans (ld32_congr (by omega) (o _ (by omega) (by omega)))
  have o2 : ∀ i, i < 134217728 → ld32 C (cntL n m2) (ll1A i) = ld32 C m (ll1A i) := fun i hi => by
    have e := ll1A_nat (i := i) (by omega); have a := align8_toNat (ll1A i)
    exact ((ld32_congr (by omega) (u _ (by omega) (by omega))).trans (f2 _ (by omega) (ne_of_toNat (by omega)))).trans (ld32_congr (by omega) (o _ (by omega) (by omega)))
  have nn := nxN_le (N := N) (n := n)
  refine ⟨?_, by have := h.pos; omega, nxN_lt hl hN, by rw [IdTable.get?_insert, ite_eq_right (Ne.symm n0)]; exact h.zero, fun i hi => ?_, fun i hi => by rw [IdTable.get?_insert, ite_eq_right (by omega)]; exact h.up i (by omega), fun i hi => ?_⟩
  · unfold cntL; rw [c2, nxN_of hle]
    by_cases c : n = N
    · subst c
      rw [ite_eq_left rfl, ite_eq_left rfl, upd1_self]; exact Lvl.nw_succ (n := n) (by omega)
    · rw [ite_eq_right fun x => c (nw_inj' (by omega) (by omega) x), ite_eq_right c]; exact c2
  · have i27 : i < 134217728 := Nat.lt_of_lt_of_le hi (nxN_lt hl hN)
    by_cases c : i = n
    · subst c
      refine ⟨d, ((ld32_congr (by omega) (u _ (by omega) (by omega))).trans f1).trans (congrArg some (lo32_of (by rw [nw64 (by omega)]; exact h32))), hd, ?_⟩
      rw [IdTable.get?_insert, ite_eq_left rfl]; unfold LvE; rw [ite_eq_right fun x => d0 x.1]
    · have iN : i < N := by rw [nxN_of hle] at hi; split at hi <;> omega
      obtain ⟨d', a1, a2, a3⟩ := h.rd i iN
      refine ⟨d', (o1 i i27 c).trans a1, Nat.lt_of_lt_of_le a2 hx.nl, ?_⟩
      rw [IdTable.get?_insert, ite_eq_right c, a3]; unfold LvE; rw [hx.lvl _ a2]
  · obtain ⟨x, x0, x1, x2⟩ := h.one i hi
    refine ⟨x, x0, (o2 i hi).trans x1, fun hx0 => ?_⟩
    obtain ⟨b1, l, b2, b3⟩ := x2 hx0
    exact ⟨Nat.lt_of_lt_of_le b1 hx.nls, l, ins_le hf _ _ b2, (hx.lvls _ b1).trans b3⟩

/-- **After the gap**: the numbers passed over are not taken. -/
theorem LvRd.gap {m m' : W → W} {A : Atoms} {N n : Nat} {t : IdTable Level} (h : LvRd C m A N t) (g : Gap C m m' 68719483152 112742891520 134217728 N n) (n0 : n ≠ 0) (hn : n < 134217728) (n28 : A.nl ≤ 2 ^ 28) : LvRd C m' A (if n < N then N else n) t ∧ t.get? n = none ∧ n ≤ (if n < N then N else n) := by
  have hl := h.lim
  have k0 : (68719483152 : W).toNat = 68719483152 := rfl
  have T0 : (112742891520 : W).toNat = 112742891520 := rfl
  refine ⟨⟨g.cnt, by have := h.pos; split <;> omega, by split <;> omega, h.zero, fun i hi => ?_, fun i hi => h.up i (by split at hi <;> omega), fun i hi => ?_⟩, ?_, by split <;> omega⟩
  · have e := (g.tab i (by split at hi <;> omega))
    by_cases c : N ≤ i ∧ i < n
    · rw [ite_eq_left c] at e
      exact ⟨0, e, h.at0.1.choose_spec.2.1 |> Nat.lt_of_le_of_lt (Nat.zero_le _), by rw [h.up i c.1]; unfold LvE; have := h.pos; rw [ite_eq_left ⟨rfl, by omega⟩]⟩
    · rw [ite_eq_right c] at e
      obtain ⟨d, a1, a2, a3⟩ := h.rd i (by split at hi <;> omega)
      exact ⟨d, e.trans a1, a2, a3⟩
  · obtain ⟨x, x0, x1, x2⟩ := h.one i hi
    have e := ll1A_nat (i := i) (by omega); have a := align8_toNat (ll1A i)
    exact ⟨x, x0, (ld32_congr (by omega) (g.same _ (ne_of_toNat (by omega)) (ne_of_toNat (by rw [show (68719483184 : W).toNat = 68719483184 from rfl]; omega)) (ne_of_toNat (by rw [show (68719483392 : W).toNat = 68719483392 from rfl]; omega)) (by omega))).trans x1, x2⟩
  · by_cases c : n < N
    · obtain ⟨d, a1, a2, a3⟩ := h.rd n c
      have : d = 0 := nw_inj' (by omega) (by decide) (Option.some.inj (a1.symm.trans (g.free c)))
      rw [a3, this]; unfold LvE; exact ite_eq_left ⟨rfl, n0⟩
    · exact h.up n (Nat.not_lt.mp c)

theorem lvRd {q : W} (h : LvOwn q) : ¬ RdO q ∧ ¬ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) ∧ ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 114890375168) ∧ ¬ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  unfold RdO
  rcases h with h | h | h
  · omega
  · omega
  · unfold T64.Own at h; omega

theorem pvRd {q : W} (h : PvOwn q) : ¬ RdO q ∧ ¬ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) ∧ ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 114890375168) ∧ ¬ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) := by
  unfold RdO
  rcases h with (h | h | h | h) | h
  · rcases h with rfl | rfl | h | h
    · decide
    · decide
    · omega
    · have := ownPS h; omega
  · unfold InArg at h; omega
  · omega
  · subst h; decide
  · omega

/-- **After the gap** before a level's number: the reader's state, with more numbers passed. -/
theorem RdI.lgap (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {s1 : St σ} {i : Nat} (f : s1.ffi = s0.ffi) (g : Gap C s0.mem s1.mem 68719483152 112742891520 134217728 NL i) (i0 : i ≠ 0) (i27 : i < 134217728) :
    RdI R S l st p s1 slot B { P with fe := s1.mem } nn ty I fs NE (if i < NL then NL else i) ∧ st.levels.get? i = none ∧ i ≤ (if i < NL then NL else i) := by
  rw [hm] at g
  have T0 : (112742891520 : W).toNat = 112742891520 := rfl
  have k0 : (68719483152 : W).toNat = 68719483152 := rfl
  have k1 : (68719483184 : W).toNat = 68719483184 := rfl
  have k2 : (68719483392 : W).toNat = 68719483392 := rfl
  have o : ∀ q : W, q.toNat ≠ 68719483152 → q.toNat ≠ 68719483184 → q.toNat ≠ 68719483392 → ¬ (112742891520 ≤ q.toNat ∧ q.toNat < 113279762432) → s1.mem q = s.mem q := fun q q1 q2 q3 q4 =>
    g.same q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)
  obtain ⟨a1, a2, a3⟩ := h.lv.gap g i0 i27 h.nl28
  refine ⟨h.move' (fun q hq => o q (by unfold RdO at hq; omega) (by unfold RdO at hq; omega) (by unfold RdO at hq; omega) (by unfold RdO at hq; omega)) (fun q hq => ?_) a1
    (h.inv.prs (by rw [f, hf]; exact .refl _) fun q hq => o q (fun c => hq (by unfold Prs; omega)) (fun c => hq (by unfold Prs; omega)) (fun c => hq (by unfold Prs; omega)) fun c => hq (by unfold Prs; omega)) (.refl _)
    fun w e hd => Nd.den_mem (fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega)) hd, a2, a3⟩
  have hq : (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q.toNat = 68719483136 := hq.imp id fun c => by rw [c]; rfl
  exact o q (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 1600000 in
/-- **A level's line**: the level is made, its set, and it is in the table. -/
theorem RdI.lvm (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {i t x y : Nat} {r : LevelRec} {V : Level} (i0 : i ≠ 0) (hle : i ≤ NL) (hfr : st.levels.get? i = none) (i27 : i < 134217728)
    (hL : LvDen fs.atoms fs.atoms.nl t x y V) (hk : Kids fs.atoms V) (he : levelOf st.lk r = .ok V) : LevM C Q X p s0 i r (nw t) (nw x) (nw y) := by
  have lim := h.lv.lim
  have h0 := h.at (s0 := s0.dec) hm hf
  unfold LevM
  refine (h0.inv.lvmk hL hk).imp ?_ fun _ _ _ x => x
  rintro w s1 ⟨-, j, a', ty1, rfl, j32, jn, jv, hx, o1, h1⟩
  refine ⟨fun q q1 q2 => o1 q fun c => (lvRd c).1 (.inl ⟨q1, q2⟩), fun ln hl => ?_⟩
  obtain ⟨cnt, ps, k, P0, sl, hh, hb, hM⟩ := h1.ndm
  have hLv : LvRep C s1.mem a' := hM.e.rp.lv
  intro w0
  have j0 : j ≠ 0 := fun c => w0 (by rw [c]; rfl)
  refine (lv_pset_wp R.hctx R.hA R.hX hLv j s1.dec ps k P0 h1.drop hM.e.pv jn).imp ?_ fun _ _ _ x => x
  rintro _ s3 ⟨r3, ps', k', P1, -, -, hr, -⟩
  obtain ⟨K, -, h3⟩ := h1.pvset (s' := s3) hb hM ⟨hr.ffi, hr.fr, hr.nn, hr.pp, hr.ext, hr.st⟩
  have hN1 := lvxA_nat (i := i) (by omega)
  have ha := align8_toNat (lvxA i)
  have k0 : (68719483152 : W).toNat = 68719483152 := rfl
  obtain ⟨m2, f0, f1, f2, f3⟩ := st32_frame (C := C) (m := s3.mem) (a := lvxA i) (nw j) (by omega) (R.hA _ (by rw [ha]; omega) (by omega) (by omega))
  refine ⟨m2, f0, ?_⟩
  have cq : ∀ q : W, q.toNat ≠ 68719483152 → cntL i m2 q = m2 q := fun q hq => by
    unfold cntL; split
    · exact upd1_ne _ _ (ne_of_toNat (by omega))
    · rfl
  have o4 : ∀ q : W, ¬ (112742891520 ≤ q.toNat ∧ q.toNat < 113816633344) → q.toNat ≠ 68719483152 → cntL i m2 q = s3.mem q := fun q q1 q2 =>
    (cq q q2).trans (f3 q (ne_of_toNat (by omega)))
  have h4 := h3.prs (s' := St.dec { s3 with mem := cntL i m2 }) (.refl _) fun q hq => o4 q (fun c => hq (by unfold Prs; omega)) (fun c => hq (by unfold Prs; omega))
  have o13 : ∀ q, ¬ LvOwn q → ¬ PvOwn q → s3.mem q = s.mem q := fun q q1 q2 => (hr.fr q q2).trans ((o1 q q1).trans (congrFun hm q))
  have o5 : ∀ q : W, (¬ LvOwn q ∧ ¬ PvOwn q) → ¬ (112742891520 ≤ q.toNat ∧ q.toNat < 113816633344) → q.toNat ≠ 68719483152 → cntL i m2 q = s.mem q := fun q q1 q2 q3 => (o4 q q2 q3).trans (o13 q q1.1 q1.2)
  have hl' : LnAt s.mem p ln (.level i r) := by have := hl; rwa [hm] at this
  have hden : ∀ w e, Den C s.mem fs.atoms B w e → Den C (cntL i m2) a' B w e := fun w e hd => hd.keep hx (Nat.le_refl _) fun N n1 n2 _ => by
    have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
    have z : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → cntL i m2 q = s.mem q := fun q q1 q2 => o5 q ⟨fun c => (lvRd c).2.1 ⟨q1, q2⟩, fun c => (pvRd c).2.1 ⟨q1, q2⟩⟩ (by omega) (by omega)
    exact row_same n2 (z _ (by omega) (by omega)) (z _ (by omega) (by omega))
  obtain ⟨l', e, hE⟩ := h.rest (st' := { st with levels := st.levels.insert i (a'.lvl j) }) (NE' := NE) (NL' := nxN NL i) hl' rfl rfl rfl (.level hfr _) (fun q hq => o5 q ⟨fun c => (lvRd c).1 hq, fun c => (pvRd c).1 hq⟩ (by unfold RdO at hq; omega) (by unfold RdO at hq; omega)) h4 hx hden
    (h.ex.congr hden
      fun q hq => by
        have hq : (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q.toNat = 68719483136 := hq.imp id fun c => by rw [c]; rfl
        exact o5 q ⟨fun c => by have := lvRd c; omega, fun c => by have := pvRd c; omega⟩ (by omega) (by omega))
    (h.lv.ins R.hA i27 i0 hle hfr hx j32 jn j0 (fun q q1 q2 => o13 q (fun c => by have := lvRd c; omega) (fun c => by have := pvRd c; omega)) (o13 _ (fun c => by have := lvRd c; omega) (fun c => by have := pvRd c; omega)) f0)
  refine hN.go h hn e hl'.rc hl'.nl (st' := { st with levels := st.levels.insert i (a'.lvl j) }) (by rw [jv]; exact level_apply hfr he hn) ⟨_, _, _, _, _, _, _, _, _, hE⟩

/-- **`fe_level`.** -/
theorem RdI.level (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) (T0 : At (Bt s.mem p) [123, 34, 105, 108, 34, 58] 6) : wp (Nm.l_fe_level C p) Q X s0 := by
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  refine fe_level_wp R.hctx R.hA R.hP r1 r2 r3 h.txt.lo r4 R.hX (by rw [hm]; exact h.txt.z) (by rw [hm]; exact T0) R.hI (by rw [hm]; exact h.lv.cnt) h.lv.lim ?_ ?_ ?_ ?_
  · intro s1 i a y f g i0 i27 ha _ hy y0
    obtain ⟨h1, fr, le⟩ := h.lgap hm hf f g i0 i27
    obtain ⟨c, rfl, -, c27, e⟩ := h1.nmAt ha hy y0
    exact h1.lvm hN hn rfl rfl (t := 4) (y := 0) i0 le fr i27 (.inr (.inr (.inr ⟨rfl, rfl, by omega, rfl⟩))) trivial (by simp only [levelOf, levelOfF, StateD.lk, e]; rfl)
  · intro s1 i a y f g i0 i27 ha hy y0
    obtain ⟨h1, fr, le⟩ := h.lgap hm hf f g i0 i27
    obtain ⟨d, rfl, d1, e⟩ := h1.lvAt ha hy y0
    exact h1.lvm hN hn rfl rfl (t := 1) (y := 0) i0 le fr i27 (.inl ⟨rfl, rfl, d1, rfl⟩) ⟨d, d1, rfl⟩ (by simp only [levelOf, levelOfF, StateD.lk, e]; rfl)
  · intro s1 i a b y y2 f g i0 i27 ha hb hy y0 hy2 y20
    obtain ⟨h1, fr, le⟩ := h.lgap hm hf f g i0 i27
    obtain ⟨d, rfl, d1, e⟩ := h1.lvAt ha hy y0
    obtain ⟨d', rfl, d1', e'⟩ := h1.lvAt hb hy2 y20
    exact h1.lvm hN hn rfl rfl (t := 2) i0 le fr i27 (.inr (.inl ⟨rfl, d1, d1', rfl⟩)) ⟨⟨d, d1, rfl⟩, ⟨d', d1', rfl⟩⟩ (by simp only [levelOf, levelOfF, StateD.lk, e, e']; rfl)
  · intro s1 i a b y y2 f g i0 i27 ha hb hy y0 hy2 y20
    obtain ⟨h1, fr, le⟩ := h.lgap hm hf f g i0 i27
    obtain ⟨d, rfl, d1, e⟩ := h1.lvAt ha hy y0
    obtain ⟨d', rfl, d1', e'⟩ := h1.lvAt hb hy2 y20
    exact h1.lvm hN hn rfl rfl (t := 3) i0 le fr i27 (.inr (.inr (.inl ⟨rfl, d1, d1', rfl⟩))) ⟨⟨d, d1, rfl⟩, ⟨d', d1', rfl⟩⟩ (by simp only [levelOf, levelOfF, StateD.lk, e, e']; rfl)

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.rest
#print axioms ConPanqueque.Lift.Front.LvRd.ins
#print axioms ConPanqueque.Lift.Front.RdI.lvm
#print axioms ConPanqueque.Lift.Front.RdI.level
