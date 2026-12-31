import ConPanqueque.Lift.Trial.BlkRd
import ConPanqueque.Lift.Trial.BsEnd

/-!
# Trial: the pinned blocks are packed

**`BkL`**: `k` of the four blocks of the basis text are packed, each at its place.  **`BkL.rd`** and **`BkL.pk`**: the two calls of the loop's body.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConPanqueque.Lift.EvalJ
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {s s' : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P P' : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs fs' : State}
  {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level} {lo hi : Nat}

/-- **Between two texts, lists of names are made and rows written.** -/
theorem PbS.toBs (h : Bs R S s slot B P nn ty I fs NE NL et lt) (h' : PbS R.hctx R.hA R.hX slot R.cmp B S.nn R.env R.Lp R.Rl nn ty R.b I R.g R.lz R.c lo hi s s' P P' fs fs') (l1 : 300647710720 ≤ lo) (l2 : hi ≤ 313532612608) :
    Bs (R.nlw P'.nm) S s' slot B P' nn ty I fs' NE NL et lt := by
  obtain ⟨a, rfl, hm⟩ := h'.ats
  have o4 : ∀ q, ¬ LlOwn q → ¬ (lo ≤ q.toNat ∧ q.toNat < hi) → s'.mem q = s.mem q := h'.out
  have k1 : (68719483136 : W).toNat = 68719483136 := rfl
  have k3 : (68719483152 : W).toNat = 68719483152 := rfl
  have k5 : (68719483488 : W).toNat = 68719483488 := rfl
  have bd := h.inv.nam.bd
  obtain ⟨A', e, hM⟩ := h.tab
  refine ⟨h'.inv, hm.ext.name.trans h.name, rfl, ⟨A', e, hM.frame R.hA fun q hq => o4 q (fun x => ?_) fun x => ?_⟩, fun i hi => ⟨?_, (h.ix i hi).2⟩, h.z, h.nd, h.inj, h.kn, (o4 _ (fun x => by have := llNum x; omega) (by omega)).trans h.w0,
    h.ex.congr (den_more hm.ext fun q q1 q2 => o4 q (fun x => by have := llNum x; omega) (by omega)) fun q hq => o4 q ?_ ?_, h.lv.congr hm.ext fun q hq => o4 q ?_ ?_,
    clsT_congr h.cls fun q q1 q2 => o4 q (fun x => by have := llNum x; omega) (by omega)⟩
  · have := llNum x
    rcases hq with hq | hq | hq | hq
    · omega
    · omega
    · have := ownN hq; omega
    · omega
  · rcases hq with hq | hq | hq | hq
    · omega
    · omega
    · have := ownN hq; omega
    · omega
  · have e := nmxA_nat (i := i) (by omega); have a := align8_toNat (nmxA i)
    exact (ld32_congr (by omega) (o4 _ (fun x => by have := llNum x; omega) (by omega))).trans (h.ix i hi).1
  · intro x; have := llNum x; rcases hq with hq | rfl <;> omega
  · rcases hq with hq | rfl <;> omega
  · intro x; have := llNum x; rcases hq with hq | rfl <;> omega
  · rcases hq with hq | rfl <;> omega

/-- The words that the loop writes. -/
def BlW (q : W) : Prop := BkW q ∨ RcN q ∨ LlOwn q ∨ (301721452544 ≤ q.toNat ∧ q.toNat < 302795194368)

/-- **`k` blocks are packed.** -/
structure BkL (R : RdC σ C X) (S : Sm) (s0 : St σ) (slot : Nat → Nat → Nat) (B : Nat) (P0 : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs0 : State) (NE NL : Nat) (et : IdTable Expr) (lt : IdTable Level) (k : Nat) (s : St σ) (P : SPar) (fs : State) : Prop where
  bs : Bs (R.nlw P.nm) S s slot B P nn ty I fs NE NL et lt
  nms : ∀ p ps, P0.nm p ps → P.nm p ps
  den : ∀ w e, Den C s0.mem fs0.atoms B w e → Den C s.mem fs.atoms B w e
  ext : fs0.atoms.Ext fs.atoms
  out : ∀ q, ¬ BlW q → s.mem q = s0.mem q
  sf : SameF s0.ffi s.ffi
  nt : (s.mem 68719478392).toNat ≤ 134217728
  pb : ∀ j (h : j < kinds.length), j < k → PbAt C P.nm R.f S.nn s.mem (Den C s.mem fs.atoms B) (pbP j) kinds[j].decls

theorem BlW.num {q : W} (h : BlW q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ q.toNat = 68719478392 ∨ q.toNat = 68719478400 ∨
    q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) ∨ (301721452544 ≤ q.toNat ∧ q.toNat < 302795194368) ∨ (310311387136 ≤ q.toNat ∧ q.toNat < 311385128960) := by
  rcases h with (h | h) | (h | h | h) | h | h
  · have := h.num; omega
  · unfold IdW at h; omega
  · rw [h]; decide
  · rw [h]; decide
  · omega
  · have := llNum h; omega
  · omega

variable {s0 : St σ} {P0 : SPar} {fs0 : State} {k : Nat}

theorem BkL.frame (h : BkL R S s0 slot B P0 nn ty I fs0 NE NL et lt k s P fs) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ (BkW q ∨ RcN q) → s'.mem q = s.mem q) (nt : (s'.mem 68719478392).toNat ≤ 134217728) :
    BkL R S s0 slot B P0 nn ty I fs0 NE NL et lt k s' { P with fe := s'.mem } fs := by
  have num : ∀ q, BkW q ∨ RcN q → q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) ∨ q.toNat = 68719478392 ∨ q.toNat = 68719478400 ∨ (310311387136 ≤ q.toNat ∧ q.toNat < 311385128960) := fun q c => by
    rcases c with (c | c) | c | c | c
    · have := c.num; omega
    · unfold IdW at c; omega
    · rw [c]; decide
    · rw [c]; decide
    · omega
  have hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs.atoms B w e := den_more (.refl _) fun q q1 q2 => o q fun c => by have := num q c; omega
  refine ⟨h.bs.frame hφ (fun q hq => o q fun c => hq (by have := num q c; unfold StW RkW; omega)) fun q hq => o q fun c => ?_, h.nms, fun w e x => hd _ _ (h.den w e x), h.ext, fun q hq => (o q fun c => hq (c.elim .inl fun c => .inr (.inl c))).trans (h.out q hq), h.sf.trans hφ, nt,
    fun j j1 j2 => (h.pb j j1 j2).keep (by unfold pbP; omega) (by have : kinds.length = 4 := rfl; unfold pbP; omega) (fun _ _ x => x) hd fun q q1 q2 => o q fun c => by have := num q c; have : kinds.length = 4 := rfl; unfold pbP at q1 q2; omega⟩
  have := num q c
  have k1 : (68719483136 : W).toNat = 68719483136 := rfl
  have k3 : (68719483152 : W).toNat = 68719483152 := rfl
  rcases hq with hq | hq | hq <;> omega

/-- **Block `k` is read.** -/
theorem BkL.rd {st : StateD} (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : BkL R S s0 slot B P0 nn ty I fs0 NE NL st.exprs lt k s P fs) (hk : k < kinds.length) (hp : parseLines StateD.init basT 1 = some st) (cnt : s0.mem 68719483144 = nw S.N) (hN : S.N ≤ 268435456) (hi : IdR st.names S.N fun i => R.f (S.ix i))
    (hm : s0.mem 68719479168 = 0) (ph : s0.mem 68719478344 = 1) (sv : Saved C (LineOf basT) 0 s0.mem fs0.atoms B st) {Q : W → St σ → Prop}
    (hK : ∀ r s' ts cs rs N, BkL R S s0 slot B P0 nn ty I fs0 NE NL st.exprs lt k s' { P with fe := s'.mem } fs → SrcBlk C R.f S.nn s'.mem fs.atoms B ts cs rs N → (ts ++ cs ++ rs).map noCaps = kinds[k].decls.map noCaps → Q r s') :
    wp (Nm.l_fe_r_ind C (s0.mem (rkrA k))) Q X s := by
  have k4 : kinds.length = 4 := rfl
  obtain ⟨T, hT, sz, hb⟩ := bas_blk hp
  obtain ⟨lf, x, -, -, -, l1, -, x1, rows⟩ := sv.ex
  have hr := rows k (by omega)
  rw [Nat.zero_add] at hr
  obtain ⟨a, j, l, d, st0, b1, -, b3, b4, b5, b6, b7, b8, b9, b10, -⟩ := hr
  have o : ∀ q, ¬ BlW q → s.mem q = s0.mem q := h.out
  have an : (nw a).toNat = a := nw64 (by omega)
  have oa : ∀ q : W, a - 8 ≤ q.toNat → q.toNat < a + l.length + 16 → s.mem q = s0.mem q := fun q q1 q2 => o q fun c => by have := c.num; omega
  have hl : LnAt s.mem (nw a) l (.decl d) := lnAt_congr b7 (by omega) fun q q1 q2 => oa q (by omega) (by omega)
  have hz : Bt s.mem (nw a) (l.length + 1) = 0 := by
    have e := off_nat (p := nw a) (k := l.length + 1) (by omega)
    have := align8_toNat (nw a + nw (l.length + 1))
    rw [← b8]; unfold Bt byt; rw [oa _ (by omega) (by omega)]
  rw [b3]
  refine row_ind_wp (R := R.nlw P.nm) hE h.bs ((o _ fun c => absurd c.num (by decide)).trans cnt) hN hi ((o _ fun c => absurd c.num (by decide)).trans hm) ((o _ fun c => absurd c.num (by decide)).trans ph) h.nt hT (by omega) (by omega) hz hl
    (hb k (by omega) hk l d st0 b1 b7.rc b9 b10) fun r s' ts cs rs N g1 g2 g3 g4 g5 => ?_
  exact hK r s' ts cs rs N (h.frame (by rw [g1]; exact .refl _) g2 g3) g4 g5

/-- **Block `k` is packed.** -/
theorem BkL.pk {ts cs rs : List ConstantInfo} {N : Nat} (h : BkL R S s0 slot B P0 nn ty I fs0 NE NL et lt k s P fs) (hk : k < kinds.length) (hs : SrcBlk C R.f S.nn s.mem fs.atoms B ts cs rs N) (e : (ts ++ cs ++ rs).map noCaps = kinds[k].decls.map noCaps) {Q : W → St σ → Prop}
    (hK : ∀ s' P' fs', BkL R S s0 slot B P0 nn ty I fs0 NE NL et lt (k + 1) s' P' fs' → Q 0 s') : wp (Nm.l_pb_pack C (nw (pbP k))) Q X s := by
  have k4 : kinds.length = 4 := rfl
  have pk : pbP k = 301721452544 + 268435456 * k := rfl
  refine pb_pack_wp h.bs.inv h.bs.name hs (by omega) (by omega) (by omega) fun s' P' fs' g1 g2 => ?_
  have hd := g1.den (by omega)
  obtain ⟨a, a1, a2⟩ := g1.ats
  have hb := PbS.toBs h.bs g1 (by omega) (by omega)
  refine hK s' P' fs' ⟨hb, fun p ps x => g1.nms p ps (h.nms p ps x), fun w e x => hd w e (h.den w e x), h.ext.trans (by rw [a1]; exact a2.ext), fun q hq => (g1.out q (fun c => hq (.inr (.inr (.inl c)))) fun c => hq (.inr (.inr (.inr (by omega))))).trans (h.out q hq), h.sf.trans g1.sf, ?_, fun j j1 j2 => ?_⟩
  · rw [g1.out _ (fun c => by have := llNum c; revert this; decide) (fun c => by have k0 : (68719478392 : W).toNat = 68719478392 := rfl; omega)]; exact h.nt
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j2) with c | rfl
    · have pj : pbP j = 301721452544 + 268435456 * j := rfl
      exact (h.pb j j1 c).keep (by omega) (by omega) g1.nms hd fun q q1 q2 => g1.out q (fun x => by have := llNum x; omega) (by omega)
    · exact g2.caps e
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.BkL.rd
#print axioms ConPanqueque.Lift.Front.BkL.pk
