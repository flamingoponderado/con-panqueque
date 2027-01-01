import ConPanqueque.Lift.Checker.TabNew

/-!
# `nm_init`

The start of the machine: thirteen tables are made, the runtime is told about the large areas, and the first region is
opened.  `nm_init_wp`: afterwards the stores and memos are those of an empty region.
-/

namespace ConPanqueque.Lift.Start
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Checker ConPanqueque.Lift.Memo
open ConPanqueque.Lift.Stores (TABP TABB tabP)
open ConPanqueque.Lift.Region

variable {σ : Type}

def nVT : NT := ⟨68719481216, 181732900864, 28, 2⟩
def nFT : NT := ⟨68719481280, 183880384512, 28, 2⟩
def nEV : NT := ⟨68719481344, 186027868160, 28, 2⟩
def nTYT : NT := ⟨68719481408, 188175351808, 28, 4⟩
def nTYI : NT := ⟨68719483904, 196765286400, 28, 4⟩
def nPOS : NT := ⟨68719481472, 205355220992, 27, 4⟩
def nNEG : NT := ⟨68719481536, 209650188288, 27, 4⟩
def nGUARD : NT := ⟨68719481600, 213945155584, 24, 4⟩
def nCHKM : NT := ⟨68719481664, 214482026496, 26, 4⟩
def nPX : NT := ⟨68719481728, 216629510144, 26, 4⟩
def nTYO : NT := ⟨68719481792, 218776993792, 26, 4⟩
def nFAR : NT := ⟨68719481856, 220924477440, 25, 4⟩
def nSUB : NT := ⟨68719481920, 221998219264, 26, 4⟩

/-- The tables `nm_init` makes, the last first. -/
def nmTabs : List NT := [nSUB, nFAR, nTYO, nPX, nCHKM, nGUARD, nNEG, nPOS, nTYI, nTYT, nEV, nFT, nVT]

/-- The rows of the region stores are mapped. -/
def DomS (C : Ctx) : Prop :=
  ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 2 ^ 35 → C.dom a = true

theorem mapH {C : Ctx} (hC : Region.Dom C) (hS : DomS C) {a l : W}
    (h : (2 ^ 30 ≤ a.toNat ∧ a.toNat + l.toNat ≤ 2 ^ 35) ∨
      (313532612608 ≤ a.toNat ∧ a.toNat + l.toNat ≤ 314069483520) ∨
      (148176371712 ≤ a.toNat ∧ a.toNat + l.toNat ≤ 273804165120)) : MapB C a l.toNat := by
  refine ⟨by omega, fun x x1 x2 => ?_⟩
  have := align8_toNat x
  rcases h with h | h | h
  · exact hS _ (by omega) (by omega) (by omega)
  · exact hC.tyf _ (by omega) (by omega) (by omega)
  · exact hC.misc _ (by omega) (by omega) (by omega)

/-- A call of `@huge`: only the log of events changes. -/
theorem Made.huge {C : Ctx} {m0 : W → W} {f0 : HolFfiState σ} {p : W} {L : List NT} {s : St σ}
    {k : List W → PM σ SR} {vs : List W} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {a l : W}
    (h : Made C m0 f0 p L s) (hh : KeepOk f0 hugeName) (hm : MapB C a l.toNat)
    (hk : ∀ s', Made C m0 f0 p L s' → wp (k vs) Q X s') :
    wp (PM.seqS (PM.ffi C hugeName 0 0 a l (PM.pure (SR.norm vs))) k) Q X s :=
  wp_seqS (wp_call_keep (hh.same h.same) (MapB.zero C 0) hm fun _ hf => wp_pure (hk _
    ⟨h.same.trans hf, h.virgin, h.fresh, h.out, h.base⟩))

/-- The first word of a new table is the place of one of its areas. -/
theorem Fresh'.base {C : Ctx} {m : W → W} {t : NT} (hg : t.Good) (h : Fresh' C m t) :
    m t.d = t.p ∨ (m t.d).toNat = t.p.toNat + 2 ^ (t.cap + t.sh) := by
  obtain ⟨d, p, cap, sh⟩ := t
  obtain ⟨g1, g2, g3, g4, g5, hs, g7, g8⟩ := hg
  dsimp only at g1 g2 g3 g4 g5 g7 g8 hs ⊢
  rcases hs with rfl | rfl | rfl
  · have e1 : 2 ^ (cap + 2) = 4 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    obtain ⟨b, nb, bits, h, -, -, -, h4⟩ := (show T64.Tab4 C m d p cap 0 from h)
    rw [h.p0, e1]
    rcases h4 with h4 | h4
    · exact .inl (BitVec.eq_of_toNat_eq h4.1)
    · exact .inr h4.2
  · have e1 : 2 ^ (cap + 3) = 8 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    obtain ⟨ib, b, nb, bits, slots, h, -⟩ := (show T8.Set8 C m d p cap (fun _ => False) 0 from h)
    rw [h.desc.d0, e1]
    rcases h.sides with h4 | h4
    · exact .inl h4.1
    · exact .inr (by rw [h4.1]; exact addK p _ (by omega))
  · have e1 : 2 ^ (cap + 4) = 16 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    obtain ⟨ib, b, nb, bits, slots, h, -⟩ := (show T64.Map64 C m d p cap fun _ => 0 from h)
    rw [h.d0, e1]
    rcases h.sides with h4 | h4
    · exact .inl h4.1
    · exact .inr (by rw [h4.1]; exact addK p _ (by omega))

/-- `@huge` on a table with a first area of 2 GiB or less behind which there is room. -/
theorem Made.hugeT {C : Ctx} (hC : Region.Dom C) (hS : DomS C) {m0 : W → W} {f0 : HolFfiState σ} {p : W} {L : List NT}
    {s : St σ} {k : List W → PM σ SR} {vs : List W} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (t : NT)
    (h : Made C m0 f0 p L s) (hh : KeepOk f0 hugeName) (ht : t ∈ L) (hg : t.Good)
    (hr : t.p.toNat + 2 ^ (t.cap + t.sh) + 2147483648 ≤ 273804165120)
    (hk : ∀ s', Made C m0 f0 p L s' → wp (k vs) Q X s') :
    wp (PM.ev (fun s => ld64 C (St.mem s) t.d) fun v =>
      PM.seqS (PM.ffi C hugeName 0 0 v (2 * 1073741824) (PM.pure (SR.norm vs))) k) Q X s := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := id hg
  refine wp_ev (a := s.mem t.d) (by
    show ld64 C s.mem t.d = _
    rw [ld64, ite_eq_left (hC.glob _ g1 (by omega) (by omega))]) (h.huge hh (mapH hC hS (.inr (.inr ?_))) hk)
  have e2 : (2 * 1073741824 : W).toNat = 2147483648 := rfl
  rw [e2]
  rcases (h.fresh t ht).base hg with e | e
  · rw [e]; omega
  · rw [e]; omega

theorem nmTabs_desc : ∀ t ∈ nmTabs, (68719481216 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719481984) ∨
    (68719483904 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719483968) := by decide

theorem nmTabs_good : ∀ t ∈ nmTabs, t.Good ∧ 181732900864 ≤ t.p.toNat := by decide

theorem reg_mem : ∀ t ∈ regTabs, (⟨t.d, t.p, t.cap, 4⟩ : NT) ∈ nmTabs := by decide

/-- What `nm_init` may write. -/
def InitOwn (a : W) : Prop :=
  a = TABP ∨ (68719479328 ≤ a.toNat ∧ a.toNat < 68719479360) ∨ a.toNat = 68719477808 ∨
    (68719481216 ≤ a.toNat ∧ a.toNat < 68719481984) ∨ (68719483904 ≤ a.toNat ∧ a.toNat < 68719483968) ∨
    RegOwn a ∨ Big.BigOwn a

/-- The machine at its start. -/
structure Started (C : Ctx) (m0 m : W → W) : Prop where
  post : Post C m0 m
  tyt : T64.Map64 C m 68719481408 188175351808 28 fun _ => 0
  tyb : m 68719481408 = 188175351808
  cheap : m 68719477808 = 0
  virgin : Virgin m 224145702912

set_option maxHeartbeats 1000000 in
/-- **`nm_init` opens the first region.** -/
theorem nm_init_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {keep B : Nat} {off len hs : Nat → Nat}
    {lim : Nat → Option W} (hC : Region.Dom C) (hB : Big.DomB C) (hS : DomS C) (hv : Virgin s.mem 181732900864) (hc0 : Cach s.mem)
    (h1 : ∃ f, T64.Map64 C s.mem tLINST.d tLINST.p tLINST.cap f)
    (h2 : ∃ f, T64.Map64 C s.mem tLSINST.d tLSINST.p tLSINST.cap f)
    (hb : Big.Kept C off len hs keep B lim s.mem) (hf : DropOk s.ffi relName) (hst : KeepOk s.ffi Region.statName)
    (hh : KeepOk s.ffi hugeName) (hX : ∀ s', X (nm [69, 114, 114]) 11 s') :
    wp (Nm.l_nm_init C) (fun _ s' => SameF s.ffi s'.ffi ∧ Started C s.mem s'.mem ∧
      Big.Kept C off len hs keep B lim s'.mem ∧ ∀ a, ¬ InitOwn a → s'.mem a = s.mem a) X s := by
  have D : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true := fun a a1 a2 a3 => hC.glob a a1 a2 (by omega)
  show wp (Nm.s_nm_init C).1 _ _ _
  dsimp only [Nm.s_nm_init]
  refine wp_retS ?_
  have h0 : Made C s.mem s.ffi nVT.p [] s :=
    ⟨SameF.refl _, hv, (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  refine h0.new hC nVT 16 nFT.p (by decide) fun s1 h1' => ?_
  refine h1'.new hC nFT 16 nEV.p (by decide) fun s2 h2' => ?_
  refine h2'.new hC nEV 16 nTYT.p (by decide) fun s3 h3' => ?_
  refine h3'.new hC nTYT 16 nTYI.p (by decide) fun s4 h4' => ?_
  refine h4'.new hC nTYI 12 nPOS.p (by decide) fun s5 h5' => ?_
  refine h5'.new hC nPOS 12 nNEG.p (by decide) fun s6 h6' => ?_
  refine h6'.new hC nNEG 12 nGUARD.p (by decide) fun s7 h7' => ?_
  refine h7'.new hC nGUARD 8 nCHKM.p (by decide) fun s8 h8' => ?_
  refine h8'.new hC nCHKM 8 nPX.p (by decide) fun s9 h9' => ?_
  refine h9'.new hC nPX 8 nTYO.p (by decide) fun s10 h10' => ?_
  refine h10'.new hC nTYO 8 nFAR.p (by decide) fun s11 h11' => ?_
  refine h11'.new hC nFAR 10 nSUB.p (by decide) fun s12 h12' => ?_
  refine h12'.new hC nSUB 10 224145702912 (by decide) fun s13 h13 => ?_
  clear h0 h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' h12'
  have h13 : Made C s.mem s.ffi 224145702912 nmTabs s13 := h13
  refine h13.huge hh (mapH hC hS (.inl (by decide))) fun s14 h14 => ?_
  refine h14.huge hh (mapH hC hS (.inl (by decide))) fun s15 h15 => ?_
  refine h15.huge hh (mapH hC hS (.inl (by decide))) fun s16 h16 => ?_
  refine h16.huge hh (mapH hC hS (.inl (by decide))) fun s17 h17 => ?_
  refine h17.huge hh (mapH hC hS (.inr (.inl (by decide)))) fun s18 h18 => ?_
  refine h18.hugeT hC hS nVT hh (by decide) (by decide) (by decide) fun s19 h19 => ?_
  refine h19.hugeT hC hS nFT hh (by decide) (by decide) (by decide) fun s20 h20 => ?_
  refine h20.hugeT hC hS nEV hh (by decide) (by decide) (by decide) fun s21 h21 => ?_
  refine h21.hugeT hC hS nTYT hh (by decide) (by decide) (by decide) fun s22 h22 => ?_
  clear h13 h14 h15 h16 h17 h18 h19 h20 h21
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_st64 (D _ (by decide) (by decide) (by decide))
    (wp_st64 (D _ (by decide) (by decide) (by decide)) ?_))
  obtain ⟨m, c, f⟩ := s22
  obtain ⟨hsf, hvg, hfr, hout, hbs⟩ := h22
  have hbs : m 68719481408 = 188175351808 := hbs nTYT (by decide)
  have hsf : SameF s.ffi f := hsf
  have hvg : Virgin m 224145702912 := hvg
  have hfr : ∀ t ∈ nmTabs, Fresh' C m t := hfr
  have hout : ∀ a, a ≠ TABP → (∀ t ∈ nmTabs, ¬ (t.d.toNat ≤ a.toNat ∧ a.toNat < t.d.toNat + 64)) → m a = s.mem a := hout
  dsimp only
  generalize hM : upd1 (upd1 (upd1 m 68719479328 18446744073709551615) 68719477808 0) 68719477768 (134217728 + 1) = M
  have M2 : M 68719477808 = 0 := by subst hM; exact (upd1_ne _ _ (by decide)).trans (upd1_self _ _ _)
  have M3 : M 68719477768 = 134217729 := by subst hM; exact upd1_self _ _ _
  have M4 : ∀ a : W, a.toNat ≠ 68719479328 → a.toNat ≠ 68719477808 → a.toNat ≠ 68719477768 → M a = m a :=
    fun a a1 a2 a3 => by
      subst hM
      exact (upd1_ne _ _ (ne_of_toNat a3)).trans ((upd1_ne _ _ (ne_of_toNat a2)).trans (upd1_ne _ _ (ne_of_toNat a1)))
  clear hM
  have M5 : ∀ a : W, a.toNat ≠ 68719479328 → a.toNat ≠ 68719477808 → a.toNat ≠ 68719477768 → a.toNat ≠ 68719476832 →
      ¬ (68719481216 ≤ a.toNat ∧ a.toNat < 68719481984) → ¬ (68719483904 ≤ a.toNat ∧ a.toNat < 68719483968) →
      M a = s.mem a := fun a a1 a2 a3 a4 a5 a6 => (M4 a a1 a2 a3).trans (hout a (ne_of_toNat a4) fun t ht q => by
        have := nmTabs_desc t ht; omega)
  have hF : ∀ t ∈ nmTabs, Fresh' C M t := fun t ht => (hfr t ht).frame hC (nmTabs_good t ht).1 fun a ha => by
    obtain ⟨⟨g1, g2, g3, g4, -⟩, -⟩ := nmTabs_good t ht
    have := nmTabs_desc t ht
    exact M4 a (by omega) (by omega) (by omega)
  have old : ∀ t : T64.Tb, t = tLINST ∨ t = tLSINST → ∀ a, T64.Own t.d t.p t.cap a → M a = s.mem a := fun t ht a ha => by
    have hr : (68719481024 ≤ a.toNat ∧ a.toNat < 68719481152) ∨ (167503724544 ≤ a.toNat ∧ a.toNat < 171798691840) := by
      unfold T64.Own at ha
      rcases ht with rfl | rfl
      · have e1 : tLINST.d.toNat = 68719481024 := rfl
        have e2 : tLINST.p.toNat = 167503724544 := rfl
        have e3 : tLINST.cap = 26 := rfl
        rw [e1, e2, e3] at ha; omega
      · have e1 : tLSINST.d.toNat = 68719481088 := rfl
        have e2 : tLSINST.p.toNat = 169651208192 := rfl
        have e3 : tLSINST.cap = 26 := rfl
        rw [e1, e2, e3] at ha; omega
    exact M5 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hP : Pre C M 0 0 0 := {
    vt := hF nVT (by decide)
    ft := hF nFT (by decide)
    ev := hF nEV (by decide)
    tabs := fun t ht => by
      refine ⟨?_, fun h => nomatch h⟩
      have hG := allTabs_group hC
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact h1.imp fun _ hf => hf.frame (hG.lay _ ht) (old _ (.inl rfl))
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact h2.imp fun _ hf => hf.frame (hG.lay _ ht) (old _ (.inr rfl))
      · exact ⟨_, hF _ (reg_mem t ht')⟩
    vn0 := by rw [M3]; decide
    vn1 := by rw [M3]; decide
    first := fun _ => hc0.frame fun a ha => by unfold isCache at ha; exact M5 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) }
  have hK : Big.Kept C off len hs keep B lim M := hb.frame hC fun a ha => by
    have := Big.bigOwn_range ha
    exact M5 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine T64.seq_call ((Big.region_reset_big (s := St.dec ⟨M, c, f⟩) hC hB hP hK (hf.same hsf) (hst.same hsf) hX).imp ?_
    fun _ _ _ x => x)
  rintro _ ⟨m', c', f'⟩ ⟨r1, r2, r3, r4⟩
  have r2 : Post C M m' := r2
  have r3 : Big.Kept C off len hs keep B lim m' := r3
  have r4 : ∀ a, ¬ RegOwn a → ¬ Big.BigOwn a → m' a = M a := r4
  -- what the region reset leaves alone
  have nr : ∀ a : W, RegOwn a → isCtr a ∨ a.toNat = 68719477936 ∨ isRow a ∨ isCache a ∨
      (68719481216 ≤ a.toNat ∧ a.toNat < 68719481408) ∨ (181732900864 ≤ a.toNat ∧ a.toNat < 188175351808) ∨
      T64.OwnL allTabs a ∨ a.toNat = 68719479296 := fun a ha => by
    have hw := own4_lt (a := a)
    rcases ha with (q | q | q | q | q | q | q | q) | q
    · exact .inl q
    · exact .inr (.inl (congrArg BitVec.toNat q))
    · exact .inr (.inr (.inl q))
    · exact .inr (.inr (.inr (.inl q)))
    · have := hw.1 q; omega
    · have := hw.2.1 q; omega
    · have := hw.2.2 q; omega
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (congrArg BitVec.toNat q)))))))
  have k4 : ∀ a : W, (68719479328 ≤ a.toNat ∧ a.toNat < 68719479360) ∨ a.toNat = 68719477808 ∨ a.toNat = 68719476832 ∨
      (68719481408 ≤ a.toNat ∧ a.toNat < 68719481472) ∨ (188175351808 ≤ a.toNat ∧ a.toNat < 196765286400) ∨
      (224145702912 ≤ a.toNat ∧ a.toNat < 273804165120) → m' a = M a := fun a ha => by
    refine r4 a (fun q => ?_) fun q => ?_
    · rcases nr a q with q | q | q | q | q | q | q | q
      · unfold isCtr at q; omega
      · omega
      · unfold isRow at q; omega
      · unfold isCache at q; omega
      · omega
      · omega
      · have := allTabs_own q; omega
      · omega
    · have := Big.bigOwn_range q; omega
  have eT : TABP.toNat = 68719476832 := rfl
  have hO : T64.Kept0 C [tLINST, tLSINST] s.mem M := fun t ht f hf => .inl (hf.frame ((allTabs_group hC).lay t (by rcases (by simpa using ht : t = tLINST ∨ t = tLSINST) with rfl | rfl <;> decide)) (old t (by simpa using ht)))
  refine wp_pure ⟨hsf.trans r1, ⟨{ r2 with old := hO.trans r2.old, ctr := { r2.ctr with epoch := ?_, epoch_lt := ?_ } }, ?_, (k4 _ (by decide)).trans ((M4 _ (by decide) (by decide) (by decide)).trans hbs), ?_, ⟨?_, ?_⟩⟩, r3,
    fun a ha => ?_⟩
  · exact r2.ctr.epoch.trans (congrArg (· + 4294967296)
      (M5 EP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  · have := r2.ctr.epoch_lt
    rwa [M5 EP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at this
  · have hT : Fresh' C m' nTYT := (hF nTYT (by decide)).frame hC (by decide) fun a ha => by
      have e1 : nTYT.d.toNat = 68719481408 := rfl
      have e2 : nTYT.p.toNat = 188175351808 := rfl
      have e3 : 2 * 2 ^ (nTYT.cap + nTYT.sh) = 8589934592 := rfl
      rw [e1, e2, e3] at ha
      exact k4 a (by omega)
    exact hT
  · exact (k4 _ (by decide)).trans M2
  · have : m' TABP = m TABP := (k4 _ (by decide)).trans (M4 _ (by decide) (by decide) (by decide))
    show tabP m' = _
    unfold tabP; rw [this]; exact hvg.ptr
  · intro a a1 a2 a3
    have e : (224145702912 : W).toNat = 224145702912 := rfl
    rw [e] at a2
    exact ((k4 a (by omega)).trans (M4 a (by omega) (by omega) (by omega))).trans (hvg.zero a a1 (by omega) a3)
  · simp only [InitOwn, not_or] at ha
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
    refine (r4 a a6 a7).trans (M5 a (by omega) a3 (fun q => a6 (.inl (.inl (by unfold isCtr; omega)))) (fun q => a1 ?_) a4 a5)
    exact BitVec.eq_of_toNat_eq (q.trans eT.symm)

end ConPanqueque.Lift.Start

#print axioms ConPanqueque.Lift.Start.nm_init_wp
