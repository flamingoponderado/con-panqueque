import ConPanqueque.T.Big.Pow
import ConPanqueque.T.Big.CopyHash
import ConPanqueque.V.LitStrong
import ConPanqueque.V.VTFrame
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.Hash
open ConRon.Arena

/-!
# Writing a literal's key straight into its table's key heap

A literal's key words are built in place, at the top of the key heap of the tier the intern will insert into
(`litHash`, `T/Big/LitHash.lean`); a miss then keeps them where they are (`insCopyK`, `V/Ins.lean`). A table's
representation reads its key heap only below the top, so stores at or above the top leave every store
represented (`sr_storeLitFree`). The words written stay known as memory facts of the invariant (`Inv`'s list):
stores into the free key heap and heap stores keep the facts at other addresses (`step_storeFreeI`,
`step_heapStoreOI`), the counted loop and the call carry a varying fact list (`specR_forIM`, `specR_callNIHM`).
-/

namespace ConPanqueque.VKeyIn

open ConPanqueque.T ConPanqueque.ConsModel

section
variable {σ : Type}

/-- A table's representation depends only on its cells below the key heap's top. -/
theorem vt_frameBelow {α : Type} {t u : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat}
    (h : VT t enc rows ders slots g hu kh) (hd : u.memaddrs = t.memaddrs)
    (hm : ∀ c, inR g c → c.toNat < g.KH.toNat + 8 * hu → u.memory c = t.memory c) : VT u enc rows ders slots g hu kh := by
  have lC := h.layC; have lS := h.layS; have lR := h.layR; have lD := h.layD; have lK := h.layK
  have hule := h.hu_le; have hle := h.le
  have tS : ∀ j, j < g.n → (g.S + BitVec.ofNat 64 (8 * j)).toNat = g.S.toNat + 8 * j := fun j hj => tn _ _ (by omega)
  have tR : ∀ i, i < g.cap → (g.R + BitVec.ofNat 64 (16 * i)).toNat = g.R.toNat + 16 * i := fun i hi => tn _ _ (by omega)
  have tR8 : ∀ i, i < g.cap → (g.R + BitVec.ofNat 64 (16 * i) + 8).toNat = g.R.toNat + 16 * i + 8 := fun i hi => by
    rw [tn8 _ (by rw [tR i hi]; omega), tR i hi]
  have tD : ∀ i, i < g.cap → (g.D + BitVec.ofNat 64 (16 * i)).toNat = g.D.toNat + 16 * i := fun i hi => tn _ _ (by omega)
  have tD8 : ∀ i, i < g.cap → (g.D + BitVec.ofNat 64 (16 * i) + 8).toNat = g.D.toNat + 16 * i + 8 := fun i hi => by
    rw [tn8 _ (by rw [tD i hi]; omega), tD i hi]
  have tC8 : (g.C + 8).toNat = g.C.toNat + 8 := tn8 _ (by omega)
  refine vt_frameLive h hd (fun j hj => hm _ ⟨by rw [tS j hj]; omega, by rw [tS j hj]; omega⟩ (by rw [tS j hj]; omega))
    (fun i hi => ⟨hm _ ⟨by rw [tR i (by omega)]; omega, by rw [tR i (by omega)]; omega⟩ (by rw [tR i (by omega)]; omega),
      hm _ ⟨by rw [tR8 i (by omega)]; omega, by rw [tR8 i (by omega)]; omega⟩ (by rw [tR8 i (by omega)]; omega)⟩)
    (fun i hi => ⟨hm _ ⟨by rw [tD i (by omega)]; omega, by rw [tD i (by omega)]; omega⟩ (by rw [tD i (by omega)]; omega),
      hm _ ⟨by rw [tD8 i (by omega)]; omega, by rw [tD8 i (by omega)]; omega⟩ (by rw [tD8 i (by omega)]; omega)⟩)
    (fun c h1 h2 => hm c ⟨by omega, by omega⟩ h2) (hm _ ⟨by omega, by omega⟩ (by omega))
    (hm _ ⟨by rw [tC8]; omega, by rw [tC8]; omega⟩ (by rw [tC8]; omega))

theorem tierRepV_frameBelow {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t u : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (h : TierRepV t enc dW g tb rows ders slots hu mkI kh)
    (hm : ∀ c, inR g c → c.toNat < g.KH.toNat + 8 * hu → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) :
    TierRepV u enc dW g tb rows ders slots hu mkI kh := by
  obtain ⟨b', hb0, hbb, hT, hi, hC1, hC2⟩ := h.live
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lS : g.S.toNat + 8 * g.n ≤ g.R.toNat := h.geo.2.2.2.2
  have lC24 : g.C.toNat + 24 ≤ g.S.toNat := h.geo.2.2.2.1
  have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
  exact ⟨⟨b', hb0, hbb, vt_frameBelow hT hd hm, hi, by rw [hd]; exact hC1,
    by rw [hm _ ⟨by rw [e16]; omega, by rw [e16]; omega⟩ (by rw [e16]; omega)]; exact hC2⟩, h.geo,
    fun j hj => by rw [hd]; exact h.sroom j hj, h.rel, h.der⟩

/-- A table at a state agreeing below its heap top (the word at `C + 8`) and on its descriptor. -/
theorem tabAt_frameTop {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)} {kh : α → BitVec 64}
    {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI kh)
    (hdesc : ∀ m, m < 8 → u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
      t.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (K : BitVec 64) (hK : t.memory ((L.geo k tier).C + 8) = .word K)
    (hm : ∀ c, inR (L.geo k tier) c → c.toNat < K.toNat → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) :
    TabAt u L k tier enc dW tb mkI kh := by
  obtain ⟨hD, hc, rows, ders, slots, hu, hR⟩ := h
  obtain ⟨b', hL⟩ := hR.live
  have hT := hL.2.2.1
  have e := hT.top.2
  rw [hK] at e
  have hK' : K = (L.geo k tier).KH + BitVec.ofNat 64 (8 * hu) := by injection e
  have lK : (L.geo k tier).KH.toNat + 8 * (L.geo k tier).kcap < 2 ^ 64 := hT.layK
  have hule : hu ≤ (L.geo k tier).kcap := hT.hu_le
  have eK : K.toNat = (L.geo k tier).KH.toNat + 8 * hu := by rw [hK', tn _ _ (by omega)]
  exact ⟨fun m hm' => by rw [hd, hdesc m hm']; exact hD m hm', hc, rows, ders, slots, hu,
    tierRepV_frameBelow hR (fun c h1 h2 => hm c h1 (by rw [eK]; exact h2)) hd⟩

/-- The tiers apart from the literal tier `tier` agree; that tier agrees below its heap top. -/
theorem srep_frameLit {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {FLn FLl FLs FLe : BitVec 64} {st : EStore}
    (h : SRep t L FLn FLl FLs FLe st)
    (hfl : u.memory FLn = t.memory FLn ∧ u.memory FLl = t.memory FLl ∧ u.memory FLs = t.memory FLs ∧
      u.memory FLe = t.memory FLe)
    (hd : u.memaddrs = t.memaddrs) (tier : Nat) (htier : tier < 2)
    (hag : ∀ k tier', k < 19 → tier' < 2 → (k ≠ 17 ∨ tier' ≠ tier) → Agree L FLe t u k tier')
    (hdesc : ∀ m, m < 8 → u.memory (descAddr L 17 tier + BitVec.ofNat 64 (8 * m)) =
      t.memory (descAddr L 17 tier + BitVec.ofNat 64 (8 * m)))
    (K : BitVec 64) (hK : t.memory ((L.geo 17 tier).C + 8) = .word K)
    (hm : ∀ c, inR (L.geo 17 tier) c → c.toNat < K.toNat → u.memory c = t.memory c) :
    SRep u L FLn FLl FLs FLe st := by
  have A : ∀ k tier', k < 19 → tier' < 2 → (k ≠ 17 ∨ tier' ≠ tier) → ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α]
      [DecidableEq α] {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ}
      {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t L k tier' enc dW tb mkI kh → TabAt u L k tier' enc dW tb mkI kh :=
    fun k tier' h2 h3 h4 _ _ _ _ _ _ _ _ _ _ _ _ hT => tabAt_frame hT (hag k tier' h2 h3 h4).1 (hag k tier' h2 h3 h4).2 hd
  have L17 : ∀ tier', tier' < 2 → ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α]
      [DecidableEq α] {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ}
      {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t L 17 tier' enc dW tb mkI kh → TabAt u L 17 tier' enc dW tb mkI kh := by
    intro tier' ht' _ _ _ _ _ _ _ _ _ _ _ _ hT
    by_cases e : tier' = tier
    · subst e; exact tabAt_frameTop hT hdesc K hK hm hd
    · exact A 17 tier' (by decide) ht' (Or.inr e) hT
  have hE : ERep u L FLe { st with pers := { st.pers with lits := st.pers.lits }, scr := { st.scr with lits := st.scr.lits } } :=
    erep_lits h.e st.pers.lits st.scr.lits (L17 0 (by decide) h.e.p8) (L17 1 (by decide) h.e.s8) hfl.2.2.2 hd
      (fun k tier' _ h2 h3 h4 => hag k tier' h2 h3 (Or.inl h4))
  refine ⟨hE, ?_, ?_, ?_⟩
  · exact ⟨⟨by rw [hd]; exact h.ls.fl.1, by rw [hfl.2.2.1]; exact h.ls.fl.2⟩,
      A 8 0 (by decide) (by decide) (Or.inl (by decide)) h.ls.pl, A 8 1 (by decide) (by decide) (Or.inl (by decide)) h.ls.sl⟩
  · exact ⟨⟨by rw [hd]; exact h.l.fl.1, by rw [hfl.2.1]; exact h.l.fl.2⟩,
      A 3 0 (by decide) (by decide) (Or.inl (by decide)) h.l.pz, A 4 0 (by decide) (by decide) (Or.inl (by decide)) h.l.ps,
      A 5 0 (by decide) (by decide) (Or.inl (by decide)) h.l.pm, A 6 0 (by decide) (by decide) (Or.inl (by decide)) h.l.pi,
      A 7 0 (by decide) (by decide) (Or.inl (by decide)) h.l.pp, A 3 1 (by decide) (by decide) (Or.inl (by decide)) h.l.sz,
      A 4 1 (by decide) (by decide) (Or.inl (by decide)) h.l.ss, A 5 1 (by decide) (by decide) (Or.inl (by decide)) h.l.sm,
      A 6 1 (by decide) (by decide) (Or.inl (by decide)) h.l.si, A 7 1 (by decide) (by decide) (Or.inl (by decide)) h.l.sp⟩
  · exact ⟨⟨by rw [hd]; exact h.n.fl.1, by rw [hfl.1]; exact h.n.fl.2⟩,
      A 0 0 (by decide) (by decide) (Or.inl (by decide)) h.n.pa, A 1 0 (by decide) (by decide) (Or.inl (by decide)) h.n.ps,
      A 2 0 (by decide) (by decide) (Or.inl (by decide)) h.n.pn, A 0 1 (by decide) (by decide) (Or.inl (by decide)) h.n.sa,
      A 1 1 (by decide) (by decide) (Or.inl (by decide)) h.n.ss, A 2 1 (by decide) (by decide) (Or.inl (by decide)) h.n.sn⟩

/-- A store at or above a literal tier's heap top leaves the stores represented. -/
theorem sr_storeLitFree {C : Ctx} (hok : CtxOK C) {s : AState} {t : PState σ} (h : SR C s t) (tier : Nat)
    (htier : tier < 2) (K a : BitVec 64) (hK : t.memory ((C.L.geo 17 tier).C + 8) = .word K)
    (ha : inR (C.L.geo 17 tier) a) (hka : K.toNat ≤ a.toNat) (w : BitVec 64) :
    SR C s { t with memory := fun c => if c = a then .word w else t.memory c } := by
  have S := hok.sepLit
  have hne : ∀ c, c ≠ a → (fun c => if c = a then HolWordLab.word w else t.memory c) c = t.memory c :=
    fun c hc => by simp [hc]
  have hA : inAny C.L a := ⟨17, tier, by decide, htier, ha⟩
  have hnA : ∀ c, ¬ inAny C.L c → c ≠ a := fun c hc e => hc (e ▸ hA)
  have hfl : ∀ F, (F = C.FLn ∨ F = C.FLl ∨ F = C.FLs ∨ F = C.FLe) → F ≠ a := fun F hF e => by
    have := S.fls F hF
    rcases Nat.lt_or_ge tier 1 with h0 | h1
    · obtain rfl : tier = 0 := by omega
      exact this.1 (e ▸ ha)
    · obtain rfl : tier = 1 := by omega
      exact this.2.1 (e ▸ ha)
  have hin : ∀ c, inR (C.L.geo 17 tier) c → ¬ inR (C.L.geo 17 (1 - tier)) c := fun c hc => by
    rcases Nat.lt_or_ge tier 1 with h0 | h1
    · have : tier = 0 := by omega
      subst this; exact S.dis c hc
    · have : tier = 1 := by omega
      subst this; exact fun h2 => S.dis c h2 hc
  refine ⟨srep_frameLit h.rep ⟨hne _ (hfl _ (Or.inl rfl)), hne _ (hfl _ (Or.inr (Or.inl rfl))),
      hne _ (hfl _ (Or.inr (Or.inr (Or.inl rfl)))), hne _ (hfl _ (Or.inr (Or.inr (Or.inr rfl))))⟩ rfl tier htier
      (fun k tier' hk ht' hne' => ⟨fun m hm => hne _ (fun e => ?_), fun c hc => hne c (fun e => ?_)⟩)
      (fun m hm => hne _ (fun e => ?_)) K hK
      (fun c _ hc => hne c (fun e => by subst e; omega)),
    h.gdir, h.gfln, h.gfll, h.gfls, h.gfle, h.gkb, h.code, h.kbuf,
    fun mk => memoAtE_frame (h.memo mk) (fun c hc => hne c (hnA c (hok.memoOut (.e mk) c hc)))
      (fun k hk => hne _ (hnA _ (hok.mdescOut (.e mk) k hk))) rfl,
    fun mk => memoAtNE_frame (h.memoN mk) (fun c hc => hne c (hnA c (hok.memoOut (.n mk) c hc)))
      (fun k hk => hne _ (hnA _ (hok.mdescOut (.n mk) k hk))) rfl,
    fun mk => cacheAt_frame (h.cache mk) (fun c hc => hne c (hnA c (hok.memoOut (.c mk) c hc)))
      (fun k hk => hne _ (hnA _ (hok.mdescOut (.c mk) k hk))) rfl,
    modeAt_frame h.mode (fun b mk c hc => hne c (hnA c (hok.memoOut (.m b mk) c hc)))
      (fun b mk k hk => hne _ (hnA _ (hok.mdescOut (.m b mk) k hk))) rfl rfl,
    envAt_frame h.env (fun b c hc => hne c (hnA c (hok.memoOut (envR b) c hc)))
      (fun b k hk => hne _ (hnA _ (hok.mdescOut (envR b) k hk))) (fun i hi => hne _ (hnA _ (hok.envOut i hi))) rfl
      ⟨rfl, rfl⟩, h.pins,
    heapEx_frame h.heap (fun i hi => hne _ (hnA _ (hok.heapOut i hi))) rfl rfl, h.twf, h.envd, h.floor, h.cok⟩
  · -- a descriptor word of another table
    subst e
    rcases Nat.lt_or_ge tier 1 with h0 | h1
    · have : tier = 0 := by omega
      subst this; exact (S.dsc k tier' m hk ht' hm).1 ha
    · have : tier = 1 := by omega
      subst this; exact (S.dsc k tier' m hk ht' hm).2.1 ha
  · -- a cell of another table
    subst e
    rcases hne' with h17 | htr
    · have := S.oth k tier' c hk ht' h17 hc
      rcases Nat.lt_or_ge tier 1 with h0 | h1
      · have : tier = 0 := by omega
        subst this; exact (S.oth k tier' c hk ht' h17 hc).1 ha
      · have : tier = 1 := by omega
        subst this; exact (S.oth k tier' c hk ht' h17 hc).2 ha
    · -- the other literal tier
      by_cases hk17 : k = 17
      · subst hk17
        have : tier' = 1 - tier := by omega
        subst this; exact hin c ha hc
      · rcases Nat.lt_or_ge tier 1 with h0 | h1
        · have : tier = 0 := by omega
          subst this; exact (S.oth k tier' c hk ht' hk17 hc).1 ha
        · have : tier = 1 := by omega
          subst this; exact (S.oth k tier' c hk ht' hk17 hc).2 ha
  · -- the tier's own descriptor
    subst e
    rcases Nat.lt_or_ge tier 1 with h0 | h1
    · have : tier = 0 := by omega
      subst this; exact (S.dsc 17 0 m (by decide) (by decide) hm).1 ha
    · have : tier = 1 := by omega
      subst this; exact (S.dsc 17 1 m (by decide) (by decide) hm).2.1 ha

/-- A literal tier's key heap words are addressable. -/
theorem dom_litKey {C : Ctx} {s : AState} {t : PState σ} (h : SR C s t) (tier : Nat) (htier : tier < 2) (k : Nat)
    (hk : k < (C.L.geo 17 tier).kcap) : t.memaddrs ((C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * k)) := by
  have A : ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] {enc : α → List (BitVec 64)}
      {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t C.L 17 tier enc dW tb mkI kh →
      t.memaddrs ((C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * k)) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hT
    obtain ⟨_, _, rows, ders, slots, hu, hR⟩ := hT
    obtain ⟨b', hL⟩ := hR.live
    exact hL.2.2.1.hroom k hk
  match tier, htier with
  | 0, _ => exact A h.rep.e.p8
  | 1, _ => exact A h.rep.e.s8

/-- A literal tier's layout. -/
theorem lit_lay {C : Ctx} {s : AState} {t : PState σ} (h : SR C s t) (tier : Nat) (htier : tier < 2) :
    (C.L.geo 17 tier).KH.toNat + 8 * (C.L.geo 17 tier).kcap < 2 ^ 64 ∧
    (C.L.geo 17 tier).C.toNat + 16 ≤ (C.L.geo 17 tier).S.toNat ∧
    (C.L.geo 17 tier).S.toNat ≤ (C.L.geo 17 tier).R.toNat ∧
    (C.L.geo 17 tier).R.toNat ≤ (C.L.geo 17 tier).D.toNat ∧
    (C.L.geo 17 tier).D.toNat ≤ (C.L.geo 17 tier).KH.toNat := by
  have A : ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] {enc : α → List (BitVec 64)}
      {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t C.L 17 tier enc dW tb mkI kh →
      (C.L.geo 17 tier).KH.toNat + 8 * (C.L.geo 17 tier).kcap < 2 ^ 64 ∧
      (C.L.geo 17 tier).C.toNat + 16 ≤ (C.L.geo 17 tier).S.toNat ∧
      (C.L.geo 17 tier).S.toNat ≤ (C.L.geo 17 tier).R.toNat ∧
      (C.L.geo 17 tier).R.toNat ≤ (C.L.geo 17 tier).D.toNat ∧
      (C.L.geo 17 tier).D.toNat ≤ (C.L.geo 17 tier).KH.toNat := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hT
    obtain ⟨_, _, rows, ders, slots, hu, hR⟩ := hT
    obtain ⟨b', hL⟩ := hR.live
    have hT := hL.2.2.1
    have a1 : (C.L.geo 17 tier).KH.toNat + 8 * (C.L.geo 17 tier).kcap < 2 ^ 64 := hT.layK
    have a2 : (C.L.geo 17 tier).C.toNat + 16 ≤ (C.L.geo 17 tier).S.toNat := hT.layC
    have a3 : (C.L.geo 17 tier).S.toNat + 8 * 2 ^ b' ≤ (C.L.geo 17 tier).R.toNat := hT.layS
    have a4 : (C.L.geo 17 tier).R.toNat + 16 * (C.L.geo 17 tier).cap ≤ (C.L.geo 17 tier).D.toNat := hT.layR
    have a5 : (C.L.geo 17 tier).D.toNat + 16 * (C.L.geo 17 tier).cap ≤ (C.L.geo 17 tier).KH.toNat := hT.layD
    exact ⟨a1, a2, by omega, by omega, by omega⟩
  match tier, htier with
  | 0, _ => exact A h.rep.e.p8
  | 1, _ => exact A h.rep.e.s8

/-- A store into a literal tier's free key heap: the stores stay represented; the fact list gains the word and
keeps the facts at other addresses. -/
theorem step_storeFreeI {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M M' : Mem} {D : List MlS}
    (tier : Nat) (htier : tier < 2) (K : BitVec 64) (hKm : ((C.L.geo 17 tier).C + 8, K) ∈ M)
    (ea ev : ExpHOL 64) (a w : BitVec 64) (hea : sev Γ ea = some a) (hev : sev Γ ev = some w)
    (k : Nat) (hk : k < (C.L.geo 17 tier).kcap) (hak : a = (C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * k))
    (hka : K.toNat ≤ a.toNat)
    (hM' : ∀ b v, (b, v) ∈ M' → (b = a ∧ v = w) ∨ ((b, v) ∈ M ∧ b ≠ a)) :
    Step (Inv (σ := σ) C s Γ M D) (.store ea ev) (Inv C s Γ M' D) := by
  intro t ht
  have hdom : t.memaddrs a := by rw [hak]; exact dom_litKey ht.sr tier htier k hk
  obtain ⟨l1, l2, l3, l4, l5⟩ := lit_lay ht.sr tier htier
  have lK : ((C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * k)).toNat = (C.L.geo 17 tier).KH.toNat + 8 * k :=
    tn _ _ (by omega)
  have ha : inR (C.L.geo 17 tier) a := by rw [hak]; exact ⟨by rw [lK]; omega, by rw [lK]; omega⟩
  rw [store_word t ea ev a w (inv_ev ht hea) (inv_ev ht hev) hdom]
  refine Or.inr ⟨rfl, sr_storeLitFree hok ht.sr tier htier K a (ht.mem _ _ hKm).2 ha hka w, fun y v hy => ht.env y v hy,
    fun b v hb => ?_, ht.decl⟩
  rcases hM' b v hb with ⟨rfl, rfl⟩ | ⟨hm, hne⟩
  · exact ⟨hdom, by simp⟩
  · exact ⟨(ht.mem b v hm).1, by simp only [if_neg hne]; exact (ht.mem b v hm).2⟩

/-- A heap store keeps the memory facts inside the stores (the heap lies apart from them). -/
theorem step_heapStoreOI {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (ea ev : ExpHOL 64) (j : Nat) (hj : j < C.H.length) (w : BitVec 64) (hea : sev Γ ea = some (cellA C j))
    (hev : sev Γ ev = some w) (hM : ∀ a v, (a, v) ∈ M → inAny C.L a) :
    Step (Inv (σ := σ) C s Γ M D) (.store ea ev) (Inv (ctxH C (C.H.set j w)) s Γ M D) := by
  intro t ht
  obtain ⟨H', hp, ha⟩ := ht.sr.heap
  have hl := hp.length_le
  have hjN : j < C.HN := by have := ha.len; omega
  rw [store_word t ea ev _ w (inv_ev ht hea) (inv_ev ht hev) (heap_cell ht.sr j hj).1]
  refine Or.inr ⟨rfl, sr_heapStore hok ht.sr j hj w, fun y v hy => ht.env y v hy, fun a v ha' => ?_, ht.decl⟩
  have hne : a ≠ cellA C j := fun e => hok.heapOut j hjN (by have := hM a v ha'; rw [e] at this; exact this)
  refine ⟨(ht.mem a v ha').1, ?_⟩
  show (if a = cellA C j then _ else _) = _
  rw [if_neg hne]; exact (ht.mem a v ha').2

theorem specR_heapStoreOI {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (ea ev : ExpHOL 64) (j : Nat)
    (hj : j < C.H.length) (w : BitVec 64) (hea : sev Γ ea = some (cellA C j)) (hev : sev Γ ev = some w)
    (hM : ∀ a v, (a, v) ∈ M → inAny C.L a)
    (h : SpecR (Inv (ctxH C (C.H.set j w)) s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.store ea ev) rest) s m R :=
  specR_step (step_heapStoreOI hok ea ev j hj w hea hev hM) h

theorem step_skipK {P Q : PState σ → Prop} (h : ∀ t, P t → Q t) : Step P .skip Q := by
  intro t ht
  right
  have e : evaluateHOLFiniteState t .skip = (none, t) := by rw [evaluateHOLFiniteState_eq_evaluate_def]
  rw [e]; exact ⟨rfl, h t ht⟩

/-- Dropping memory facts. -/
theorem specR_memWeak {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M M' : Mem} {D : List MlS} {c : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (hM : ∀ a v, (a, v) ∈ M' → (a, v) ∈ M)
    (h : SpecR (Inv C s Γ M' D) c s m R) : SpecR (Inv C s Γ M D) c s m R :=
  fun t ht => h t ⟨ht.sr, ht.env, fun a v ha => ht.mem a v (hM a v ha), ht.decl⟩

/-- `if e then hang; rest`. -/
theorem specR_hangIfI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (e : ExpHOL 64) (v : BitVec 64) (hev : sev Γ e = some v)
    (h : v = 0 → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.ite e hang .skip) rest) s m R := by
  intro t ht
  by_cases hv : v ≠ 0
  · exact Or.inl (seq_stop _ _ _ (by rw [ite_word t _ _ _ v (inv_ev ht hev), if_pos hv]; exact hang_stop t))
  · rw [seq_normal _ (by rw [ite_word t _ _ _ v (inv_ev ht hev), if_neg hv]; exact skip_evalV t)]
    exact h (by simpa using hv) t ht

/-- A counted loop whose memory facts vary with the count. -/
theorem specR_forIM {α : Type} {s : AState} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    {D : List MlS} (M : Nat → Mem) (c : ExpHOL 64) (body rest : ProgHOL 64) (n : Nat) (K : Nat → Ctx) (G : Nat → Env)
    (hc : ∀ i, i ≤ n → ∃ w, sev (G i) c = some w ∧ (w ≠ 0 ↔ i < n))
    (hb : ∀ i, i < n → Step (Inv (σ := σ) (K i) s (G i) (M i) D) body (Inv (K (i + 1)) s (G (i + 1)) (M (i + 1)) D))
    (hr : SpecR (Inv (K n) s (G n) (M n) D) rest s m R) :
    SpecR (Inv (K 0) s (G 0) (M 0) D) (.seq (.while c body) rest) s m R := by
  refine specR_seq (fun t ht => ?_) hr
  have W := while_stop (σ := σ) c body (fun u => ∃ i, i ≤ n ∧ Inv (K i) s (G i) (M i) D u)
    (Inv (K n) s (G n) (M n) D)
    (by
      intro u hu
      obtain ⟨i, hi, hu⟩ := hu
      obtain ⟨w, hw, hiff⟩ := hc i hi
      refine ⟨w, ?_, fun h0 => ?_, fun hn _ => ?_⟩
      · simp only [evalHOLFinite]; exact inv_ev hu hw
      · have : i = n := by
          rcases Nat.lt_or_ge i n with hlt | hge
          · exact absurd h0 (hiff.mpr hlt)
          · omega
        subst this; exact hu
      · have hlt := hiff.mp hn
        rcases hb i hlt _ (inv_decClock hu) with hs | ⟨hn', hq⟩
        · exact Or.inl hs
        · exact Or.inr ⟨hn', i + 1, by omega, hq⟩)
    t ⟨0, Nat.zero_le _, ht⟩
  exact W

/-- The key words written so far, newest first: word `j < i` at `B + 8·(k0 + j)`. -/
def keyF (B : BitVec 64) (k0 : Nat) (ws : List (BitVec 64)) : Nat → Mem
  | 0 => []
  | i + 1 => (B + BitVec.ofNat 64 (8 * (k0 + i)), ws.getD i 0) :: keyF B k0 ws i

theorem keyF_mem (B : BitVec 64) (k0 : Nat) (ws : List (BitVec 64)) (i j : Nat) (hj : j < i) :
    (B + BitVec.ofNat 64 (8 * (k0 + j)), ws.getD j 0) ∈ keyF B k0 ws i := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [keyF, List.mem_cons]
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inr (ih h)
    · have : j = i := by omega
      subst this; exact Or.inl rfl

theorem keyF_addr (B : BitVec 64) (k0 : Nat) (ws : List (BitVec 64)) (i : Nat) :
    ∀ b v, (b, v) ∈ keyF B k0 ws i → ∃ j, j < i ∧ b = B + BitVec.ofNat 64 (8 * (k0 + j)) := by
  induction i with
  | zero => intro b v h; simp [keyF] at h
  | succ i ih =>
    intro b v h
    simp only [keyF, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact ⟨i, by omega, rfl⟩
    · obtain ⟨j, hj, e⟩ := ih b v h; exact ⟨j, by omega, e⟩

theorem add8_succ (X : BitVec 64) (k : Nat) : X + BitVec.ofNat 64 (8 * k) + 8 = X + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]; congr 1

/-- The fused copy into a literal tier's free key heap: source words `us` at cells `os …`, destination
`KH + 8·(k0 + i)`; the words written become memory facts. -/
theorem specR_copyHashKI {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (tier : Nat) (htier : tier < 2) (K : BitVec 64) (M0 : Mem) (hKm : ((C.L.geo 17 tier).C + 8, K) ∈ M0)
    (us : List UInt64) (os k0 : Nat)
    (hD : lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D ∧ lNh ∈ D ∧ lFw ∈ D) (hDm : MixK.lCzm ∈ D)
    (hsrc : ∀ j (hj : j < us.length), C.H[os + j]? = some us[j].toBitVec)
    (hk0 : k0 + us.length ≤ (C.L.geo 17 tier).kcap)
    (hlay : (C.L.geo 17 tier).KH.toNat + 8 * (C.L.geo 17 tier).kcap < 2 ^ 64)
    (hKk : K.toNat ≤ (C.L.geo 17 tier).KH.toNat + 8 * k0)
    (hM0 : ∀ b v, (b, v) ∈ M0 → ∀ i, i < us.length → b ≠ (C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * (k0 + i)))
    (hn : us.length < 2 ^ 63)
    (hCn : Γ.get lCn = some (BitVec.ofNat 64 us.length)) (hz : Γ.get lCz = none) (hzm : Γ.get MixK.lCzm = none)
    (hr : SpecR (Inv C s ((lCi, BitVec.ofNat 64 us.length) ::
      (lDst, (C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * (k0 + us.length))) :: (lSrc, cellA C (os + us.length)) ::
      (lFw, 0) :: (lNh, (foldW us).toBitVec) :: Γ)
      (keyF (C.L.geo 17 tier).KH k0 (us.map UInt64.toBitVec) us.length ++ M0) D) rest s m R) :
    SpecR (Inv C s ((lCi, BitVec.ofNat 64 0) :: (lDst, (C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * (k0 + 0))) ::
      (lSrc, cellA C (os + 0)) :: (lFw, 0) :: (lNh, 0) :: Γ) M0 D) (.seq copyHashLoop rest) s m R := by
  let KH := (C.L.geo 17 tier).KH
  let ws := us.map UInt64.toBitVec
  have hwl : ws.length = us.length := List.length_map _
  let G : Nat → Env := fun i => (lCi, BitVec.ofNat 64 i) :: (lDst, KH + BitVec.ofNat 64 (8 * (k0 + i))) ::
    (lSrc, cellA C (os + i)) :: (lFw, 0) :: (lNh, (foldW (us.take i)).toBitVec) :: Γ
  let MM : Nat → Mem := fun i => keyF KH k0 ws i ++ M0
  have hG0 : G 0 = (lCi, BitVec.ofNat 64 0) :: (lDst, KH + BitVec.ofNat 64 (8 * (k0 + 0))) :: (lSrc, cellA C (os + 0)) ::
      (lFw, 0) :: (lNh, 0) :: Γ := by
    simp only [G, List.take_zero]; rfl
  have hGn : G us.length = (lCi, BitVec.ofNat 64 us.length) :: (lDst, KH + BitVec.ofNat 64 (8 * (k0 + us.length))) ::
      (lSrc, cellA C (os + us.length)) :: (lFw, 0) :: (lNh, (foldW us).toBitVec) :: Γ := by
    simp only [G, ← hwl, List.take_length]; rw [hwl, List.take_length]
  have hM00 : MM 0 = M0 := rfl
  rw [← hG0, ← hM00]
  rw [← hGn] at hr
  have hKHn : KH.toNat = (C.L.geo 17 tier).KH.toNat := rfl
  have tK : ∀ j, j ≤ us.length → (KH + BitVec.ofNat 64 (8 * (k0 + j))).toNat = KH.toNat + 8 * (k0 + j) :=
    fun j hj => tn _ _ (by omega)
  refine specR_forIM (σ := σ) (D := D) MM _ _ rest us.length (fun _ => C) G
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 us.length)
      then 1 else 0, by simp +decide [G, sev, vv, Env.get, hCn], ?_⟩) (fun i hi => ?_) hr
  · have e : (BitVec.ofNat 64 i < BitVec.ofNat 64 us.length) ↔ i < us.length := by
      rw [BitVec.lt_def]; simp; omega
    by_cases h : i < us.length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h, h]
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 us.length := fun x => h (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h]
  -- one iteration
  have hiw : i < ws.length := by rw [hwl]; exact hi
  have hwi : ws[i] = us[i].toBitVec := by simp [ws]
  have hsi : os + i < C.H.length := (List.getElem?_eq_some_iff.mp (hsrc i hi)).1
  have hvi : C.H[os + i]'hsi = us[i].toBitVec := by
    have := hsrc i hi
    rw [List.getElem?_eq_getElem hsi] at this; exact Option.some.inj this
  refine step_seq (step_heapLoadI (C := C) lCz (vv lSrc) (os + i) hsi hD.2.2.2.1
    (by simp +decide [G, cellA, ctxH, sev, vv, Env.get])) ?_
  rw [hvi]
  refine step_seq (step_storeFreeI hok tier htier K (M' := MM (i + 1)) (List.mem_append_right _ hKm) (vv lDst) (vv lCz)
    (KH + BitVec.ofNat 64 (8 * (k0 + i))) us[i].toBitVec
    (by simp +decide [G, sev, vv, Env.get]) (by simp [sev, vv, Env.get]) (k0 + i) (by omega) rfl
    (by rw [tK i (by omega)]; omega) (fun b v hb => ?_)) ?_
  · simp only [MM, keyF, List.cons_append, List.mem_cons, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | hb
    · exact Or.inl ⟨rfl, by simp [ws, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]⟩
    · refine Or.inr ⟨hb, ?_⟩
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, hj, rfl⟩ := keyF_addr KH k0 ws i b v hb
        exact ne_of_toNat (by rw [tK j (by omega), tK i (by omega)]; omega)
      · exact hM0 b v hb i hi
  let Γ1 : Env := (lCz, us[i].toBitVec) :: G i
  have gnh : Γ1.get lNh = some (foldW (us.take i)).toBitVec := by simp +decide [Γ1, G, Env.get]
  have gcz : Γ1.get lCz = some us[i].toBitVec := by simp [Γ1, Env.get]
  have hnh : Step (Inv (σ := σ) C s Γ1 (MM (i + 1)) D)
      (.ite (vv lCi)
        (.seq (.assign .local MixK.lCzm (.panop .mul [vv lCz, M])) (.assign .local lNh (MixK.mixKExp (vv lNh) (vv MixK.lCzm))))
        (.assign .local lNh (vv lCz)))
      (Inv C s ((lNh, (foldW (us.take (i + 1))).toBitVec) :: Γ1) (MM (i + 1)) D) := by
    refine step_ifCH (vv lCi) (BitVec.ofNat 64 i) (by simp +decide [Γ1, G, sev, vv, Env.get]) (fun hw => ?_) (fun hw => ?_)
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; exact absurd rfl hw
        · exact h0
      rw [foldW_take_succ us i hi1 hi]
      have gzm : Γ1.get MixK.lCzm = none := by simp +decide [Γ1, G, Env.get]; exact hzm
      refine step_mono (step_seq (step_assignI MixK.lCzm _ (us[i] * 0xc6a4a7935bd1e995).toBitVec hDm ?_)
        (step_mixKI lNh lNh MixK.lCzm (foldW (us.take i)) us[i] hD.2.2.2.2.1 ?_ ?_)) (fun _ h => h)
        (fun t ht => inv_envMono ht (fun z v hz => ?_))
      · simp [sev, vv, gcz, M]
      · simp only [Env.get_cons, show lNh ≠ MixK.lCzm by decide, ite_false]; exact gnh
      · simp [Env.get_cons]
      · simp only [Env.get_cons] at hz ⊢
        by_cases e1 : z = lNh
        · simp only [e1, ite_true] at hz ⊢; exact hz
        by_cases e2 : z = MixK.lCzm
        · subst e2; simp only [e1, ite_false] at hz; rw [gzm] at hz; exact absurd hz (by simp)
        simp only [e1, e2, ite_false] at hz ⊢; exact hz
    · have hi0 : i = 0 := by
        have := congrArg BitVec.toNat hw; simp at this; omega
      subst hi0
      rw [foldW_take_one us hi]
      exact step_assignI lNh _ _ hD.2.2.2.2.1 (by simp [sev, vv, gcz])
  refine step_seq hnh ?_
  refine step_seq (step_assignI lSrc _ (cellA C (os + i + 1)) hD.1
    (by simp +decide [Γ1, G, sev, vv, Env.get]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI lDst _ (KH + BitVec.ofNat 64 (8 * (k0 + i + 1))) hD.2.1
    (by simp +decide [Γ1, G, sev, vv, Env.get]; exact add8_succ KH _)) ?_
  refine step_mono (step_assignI lCi _ (BitVec.ofNat 64 (i + 1)) hD.2.2.1
    (by simp +decide [Γ1, G, sev, vv, Env.get]; exact word_add1_eq i)) (fun _ h => h) (fun t ht => ?_)
  refine inv_envMono ht (fun x v hx => ?_)
  simp only [G, Γ1, Env.get_cons] at hx ⊢
  by_cases h1 : x = lCi
  · simp_all
  by_cases h2 : x = lDst
  · subst h2; simp_all [show lDst ≠ lCi by decide, Nat.add_assoc]
  by_cases h3 : x = lSrc
  · subst h3; simp_all [show lSrc ≠ lCi by decide, show lSrc ≠ lDst by decide, Nat.add_assoc]
  by_cases h4 : x = lFw
  · subst h4; simp_all [show lFw ≠ lCi by decide, show lFw ≠ lDst by decide, show lFw ≠ lSrc by decide,
      show lFw ≠ lNh by decide, show lFw ≠ lCz by decide]
  by_cases h5 : x = lNh
  · subst h5; simp_all [show lNh ≠ lCi by decide, show lNh ≠ lDst by decide, show lNh ≠ lSrc by decide,
      show lNh ≠ lFw by decide]
  by_cases h6 : x = lCz
  · subst h6; simp_all [show lCz ≠ lCi by decide, show lCz ≠ lDst by decide, show lCz ≠ lSrc by decide,
      show lCz ≠ lFw by decide, show lCz ≠ lNh by decide]
  simp_all

/-- `specR_callNIH` whose callee also leaves memory facts `Mx`, carried into the continuation. -/
theorem specR_callNIHM {α β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {k : α → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (Rf : α → BitVec 64 → AState → PState σ → Prop) (Qx : α → BitVec 64 → AState → List (BitVec 64) → Mem → Prop)
    (hRf : ∀ a w s' st, Rf a w s' st → ∃ H' Mx, C.H <+: H' ∧ Qx a w s' H' Mx ∧ SR (ctxH C H') s' st ∧
      ∀ b v, (b, v) ∈ Mx → st.memaddrs b ∧ st.memory b = .word v)
    (hB : ∀ u : PState σ, SR C s u → (∀ a v, (a, v) ∈ M → u.memaddrs a ∧ u.memory a = .word v) →
      (∀ i (hi : i < ps.length), u.locals.lookup ps[i] = some (.val (.word (vs[i]'(by omega))))) →
      SpecR (· = u) B s m Rf)
    (hk : ∀ a w s' H' Mx, C.H <+: H' → Qx a w s' H' Mx →
      SpecR (Inv (ctxH C H') s' ((x, w) :: Γ) Mx D) rest s' (k a) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (m >>= k) R := by
  intro t ht
  obtain ⟨cal, hlk, hcal⟩ := lookupCodeN t f ps B vs hnd hl (by rw [ht.sr.code]; exact hC)
  have hc := spec_callN (P := (· = t)) (s := s) (m := m)
    (Q := fun a s' t' => ∃ w H' Mx, C.H <+: H' ∧ Qx a w s' H' Mx ∧ Inv (ctxH C H') s' ((x, w) :: Γ) Mx D t')
    x f es B (fun _ => vs.map fun v => .val (.word v)) (fun _ => cal)
    (fun u hu => by subst hu; exact evalList_words u es vs (evAll_imp (fun e v h => inv_ev ht h) es vs hes))
    (fun u hu => by subst hu; exact hlk) (fun u hu => by rw [hu]; exact ht.decl x hx) (fun _ => Rf)
    (fun u hu => by
      subst hu
      exact hB _ (sr_of_eq ht.sr rfl rfl rfl rfl) (fun a v ha => ht.mem a v ha) hcal)
    (fun u hu a w s' st hr => by
      subst hu
      obtain ⟨H', Mx, hp, hq, hs, hmx⟩ := hRf a w s' st hr
      refine ⟨w, H', Mx, hp, hq, ⟨sr_of_eq hs rfl rfl rfl rfl, fun y v hy => ?_, fun b v hb => hmx b v hb,
        fun y hy => ?_⟩⟩
      · simp only [setKvarHOLFinite, Env.get] at hy ⊢
        split at hy
        · rename_i e; subst e; simp at hy; subst hy; exact lookup_setVar_same _ _ _
        · rename_i e; rw [lookup_setVar_other _ _ e]; exact ht.env y v hy
      · simp only [setKvarHOLFinite]
        by_cases e : y = x
        · subst e; exact ⟨w, lookup_setVar_same _ _ _⟩
        · rw [lookup_setVar_other _ _ e]; exact ht.decl y hy)
  exact specR_bind (Q1 := fun a s' t' => ∃ w H' Mx, C.H <+: H' ∧ Qx a w s' H' Mx ∧ Inv (ctxH C H') s' ((x, w) :: Γ) Mx D t')
    hc (fun a s' u ⟨w, H', Mx, hp, hq, hu⟩ => hk a w s' H' Mx hp hq u hu) t rfl

/-- A literal tier's heap top, and its descriptor. -/
theorem lit_top {C : Ctx} {s : AState} {t : PState σ} (h : SR C s t) (tier : Nat) (htier : tier < 2) :
    ∃ hu, t.memory ((C.L.geo 17 tier).C + 8) = .word ((C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * hu)) ∧
      hu ≤ (C.L.geo 17 tier).kcap ∧ t.memaddrs ((C.L.geo 17 tier).C + 8) ∧
      DescV t (descAddr C.L 17 tier) (C.L.geo 17 tier) (C.L.base 17 tier) := by
  have A : ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] {enc : α → List (BitVec 64)}
      {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t C.L 17 tier enc dW tb mkI kh →
      ∃ hu, t.memory ((C.L.geo 17 tier).C + 8) = .word ((C.L.geo 17 tier).KH + BitVec.ofNat 64 (8 * hu)) ∧
        hu ≤ (C.L.geo 17 tier).kcap ∧ t.memaddrs ((C.L.geo 17 tier).C + 8) ∧
        DescV t (descAddr C.L 17 tier) (C.L.geo 17 tier) (C.L.base 17 tier) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hT
    obtain ⟨hD, _, rows, ders, slots, hu, hR⟩ := hT
    obtain ⟨b', hL⟩ := hR.live
    exact ⟨hu, hL.2.2.1.top.2, hL.2.2.1.hu_le, hL.2.2.1.top.1, hD⟩
  match tier, htier with
  | 0, _ => exact A h.rep.e.p8
  | 1, _ => exact A h.rep.e.s8

/-- The key facts a literal's in-place build leaves: the words `0 :: ws` from the old top `KH + 8·hu`, and the
top word still at `C + 8`. -/
def keyM (g : VGeo) (hu : Nat) (ws : List (BitVec 64)) : Mem :=
  keyF g.KH (hu + 1) ws ws.length ++ [(g.KH + BitVec.ofNat 64 (8 * hu), 0), (g.C + 8, g.KH + BitVec.ofNat 64 (8 * hu))]

theorem words_of_keyM (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (hu : Nat) (ws : List (BitVec 64))
    (h : ∀ b v, (b, v) ∈ keyM g hu ws → t.memaddrs b ∧ t.memory b = .word v) :
    Words t (g.KH + BitVec.ofNat 64 (8 * hu)) (0 :: ws) ∧
      t.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (8 * hu)) := by
  refine ⟨fun k hk => ?_, (h _ _ (List.mem_append_right _ (by simp))).2⟩
  rcases k with _ | j
  · have := h _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    simpa using this
  · simp only [List.length_cons] at hk
    have := h _ _ (List.mem_append_left _ (keyF_mem g.KH (hu + 1) ws ws.length j (by omega)))
    rw [ofNat_add8, show hu + (j + 1) = hu + 1 + j by omega]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ws.length by omega)] using this

end

end ConPanqueque.VKeyIn
