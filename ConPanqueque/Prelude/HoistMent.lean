import ConPanqueque.Prelude.HoistFirst
import ConRon.Bridge.Inductives.PosWalks

/-! # Does a record mention a name?

* `mentCall_step`: one `mentionsAnyGo` call on the expression in `hz_xe` against the one-name block at
  `hz_pa`; the answer, or-ed into `hz_mf`, is con-leche's `mentionsAnyConst` of the denotations.
* `mentP_step`: over all of the record's expressions (`exprsOf`), `hz_mf` says whether one mentions the
  name (`Ment`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def mentMods : List MlS := [hzRr, hzV, hzMf]

/-- **One call.** -/
theorem mentCall_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s) {Γ : Env}
    {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {pn : Nat} {h : NIdx} (hns : ConPanqueque.T.Ind.Elems C.H pn [h])
    (hPa : Γ.get hzPa = some (cellA C pn)) {x : EIdx} (hXe : Γ.get hzXe = some (Enc.idxW x)) {b0 : Bool}
    (hMf : Γ.get hzMf = some (boolW b0)) {nm : ConLeche.Name} (hnm : denoteN s.store.ns h = some nm)
    {e : ConLeche.Expr} (he : denoteE s.store x = some e) :
    Step (Inv (σ := σ) C s Γ [] D) mentCall (fun t => ∃ H' Γ', C.H <+: H' ∧
      Γ'.get hzMf = some (boolW (b0 || e.mentionsAnyConst [nm])) ∧
      (∀ z, z ∉ mentMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  unfold mentCall
  have hmx := WC.mx_spec (σ := σ) C hok hc [h] pn (by simp) hns coreWalkFuel CV.coreWalkFuel_lt x ∅ C.H s 0
    (List.prefix_refl _) (WC.lbRep_empty C C.H)
  rw [ctxH_self] at hmx
  refine step_seq (step_callNIH (C := C) (s := s) (M := []) (D := D) (Γ := Γ) hzRr WC.fMx WC.mxParams
    [.const (BitVec.ofNat 64 coreWalkFuel), vv hzPa, .const 1, vv hzXe, .const 0] (WC.mxBody C)
    [BitVec.ofNat 64 coreWalkFuel, cellA C pn, BitVec.ofNat 64 [h].length, Enc.idxW x, 0] (by decide) rfl
    (hD _ (by simp [hzVars])) hc.self
    ⟨rfl, by simp [sev, vv, hPa], rfl, by simp [sev, vv, hXe], rfl, trivial⟩
    (WC.PostLb C s)
    (fun rm w s' H' => s' = s ∧ ∃ o pm', w = cellA C o ∧ H'[o]? = some (boolW rm.1) ∧ H'[o + 1]? = some pm' ∧
      WC.LbRep C H' pm' rm.2)
    (fun rm w s' st ⟨h1, H', o, pm', hp', hw, h0, h1', hrep', hsr⟩ =>
      ⟨H', hp', ⟨h1, o, pm', hw, h0, h1', WC.lbRep_ofH hrep'⟩, by subst h1; exact hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu WC.mxParams _ rfl hlk) hmx)) ?_
  intro t ⟨rm, w, s', H', hrun, hp, ⟨hs', o, pm', hw, h0, _, _⟩, ht⟩
  subst s'
  subst hw
  -- the answer is con-leche's
  have hans : rm.1 = e.mentionsAnyConst [nm] := by
    have := ConRon.Bridge.Inductives.mentionsAnyGo_spec [h] [nm] ∅ coreWalkFuel x e s s rm hst
      ⟨by simp [ConRon.Arena.Frontend.denoteNList, hnm], he, ConRon.Bridge.Inductives.MentionsAnyMemoOK.empty⟩ hrun
    exact this.2.1
  have st1 := step_loadW (σ := σ) (C := ctxH C H') (s := s) (D := D) (Γ := (hzRr, cellA C o) :: Γ) hzV (vv hzRr) o _ h0
    (hD _ (by simp [hzVars])) (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons]; rfl)
  have st2 := step_assignI (σ := σ) (C := ctxH C H') (s := s) (M := []) (D := D)
    (Γ := (hzV, boolW rm.1) :: (hzRr, cellA C o) :: Γ) hzMf (.op .or [vv hzMf, vv hzV]) (boolW (b0 || rm.1))
    (hD _ (by simp [hzVars])) (by
      rw [← WC.mx_boolW_or]
      simp (config := {decide := true}) only [sev, vv, T.Env.get_cons, ite_false, ite_true]
      rw [hMf]; rfl)
  refine (step_seq st1 st2 t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H', _, hp, by rw [hans]; simp (config := {decide := true}) [T.Env.get_cons], fun z hz => ?_, hq⟩)
  have h1 : z ≠ hzMf := fun e => hz (by simp [e, mentMods])
  have h2 : z ≠ hzV := fun e => hz (by simp [e, mentMods])
  have h3 : z ≠ hzRr := fun e => hz (by simp [e, mentMods])
  rw [get_cons_ne _ _ _ _ h1, get_cons_ne _ _ _ _ h2, get_cons_ne _ _ _ _ h3]

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem mxCodes_ctxH {C : Ctx} (hc : WC.MxCodes C) (H : List (BitVec 64)) : WC.MxCodes (ctxH C H) :=
  ⟨hc.ml, hc.lh, hc.self⟩

theorem elems_prefix {H H' : List (BitVec 64)} (hp : H <+: H') {pn : Nat} {xs : List NIdx}
    (h : ConPanqueque.T.Ind.Elems H pn xs) : ConPanqueque.T.Ind.Elems H' pn xs :=
  fun j hj => ConPanqueque.T.Decl.get_prefix (h j hj) hp

theorem ment_iff {st : EStore} {h : NIdx} {x : EIdx} {nm : ConLeche.Name} {e : ConLeche.Expr}
    (hn : denoteN st.ns h = some nm) (he : denoteE st x = some e) : Ment st h x ↔ e.mentionsAnyConst [nm] = true := by
  constructor
  · rintro ⟨e', nm', he', hn', ho⟩
    rw [he] at he'; cases he'; rw [hn] at hn'; cases hn'; exact ho
  · intro ho; exact ⟨e, nm, he, hn, ho⟩

/-- One call at a grown heap. -/
theorem mentCall_grown {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {Γ : Env} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {H : List (BitVec 64)} (hp : C.H <+: H) {pn : Nat} {h : NIdx}
    (hns : ConPanqueque.T.Ind.Elems C.H pn [h]) (hPa : Γ.get hzPa = some (cellA C pn)) {x : EIdx}
    (hXe : Γ.get hzXe = some (Enc.idxW x)) {b0 : Bool} (hMf : Γ.get hzMf = some (boolW b0)) {nm : ConLeche.Name}
    (hnm : denoteN s.store.ns h = some nm) {e : ConLeche.Expr} (he : denoteE s.store x = some e) :
    Step (Inv (σ := σ) (ctxH C H) s Γ [] D) mentCall (fun t => ∃ H' Γ', C.H <+: H' ∧
      Γ'.get hzMf = some (boolW (b0 || e.mentionsAnyConst [nm])) ∧
      (∀ z, z ∉ mentMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) :=
  fun t ht => (mentCall_step (C := ctxH C H) (ctxOK_ctxH hok) (mxCodes_ctxH hc H) hst hD (elems_prefix hp hns) hPa hXe hMf
    hnm he t ht).imp id (fun ⟨hn, H', Γ', hp', h1, h2, h3⟩ => ⟨hn, H', Γ', hp.trans hp', h1, h2, h3⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def rulesMods : List MlS := [hzR, hzXe] ++ mentMods

/-- **A recursor's rules**: `hz_mf` or-ed with whether a rule's right-hand side mentions the name. -/
theorem rules_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {pn : Nat} {h : NIdx} (hns : ConPanqueque.T.Ind.Elems C.H pn [h])
    {nm : ConLeche.Name} (hnm : denoteN s.store.ns h = some nm) (rules : List IRecRule) {orb : Nat}
    (hRB : C.H[orb]? = some (BitVec.ofNat 64 rules.length))
    (hrs : ∀ i (hi : i < rules.length), ∃ q, C.H[orb + 1 + i]? = some (cellA C q) ∧
      C.H[q + 5]? = some (Enc.idxW rules[i].rhs))
    (hlen : rules.length < 2 ^ 61) (hden : ∀ r ∈ rules, ∃ e, denoteE s.store r.rhs = some e)
    (P0 : Prop) {Γ : Env} {H : List (BitVec 64)} (hp : C.H <+: H) {b0 : Bool} (hb0 : b0 = true ↔ P0)
    (hRb : Γ.get hzRb = some (cellA C orb)) (hNr : Γ.get hzNr = some (BitVec.ofNat 64 rules.length))
    (hR : Γ.get hzR = some 0) (hMf : Γ.get hzMf = some (boolW b0)) (hPa : Γ.get hzPa = some (cellA C pn)) :
    Step (Inv (σ := σ) (ctxH C H) s Γ [] D) (.while (.cmp .lower (vv hzR) (vv hzNr)) ruleBody)
      (fun t => ∃ H' Γ' b, C.H <+: H' ∧ Γ'.get hzMf = some (boolW b) ∧
        (b = true ↔ P0 ∨ ∃ r ∈ rules, Ment s.store h r.rhs) ∧
        (∀ z, z ∉ rulesMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  let Pr : Nat → Prop := fun r => P0 ∨ ∃ i, ∃ hi : i < rules.length, i < r ∧ Ment s.store h rules[i].rhs
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' r b, C' = ctxH C H' ∧ C.H <+: H' ∧ r ≤ rules.length ∧ Γ'.get hzR = some (BitVec.ofNat 64 r) ∧
      Γ'.get hzMf = some (boolW b) ∧ (b = true ↔ Pr r) ∧ (∀ z, z ∉ rulesMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H' b, C' = ctxH C H' ∧ C.H <+: H' ∧ Γ'.get hzMf = some (boolW b) ∧ (b = true ↔ Pr rules.length) ∧
      (∀ z, z ∉ rulesMods → Γ'.get z = Γ.get z))
    (ctxH C H) Γ ⟨H, 0, b0, rfl, hp, Nat.zero_le _, by rw [hR]; rfl, hMf,
      by rw [hb0]; constructor
         · exact Or.inl
         · rintro (h | ⟨i, -, hi, -⟩); exact h; omega, fun _ _ => rfl⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', b, hC, hp', gM, hb, hag⟩, hq⟩ => by
      subst hC
      refine ⟨hn, H', Γ', b, hp', gM, ?_, hag, hq⟩
      rw [hb]
      constructor
      · rintro (h | ⟨i, hi, -, hm⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rules[i], List.getElem_mem hi, hm⟩
      · rintro (h | ⟨r, hr, hm⟩)
        · exact Or.inl h
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
          exact Or.inr ⟨i, hi, hi, hm⟩)
  intro C' Γ' ⟨H', r, b, hC, hp', hr, gR, gM, hb, hag⟩
  subst hC
  have gNr : Γ'.get hzNr = some (BitVec.ofNat 64 rules.length) := by rw [hag _ (by decide)]; exact hNr
  refine ⟨bw (r < rules.length), sev_lowerV _ _ _ _ _ gR gNr (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : r = rules.length := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', b, rfl, hp', gM, hb, hag⟩
  · have hlt := bw_ne0' h1
    obtain ⟨q, hq1, hq2⟩ := hrs r hlt
    have gRb : Γ'.get hzRb = some (cellA C orb) := by rw [hag _ (by decide)]; exact hRb
    refine step_seq (step_loadW (C := ctxH C H') hzXe (slotE hzRb hzR 1) _ _ (ConPanqueque.T.Decl.get_prefix hq1 hp')
      (hD _ (by simp [hzVars])) (by rw [sev_slot _ _ hzRb hzR orb r 1 gRb gR (by omega)]; rfl)) ?_
    refine step_seq (step_loadW (C := ctxH C H') hzXe (offE hzXe 5) _ _ (ConPanqueque.T.Decl.get_prefix hq2 hp')
      (hD _ (by simp [hzVars])) (sev_off _ _ hzXe q 5 (by simp (config := {decide := true}) [T.Env.get_cons]; rfl))) ?_
    obtain ⟨e, he⟩ := hden rules[r] (List.getElem_mem hlt)
    refine step_cont (mentCall_grown (b0 := b) hok hc hst hD hp' hns
      (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), hag _ (by decide)]; exact hPa)
      (by simp (config := {decide := true}) [T.Env.get_cons])
      (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gM) hnm he)
      (fun t ⟨H2, Γ2, hp2, gM2, hag2, ht2⟩ => ?_)
    have gR2 : Γ2.get hzR = some (BitVec.ofNat 64 r) := by
      rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gR
    refine step_here (fun t ht => (step_assignI hzR (.op .add [vv hzR, .const 1]) _ (hD _ (by simp [hzVars])) (sev_succV _ hzR r gR2)
      t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, _, _, ⟨H2, r + 1, _, rfl, hp2, by omega,
        by simp (config := {decide := true}) [T.Env.get_cons], by rw [get_cons_ne _ _ _ _ (by decide)]; exact gM2,
        ?_, fun z hz => ?_⟩, hq⟩)) ht2
    · rw [Bool.or_eq_true, hb, ← ment_iff hnm he]
      constructor
      · rintro ((h | ⟨i, hi, hir, hm⟩) | hm)
        · exact Or.inl h
        · exact Or.inr ⟨i, hi, by omega, hm⟩
        · exact Or.inr ⟨r, hlt, by omega, hm⟩
      · rintro (h | ⟨i, hi, hir, hm⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hir with hir | rfl
          · exact Or.inl (Or.inr ⟨i, hi, hir, hm⟩)
          · exact Or.inr hm
    · have h1 : z ≠ hzR := fun e => hz (by simp [e, rulesMods])
      have h2 : z ∉ mentMods := fun e => hz (by simp [rulesMods, e])
      have h3 : z ≠ hzXe := fun e => hz (by simp [e, rulesMods])
      rw [get_cons_ne _ _ _ _ h1, hag2 z h2, get_cons_ne _ _ _ _ h3, get_cons_ne _ _ _ _ h3]; exact hag z hz

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def membersMods : List MlS := [hzQ2, hzCk, hzCt, hzRb, hzNr] ++ rulesMods

theorem tagCI_lt (ci : IConstantInfo) : tagCI ci < 7 := by cases ci <;> simp [tagCI]

theorem ciExprsI_rec (v : IConstantVal) (mi rp : Nat) (k : Bool) (rs : List IRecRule) :
    ciExprsI (.recInfo v mi rp k rs) = v.type :: rs.map (·.rhs) := rfl

theorem ciExprsI_nonrec {ci : IConstantInfo} (h : tagCI ci ≠ 5) : ciExprsI ci = [ci.toConstantVal.type] := by
  cases ci <;> simp_all [tagCI, ciExprsI]

/-- **A block's members**: `hz_mf` says whether a member's type or a recursor's rule mentions the name. -/
theorem members_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {pn : Nat} {h : NIdx} (hns : ConPanqueque.T.Ind.Elems C.H pn [h])
    {nm : ConLeche.Name} (hnm : denoteN s.store.ns h = some nm) (block : List IConstantInfo) {ob : Nat}
    (os : List Nat) (hlen : os.length = block.length) (hblk : BlkAt C.H ob (os.map (cellA C)))
    (hcie : ∀ i (hi : i < block.length) (ho : i < os.length), CIE C.HB C.H os[i] block[i])
    (hbl : block.length < 2 ^ 59) (hden : ∀ x ∈ block.flatMap ciExprsI, ∃ e, denoteE s.store x = some e)
    {Γ : Env} {H : List (BitVec 64)} (hp : C.H <+: H)
    (hBk : Γ.get hzBk = some (cellA C ob)) (hQn2 : Γ.get hzQn2 = some (BitVec.ofNat 64 os.length))
    (hQ2 : Γ.get hzQ2 = some 0) (hMf : Γ.get hzMf = some (boolW false)) (hPa : Γ.get hzPa = some (cellA C pn)) :
    Step (Inv (σ := σ) (ctxH C H) s Γ [] D) (.while (.cmp .lower (vv hzQ2) (vv hzQn2)) memberBody)
      (fun t => ∃ H' Γ' b, C.H <+: H' ∧ Γ'.get hzMf = some (boolW b) ∧
        (b = true ↔ ∃ x ∈ block.flatMap ciExprsI, Ment s.store h x) ∧
        (∀ z, z ∉ membersMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  let Pq : Nat → Prop := fun q => ∃ i, ∃ hi : i < block.length, i < q ∧ ∃ x ∈ ciExprsI block[i], Ment s.store h x
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' q b, C' = ctxH C H' ∧ C.H <+: H' ∧ q ≤ os.length ∧ Γ'.get hzQ2 = some (BitVec.ofNat 64 q) ∧
      Γ'.get hzMf = some (boolW b) ∧ (b = true ↔ Pq q) ∧ (∀ z, z ∉ membersMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H' b, C' = ctxH C H' ∧ C.H <+: H' ∧ Γ'.get hzMf = some (boolW b) ∧ (b = true ↔ Pq os.length) ∧
      (∀ z, z ∉ membersMods → Γ'.get z = Γ.get z))
    (ctxH C H) Γ ⟨H, 0, false, rfl, hp, Nat.zero_le _, by rw [hQ2]; rfl, hMf,
      ⟨fun h => absurd h (by simp), fun ⟨i, _, hi, _⟩ => absurd hi (by omega)⟩, fun _ _ => rfl⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', b, hC, hp', gM, hb, hag⟩, hq⟩ => by
      subst hC
      refine ⟨hn, H', Γ', b, hp', gM, ?_, hag, hq⟩
      rw [hb]
      constructor
      · rintro ⟨i, hi, -, x, hx, hm⟩
        exact ⟨x, List.mem_flatMap.mpr ⟨block[i], List.getElem_mem hi, hx⟩, hm⟩
      · rintro ⟨x, hx, hm⟩
        obtain ⟨ci, hci, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hci
        exact ⟨i, hi, by omega, x, hx, hm⟩)
  intro C' Γ' ⟨H', q, b, hC, hp', hq, gQ, gM, hb, hag⟩
  subst hC
  have gQn : Γ'.get hzQn2 = some (BitVec.ofNat 64 os.length) := by rw [hag _ (by decide)]; exact hQn2
  refine ⟨bw (q < os.length), sev_lowerV _ _ _ _ _ gQ gQn (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : q = os.length := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', b, rfl, hp', gM, hb, hag⟩
  · have hlt := bw_ne0' h1
    have hqb : q < block.length := by omega
    have hbi := hblk.2 q (by simpa using hlt)
    simp only [List.getElem_map] at hbi
    have hce := hcie q hqb hlt
    have gBk : Γ'.get hzBk = some (cellA C ob) := by rw [hag _ (by decide)]; exact hBk
    refine step_seq (step_loadW (C := ctxH C H') hzCk (slotE hzBk hzQ2 1) _ _ (ConPanqueque.T.Decl.get_prefix hbi hp')
      (hD _ (by simp [hzVars])) (by rw [sev_slot _ _ hzBk hzQ2 ob q 1 gBk gQ (by omega)]; rfl)) ?_
    have htyc : C.H[os[q] + 3]? = some (Enc.idxW block[q].toConstantVal.type) := by
      have := hce.1.2.2; rwa [show os[q] + 1 + 2 = os[q] + 3 by omega] at this
    refine step_seq (step_loadW (C := ctxH C H') hzXe (offE hzCk 3) _ _ (ConPanqueque.T.Decl.get_prefix htyc hp')
      (hD _ (by simp [hzVars])) (sev_off _ _ hzCk _ 3 (by simp (config := {decide := true}) [T.Env.get_cons]; rfl))) ?_
    have hty_mem : block[q].toConstantVal.type ∈ block.flatMap ciExprsI :=
      List.mem_flatMap.mpr ⟨block[q], List.getElem_mem hqb, by simp [ciExprsI]⟩
    obtain ⟨e, he⟩ := hden _ hty_mem
    refine step_cont (mentCall_grown (b0 := b) hok hc hst hD hp' hns
      (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), hag _ (by decide)]; exact hPa)
      (by simp (config := {decide := true}) [T.Env.get_cons])
      (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gM) hnm he)
      (fun t ⟨H2, Γ2, hp2, gM2, hag2, ht2⟩ => ?_)
    refine step_here ?_ ht2
    have gCk2 : Γ2.get hzCk = some (cellA C os[q]) := by
      rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]
    have gQ2 : Γ2.get hzQ2 = some (BitVec.ofNat 64 q) := by
      rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gQ
    have hag2' : ∀ z, z ∉ membersMods → Γ2.get z = Γ.get z := by
      intro z hz
      have h2 : z ∉ mentMods := fun e => hz (by simp [membersMods, rulesMods, e])
      have h3 : z ≠ hzXe := fun e => hz (by simp [e, membersMods, rulesMods])
      have h4 : z ≠ hzCk := fun e => hz (by simp [e, membersMods])
      rw [hag2 z h2, get_cons_ne _ _ _ _ h3, get_cons_ne _ _ _ _ h4]; exact hag z hz
    have htag := cie_tag hce
    have gCk3 : ∀ w, T.Env.get ((hzCt, w) :: Γ2) hzCk = some (cellA C os[q]) := fun w => by
      rw [get_cons_ne _ _ _ _ (by decide)]; exact gCk2
    refine step_seq (step_loadW (C := ctxH C H2) hzCt (vv hzCk) _ _ (ConPanqueque.T.Decl.get_prefix htag hp2)
      (hD _ (by simp [hzVars])) (by simp only [sev, vv]; rw [gCk2]; rfl)) ?_
    have hm1 : (b || e.mentionsAnyConst [nm]) = true ↔ Pq q ∨ Ment s.store h block[q].toConstantVal.type := by
      rw [Bool.or_eq_true, hb, ← ment_iff hnm he]
    -- the member's rules, if a recursor
    refine step_seq (Q := fun t => ∃ H3 Γ3 b3, C.H <+: H3 ∧ Γ3.get hzMf = some (boolW b3) ∧ (b3 = true ↔ Pq (q + 1)) ∧
        Γ3.get hzQ2 = some (BitVec.ofNat 64 q) ∧ (∀ z, z ∉ membersMods → Γ3.get z = Γ.get z) ∧
        Inv (ctxH C H3) s Γ3 [] D t)
      (step_ifI _ _ (sev_eqC _ hzCt 5 (BitVec.ofNat 64 (tagCI block[q])) (by simp (config := {decide := true}) [T.Env.get_cons])) (fun h5 => ?_) (fun h5 => ?_)) ?_
    · -- a recursor
      have ht5 : tagCI block[q] = 5 := tagOf_inj (tagCI_lt _) (by omega) (ite10_ne h5)
      generalize hci : block[q] = ci at hce ht5 hm1 hty_mem htyc htag
      cases ci with
      | recInfo v mi rp k rs =>
        obtain ⟨-, -, -, -, -, w, hw, o', hwo, hrl, hrs⟩ := hce
        have hwe : w = cellA C o' := hwo
        subst hwe
        refine step_seq (step_loadW (C := ctxH C H2) hzRb (offE hzCk 7) _ _ (ConPanqueque.T.Decl.get_prefix hw hp2)
          (hD _ (by simp [hzVars])) (sev_off _ _ hzCk _ 7 (gCk3 _))) ?_
        refine step_seq (step_loadW (C := ctxH C H2) hzNr (vv hzRb) _ _ (ConPanqueque.T.Decl.get_prefix hrl hp2)
          (hD _ (by simp [hzVars])) (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons]; rfl)) ?_
        refine step_seq (step_assignI hzR (.const 0) 0 (hD _ (by simp [hzVars])) rfl) ?_
        intro t ht
        have hHN := inv_heapLen ht
        have hlay := hok.heapLay
        have hrsl : rs.length ≤ C.H.length := rulesE_len hrs
        have hHl : C.H.length ≤ H2.length := hp2.length_le
        refine (rules_step hok hc hst hD hns hnm rs (orb := o') hrl (fun i hi => by
            obtain ⟨q', hq', hr⟩ := hrs i hi
            exact ⟨q', hq', hr.2.2.2⟩)
          (by have h2 : H2.length ≤ C.HN := hHN; omega)
          (fun r hr => hden r.rhs (List.mem_flatMap.mpr ⟨block[q], List.getElem_mem hqb, by
            rw [hci, ciExprsI_rec]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩))
          (Pq q ∨ Ment s.store h v.type) hp2 hm1
          (by simp (config := {decide := true}) [T.Env.get_cons])
          (by simp (config := {decide := true}) [T.Env.get_cons])
          (by simp (config := {decide := true}) [T.Env.get_cons])
          (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
            get_cons_ne _ _ _ _ (by decide)]; exact gM2)
          (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
            get_cons_ne _ _ _ _ (by decide), hag2' _ (by decide)]; exact hPa) t ht).imp id
          (fun ⟨hn, H3, Γ3, b3, hp3, gM3, hb3, hag3, ht3⟩ => ⟨hn, H3, Γ3, b3, hp3, gM3, ?_, ?_, fun z hz => ?_, ht3⟩)
        · rw [hb3]
          constructor
          · rintro ((h' | hm) | ⟨r, hr, hm⟩)
            · obtain ⟨i, hi, hiq, hx⟩ := h'; exact ⟨i, hi, by omega, hx⟩
            · exact ⟨q, hqb, by omega, v.type, by rw [hci, ciExprsI_rec]; simp, hm⟩
            · exact ⟨q, hqb, by omega, r.rhs, by rw [hci, ciExprsI_rec]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hr), hm⟩
          · rintro ⟨i, hi, hiq, x, hx, hm⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hiq with hiq | rfl
            · exact Or.inl (Or.inl ⟨i, hi, hiq, x, hx, hm⟩)
            · rw [hci, ciExprsI_rec] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl (Or.inr hm)
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
                exact Or.inr ⟨r, hr, hm⟩
        · rw [hag3 _ (by decide)]; simp (config := {decide := true}) only [T.Env.get_cons, ite_false]
          rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gQ
        · have h1 : z ∉ rulesMods := fun e => hz (by simp [membersMods, e])
          rw [hag3 z h1]
          have h2 : z ≠ hzNr := fun e => hz (by simp [e, membersMods])
          have h3 : z ≠ hzRb := fun e => hz (by simp [e, membersMods])
          have h4 : z ≠ hzCt := fun e => hz (by simp [e, membersMods])
          have h5 : z ≠ hzR := fun e => hz (by simp [e, membersMods, rulesMods])
          rw [get_cons_ne _ _ _ _ h5, get_cons_ne _ _ _ _ h2, get_cons_ne _ _ _ _ h3, get_cons_ne _ _ _ _ h4]
          exact hag2' z hz
      | _ => simp [tagCI] at ht5
    · -- not a recursor: its type only
      have ht5 : tagCI block[q] ≠ 5 := fun e => ite10_eq h5 (by rw [e])
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq'⟩ => ⟨hn, H2, _, _, hp2,
        by rw [get_cons_ne _ _ _ _ (by decide)]; exact gM2, ?_, by rw [get_cons_ne _ _ _ _ (by decide)]; exact gQ2,
        fun z hz => by rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, membersMods]))]; exact hag2' z hz, hq'⟩)
      rw [hm1]
      constructor
      · rintro (⟨i, hi, hiq, hx⟩ | hm)
        · exact ⟨i, hi, by omega, hx⟩
        · exact ⟨q, hqb, by omega, _, by rw [ciExprsI_nonrec ht5]; simp, hm⟩
      · rintro ⟨i, hi, hiq, x, hx, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hiq with hiq | rfl
        · exact Or.inl ⟨i, hi, hiq, x, hx, hm⟩
        · rw [ciExprsI_nonrec ht5, List.mem_singleton] at hx; subst hx; exact Or.inr hm
    · intro t ⟨H3, Γ3, b3, hp3, gM3, hb3, gQ3, hag3, ht3⟩
      refine (step_assignI hzQ2 (.op .add [vv hzQ2, .const 1]) _ (hD _ (by simp [hzVars])) (sev_succV _ hzQ2 q gQ3)
        t ht3).imp id (fun ⟨hn, hq'⟩ => ⟨hn, _, _, ⟨H3, q + 1, b3, rfl, hp3, by omega,
          by simp (config := {decide := true}) [T.Env.get_cons], by rw [get_cons_ne _ _ _ _ (by decide)]; exact gM3,
          hb3, fun z hz => by rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, membersMods]))]; exact hag3 z hz⟩, hq'⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def mentPMods : List MlS := [hzMf, hzTk, hzBk, hzQn2] ++ membersMods

theorem sev_ltC (Γ : Env) (x : MlS) (n m : Nat) (hx : Γ.get x = some (BitVec.ofNat 64 n)) (hn : n < 2 ^ 64)
    (hm : m < 2 ^ 64) : sev Γ (.cmp .lower (vv x) (.const (BitVec.ofNat 64 m))) = some (bw (n < m)) :=
  sev_lower Γ (vv x) (.const _) n m (by simpa [sev, vv] using hx) rfl hn hm

/-- A value record's path: its type, then its value when it has one (`tag < 4`). -/
theorem valPath_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {Γ : Env} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {pn : Nat} {h : NIdx}
    (hns : ConPanqueque.T.Ind.Elems C.H pn [h]) (hPa : Γ.get hzPa = some (cellA C pn)) {nm : ConLeche.Name}
    (hnm : denoteN s.store.ns h = some nm) {o tg : Nat} (htg : tg < 7) (hDk : Γ.get hzDk = some (cellA C o))
    (hTk : Γ.get hzTk = some (BitVec.ofNat 64 tg)) (hMf : Γ.get hzMf = some (boolW false))
    {ty : EIdx} (hty : C.H[o + 3]? = some (Enc.idxW ty)) {ety : ConLeche.Expr} (hety : denoteE s.store ty = some ety)
    {v : EIdx} (hv : tg < 4 → C.H[o + 4]? = some (Enc.idxW v)) {ev : ConLeche.Expr}
    (hev : tg < 4 → denoteE s.store v = some ev) :
    Step (Inv (σ := σ) C s Γ [] D)
      (.seq (.assign .local hzXe (.load .one (offE hzDk 3)))
        (.seq mentCall
          (.ite (.cmp .lower (vv hzTk) (.const 4))
            (.seq (.assign .local hzXe (.load .one (offE hzDk 4))) mentCall)
            .skip)))
      (fun t => ∃ H' Γ' b, C.H <+: H' ∧ Γ'.get hzMf = some (boolW b) ∧
        (b = true ↔ Ment s.store h ty ∨ (tg < 4 ∧ Ment s.store h v)) ∧
        (∀ z, z ∉ mentPMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  refine step_seq (step_loadW hzXe (offE hzDk 3) _ _ hty (hD _ (by simp [hzVars])) (sev_off _ _ hzDk o 3 hDk)) ?_
  rw [← ctxH_self C]
  refine step_cont (mentCall_grown (b0 := false) hok hc hst hD (List.prefix_refl _) hns
    (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hPa) (by simp (config := {decide := true}) [T.Env.get_cons])
    (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hMf) hnm hety) (fun t ⟨H1, Γ1, hp1, gM1, hag1, ht1⟩ => ?_)
  refine step_here ?_ ht1
  have hag1' : ∀ z, z ∉ mentPMods → Γ1.get z = Γ.get z := fun z hz => by
    rw [hag1 z (fun e => hz (by simp [mentPMods, membersMods, rulesMods, e])),
      get_cons_ne _ _ _ _ (fun e => hz (by simp [e, mentPMods, membersMods, rulesMods]))]
  have gTk1 : Γ1.get hzTk = some (BitVec.ofNat 64 tg) := by
    rw [hag1 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hTk
  have m1 : (false || ety.mentionsAnyConst [nm]) = true ↔ Ment s.store h ty := by
    rw [Bool.false_or, ment_iff hnm hety]
  refine step_ifI _ _ (sev_ltC _ hzTk tg 4 gTk1 (by omega) (by omega)) (fun h4 => ?_) (fun h4 => ?_)
  · have hlt : tg < 4 := bw_ne0' h4
    have gDk1 : Γ1.get hzDk = some (cellA C o) := by rw [hag1' _ (by decide)]; exact hDk
    refine step_seq (step_loadW (C := ctxH C H1) hzXe (offE hzDk 4) _ _
      (ConPanqueque.T.Decl.get_prefix (hv hlt) hp1) (hD _ (by simp [hzVars])) (sev_off _ _ hzDk o 4 gDk1)) ?_
    refine fun t ht => (mentCall_grown (b0 := false || ety.mentionsAnyConst [nm]) hok hc hst hD hp1 hns
      (by rw [get_cons_ne _ _ _ _ (by decide), hag1' _ (by decide)]; exact hPa) (by simp (config := {decide := true}) [T.Env.get_cons])
      (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gM1) hnm (hev hlt) t ht).imp id
      (fun ⟨hn, H2, Γ2, hp2, gM2, hag2, ht2⟩ => ⟨hn, H2, Γ2, _, hp2, gM2, ?_, fun z hz => ?_, ht2⟩)
    · rw [Bool.or_eq_true, m1, ment_iff hnm (hev hlt)]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨hlt, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    · rw [hag2 z (fun e => hz (by simp [mentPMods, membersMods, rulesMods, e])),
        get_cons_ne _ _ _ _ (fun e => hz (by simp [e, mentPMods, membersMods, rulesMods]))]
      exact hag1' z hz
  · have hge : ¬ tg < 4 := bw_eq0' h4
    refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H1, Γ1, _, hp1, gM1, ?_, hag1', hq⟩)
    rw [m1]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hge

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- **`mentP`**: `hz_mf` says whether one of the record's expressions mentions the name. -/
theorem mentP_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {Γ : Env} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {pn : Nat} {h : NIdx}
    (hns : ConPanqueque.T.Ind.Elems C.H pn [h]) (hPa : Γ.get hzPa = some (cellA C pn)) {nm : ConLeche.Name}
    (hnm : denoteN s.store.ns h = some nm) {F o : Nat} {d : IDeclaration} (hr : RecEnc C F C.H o d)
    (hDk : Γ.get hzDk = some (cellA C o)) (hden : ∀ x ∈ exprsOf d, ∃ e, denoteE s.store x = some e) :
    Step (Inv (σ := σ) C s Γ [] D) mentP
      (fun t => ∃ H' Γ' b, C.H <+: H' ∧ Γ'.get hzMf = some (boolW b) ∧
        (b = true ↔ ∃ x ∈ exprsOf d, Ment s.store h x) ∧
        (∀ z, z ∉ mentPMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  unfold mentP
  refine step_seq (step_assignI hzMf (.const 0) (boolW false) (hD _ (by simp [hzVars])) rfl) ?_
  refine step_seq (step_loadW hzTk (vv hzDk) o _ (recEnc_tag hr) (hD _ (by simp [hzVars]))
    (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide)]; exact hDk)) ?_
  let Γ1 : Env := (hzTk, BitVec.ofNat 64 (tagOf d)) :: (hzMf, boolW false) :: Γ
  have g1 : ∀ z, z ∉ mentPMods → Γ1.get z = Γ.get z := fun z hz => by
    rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, mentPMods])),
      get_cons_ne _ _ _ _ (fun e => hz (by simp [e, mentPMods]))]
  have gDk1 : Γ1.get hzDk = some (cellA C o) := by rw [g1 _ (by decide)]; exact hDk
  have gPa1 : Γ1.get hzPa = some (cellA C pn) := by rw [g1 _ (by decide)]; exact hPa
  refine step_ifI _ _ (sev_eqC Γ1 hzTk 4 (BitVec.ofNat 64 (tagOf d)) (by simp (config := {decide := true}) [Γ1, T.Env.get_cons])) (fun h4 => ?_) (fun h4 => ?_)
  · -- a block
    have ht4 : tagOf d = 4 := tagOf_inj (tagOf_lt d) (by omega) (ite10_ne h4)
    cases d with
    | indDecl block nP =>
      obtain ⟨-, -, -, -, ob, hob, h3, h4', h59, -⟩ := hr
      obtain ⟨os, hlen, hblk, hcie⟩ := h4' C.H (fun _ _ _ h => h)
      refine step_seq (step_loadW hzBk (offE hzDk 2) (o + 2) _ h3 (hD _ (by simp [hzVars])) (sev_off _ C hzDk o 2 gDk1)) ?_
      refine step_seq (step_loadW hzQn2 (vv hzBk) ob _ hblk.1 (hD _ (by simp [hzVars]))
        (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
      refine step_seq (step_assignI hzQ2 (.const 0) 0 (hD _ (by simp [hzVars])) rfl) ?_
      refine fun t ht => (members_step (H := C.H)
        (Γ := (hzQ2, 0) :: (hzQn2, BitVec.ofNat 64 (os.map (cellA C)).length) :: (hzBk, cellA C ob) :: Γ1) hok hc hst hD hns hnm block os hlen hblk hcie h59 hden (List.prefix_refl _)
        (by simp (config := {decide := true}) [T.Env.get_cons])
        (by simp (config := {decide := true}) [T.Env.get_cons])
        (by simp (config := {decide := true}) [T.Env.get_cons])
        (by simp (config := {decide := true}) [Γ1, T.Env.get_cons])
        (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gPa1)
        t (by rw [ctxH_self]; exact ht)).imp id
        (fun ⟨hn, H', Γ', b, hp', gM, hb, hag, hq⟩ => ⟨hn, H', Γ', b, hp', gM, hb, fun z hz => ?_, hq⟩)
      have h1 : z ∉ membersMods := fun e => hz (by simp [mentPMods, e])
      rw [hag z h1, get_cons_ne _ _ _ _ (fun e => h1 (by simp [e, membersMods])),
        get_cons_ne _ _ _ _ (fun e => hz (by simp [e, mentPMods])), get_cons_ne _ _ _ _ (fun e => hz (by simp [e, mentPMods]))]
      exact g1 z hz
    | _ => simp [tagOf] at ht4
  · have hn4 : tagOf d ≠ 4 := fun e => ite10_eq h4 (by rw [e])
    refine step_ifI _ _ (sev_eqC Γ1 hzTk 6 (BitVec.ofNat 64 (tagOf d)) (by simp (config := {decide := true}) [Γ1, T.Env.get_cons])) (fun h6 => ?_) (fun h6 => ?_)
    · -- a quotient: no expressions
      have ht6 : tagOf d = 6 := tagOf_inj (tagOf_lt d) (by omega) (ite10_ne h6)
      cases d with
      | quotDecl k cv =>
        refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, C.H, Γ1, false, List.prefix_refl _,
          by simp (config := {decide := true}) [Γ1, T.Env.get_cons], by simp [exprsOf], g1, by rw [ctxH_self]; exact hq⟩)
      | _ => simp [tagOf] at ht6
    · have hn6 : tagOf d ≠ 6 := fun e => ite10_eq h6 (by rw [e])
      have hv : isVal d = true := isVal_of_tag hn4
      have hcv := recEnc_cv hr hv
      obtain ⟨ol, -, -, -, hty, -, -⟩ := hcv
      rw [show o + 1 + 2 = o + 3 by omega] at hty
      -- the record's value, when it has one
      have hval : ∃ v, (tagOf d < 4 → C.H[o + 4]? = some (Enc.idxW v)) ∧
          exprsOf d = (cvOf d).type :: (if tagOf d < 4 then [v] else []) := by
        cases d with
        | defnDecl cv v hh => exact ⟨v, fun _ => hr.2.2.2.1, rfl⟩
        | thmDecl cv v => exact ⟨v, fun _ => hr.2.2.2, rfl⟩
        | opaqueDecl cv v => exact ⟨v, fun _ => hr.2.2.2, rfl⟩
        | axiomDecl cv => exact ⟨default, fun h => absurd h (by simp [tagOf]), rfl⟩
        | indDecl => simp [tagOf] at hn4
        | quotDecl => simp [tagOf] at hn6
      obtain ⟨v, hv4, hex⟩ := hval
      obtain ⟨ety, hety⟩ := hden (cvOf d).type (by rw [hex]; simp)
      have hev : tagOf d < 4 → ∃ ev, denoteE s.store v = some ev := fun hlt => hden v (by rw [hex, if_pos hlt]; simp)
      refine fun t ht => (valPath_step (ev := if h : tagOf d < 4 then (hev h).choose else default) hok hc hst hD hns gPa1 hnm
        (tagOf_lt d) gDk1 (by simp (config := {decide := true}) [Γ1, T.Env.get_cons])
        (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]) hty hety hv4
        (fun hlt => by rw [dif_pos hlt]; exact (hev hlt).choose_spec) t ht).imp id
        (fun ⟨hn, H', Γ', b, hp', gM, hb, hag, hq⟩ => ⟨hn, H', Γ', b, hp', gM, ?_, fun z hz => by rw [hag z hz]; exact g1 z hz, hq⟩)
      rw [hb, hex]
      by_cases hlt : tagOf d < 4
      · simp only [hlt, ite_true, true_and, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h)
          · exact ⟨_, Or.inl rfl, h⟩
          · exact ⟨_, Or.inr rfl, h⟩
        · rintro ⟨x, rfl | rfl, h⟩
          · exact Or.inl h
          · exact Or.inr h
      · simp only [hlt, ite_false, false_and, or_false, List.mem_singleton, exists_eq_left]

end ConPanqueque.Prelude
