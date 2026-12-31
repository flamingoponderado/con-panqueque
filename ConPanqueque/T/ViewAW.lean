import ConPanqueque.T.LoopT
import ConPanqueque.T.Copy
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Viewing a wide (`app`) handle

`eViewAW`: the twin's `viewApp` at a handle whose wide bit is set (so its tag is `app`), as straight-line code:
the tier and index from the word, the scratch tier's on-flag, the app table's count and top words, and the
record address `top − ((count − index) << 5) = KH + 32·index` (`KA`). Generic `eViewP` also decodes the narrow
layout, tests the tag range and selects the table; spine walks only ever view wide handles, so they use this
one. `step_viewAW` is its `Step` in the `Inv` style (usable inside loops); `specR_viewAWI` the `SpecR` form.
-/

namespace ConPanqueque.T

/-- `dt := dh >>> 31; di := dh & 0x3fffffff; (dt ⇒ the on-flag); dc := desc(13, dt)[3]; dn := [dc];
di < dn; rp := [dc + 8] − ((dn − di) << 5)`. -/
def eViewAW : ProgHOL 64 :=
  .seq (.assign .local lDt (.shift .lsr (vv lDh) (.const 31)))
  (.seq (.assign .local lDi (.op .and [vv lDh, .const 0x3fffffff]))
  (.seq (.ite (vv lDt) (.seq (.assign .local lDc (.load .one (vv lFle))) (.ite (vv lDc) .skip hang)) .skip)
  (.seq (.assign .local lDc (.load .one (.op .add [.op .add [vv lDir,
      .shift .lsl (.op .add [.panop .mul [vv lDt, .const 19], .const 13]) (.const 6)], .const 24])))
  (.seq (.assign .local lDn (.load .one (vv lDc)))
  (.seq (.ite (.cmp .lower (vv lDi) (vv lDn)) .skip hang)
  (.seq (.assign .local lRp (.load .one (.op .add [vv lDc, .const 8])))
  (.assign .local lRp (.op .sub [vv lRp, .shift .lsl (.op .sub [vv lDn, vv lDi]) (.const 5)]))))))))

/-- The app table of tier `tr`. -/
def appsAt (st : EStore) (tr : Nat) : Tbl AppNode EIdx UInt64 := if tr = 0 then st.pers.apps else st.scr.apps

section
variable {σ : Type}

theorem idxW_tier (h : EIdx) : Enc.idxW h >>> (31 : BitVec 64).toNat = BitVec.ofNat 64 h.tier.toNat := by
  have hwl : h.word.toNat < 2 ^ 32 := h.word.toNat_lt
  have hW : (Enc.idxW h).toNat = h.word.toNat := by simp [Enc.idxW]
  apply BitVec.eq_of_toNat_eq
  rw [show (31 : BitVec 64).toNat = 31 from rfl, BitVec.toNat_ushiftRight, hW, Nat.shiftRight_eq_div_pow]
  simp [Idx.tier, UInt32.toNat_div]; omega

theorem idxW_idxW (h : EIdx) (hw : h.isWide = true) : Enc.idxW h &&& 0x3fffffff = BitVec.ofNat 64 h.idxNat := by
  have hwl : h.word.toNat < 2 ^ 32 := h.word.toNat_lt
  have hW : (Enc.idxW h).toNat = h.word.toNat := by simp [Enc.idxW]
  apply BitVec.eq_of_toNat_eq
  rw [show (0x3fffffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 30 - 1) from rfl, and_mask_nat _ 30 (by decide), hW]
  simp [Idx.idxNat, Idx.index, hw, UInt32.toNat_mod]; omega

theorem idxW_wide (h : EIdx) : (Enc.idxW h >>> (30 : BitVec 64).toNat &&& 1) = bw (h.isWide = true) := by
  have hwl : h.word.toNat < 2 ^ 32 := h.word.toNat_lt
  have hW : (Enc.idxW h).toNat = h.word.toNat := by simp [Enc.idxW]
  apply BitVec.eq_of_toNat_eq
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, and_mask_nat _ 1 (by decide),
    show (30 : BitVec 64).toNat = 30 from rfl, BitVec.toNat_ushiftRight, hW, Nat.shiftRight_eq_div_pow]
  by_cases hh : h.isWide = true
  · have : h.word.toNat / 2 ^ 30 % 2 = 1 := by
      simp [Idx.isWide] at hh; have := congrArg UInt32.toNat hh; simpa [UInt32.toNat_div, UInt32.toNat_mod] using this
    simp [bw, hh, this]
  · have : h.word.toNat / 2 ^ 30 % 2 = 0 := by
      simp [Idx.isWide] at hh
      have h' : ¬ (h.word.toNat / 1073741824 % 2 = 1) := fun e => hh (UInt32.toNat_inj.mp (by simpa [UInt32.toNat_div, UInt32.toNat_mod] using e))
      omega
    simp [bw, hh, this]

theorem wide_tag (h : EIdx) (hw : h.isWide = true) : h.tag = 4 := by simp [Idx.tag, hw]

/-- What the memory says about a wide handle's app table: the descriptor's count pointer, the count `n`, the
top word, and (when the index is live) the record. -/
theorem aw_facts {C : Ctx} {s : AState} {t : PState σ} (hsr : SR C s t) (h : EIdx) (hw : h.isWide = true) :
    let tr := h.tier.toNat
    let g := C.L.geo 13 tr
    let n := (appsAt s.store tr).nodes.size
    n < 2 ^ 30 ∧ g.KH.toNat + 32 * n < 2 ^ 64 ∧
    (t.memaddrs (descAddr C.L 13 tr + 24) ∧ t.memory (descAddr C.L 13 tr + 24) = .word g.C) ∧
    (t.memaddrs g.C ∧ t.memory g.C = .word (BitVec.ofNat 64 n)) ∧
    (t.memaddrs (g.C + 8) ∧ t.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (32 * n))) ∧
    (h.idxNat < n → (tr = 0 ∨ s.store.scratchOn = true) → ∃ f a, s.store.viewApp h = some (f, a) ∧
      Words t (g.KH + BitVec.ofNat 64 (32 * h.idxNat)) (Enc.encApp ⟨f, a⟩)) := by
  intro tr g n
  have htl := Idx.tier_lt h
  have hR := hsr.rep.e
  have hTW : TabAtW t C.L 13 tr Enc.encApp dWN (appsAt s.store tr) (mkW h.tier) := by
    rcases (by omega : tr = 0 ∨ tr = 1) with h0 | h0
    · have e0 : h.tier = 0 := UInt32.toNat_inj.mp (by rw [show (0 : UInt32).toNat = 0 from rfl]; exact h0)
      have : appsAt s.store tr = s.store.pers.apps := by simp [appsAt, h0]
      rw [this, e0]; show TabAtW t C.L 13 tr _ _ _ _; rw [h0]; exact hR.p4
    · have e1 : h.tier = 1 := UInt32.toNat_inj.mp (by rw [show (1 : UInt32).toNat = 1 from rfl]; exact h0)
      have : appsAt s.store tr = s.store.scr.apps := by simp [appsAt, h0]
      rw [this, e1]; show TabAtW t C.L 13 tr _ _ _ _; rw [h0]; exact hR.s4
  obtain ⟨⟨hdesc, hcap, rows, ders, slots, hu, hRv⟩, hKA, hKD⟩ := hTW
  obtain ⟨b', hT⟩ := hRv.vtL
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have hle : rows.length ≤ g.cap := hT.le
  have hcap' : g.cap < 2 ^ 30 := hcap
  have hrows : rows = (appsAt s.store tr).nodes.toList := hRv.rel.nodes.symm
  have hn : rows.length = n := by rw [hrows]; simp [n]
  obtain ⟨n', hn', k1, k2, k3⟩ := hKA
  have hcnt : t.memory g.C = .word (BitVec.ofNat 64 rows.length) := hT.cnt.2
  have hn'c : n' ≤ g.cap := hn'
  have en : n' = rows.length := by
    rw [k1] at hcnt; injection hcnt with e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)] at this; exact this
  have h4 : 4 * g.cap ≤ g.kcap := hKD.1
  have hnl : n < 2 ^ 30 := by omega
  refine ⟨hnl, by omega, ?_, ⟨hT.cnt.1, by rw [hcnt, hn]⟩, ⟨hT.top.1, by rw [k2, en, hn]⟩, ?_⟩
  · have d3 := hdesc 3 (by decide)
    exact ⟨d3.1, d3.2⟩
  · intro hi hlive
    have hi' : h.idxNat < rows.length := by omega
    obtain ⟨P, a1, a2, a3, a4, a5, _, _⟩ := hT.row h.idxNat hi'
    have eP : P = g.KH + BitVec.ofNat 64 (32 * h.idxNat) := by
      rw [k3 _ (by omega)] at a3; injection a3 with e; exact e.symm
    have hix : rows[h.idxNat] = (appsAt s.store tr).nodes[h.idxNat]'(by omega) := by subst hrows; simp
    refine ⟨rows[h.idxNat].f, rows[h.idxNat].a, ?_, ?_⟩
    · have hget : (appsAt s.store tr).nodes[h.idxNat]? = some rows[h.idxNat] := by
        rw [hix]; exact Array.getElem?_eq_getElem _
      simp only [EStore.viewApp, EStore.persGetApp, ETables.getApp, hw, ↓reduceIte, Tbl.node?, Idx.isPersistent, beq_iff_eq]
      by_cases h0 : h.tier = 0
      · have : tr = 0 := by simp [tr, h0]
        rw [ite_eq_left h0]; simp only [appsAt, this, ↓reduceIte] at hget; rw [hget]; rfl
      · have : tr ≠ 0 := by intro e; apply h0; exact UInt32.toNat_inj.mp (by simpa [tr] using e)
        have hon : s.store.scratchOn = true := by rcases hlive with e | e; exact absurd e this; exact e
        rw [ite_eq_right h0, ite_eq_left hon]; simp only [appsAt, this, ↓reduceIte] at hget; rw [hget]; rfl
    · rw [← eP]; exact a5

theorem Env.get_kill_of (Γ : Env) (xs : List MlS) (y : MlS) (hy : y ∉ xs) : (Γ.kill xs).get y = Γ.get y := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    obtain ⟨x, v⟩ := p
    simp only [Env.kill, List.filter_cons]
    split
    · simp only [Env.get]; split
      · rfl
      · exact ih
    · rename_i hx
      simp only [Env.get]
      have : y ≠ x := by intro e; subst e; exact hy (by simpa using hx)
      rw [ite_eq_right this]; exact ih

/-! ## Steps -/

theorem step_skipW {P : PState σ → Prop} : Step P .skip P := by
  intro t ht
  right; rw [evaluateHOLFiniteState_eq_evaluate_def]; exact ⟨rfl, ht⟩

theorem step_hangW {P Q : PState σ → Prop} : Step P hang Q := fun t _ => Or.inl (hang_stop t)

theorem step_ifW {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {Q : PState σ → Prop} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    (h1 : w ≠ 0 → Step (Inv C s Γ M D) c1 Q) (h2 : w = 0 → Step (Inv C s Γ M D) c2 Q) :
    Step (Inv C s Γ M D) (.ite e c1 c2) Q := by
  intro t ht
  rw [ite_word t e c1 c2 w (inv_ev ht he)]
  by_cases hw : w ≠ 0
  · rw [ite_eq_left hw]; exact h1 hw t ht
  · rw [ite_eq_right hw]; exact h2 (by simpa using hw) t ht

/-- A load from a word every state representing `s` holds. -/
theorem step_loadSR {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x : MlS) (e : ExpHOL 64)
    (a v : BitVec 64) (hx : x ∈ D) (he : sev Γ e = some a)
    (hm : ∀ t : PState σ, SR C s t → t.memaddrs a ∧ t.memory a = .word v) :
    Step (Inv (σ := σ) C s Γ M D) (.assign .local x (.load .one e)) (Inv C s ((x, v) :: Γ) M D) := by
  intro t ht
  obtain ⟨w0, h0⟩ := ht.decl x hx
  have hmm := hm t ht.sr
  rw [ConsLoop.assign_local t x _ v w0 (by rw [eval_load_word t _ _ (inv_ev ht he) hmm.1, hmm.2]) h0]
  exact Or.inr ⟨rfl, inv_set ht x _⟩

theorem step_pure {P Q : PState σ → Prop} {c : ProgHOL 64} {p : Prop} (h : p → Step P c Q) :
    Step (fun t => P t ∧ p) c Q := fun t ⟨ht, hp⟩ => h hp t ht

theorem step_mono' {P Q Q' : PState σ → Prop} {c : ProgHOL 64} (h : Step P c Q) (hQ : ∀ t, Q t → Q' t) :
    Step P c Q' := step_mono h (fun _t ht => ht) hQ

theorem descAddr13 (C : Ctx) (tr : Nat) (htr : tr < 2) :
    C.L.DIR + (BitVec.ofNat 64 tr * 19 + 13) <<< (6 : BitVec 64).toNat + 24 = descAddr C.L 13 tr + 24 := by
  unfold descAddr
  rcases (by omega : tr = 0 ∨ tr = 1) with rfl | rfl <;> rfl

/-- The locals `eViewAW` writes. -/
def awOut : List MlS := [lRp, lDn, lDc, lDi, lDt]

/-- `eViewAW` at a wide handle: the twin's view is an `app` whose fields are at `rp`. -/
theorem step_viewAW {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (h : EIdx) (hw : h.isWide = true)
    (hdh : Γ.get lDh = some (Enc.idxW h)) (hfl : Γ.get lFle = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lDt ∈ D ∧ lDi ∈ D ∧ lDc ∈ D ∧ lDn ∈ D ∧ lRp ∈ D) :
    Step (Inv (σ := σ) C s Γ M D) eViewAW (fun t' => ∃ f a P, s.store.viewApp h = some (f, a) ∧
      Inv C s ((lRp, P) :: Γ.kill awOut) ((P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: M) D t') := by
  obtain ⟨dDt, dDi, dDc, dDn, dRp⟩ := hD
  have htl := Idx.tier_lt h
  let tr := h.tier.toNat
  let i := h.idxNat
  let g := C.L.geo 13 tr
  let n := (appsAt s.store tr).nodes.size
  have hi30 : i < 2 ^ 30 := by
    simp only [i, Idx.idxNat, Idx.index, hw, ↓reduceIte]; simp [UInt32.toNat_mod]; omega
  -- the facts hold in every representing state; `n`, `g` are the twin's
  have F := fun (t : PState σ) (hs : SR C s t) => aw_facts hs h hw
  intro t0 ht0
  obtain ⟨hnl0, hkn0, -⟩ := F t0 ht0.sr
  have hnl : n < 2 ^ 30 := hnl0
  have hkn : g.KH.toNat + 32 * n < 2 ^ 64 := hkn0
  refine (?_ : Step (Inv (σ := σ) C s Γ M D) eViewAW (fun t' => ∃ f a P, s.store.viewApp h = some (f, a) ∧
      Inv C s ((lRp, P) :: Γ.kill awOut) ((P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: M) D t')) t0 ht0
  clear t0 ht0
  -- dt, di
  let Γ1 : Env := (lDt, BitVec.ofNat 64 tr) :: Γ
  let Γ2 : Env := (lDi, BitVec.ofNat 64 i) :: Γ1
  have s1 : Step (Inv (σ := σ) C s Γ M D) (.assign .local lDt (.shift .lsr (vv lDh) (.const 31))) (Inv C s Γ1 M D) :=
    step_assignI lDt _ _ dDt (by simp only [sev, vv, hdh]; simp only [Option.map_some]; rw [idxW_tier]; rfl)
  have s2 : Step (Inv (σ := σ) C s Γ1 M D) (.assign .local lDi (.op .and [vv lDh, .const 0x3fffffff])) (Inv C s Γ2 M D) :=
    step_assignI lDi _ _ dDi (by
      simp only [sev, vv, Γ1, Env.get, show lDh ≠ lDt from by decide, ↓reduceIte, hdh, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      rw [idxW_idxW h hw])
  -- the on-flag: afterwards `tr = 0 ∨ scratchOn`
  have hfl2 : Γ2.get lFle = some C.FLe := by
    simp only [Γ2, Γ1, Env.get, show lFle ≠ lDi from by decide, show lFle ≠ lDt from by decide, ↓reduceIte]; exact hfl
  have s3 : Step (Inv (σ := σ) C s Γ2 M D)
      (.ite (vv lDt) (.seq (.assign .local lDc (.load .one (vv lFle))) (.ite (vv lDc) .skip hang)) .skip)
      (fun t => Inv C s (Γ2.kill [lDc]) M D t ∧ (tr = 0 ∨ s.store.scratchOn = true)) := by
    refine step_ifW (vv lDt) (BitVec.ofNat 64 tr) (by simp [sev, vv, Γ2, Γ1, Env.get, show lDt ≠ lDi from by decide])
      (fun hn => ?_) (fun hz => ?_)
    · have h1 : tr = 1 := by
        rcases (by omega : tr = 0 ∨ tr = 1) with e | e
        · exact absurd (by rw [e]; rfl) hn
        · exact e
      refine step_seq (step_loadSR lDc (vv lFle) C.FLe (if s.store.scratchOn then 1 else 0) dDc
        (by simp [sev, vv, hfl2]) (fun t hs => hs.rep.e.fl)) ?_
      refine step_ifW (vv lDc) (if s.store.scratchOn then 1 else 0) (by simp [sev, vv, Env.get]) (fun hon => ?_)
        (fun _ => step_hangW)
      have hon' : s.store.scratchOn = true := by
        cases c : s.store.scratchOn
        · rw [c] at hon; exact absurd rfl hon
        · rfl
      refine step_mono' step_skipW (fun t ht => ⟨inv_envMono ht (fun x v hx => ?_), Or.inr hon'⟩)
      obtain ⟨hx1, hx2⟩ := Env.get_kill _ _ x v hx
      simp only [Env.get]; rw [ite_eq_right (by simpa using hx1)]; exact hx2
    · have h0 : tr = 0 := by
        have := congrArg BitVec.toNat hz; rw [toNat_ofNat_lt _ (by omega)] at this; exact this
      refine step_mono' step_skipW (fun t ht => ⟨inv_envMono ht (fun x v hx => (Env.get_kill _ _ x v hx).2), Or.inl h0⟩)
  -- the rest, given the on-flag
  let Γ3 : Env := Γ2.kill [lDc]
  have g3 : ∀ y, y ≠ lDc → Γ3.get y = Γ2.get y := fun y hy => Env.get_kill_of _ _ _ (by simpa using hy)
  have g3dir : Γ3.get lDir = some C.L.DIR := by
    rw [g3 _ (by decide)]; simp only [Γ2, Γ1, Env.get, show lDir ≠ lDi from by decide, show lDir ≠ lDt from by decide,
      ↓reduceIte]; exact hdir
  have g3dt : Γ3.get lDt = some (BitVec.ofNat 64 tr) := by
    rw [g3 _ (by decide)]; simp [Γ2, Γ1, Env.get, show lDt ≠ lDi from by decide]
  have g3di : Γ3.get lDi = some (BitVec.ofNat 64 i) := by rw [g3 _ (by decide)]; simp [Γ2, Env.get]
  have rest : (tr = 0 ∨ s.store.scratchOn = true) → Step (Inv (σ := σ) C s Γ3 M D)
      (.seq (.assign .local lDc (.load .one (.op .add [.op .add [vv lDir,
        .shift .lsl (.op .add [.panop .mul [vv lDt, .const 19], .const 13]) (.const 6)], .const 24])))
      (.seq (.assign .local lDn (.load .one (vv lDc)))
      (.seq (.ite (.cmp .lower (vv lDi) (vv lDn)) .skip hang)
      (.seq (.assign .local lRp (.load .one (.op .add [vv lDc, .const 8])))
      (.assign .local lRp (.op .sub [vv lRp, .shift .lsl (.op .sub [vv lDn, vv lDi]) (.const 5)]))))))
      (fun t' => ∃ f a P, s.store.viewApp h = some (f, a) ∧
        Inv C s ((lRp, P) :: Γ.kill awOut) ((P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: M) D t') := by
    intro hlive
    let Γ4 : Env := (lDc, g.C) :: Γ3
    let Γ5 : Env := (lDn, BitVec.ofNat 64 n) :: Γ4
    refine step_seq (step_loadSR (Γ := Γ3) lDc _ (descAddr C.L 13 tr + 24) g.C dDc ?_ (fun t hs => (F t hs).2.2.1)) ?_
    · simp only [sev, vv, g3dir, g3dt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        show (6 : BitVec 64).toNat < 64 from by decide, ↓reduceIte, Option.map_some]
      rw [descAddr13 C tr htl]
    refine step_seq (step_loadSR (Γ := Γ4) lDn _ g.C (BitVec.ofNat 64 n) dDn (by simp [sev, vv, Γ4, Env.get])
      (fun t hs => (F t hs).2.2.2.1)) ?_
    have g5di : Γ5.get lDi = some (BitVec.ofNat 64 i) := by
      simp only [Γ5, Γ4, Env.get, show lDi ≠ lDn from by decide, show lDi ≠ lDc from by decide, ↓reduceIte]; exact g3di
    have hlt : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → (BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b) := by
      intro a b ha hb; rw [BitVec.lt_def, toNat_ofNat_lt _ ha, toNat_ofNat_lt _ hb]
    refine step_seq (Q := fun t => Inv C s Γ5 M D t ∧ i < n)
      (step_ifW (.cmp .lower (vv lDi) (vv lDn)) (if i < n then 1 else 0) ?_
        (fun hin => step_mono' step_skipW (fun t ht => ⟨ht, ?_⟩)) (fun _ => step_hangW)) (step_pure fun hin' => ?_)
    · have g5dn : Γ5.get lDn = some (BitVec.ofNat 64 n) := by simp [Γ5, Env.get]
      have g4di : Γ4.get lDi = some (BitVec.ofNat 64 i) := by
        simp only [Γ4, Env.get, show lDi ≠ lDc from by decide, ↓reduceIte]; exact g3di
      have hs : sev Γ5 (.cmp .lower (vv lDi) (vv lDn)) =
          some (if BitVec.ofNat 64 i < BitVec.ofNat 64 n then 1 else 0) := by
        simp only [sev, vv, Option.bind_eq_bind]; rw [g5di, g5dn]
        simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      rw [hs]
      by_cases e : i < n
      · simp [e, (hlt i n (by omega) (by omega)).mpr e]
      · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 n := fun x => e ((hlt i n (by omega) (by omega)).mp x)
        simp [e, this]
    · by_cases e : i < n
      · exact e
      · simp [e] at hin
    let P0 := g.KH + BitVec.ofNat 64 (32 * n)
    let P := g.KH + BitVec.ofNat 64 (32 * i)
    let Γ6 : Env := (lRp, P0) :: Γ5
    refine step_seq (step_loadSR (Γ := Γ5) lRp _ (g.C + 8) P0 dRp
      (by simp [sev, vv, Γ5, Γ4, Env.get, show lDc ≠ lDn from by decide]) (fun t hs => (F t hs).2.2.2.2.1)) ?_
    have hP : P0 - (BitVec.ofNat 64 n - BitVec.ofNat 64 i) <<< (5 : BitVec 64).toNat = P := by
      have es : BitVec.ofNat 64 n - BitVec.ofNat 64 i = BitVec.ofNat 64 (n - i) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
        omega
      rw [es, show (5 : BitVec 64).toNat = 5 from rfl, shl_ofNat _ _ (by omega),
        show 2 ^ 5 * (n - i) = 32 * (n - i) by omega]
      show g.KH + BitVec.ofNat 64 (32 * n) - BitVec.ofNat 64 (32 * (n - i)) = g.KH + BitVec.ofNat 64 (32 * i)
      rw [show BitVec.ofNat 64 (32 * n) = BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (32 * (n - i)) by
        rw [← BitVec.ofNat_add]; congr 1; omega, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    refine step_mono' (step_assignI (Γ := Γ6) lRp _ P dRp ?_) ?_
    · simp only [sev, vv, Γ6, Γ5, Env.get, ↓reduceIte, show lDn ≠ lRp from by decide, show lDi ≠ lRp from by decide,
        show lDi ≠ lDn from by decide, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        show (5 : BitVec 64).toNat < 64 from by decide]
      rw [show Γ4.get lDi = some (BitVec.ofNat 64 i) by
        simp only [Γ4, Env.get, show lDi ≠ lDc from by decide, ↓reduceIte]; exact g3di]
      simp only [Option.map_some, Option.bind_some, Option.some.injEq]; exact hP
    intro t ht
    obtain ⟨f, a, hv, hW⟩ := (F t ht.sr).2.2.2.2.2 hin' hlive
    refine ⟨f, a, P, hv, ?_⟩
    have w0 := hW 0 (by simp [Enc.encApp]); have w1 := hW 1 (by simp [Enc.encApp])
    simp only [Nat.mul_zero, BitVec.add_zero] at w0
    refine ⟨ht.sr, fun y v hy => ?_, fun b v hb => ?_, ht.decl⟩
    · apply ht.env
      simp only [Env.get] at hy ⊢
      split at hy
      · rename_i e; subst e; simpa using hy
      · rename_i e
        obtain ⟨hy1, hy2⟩ := Env.get_kill _ _ y v hy
        simp only [awOut, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy1
        obtain ⟨_, n1, n2, n3, n4⟩ := hy1
        rw [ite_eq_right e]
        simp only [Γ6, Γ5, Γ4, Env.get, ite_eq_right e, ite_eq_right n1, ite_eq_right n2]
        rw [g3 _ n2]; simp only [Γ2, Γ1, Env.get, ite_eq_right n3, ite_eq_right n4]; exact hy2
    · simp only [List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · simp only [Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact w0
      · simp only [Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact w1
      · exact ht.mem b v hb
  refine step_seq s1 (step_seq s2 (step_seq s3 ?_))
  intro t ⟨ht, hl⟩
  exact rest hl t ht

end

end ConPanqueque.T
