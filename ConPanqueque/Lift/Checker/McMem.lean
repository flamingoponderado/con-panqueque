import ConPanqueque.Lift.Checker.MInv

/-!
# the machine's memory while it runs

**`MW`**: the invariant `MInv` opened, for a running machine: the objects `σ`, the next free index `mp` (as the function that works on the area knows it; the cell `G_MP` may lag behind), the
epoch and the shift of the tables.  **`MW.frame`**: only the words of `MUse` matter.  **`MW.add`**: what was written in the free part becomes an object.  **`MW.poke`**: the words of an object
change, and still say what the ghost says.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF)
open NM (clo slot)

/-- The words that the machine's objects and tables read, when the next free index is `mp`. -/
def MUse (mp : Nat) (q : W) : Prop := (265214230528 ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * mp) ∨ (269509197824 ≤ q.toNat ∧ q.toNat < 272730488832) ∨
  (272730554368 ≤ q.toNat ∧ q.toNat < 273804165120) ∨ q = MEPc ∨ q = MDc ∨ q = MSHc ∨ q = MTNc

section
variable {C : Ctx} {m m' : W → W} {lo hi : Nat} (h : ∀ q : W, lo ≤ q.toNat → q.toNat < hi → m' q = m q)
include h

theorem mr64 {a : Nat} (ha : a < 2 ^ 63) (h1 : lo ≤ a) (h2 : a < hi) : ld64 C m' (BitVec.ofNat 64 a) = ld64 C m (BitVec.ofNat 64 a) := by
  unfold ld64; rw [h _ (by rw [ofA ha]; exact h1) (by rw [ofA ha]; exact h2)]
theorem mr32 {a : Nat} (ha : a < 2 ^ 63) (h0 : lo % 8 = 0) (h1 : lo ≤ a) (h2 : a < hi) (h3 : a % 4 = 0) : ld32 C m' (BitVec.ofNat 64 a) = ld32 C m (BitVec.ofNat 64 a) := by
  have e := ofA ha
  exact Memo.ld32_congr (by rw [e]; exact h3) (h _ (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega) (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega))
theorem mr8 {a : Nat} (ha : a < 2 ^ 63) (h0 : lo % 8 = 0) (h1 : lo ≤ a) (h2 : a < hi) : ld8 C m' (BitVec.ofNat 64 a) = ld8 C m (BitVec.ofNat 64 a) := by
  have e := ofA ha
  exact ld8_congr (h _ (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega) (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega))
end

/-- **The machine's memory while it runs.** -/
structure MW (C : Ctx) (σ : MSt) (mp : Nat) (ep sh : W) (m : W → W) (I : IdMap) (s : State) : Prop where
  fix : MFix C m I s
  epc : ld64 C m MEPc = some ep
  shc : ld64 C m MSHc = some sh
  mdc : ld64 C m MDc = some 1
  ep0 : ep ≠ 0
  ep1 : ep.toNat % 2 ^ 32 = 0
  ep2 : ep.toNat < 2 ^ 63
  shv : sh = 46 ∨ sh = 52
  old : MOld C m ep
  lo : 229376 ≤ mp
  hi : mp ≤ 520093760
  obj : MObjs C m I s σ mp
  dyn : MDyn C m I s σ ep

/-- `σ` with the object `e` at `i`. -/
def MSt.set (σ : MSt) (i : Nat) (e : MEnt) : MSt := fun j => if j = i then some e else σ j

theorem MSt.set_self (σ : MSt) (i : Nat) (e : MEnt) : σ.set i e i = some e := by unfold MSt.set; exact ite_eq_left rfl
theorem MSt.set_ne (σ : MSt) {i j : Nat} (e : MEnt) (h : j ≠ i) : σ.set i e j = σ j := by unfold MSt.set; exact ite_eq_right h

section
variable {C : Ctx} {σ : MSt} {mp : Nat} {ep sh : W} {m m' : W → W} {I : IdMap} {s : State}

/-- **The invariant from the opened view.** -/
theorem MW.inv (h : MW C σ mp ep sh m I s) (hp : ld64 C m MPc = some (nw mp)) : MInv C ⟨σ, true⟩ m I s := by
  have e : (nw mp).toNat = mp := nw_toNat (by have := h.hi; omega)
  exact ⟨h.fix, σ, nw mp, ep, sh, 1, .refl _, hp, h.epc, h.shc, h.mdc, rfl, fun q => (by cases q), h.ep1, h.ep2, fun _ => h.shv, h.old,
    fun _ => ⟨h.ep0, by rw [e]; exact h.hi⟩, .inl (by rw [e]; exact h.hi), fun _ _ => by rw [e]; exact ⟨h.lo, h.obj, h.dyn⟩⟩

/-- **The invariant of a running machine, opened.** -/
theorem MInv.open {p : MStore} (h : MInv C p m I s) (hr : p.md = true) :
    ∃ σ mp ep sh, p.at_.Le σ ∧ MW C σ mp ep sh m I s ∧ ld64 C m MPc = some (nw mp) := by
  obtain ⟨σ, mp, ep, sh, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h.rd
  rw [hr] at a6; subst a6
  obtain ⟨b1, b2⟩ := a12 hr
  obtain ⟨b3, b4, b5⟩ := a14 b1 b2
  exact ⟨σ, mp.toNat, ep, sh, a1, ⟨h.fix, a3, a4, a5, b1, a8, a9, a10 b1, a11, b3, b2, b4, b5⟩, by rw [a2]; congr 1; exact BitVec.eq_of_toNat_eq (by rw [nw, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt mp.isLt).symm)⟩

/-- **Only the words of `MUse` matter.** -/
theorem MW.frame (h : MW C σ mp ep sh m I s) (hwf : s.WF) (hm : ∀ q, MUse mp q → m' q = m q) : MW C σ mp ep sh m' I s := by
  have hhi := h.hi
  have r1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 265214230528 + 8 * mp → m' q = m q := fun q a b => hm q (.inl ⟨a, b⟩)
  have r2 : ∀ q : W, 269509197824 ≤ q.toNat → q.toNat < 272730488832 → m' q = m q := fun q a b => hm q (.inr (.inl ⟨a, b⟩))
  have r3 : ∀ q : W, 272730554368 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q (.inr (.inr (.inl ⟨a, b⟩)))
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by unfold ld64; rw [hm c (.inr (.inr (.inr hc)))]
  exact ⟨h.fix.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r2 (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r3 (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r3 (by omega) (by omega) (by omega) (by omega) (by omega)) (g _ (.inr (.inr (.inr rfl))))
      (fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r3 (by omega) (by omega) (by omega) (by omega) (by omega),
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr (.inl rfl)))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    h.old.congr (fun j hj => mr64 r2 (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega)) fun j hj => mr64 r2 (by omega) (by omega) (by omega),
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega),
    h.dyn.mono (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf (fun j hj => mr64 r2 (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega))
      fun j hj => mr64 r2 (by omega) (by omega) (by omega)⟩

theorem MW.free (h : MW C σ mp ep sh m I s) {i : Nat} (hi : mp ≤ i) : σ i = none := by
  cases e : σ i with
  | none => rfl
  | some x => have := h.obj.rng i x e; omega

theorem MSt.le_set {σ : MSt} {i : Nat} (e : MEnt) (h : σ i = none) : σ.Le (σ.set i e) := fun j x q => by
  rw [MSt.set_ne]
  · exact q
  · rintro rfl; rw [h] at q; exact nomatch q

theorem MW.leSet (h : MW C σ mp ep sh m I s) (e : MEnt) : σ.Le (σ.set mp e) := MSt.le_set e (h.free (Nat.le_refl _))

/-- **What was written at the next free index becomes an object.** -/
theorem MW.add (h : MW C σ mp ep sh m I s) (hwf : s.WF) {e : MEnt} (hz : 0 < e.sz) {mp' : Nat} (hc : mp + e.sz ≤ mp') (hc' : mp' ≤ 520093760) (ho : ObjOK C (σ.set mp e) m I s mp e) :
    MW C (σ.set mp e) mp' ep sh m I s := by
  have hle := h.leSet e
  refine { h with lo := by have := h.lo; omega, hi := hc', obj := ⟨fun i x q => ?_, fun i x q => ?_, fun i j x y q q' hij => ?_⟩, dyn := h.dyn.mono hle (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl }
  · by_cases c : i = mp
    · subst c; rw [MSt.set_self] at q; obtain rfl := Option.some.inj q; exact ho
    · rw [MSt.set_ne _ _ c] at q
      exact (h.obj.ok i x q).mono hle (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun _ _ => rfl
  · by_cases c : i = mp
    · subst c; rw [MSt.set_self] at q; obtain rfl := Option.some.inj q; exact ⟨h.lo, hz, hc⟩
    · rw [MSt.set_ne _ _ c] at q
      have := h.obj.rng i x q; omega
  · by_cases c : i = mp
    · subst c
      rw [MSt.set_ne _ _ (by omega)] at q'
      have := h.obj.rng j y q'; omega
    · rw [MSt.set_ne _ _ c] at q
      by_cases c' : j = mp
      · subst c'; exact (h.obj.rng i x q).2.2
      · rw [MSt.set_ne _ _ c'] at q'; exact h.obj.sep i j x y q q' hij

/-- The next free index may be larger. -/
theorem MW.skip (h : MW C σ mp ep sh m I s) {mp' : Nat} (h1 : mp ≤ mp') (h2 : mp' ≤ 520093760) : MW C σ mp' ep sh m I s :=
  { h with lo := by have := h.lo; omega, hi := h2, obj := ⟨h.obj.ok, fun i e q => by have := h.obj.rng i e q; omega, h.obj.sep⟩ }

/-- **The words of the object `i` change**, and they still say what the ghost says. -/
theorem MW.poke (h : MW C σ mp ep sh m I s) (hwf : s.WF) {i : Nat} {e : MEnt} (hi : σ i = some e)
    (hm : ∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + e.sz)) → m' q = m q) (ho : ObjOK C σ m' I s i e) : MW C σ mp ep sh m' I s := by
  have hr := h.obj.rng i e hi
  have hhi := h.hi
  -- the memory with the old words of the object
  have r2 : ∀ q : W, 269509197824 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q (by omega)
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by
    unfold ld64; rw [hm c fun x => ?_]
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    have e4 : MTNc.toNat = 68719479416 := rfl
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  refine ⟨h.fix.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r2 (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) (g _ (.inr (.inr (.inr rfl))))
      (fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega),
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr (.inl rfl)))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    h.old.congr (fun j hj => mr64 r2 (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega)) fun j hj => mr64 r2 (by omega) (by omega) (by omega),
    h.lo, h.hi, ⟨fun j x q => ?_, h.obj.rng, h.obj.sep⟩,
    h.dyn.mono (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf (fun j hj => mr64 r2 (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega))
      fun j hj => mr64 r2 (by omega) (by omega) (by omega)⟩
  by_cases c : j = i
  · subst c; rw [hi] at q; obtain rfl := Option.some.inj q; exact ho
  have hr' := h.obj.rng j x q
  refine (h.obj.ok j x q).mono (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun k hk => ?_
  have hs : j + x.sz ≤ i ∨ i + e.sz ≤ j := by
    rcases Nat.lt_or_gt_of_ne c with c | c
    · exact .inl (h.obj.sep j i x e q hi c)
    · exact .inr (h.obj.sep i j e x hi q c)
  exact mr32 (lo := 265214230528 + 8 * j) (hi := 265214230528 + 8 * (j + x.sz)) (fun q a b => hm q (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### The tables -/

/-- A mask that keeps the number of a row, at the scale of a table. -/
theorem and_scale {n k j : Nat} (hj : j < 2 ^ n) : (2 ^ k * (2 ^ n + j)) &&& (2 ^ k * (2 ^ n - 1)) = 2 ^ k * j := by
  rw [Nat.mul_comm, Nat.mul_comm _ (2 ^ n - 1), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hj, Nat.shiftLeft_eq, Nat.mul_comm]

theorem nbA_nat {j : Nat} (h : j < 2 ^ 28) : (nbA j).toNat = 269509197824 + 8 * j := ofA (by omega)
theorem mtA_nat {j : Nat} (h : j < 2 ^ 18) : (mtA j).toNat = 271656681472 + 8 * j := ofA (by omega)
theorem vcA_nat {j : Nat} (h : j < 2 ^ 19) : (vcA j).toNat = 271925116928 + 8 * j := ofA (by omega)
theorem tiA_nat {j : Nat} (h : j < 2 ^ 27) : (tiA j).toNat = 272193552384 + 4 * j := ofA (by omega)
theorem tpA_nat {j : Nat} (h : j < 2 ^ 27) : (tpA j).toNat = 273267294208 + 4 * j := ofA (by omega)
theorem otA_nat {j : Nat} (h : j < 4096) : (otA j).toNat = 272730423296 + j := ofA (by omega)
theorem mrA_nat {j k : Nat} (h : j < 1024) (hk : k < 32) : (mrA j k).toNat = 272730554368 + 32 * j + k := ofA (by omega)

/-- The place of a node in the table of cells. -/
theorem nbA_node {x : W} {j : Nat} (hj : j < 2 ^ 27) (hx : x = BitVec.ofNat 64 (2 ^ 31 + 16 * j)) : (269509197824 : W) + (x >>> (1 : Nat) &&& 1073741816) = nbA j := by
  apply BitVec.eq_of_toNat_eq
  have e : (x >>> (1 : Nat) &&& 1073741816).toNat = 2 ^ 3 * j := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx, BitVec.toNat_ofNat, show (2 ^ 31 + 16 * j) % 2 ^ 64 / 2 ^ 1 = 2 ^ 3 * (2 ^ 27 + j) by omega]
    exact and_scale (n := 27) (k := 3) hj
  rw [nbA_nat (by omega), BitVec.toNat_add, e, show (269509197824 : W).toNat = 269509197824 from rfl]; omega

/-- The place of a node in the table of the argument lists. -/
theorem tiA_node {x : W} {j : Nat} (hj : j < 2 ^ 27) (hx : x = BitVec.ofNat 64 (2 ^ 31 + 16 * j)) : (272193552384 : W) + (x >>> (2 : Nat) &&& 536870908) = tiA j := by
  apply BitVec.eq_of_toNat_eq
  have e : (x >>> (2 : Nat) &&& 536870908).toNat = 2 ^ 2 * j := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx, BitVec.toNat_ofNat, show (2 ^ 31 + 16 * j) % 2 ^ 64 / 2 ^ 2 = 2 ^ 2 * (2 ^ 27 + j) by omega]
    exact and_scale (n := 27) (k := 2) hj
  rw [tiA_nat hj, BitVec.toNat_add, e, show (272193552384 : W).toNat = 272193552384 from rfl]; omega

/-- A word whose upper half is the epoch. -/
theorem ep_or {ep r : W} (h : ep.toNat % 2 ^ 32 = 0) (hr : r.toNat < 2 ^ 32) : (ep ||| r).toNat = ep.toNat + r.toNat := by
  have h1 : ep.toNat = 2 ^ 32 * (ep.toNat / 2 ^ 32) := by omega
  rw [BitVec.toNat_or]
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt hr]

/-- The test `((w ^ ep) >>> 32) == 0`. -/
theorem ep_test {ep w : W} : (w ^^^ ep) >>> (32 : Nat) = 0 ↔ InEp ep w := by
  unfold InEp
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show _ = 0 ↔ _
  constructor
  · intro h
    have := congrArg (· ^^^ (ep.toNat / 2 ^ 32)) h
    simpa [Nat.xor_assoc] using this
  · intro h; rw [h]; exact Nat.xor_self _

/-- What is left of it. -/
theorem ep_low {ep w : W} (h : ep.toNat % 2 ^ 32 = 0) (hi : InEp ep w) : (w ^^^ ep).toNat = w.toNat % 2 ^ 32 := by
  unfold InEp at hi
  have h1 : w = ep ||| BitVec.ofNat 64 (w.toNat % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    have e : (BitVec.ofNat 64 (w.toNat % 2 ^ 32)).toNat = w.toNat % 2 ^ 32 := by rw [BitVec.toNat_ofNat]; omega
    rw [ep_or h (by rw [e]; omega), e]; omega
  have h2 : ep &&& BitVec.ofNat 64 (w.toNat % 2 ^ 32) = 0 := by
    apply BitVec.eq_of_toNat_eq
    have e : (BitVec.ofNat 64 (w.toNat % 2 ^ 32)).toNat = w.toNat % 2 ^ 32 := by rw [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_and, e]
    show _ = 0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases c : i < 32
    · have : ep.toNat = 2 ^ 32 * (ep.toNat / 2 ^ 32) := by omega
      rw [this, Nat.testBit_two_pow_mul]; simp; omega
    · rw [Nat.testBit_lt_two_pow (x := w.toNat % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  have h3 : w ^^^ ep = BitVec.ofNat 64 (w.toNat % 2 ^ 32) := by
    conv => lhs; rw [h1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (·.getLsbD i) h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
    revert this
    cases ep.getLsbD i <;> cases (BitVec.ofNat 64 (w.toNat % 2 ^ 32)).getLsbD i <;> simp
  rw [h3, BitVec.toNat_ofNat]; omega

/-- **One slot of the table of the closed nodes.** -/
theorem MW.nbPut (h : MW C σ mp ep sh m I s) (hwf : s.WF) {j n i z : Nat} (hj : j < 2 ^ 28) (hn : n < s.nodes.size) (hN : I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j)) (hc : ClosedN s n)
    (hi : i < 2 ^ 29) (ho : σ i = some ⟨.cell (clo (absN s.atoms s.nodes n) (s.atoms.inst 0) []), z⟩) (h1 : m' (nbA j) = ep ||| cref i) (hm : ∀ q, q ≠ nbA j → m' q = m q) :
    MW C σ mp ep sh m' I s := by
  have hhi := h.hi
  have ea := nbA_nat hj
  have hw : (ep ||| cref i).toNat = ep.toNat + (2 ^ 30 + i) := by rw [ep_or h.ep1 (by rw [cref_toNat (by omega)]; omega), cref_toNat (by omega)]
  have r1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 265214230528 + 8 * mp → m' q = m q := fun q a b => hm q fun e => by rw [e] at b; omega
  have r2 : ∀ q : W, 271656681472 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q fun e => by rw [e] at a; omega
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by
    unfold ld64; rw [hm c fun x => ?_]
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    have e4 : MTNc.toNat = 68719479416 := rfl
    rw [← x] at ea
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  have nb : ∀ k, k < 2 ^ 28 → k ≠ j → ld64 C m' (nbA k) = ld64 C m (nbA k) := fun k hk hne => by
    unfold ld64; rw [hm _ fun e => hne ?_]
    have := congrArg BitVec.toNat e; rw [ea, nbA_nat hk] at this; omega
  obtain ⟨w0, q0, -⟩ := h.old.nb j hj
  have qn : ld64 C m' (nbA j) = some (ep ||| cref i) := ld64_new q0 h1
  refine ⟨h.fix.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r2 (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) (g _ (.inr (.inr (.inr rfl))))
      (fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega),
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr (.inl rfl)))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    ⟨fun k hk => ?_, fun k hk => by rw [show ld64 C m' (mtA k) = _ from mr64 r2 (by omega) (by omega) (by omega)]; exact h.old.mt k hk,
      fun k hk => by rw [show ld64 C m' (vcA (2 * k)) = _ from mr64 r2 (by omega) (by omega) (by omega)]; exact h.old.vc k hk⟩,
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨fun k hk => ?_, fun k hk => by rw [show ld64 C m' (mtA k) = _ from mr64 r2 (by omega) (by omega) (by omega)]; exact h.dyn.mt k hk,
      fun k hk => by
        rw [show ld64 C m' (vcA (2 * k)) = _ from mr64 r2 (by omega) (by omega) (by omega), show ld64 C m' (vcA (2 * k + 1)) = _ from mr64 r2 (by omega) (by omega) (by omega)]
        exact h.dyn.vc k hk⟩⟩
  · by_cases c : k = j
    · subst c; exact ⟨_, qn, by rw [hw]; have := h.ep1; omega⟩
    · rw [nb k hk c]; exact h.old.nb k hk
  · by_cases c : k = j
    · subst c; exact ⟨_, qn, fun _ => ⟨n, i, z, hn, hN, hc, hi, by rw [hw]; have := h.ep1; omega, ho⟩⟩
    · rw [nb k hk c]; exact h.dyn.nb k hk

/-- **One slot of the memo**, with a row, or emptied. -/
theorem MW.mtPut (h : MW C σ mp ep sh m I s) (hwf : s.WF) {j : Nat} (hj : j < 2 ^ 18) {w : W} (hw : w.toNat / 2 ^ 32 ≤ ep.toNat / 2 ^ 32)
    (ho : InEp ep w → ∃ i e, i < 2 ^ 29 ∧ w.toNat % 2 ^ 32 = 2 ^ 30 + i ∧ σ i = some e ∧ ((∃ S tr, e.obj = .row S tr) ∨ ∃ V, e.obj = .crow V))
    (h1 : m' (mtA j) = w) (hm : ∀ q, q ≠ mtA j → m' q = m q) : MW C σ mp ep sh m' I s := by
  have hhi := h.hi
  have ea := mtA_nat hj
  have r1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 265214230528 + 8 * mp → m' q = m q := fun q a b => hm q fun e => by rw [e] at b; omega
  have r3 : ∀ q : W, 269509197824 ≤ q.toNat → q.toNat < 271656681472 → m' q = m q := fun q a b => hm q fun e => by rw [e] at b; omega
  have r2 : ∀ q : W, 271925116928 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q fun e => by rw [e] at a; omega
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by
    unfold ld64; rw [hm c fun x => ?_]
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    have e4 : MTNc.toNat = 68719479416 := rfl
    rw [← x] at ea
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  have mt : ∀ k, k < 2 ^ 18 → k ≠ j → ld64 C m' (mtA k) = ld64 C m (mtA k) := fun k hk hne => by
    unfold ld64; rw [hm _ fun e => hne ?_]
    have := congrArg BitVec.toNat e; rw [ea, mtA_nat hk] at this; omega
  obtain ⟨w0, q0, -⟩ := h.old.mt j hj
  have qn : ld64 C m' (mtA j) = some w := ld64_new q0 h1
  refine ⟨h.fix.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r2 (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) (g _ (.inr (.inr (.inr rfl))))
      (fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega),
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr (.inl rfl)))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    ⟨fun k hk => by rw [show ld64 C m' (nbA k) = _ from mr64 r3 (by omega) (by omega) (by omega)]; exact h.old.nb k hk, fun k hk => ?_,
      fun k hk => by rw [show ld64 C m' (vcA (2 * k)) = _ from mr64 r2 (by omega) (by omega) (by omega)]; exact h.old.vc k hk⟩,
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨fun k hk => by rw [show ld64 C m' (nbA k) = _ from mr64 r3 (by omega) (by omega) (by omega)]; exact h.dyn.nb k hk, fun k hk => ?_,
      fun k hk => by
        rw [show ld64 C m' (vcA (2 * k)) = _ from mr64 r2 (by omega) (by omega) (by omega), show ld64 C m' (vcA (2 * k + 1)) = _ from mr64 r2 (by omega) (by omega) (by omega)]
        exact h.dyn.vc k hk⟩⟩
  · by_cases c : k = j
    · subst c; exact ⟨_, qn, hw⟩
    · rw [mt k hk c]; exact h.old.mt k hk
  · by_cases c : k = j
    · subst c; exact ⟨_, qn, ho⟩
    · rw [mt k hk c]; exact h.dyn.mt k hk
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.MW.poke
#print axioms ConPanqueque.Lift.Stores.MW.mtPut
