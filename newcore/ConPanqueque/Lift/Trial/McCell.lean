import ConPanqueque.Lift.Trial.McKnot

/-!
# Trial: new objects

**`MPre.alloc`**: what was written behind the next free index becomes an object.  **`cloObj`**: the words of a cell with a node under an environment.  **`EPre.maskRd`**: a mask word 0 says
that the node uses no variable.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met)
open NM (MRed Eqv Eqvs Reach clo uses CloW)

variable {σ : Type}

/-- `G_MX`. -/
def MXc : W := 68719479320

theorem MPc_nat : MPc.toNat = 68719479296 := rfl
theorem MEPc_nat : MEPc.toNat = 68719479304 := rfl
theorem MDc_nat : MDc.toNat = 68719479312 := rfl
theorem MXc_nat : MXc.toNat = 68719479320 := rfl
theorem MSHc_nat : MSHc.toNat = 68719479408 := rfl
theorem MTNc_nat : MTNc.toNat = 68719479416 := rfl

/-- The words that the machine may write as it likes when the next free index is `mp`. -/
def MFreeW (mp : Nat) (q : W) : Prop := (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) ∨ q = MPc ∨ q = MXc

theorem MFreeW.own {mp : Nat} {q : W} (h : MFreeW mp q) : MaOwn q := by
  unfold MaOwn
  rcases h with h | rfl | rfl
  · omega
  · exact .inr (.inl (by decide))
  · exact .inr (.inl (by decide))

theorem MFreeW.not_use {mp : Nat} {q : W} (h : MFreeW mp q) (hq : MUse mp q) (hmp : mp ≤ 520093760) : False := by
  have e1 := MEPc_nat; have e2 := MDc_nat; have e3 := MSHc_nat; have e4 := MTNc_nat; have e5 := MPc_nat; have e6 := MXc_nat
  unfold MFreeW at h; unfold MUse at hq
  rcases h with h | rfl | rfl <;> rcases hq with q | q | q | q | q | q | q <;> first | omega | (rw [q] at h; omega) | (have := congrArg BitVec.toNat q; omega)

/-- The words of the machine do not meet the scratch stack. -/
theorem Keep.own {C : Ctx} {b : W} {m m' : W → W} (hb : b.toNat ≤ 148176371712) (h : ∀ q, ¬ MaOwn q → m' q = m q) : Keep C b m m' := fun a a1 a2 a3 =>
  ld32_congr a2 (h _ fun c => by
    have := Memo.align8_toNat a
    have e : SSBn = 143881404416 := rfl
    unfold MaOwn at c; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {v0 : Nat} {σm : MSt} {mp : Nat} {ep sh : W}

/-- **Only words of the machine were written.** -/
theorem MPre.own (hV : EnvN (lvlSvc hctx hD hX slot S)) (hI : MIn C T) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ MaOwn q → s'.mem q = s.mem q) (hW : MW C σm mp ep sh s'.mem I fs) (hp : ld64 C s'.mem MPc = some (nw mp)) (hle : ty.pool.ms.at_.Le σm) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s' I fs := by
  have hss := h.pre.ss
  have hb := h.pre.top
  have e : SSE = 148176367616 := rfl
  refine h.put hV hI hφ (fun q a _ _ => hm q a) ?_ hb (.own (by have := hb.hi; omega) hm) hW hp hle
  have h1 := hss.1
  rw [ld64, ite_eq_left hss.2] at h1
  rw [hm GSS fun c => c.not_scr.2 rfl]; exact Option.some.inj h1

/-- **A new object.** -/
theorem MPre.alloc (hV : EnvN (lvlSvc hctx hD hX slot S)) (hI : MIn C T) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hle : ty.pool.ms.at_.Le σm)
    (hW : MW C σm mp ep sh s.mem I fs) {e : MEnt} (hz : 0 < e.sz) {mp' : Nat} (hc : mp + e.sz ≤ mp') (hc' : mp' ≤ 520093760) (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ MFreeW mp q → s'.mem q = s.mem q) (hp : ld64 C s'.mem MPc = some (nw mp')) (ho : ObjOK C (σm.set mp e) s'.mem I fs mp e) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm.set mp e, true⟩) b s' I fs := by
  have h1 : MW C σm mp ep sh s'.mem I fs := hW.frame h.pre.wf fun q hq => hm q fun c => c.not_use hq hW.hi
  exact h.own hV hI hφ (fun q hq => hm q fun c => hq c.own) (h1.add h.pre.wf hz hc hc' ho) hp (hle.trans (h1.leSet e))
end

/-! ## Words of a new object -/

section
variable {C : Ctx} {m : W → W}

theorem ld32_of64 {a : W} {w : W} (ha : a.toNat % 8 = 0) (hd : C.dom a = true) (h : m a = w) (hlt : a.toNat < 2 ^ 63) :
    ld32 C m a = some (lo32 w) ∧ ld32 C m (a + 4) = some (hi32 w) := by
  have h4 : (4 : W).toNat = 4 := rfl
  have e4 : (a + 4).toNat = a.toNat + 4 := by rw [BitVec.toNat_add, h4]; omega
  have e1 : align8 a = a := align8_of_aligned a ha
  have e2 : align8 (a + 4) = a := BitVec.eq_of_toNat_eq (by have := Memo.align8_toNat (a + 4); rw [e4] at this; omega)
  refine ⟨by rw [ld32_eq C m (by omega), e1, ite_eq_left hd, ite_eq_left ha, h], ?_⟩
  rw [ld32_eq C m (by omega), e2, ite_eq_left hd, ite_eq_right (by omega), h]

/-- The two halves of a word. -/
theorem halves {x y : W} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) : lo32 (y <<< (32 : Nat) ||| x) = x ∧ hi32 (y <<< (32 : Nat) ||| x) = y := by
  have e : (y <<< (32 : Nat) ||| x).toNat = y.toNat * 2 ^ 32 + x.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [lo32, hi32, BitVec.toNat_ofNat, e] <;> omega

/-- **The words of a new cell**: a node under an environment, of a kind that says nothing about a result. -/
theorem cloObj {σm : MSt} {I : IdMap} {fs : State} {i a ii : Nat} {l : List NM.Val} {k e : W} (hi : i < 2 ^ 29) (hd : ∀ j, j < 4 → C.dom (align8 (MA i j)) = true)
    (hk : k = 0 ∨ k = 1 ∨ k = 4) (ha : a < fs.nodes.size) (hN : (I.N a).toNat < 2 ^ 32) (he : EnvM σm I fs e ii l) (he32 : e.toNat < 2 ^ 32)
    (h0 : m (MA i 0) = I.N a <<< (32 : Nat) ||| k) (h1 : m (MA i 2) = e) :
    ObjOK C σm m I fs i ⟨.cell (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l), 2⟩ := by
  have a0 := MA_toNat (i := i) (k := 0) (by omega)
  have a2 := MA_toNat (i := i) (k := 2) (by omega)
  have hk' : k.toNat < 2 ^ 32 := by rcases hk with rfl | rfl | rfl <;> decide
  have d0 : C.dom (MA i 0) = true := by have := hd 0 (by decide); rwa [align8_of_aligned _ (by omega)] at this
  have d2 : C.dom (MA i 2) = true := by have := hd 2 (by decide); rwa [align8_of_aligned _ (by omega)] at this
  obtain ⟨r0, r1⟩ := ld32_of64 (C := C) (m := m) (by omega) d0 h0 (by omega)
  obtain ⟨r2, r3⟩ := ld32_of64 (C := C) (m := m) (by omega) d2 h1 (by omega)
  obtain ⟨x1, x2⟩ := halves hk' hN
  rw [x1] at r0; rw [x2, MA4 hi] at r1
  rw [show MA i 2 + 4 = MA i 3 from MA_add (d := 1) (by omega)] at r3
  rw [lo32_small he32] at r2
  have x3 : hi32 e = 0 := BitVec.eq_of_toNat_eq (by simp only [hi32, BitVec.toNat_ofNat]; rw [Nat.div_eq_of_lt he32]; rfl)
  rw [x3] at r3
  exact .inl ⟨rfl, ⟨k, I.N a, e, 0, a, ii, l, r0, r1, r2, r3, ha, rfl, he, rfl, .inr (.inr ⟨hk, .inl rfl⟩)⟩⟩
end

/-! ## What the mask word says -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- The mask word and the flags of a node. -/
theorem EPre.maskRd (h : EPre L T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ w fl, ld32 C s.mem (I.N a <<< (2 : Nat)) = some w ∧ ld8 C s.mem (I.N a <<< (4 : Nat) + 13) = some fl ∧ (w = 0 → ∀ k, uses (absN fs.atoms fs.nodes a) k = false) ∧
      (fl &&& 1 = 0 ↔ (absN fs.atoms fs.nodes a).hasLevelParam = false) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[a]? = some e := ⟨_, Array.getElem?_eq_getElem ha⟩
  obtain ⟨-, ⟨fl, f1, f2⟩, M, ⟨w, w1, w2⟩, hM⟩ := hp.evm.nod.row a e he
  refine ⟨w, fl, w1, f1, fun q k => ?_, ?_⟩
  · subst q
    obtain rfl : M = 0 := by
      rcases w2 with ⟨-, q⟩ | ⟨q, -⟩
      · exact q
      · exact absurd q (by decide)
    have := hM k
    rw [h.wf.nodes.mask a e he] at this
    unfold NM.uses
    rw [this]
    have z : (NM.L2.Mask.ofWord (0 : W).toNat).keep k = false := by
      show (NM.Mask.keep ⟨0 % 2 ^ 63, decide (2 ^ 63 ≤ 0)⟩ k) = false
      simp [NM.Mask.keep]
    rw [z]; rfl
  · rw [f2, h.wf.nodes.lp a e he]
    cases (absN fs.atoms fs.nodes a).hasLevelParam <;> simp
end

/-- What an environment's word is below. -/
theorem EnvM.lt {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat}
    {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (h : EPre L T nn ty b s I fs) {σm : MSt} {y : W} {ii : Nat} {l : List NM.Val} (hy : EnvM σm I fs y ii l) : y.toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F1, hMa⟩ := hp.evm.mach
  cases hy with
  | nil q => rw [q]; decide
  | frame q1 q2 => rw [q2]; exact hMa.idr.F_lt _ (Array.getElem?_eq_some_iff.mp q1).1
  | chunk q1 q2 _ _ => rw [q2, cref_toNat (by omega)]; omega
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.MPre.alloc
#print axioms ConPanqueque.Lift.Stores.cloObj
