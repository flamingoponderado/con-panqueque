import ConPanqueque.Lift.Trial.FrFor
import ConPanqueque.Lift.Calls

/-!
# Trial: what the evaluator reads and writes

`EvM`: the memory of the evaluator: the stores with the memo (`Mach`), the far cells, the frame cache, the nodes, the
leaf cache, the values of the constants without levels, the level store and the scratch stack.  The level store is
known by its contract `LvlSvc` only.  `EvO`: what an evaluation leaves unchanged.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (FRec FCell AtomOps Atoms lcPut cvPut evPut)

variable {σ : Type}

/-! ### Areas -/

/-- The node rows, their mask words and the wide masks. -/
def AreaN (a : W) : Prop :=
  (2 ^ 35 ≤ a.toNat ∧ a.toNat < 2 ^ 36) ∨ (2 ^ 33 ≤ a.toNat ∧ a.toNat < 2 ^ 34) ∨
    (140660178944 ≤ a.toNat ∧ a.toNat < 142807662592) ∨ (264140488704 ≤ a.toNat ∧ a.toNat < 265214230528)
/-- The leaf cache. -/
def AreaL (a : W) : Prop := 148176371712 ≤ a.toNat ∧ a.toNat < 148176371712 + 2 ^ 17
/-- The constant values. -/
def AreaK (a : W) : Prop := 105226698752 ≤ a.toNat ∧ a.toNat < 105226698752 + 2 ^ 30
/-- The scratch stack's top. -/
def GSS : W := 68719477760
def SSBn : Nat := 143881404416
def SSE : Nat := 148176367616
/-- The scratch stack (with the 4 KiB above its last top). -/
def AreaT (a : W) : Prop := SSBn ≤ a.toNat ∧ a.toNat < 148176371712
def GEP : W := 68719477936

/-- What stays below the top `b` of the scratch stack. -/
def Keep (C : Ctx) (b : W) (m m' : W → W) : Prop :=
  ∀ a : W, SSBn ≤ a.toNat → a.toNat % 4 = 0 → a.toNat + 4 ≤ b.toNat → ld32 C m' a = ld32 C m a

/-- What an evaluation may write. -/
def AreaE (A : W → Prop) (a : W) : Prop := AreaS a ∨ AreaC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ A a

structure EvO (C : Ctx) (A : W → Prop) (b : W) (m m' : W → W) : Prop where
  out : ∀ a, ¬ AreaE A a → m' a = m a
  keep : Keep C b m m'

theorem EvO.refl (C : Ctx) (A : W → Prop) (b : W) (m : W → W) : EvO C A b m m :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem EvO.trans {C : Ctx} {A : W → Prop} {b : W} {m m' m'' : W → W} (h : EvO C A b m m') (h' : EvO C A b m' m'') :
    EvO C A b m m'' :=
  ⟨fun a ha => (h'.out a ha).trans (h.out a ha), fun a a1 a2 a3 => (h'.keep a a1 a2 a3).trans (h.keep a a1 a2 a3)⟩

theorem AreaS.cases {a : W} (h : AreaS a) : (2 ^ 30 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨
    (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) ∨ a.toNat = 68719477768 ∨ a.toNat = 68719477776 ∨
    a.toNat = 68719477784 ∨ (68719481216 ≤ a.toNat ∧ a.toNat < 68719481416) ∨
    (181732900864 ≤ a.toNat ∧ a.toNat < 190322835456) ∨ (313532612608 ≤ a.toNat ∧ a.toNat < 314069483520) := by
  have eN : VN.toNat = 68719477768 := rfl
  have eS : SPP.toNat = 68719477776 := rfl
  have eW : FWP.toNat = 68719477784 := rfl
  rcases h with (q | rfl | rfl | q | q | q) | (q | rfl | q | q) | q
  all_goals first | omega | (unfold AreaM at q; omega)

theorem GSS_nat : GSS.toNat = 68719477760 := rfl
theorem GEP_nat : GEP.toNat = 68719477936 := rfl

/-- The scratch stack is apart from all else. -/
theorem AreaT.not {a : W} (h : AreaT a) : ¬ (AreaS a ∨ AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ a = GSS ∨ a = GEP) := by
  unfold AreaT SSBn at h
  rintro (q | q | q | q | q | q | rfl | rfl)
  · have := q.cases; omega
  · unfold AreaC at q; omega
  · unfold AreaN at q; omega
  · unfold AreaFC at q; omega
  · unfold AreaL at q; omega
  · unfold AreaK at q; omega
  · have := GSS_nat; omega
  · have := GEP_nat; omega

/-- Writes outside the scratch stack. -/
theorem Keep.of_out {C : Ctx} {b : W} {m m' : W → W} (hb : b.toNat ≤ 148176371712)
    (h : ∀ a, AreaT a → m' a = m a) : Keep C b m m' := fun a a1 a2 a3 => by
  have q := align8_toNat a
  refine ld32_congr a2 (h _ ⟨?_, ?_⟩) <;> unfold SSBn at * <;> omega

/-- The top of the scratch stack is in range. -/
structure TopOK (b : W) : Prop where
  lo : SSBn ≤ b.toNat
  hi : b.toNat ≤ SSE + 128
  al : b.toNat % 4 = 0

/-- The level store as a contract. -/
structure LvlSvc (σ : Type) (C : Ctx) (ops : AtomOps) (X : MlS → W → St σ → Prop) where
  A : W → Prop
  Rep : (W → W) → Atoms → Prop
  sep : ∀ a, A a → ¬ (AreaS a ∨ AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP)
  frame : ∀ m m' a, (∀ x, A x → m' x = m x) → Rep m a → Rep m' a
  linst : ∀ (s : St σ) (a : Atoms) (l i : Nat) (b : W), Rep s.mem a → l < a.nl → i < a.nin → DropOk s.ffi relName → TopOK b →
    s.mem GSS = b → wp (Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [nw l, nw i]) (fun x s' => SameF s.ffi s'.ffi ∧
      ∃ l' a', ops.linst a l i = .ok (l', a') ∧ x = nw l' ∧ l' < 2 ^ 32 ∧ Rep s'.mem a' ∧ s'.mem GSS = b ∧
        Keep C b s.mem s'.mem ∧ ∀ a, ¬ A a → ¬ AreaT a → a ≠ GSS → s'.mem a = s.mem a) X s
  lsinst : ∀ (s : St σ) (a : Atoms) (l i : Nat) (b : W), Rep s.mem a → l < a.nls → i < a.nin → DropOk s.ffi relName → TopOK b →
    s.mem GSS = b → wp (Fd C Nm.prog (nm [108, 115, 105, 110, 115, 116]) [nw l, nw i]) (fun x s' => SameF s.ffi s'.ffi ∧
      ∃ l' a', ops.lsinst a l i = .ok (l', a') ∧ x = nw l' ∧ l' < 2 ^ 32 ∧ Rep s'.mem a' ∧ s'.mem GSS = b ∧
        Keep C b s.mem s'.mem ∧ ∀ a, ¬ A a → ¬ AreaT a → a ≠ GSS → s'.mem a = s.mem a) X s

/-! ### The caches of the leaves -/

/-- The key of the leaf cache and its slot. -/
def lcK (i : Nat) (N : W) : W := (nw i + 1) <<< (32 : Nat) ||| N
def lcJ (k : W) : Nat := ((k * 11400714819323198485) >>> (51 : Nat)).toNat
def LCE (j : Nat) : W := BitVec.ofNat 64 (148176371712 + 16 * j)
def KVE (c : Nat) : W := 105226698752 + nw c <<< (3 : Nat)

/-- Slot `j` of the leaf cache holds what the model's cache has there. -/
def LcOK (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (fs : NM.L2.State) : Prop :=
  ∀ j, j < 2 ^ 13 → (NM.assoc j fs.c.lc = none → m (LCE j) = 0) ∧
    ∀ i n v, NM.assoc j fs.c.lc = some ((i, n), v) → i < 2 ^ 32 ∧ n < nn ∧ v < fs.vals.size ∧
      m (LCE j) = lcK i (I.N n) ∧ ld32 C m (LCE j + 8) = some (I.V v)

/-- A word of an older generation. -/
theorem gen_ne {w g : W} (h : w.toNat < g.toNat) (hg : g.toNat % 2 ^ 32 = 0) : (w ^^^ g) >>> (32 : Nat) ≠ 0 := fun e => by
  rw [BitVec.ushiftRight_xor_distrib] at e
  have e := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp e)
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  omega

/-- The word of constant `c`: its value in this generation, or a word of an older one (older, not just other: the next region needs it). -/
def KvOK (m : W → W) (I : IdMap) (fs : NM.L2.State) : Prop :=
  ((m GEP).toNat % 2 ^ 32 = 0 ∧ (m GEP).toNat < 2 ^ 63 ∧ m GEP ≠ 0) ∧ ∀ c, c < 2 ^ 27 →
    (NM.assoc c fs.c.cval = none → (m (KVE c)).toNat < (m GEP).toNat) ∧
    ∀ v, NM.assoc c fs.c.cval = some v → v < fs.vals.size ∧ m (KVE c) = I.V v ||| m GEP

/-! ### The invariant -/

structure EvM {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (cells : Array FCell)
    (nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State) : Prop where
  mach : ∃ S F, Mach C m I S F cells nn fs ty
  far : FarRep C m I fs.vals.size cells
  frc : FrcOK C m I fs
  nod : NodeRep C m I nn fs.nodes
  lc : LcOK C m I nn fs
  kv : KvOK m I fs
  lvl : L.Rep m fs.atoms
  ss : m GSS = b
  hint : DropOk φ relName

/-- What the memory map gives, and that `Err` is a declined input. -/
structure EvC {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (I : IdMap) (nn : Nat) : Prop where
  hX : ∀ w s, X (nm [69, 114, 114]) w s
  dom : ∀ a : W, a.toNat % 8 = 0 → (AreaC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → C.dom a = true
  slot : ∀ i n, i < 2 ^ 32 → n < nn → ops.slot i n = lcJ (lcK i (I.N n))


/-! ### Frame rules -/

theorem FarRep.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {nv nv' : Nat} {cells : Array FCell} (h : FarRep C m I nv cells)
    (hV : ∀ v, v < nv → I'.V v = I.V v) (hn : nv ≤ nv') (hm : ∀ a, AreaFC a → m' a = m a) : FarRep C m' I' nv' cells := by
  refine ⟨h.sz, fun c x h0 hx => ?_⟩
  have hr := h.row c x h0 hx
  have hc : c < 2 ^ 25 := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hx).1 h.sz
  have e := rowC_toNat hc
  have w : ∀ o : Nat, o % 4 = 0 → o < 32 → ld32 C m' (rowC c + BitVec.ofNat 64 o) = ld32 C m (rowC c + BitVec.ofNat 64 o) := by
    intro o o1 o2
    have e' : (rowC c + BitVec.ofNat 64 o).toNat = (rowC c).toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have q := align8_toNat (rowC c + BitVec.ofNat 64 o)
    exact ld32_congr (by omega) (hm _ ⟨by omega, by omega⟩)
  have w0 := w 0 (by decide) (by decide)
  rw [show rowC c + BitVec.ofNat 64 0 = rowC c from BitVec.add_zero _] at w0
  obtain ⟨d, hd⟩ := hr.vd
  exact ⟨by rw [w0, hV _ hr.lt]; exact hr.v, (w 4 (by decide) (by decide)).trans hr.next,
    (w 8 (by decide) (by decide)).trans hr.jump, (w 12 (by decide) (by decide)).trans hr.len,
    ⟨d, (w 16 (by decide) (by decide)).trans hd⟩, Nat.lt_of_lt_of_le hr.lt hn⟩

/-- The words of a node's row. -/
theorem node_addr {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) :
    (N <<< (4 : Nat)).toNat = 16 * N.toNat ∧ (N <<< (2 : Nat)).toNat = 4 * N.toNat ∧
      ∀ o : W, o.toNat < 16 → (N <<< (4 : Nat) + o).toNat = 16 * N.toNat + o.toNat := by
  have e : (N <<< (4 : Nat)).toNat = 16 * N.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine ⟨e, by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega, fun o ho => ?_⟩
  rw [BitVec.toNat_add, e]; omega

theorem NodeRow.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {nn : Nat} {N : W} {e : NM.L2.NEnt} (h : NodeRow C m I nn N e)
    (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (hI : I'.N = I.N) (hm : ∀ a, AreaN a → m' a = m a) :
    NodeRow C m' I' nn N e := by
  obtain ⟨e4, e2, eo⟩ := node_addr h1 h2
  have b8 : ∀ o : W, o.toNat < 16 → ld8 C m' (N <<< (4 : Nat) + o) = ld8 C m (N <<< (4 : Nat) + o) := fun o ho => by
    have q := align8_toNat (N <<< (4 : Nat) + o); have := eo o ho
    exact ld8_congr (hm _ (.inl ⟨by omega, by omega⟩))
  have b32 : ∀ o : W, o.toNat < 16 → o.toNat % 4 = 0 → ld32 C m' (N <<< (4 : Nat) + o) = ld32 C m (N <<< (4 : Nat) + o) := fun o ho o4 => by
    have q := align8_toNat (N <<< (4 : Nat) + o); have := eo o ho
    exact ld32_congr (by omega) (hm _ (.inl ⟨by omega, by omega⟩))
  have b0 : ld32 C m' (N <<< (4 : Nat)) = ld32 C m (N <<< (4 : Nat)) := by
    have := b32 0 (by decide) (by decide); rwa [show N <<< (4 : Nat) + 0 = N <<< (4 : Nat) from BitVec.add_zero _] at this
  have t12 := b8 12 (by decide); have t13 := b8 13 (by decide)
  have b4 := b32 4 (by decide) (by decide); have bb8 := b32 8 (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have := h.row
    cases hr : e.row <;> rw [hr] at this <;> simp only [NRow, t12, b0, b4, bb8, hI] at this ⊢ <;> exact this
  · obtain ⟨fl, hfl, hx⟩ := h.lp
    exact ⟨fl, t13.trans hfl, hx⟩
  · obtain ⟨M, ⟨w, hw, hM⟩, hk⟩ := h.mask
    refine ⟨M, ⟨w, ?_, ?_⟩, hk⟩
    · rw [← hw]
      have q := align8_toNat (N <<< (2 : Nat))
      exact ld32_congr (by omega) (hm _ (.inr (.inl ⟨by omega, by omega⟩)))
    · rcases hM with hM | ⟨a1, a2, a3, a4⟩
      · exact .inl hM
      · refine .inr ⟨a1, a2, ?_, a4⟩
        rw [ld64, hm _ (.inr (.inr (.inl ?_)))]
        · exact a3
        · have e1 : (140660178944 : W).toNat = 140660178944 := rfl
          refine ⟨?_, a4⟩
          have := BitVec.toNat_and (w >>> (1 : Nat)) 536870911
          have h3 : (w >>> (1 : Nat) &&& 536870911).toNat ≤ 536870911 := by
            rw [this]; exact Nat.and_le_right
          rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1]; omega

/-- The cell of a bound. -/
theorem wmf_ad (w : W) : (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W).toNat % 4 = 0 ∧ 264140488704 ≤ (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W).toNat := by
  have q1 : (w >>> (1 : Nat) &&& 536870911 : W).toNat ≤ 536870911 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (264140488704 : W).toNat = 264140488704 from rfl]; omega

theorem NodeRep.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {nn : Nat} {nodes : Array NM.L2.NEnt} (h : NodeRep C m I nn nodes)
    (hr : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32) (hI : I'.N = I.N) (hm : ∀ a, AreaN a → m' a = m a) : NodeRep C m' I' nn nodes := by
  refine ⟨h.sz, h.cap, hI ▸ h.lo, fun n e hn => ?_, fun n e hn => ?_, fun n e hn ho => ?_, fun n hl => ?_⟩
  rotate_left 3
  · obtain ⟨w, h1, h2⟩ := h.rng n hl
    obtain ⟨-, -, eo⟩ := node_addr (h.lo n hl) (hr n hl)
    have e12 := eo 12 (by decide)
    have q := align8_toNat (I.N n <<< (4 : Nat) + 12)
    have c : (12 : W).toNat = 12 := rfl
    have l1 := h.lo n hl; have l2 := hr n hl
    refine ⟨w, ?_, h2⟩
    rw [hI, ← h1]; exact ld32_congr (by omega) (hm _ (.inl ⟨by omega, by omega⟩))
  all_goals have hl : n < nn := h.sz ▸ (Array.getElem?_eq_some_iff.mp hn).1
  · rw [hI]; exact (h.row n e hn).frame (h.lo n hl) (hr n hl) hI hm
  · obtain ⟨w, h1, h2⟩ := h.ovf n e hn
    refine ⟨w, ?_, h2⟩
    have l1 := h.lo n hl; have l2 := hr n hl
    have e1 : (I.N n <<< (2 : Nat)).toNat = 4 * (I.N n).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have q := align8_toNat (I.N n <<< (2 : Nat))
    rw [hI, ← h1]; exact ld32_congr (by omega) (hm _ (by unfold AreaN; omega))
  · obtain ⟨w, h1, h2, h3⟩ := h.far n e hn ho
    have l1 := h.lo n hl; have l2 := hr n hl
    have e1 : (I.N n <<< (2 : Nat)).toNat = 4 * (I.N n).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have q := align8_toNat (I.N n <<< (2 : Nat))
    obtain ⟨g1, g2⟩ := wmf_ad w
    refine ⟨w, by rw [hI, ← h1]; exact ld32_congr (by omega) (hm _ (by unfold AreaN; omega)), ?_, h3⟩
    generalize (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W) = p at *
    have q := align8_toNat p
    rw [← h2]; exact ld32_congr g1 (hm _ (by unfold AreaN; omega))

theorem LCE_toNat {j : Nat} (h : j < 2 ^ 13) : (LCE j).toNat = 148176371712 + 16 * j ∧
    (LCE j + 8).toNat = 148176371712 + 16 * j + 8 := by
  have e : (LCE j).toNat = 148176371712 + 16 * j := by rw [LCE, BitVec.toNat_ofNat]; omega
  exact ⟨e, by rw [← e]; exact addK _ 8 (by omega)⟩

theorem KVE_toNat {c : Nat} (h : c < 2 ^ 27) : (KVE c).toNat = 105226698752 + 8 * c := by
  have e : (105226698752 : W).toNat = 105226698752 := rfl
  have h1 : (nw c).toNat = c := nw_toNat (by omega)
  simp only [KVE, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1, e]; omega

theorem LcOK.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {nn : Nat} {fs fs' : NM.L2.State} (h : LcOK C m I nn fs)
    (hx : IdExt I I' fs) (hv : fs.vals.size ≤ fs'.vals.size) (hc : fs'.c.lc = fs.c.lc) (hm : ∀ a, AreaL a → m' a = m a) :
    LcOK C m' I' nn fs' := by
  intro j hj
  obtain ⟨e0, e8⟩ := LCE_toNat hj
  rw [hc, hm _ ⟨by omega, by omega⟩]
  refine ⟨(h j hj).1, fun i n v ha => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h j hj).2 i n v ha
  have q := align8_toNat (LCE j + 8)
  exact ⟨a1, a2, by omega, by rw [hx.N]; exact a4,
    by rw [ld32_congr (by omega) (hm _ ⟨by omega, by omega⟩), a5, hx.V v a3]⟩

theorem KvOK.frame {m m' : W → W} {I I' : IdMap} {fs fs' : NM.L2.State} (h : KvOK m I fs)
    (hx : IdExt I I' fs) (hv : fs.vals.size ≤ fs'.vals.size) (hc : fs'.c.cval = fs.c.cval)
    (hm : ∀ a, AreaK a ∨ a = GEP → m' a = m a) : KvOK m' I' fs' := by
  have eg := hm GEP (.inr rfl)
  refine ⟨by rw [eg]; exact h.1, fun c hcl => ?_⟩
  have e := KVE_toNat hcl
  rw [hc, eg, hm _ (.inl ⟨by omega, by omega⟩)]
  refine ⟨(h.2 c hcl).1, fun v ha => ?_⟩
  obtain ⟨a1, a2⟩ := (h.2 c hcl).2 v ha
  exact ⟨by omega, by rw [hx.V v a1]; exact a2⟩

/-- The machine reads the stores and the memo of the model's state only. -/
theorem Mach.cong {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs fs' : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) (hv : fs'.vals = fs.vals)
    (hf : fs'.frames = fs.frames) (he : fs'.c.ev = fs.c.ev) (ho : fs'.c.org = fs.c.org) : Mach C m I S F cells nn fs' ty := by
  have hd := h.dep.frame h.st (.refl _ _) hv hf fun _ _ => rfl
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩ := h
  exact ⟨⟨b1, b2, b3, b4, b5, by rw [hf, hv]; exact b6, by rw [hf, hv]; exact b7⟩, by rw [hf, he]; exact a2, a3, a4,
    by rw [he, hf, hv]; exact a5, by rw [hf]; exact a6, a7, a8,
    a9.frame (.refl _ _) (by rw [hv]) (by rw [hf]; exact Nat.le_refl _) ho fun _ _ _ => rfl,
    by rw [hv]; exact a10, a11, hd⟩

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {m m' : W → W} {φ φ' : HolFfiState σ} {I I' : IdMap} {fs fs' : NM.L2.State}

/-- **An operation of the stores** keeps the evaluator's memory. -/
theorem EvM.step (h : EvM L cells nn ty b m φ I fs) (hb : TopOK b) (hM : ∃ S F, Mach C m' I' S F cells nn fs' ty)
    (hx : IdExt I I' fs) (hg : Grow fs fs') (hno : fs'.nodes = fs.nodes) (hat : fs'.atoms = fs.atoms)
    (hlc : fs'.c.lc = fs.c.lc) (hcv : fs'.c.cval = fs.c.cval) (hf : FrcOK C m' I' fs') (hφ : SameF φ φ')
    (ho : ∀ a, ¬ AreaS a → ¬ AreaC a → m' a = m a) :
    EvM L cells nn ty b m' φ' I' fs' ∧ EvO C L.A b m m' := by
  obtain ⟨S, F, hM0⟩ := h.mach
  have nS : ∀ a, AreaS a → ¬ (AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ a = GSS ∨ a = GEP) := fun a ha q => by
    have := ha.cases; have e1 := GSS_nat; have e2 := GEP_nat
    unfold AreaN AreaFC AreaL AreaK at q
    rcases q with q | q | q | q | rfl | rfl <;> omega
  have nC : ∀ a, AreaC a → ¬ (AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ a = GSS ∨ a = GEP) := fun a ha q => by
    have e1 := GSS_nat; have e2 := GEP_nat
    unfold AreaC at ha
    unfold AreaN AreaFC AreaL AreaK at q
    rcases q with q | q | q | q | rfl | rfl <;> omega
  have o : ∀ a, (AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ a = GSS ∨ a = GEP) → m' a = m a := fun a ha =>
    ho a (fun q => nS a q ha) fun q => nC a q ha
  refine ⟨⟨hM, h.far.frame hx.V hg.vals fun a ha => o a (.inr (.inl ha)), hf, ?_, ?_, ?_, ?_, ?_, h.hint.same hφ⟩, ?_, ?_⟩
  · rw [hno]; exact h.nod.frame (fun n hn => hM0.idr.N_lt n hn) hx.N fun a ha => o a (.inl ha)
  · exact h.lc.frame hx hg.vals hlc fun a ha => o a (.inr (.inr (.inl ha)))
  · exact h.kv.frame hx hg.vals hcv fun a ha => o a (by rcases ha with ha | ha <;> simp [ha])
  · rw [hat]; exact L.frame _ _ _ (fun a ha => ho a (fun q => L.sep a ha (.inl q)) fun q => L.sep a ha (.inr (.inl q))) h.lvl
  · rw [o GSS (by simp)]; exact h.ss
  · exact fun a ha => ho a (fun q => ha (.inl q)) fun q => ha (.inr (.inl q))
  · exact Keep.of_out (Nat.le_trans hb.hi (by decide)) fun a ha =>
      ho a (fun q => ha.not (.inl q)) fun q => ha.not (.inr (.inl q))

end

end ConPanqueque.Lift.Stores
