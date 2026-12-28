import ConPanqueque.Lift.Trial.Eng
import ConPanqueque.Lift.Trial.MachInit

/-!
# Trial: the engine at the start of a region

**The invariant of the engine can be met**: after `region_reset`, with the nodes and the levels of the front end in memory, `EPre` holds of the
flat state with empty stores.  This is the check that its clauses do not contradict each other or the memory map.

`KvOld` is what the per-constant cache needs from before: no word of it carries a later generation than the current one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.T64 (s16)
open ConPanqueque.Lift.Memo (addK ne_of_toNat relName optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK)

variable {σ : Type}

/-- The words of the constant values are of the current generation or older ones. -/
def KvOld (m : W → W) : Prop := ((m GEP).toNat % 2 ^ 32 = 0 ∧ (m GEP).toNat < 2 ^ 63) ∧ ∀ c, c < 2 ^ 27 → (m (KVE c)).toNat < (m GEP).toNat + 2 ^ 32

/-- **What a region leaves is what the next one needs.** -/
theorem KvOK.old {m : W → W} {I : IdMap} {fs : NM.L2.State} (h : KvOK m I fs) (hV : ∀ v, v < fs.vals.size → (I.V v).toNat < 2 ^ 32) : KvOld m := by
  refine ⟨h.1, fun c hc => ?_⟩
  cases ha : NM.assoc c fs.c.cval with
  | none => have := (h.2 c hc).1 ha; omega
  | some v =>
    obtain ⟨q1, q2⟩ := (h.2 c hc).2 v ha
    have q3 := hV v q1
    rw [q2]
    have q4 : (I.V v ||| m GEP) = m GEP + I.V v := by
      have q5 : I.V v &&& m GEP = 0 := by
        apply BitVec.eq_of_toNat_eq
        have q6 : (m GEP).toNat = 2 ^ 32 * ((m GEP).toNat / 2 ^ 32) := by have := h.1.1; omega
        rw [BitVec.toNat_and, q6, Nat.and_comm]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow_mul]
        by_cases hi : 32 ≤ i
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q3 (Nat.pow_le_pow_right (by decide) hi))]; simp
        · simp [hi]
      rw [BitVec.add_comm, BitVec.add_eq_or_of_and_eq_zero _ _ q5]
    rw [q4, BitVec.toNat_add]; have := h.1.2; omega

/-- The flat state of a new region: no values, no frames, empty tables. -/
structure Fresh (fs : NM.L2.State) : Prop where
  vals : fs.vals = #[.none]
  frames : fs.frames = #[]
  c : fs.c = {}

theorem Fresh.v1 {fs : NM.L2.State} (h : Fresh fs) {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) : v = 0 ∧ r = .none := by
  rw [h.vals] at hr
  match v with
  | 0 => exact ⟨rfl, (Option.some.inj hr).symm⟩
  | v + 1 => simp at hr

theorem Fresh.f0 {fs : NM.L2.State} (h : Fresh fs) {f : Nat} {r : FRec} (hr : fs.frames[f]? = some r) : False := by
  rw [h.frames] at hr; simp at hr

theorem Fresh.wf {fs : NM.L2.State} (h : Fresh fs) (ha : fs.atoms.OK) (hn : NM.L2.NodesOK fs.atoms fs.nodes) : fs.WF where
  atoms := ha
  nodes := hn
  v0 := by rw [h.vals]; rfl
  rows := fun id r hr => by obtain ⟨rfl, rfl⟩ := h.v1 hr; rfl
  frames := fun f fr hf => (h.f0 hf).elim
  vnodup := fun i j r h1 h2 => (h.v1 h1).1.trans (h.v1 h2).1.symm
  fnodup := fun i j r h1 _ => (h.f0 h1).elim
  fcanon := fun f fr hf => (h.f0 hf).elim

theorem Fresh.cok {fs : NM.L2.State} (h : Fresh fs) : fs.COK := by
  exact .empty h.c

/-- The ghost of a new region. -/
def gh0 : Gh := ⟨fun _ _ => 0, fun _ _ => 0, 0, fun _ => 0, fun _ _ => 0⟩

variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat} {I : IdMap} {fs : NM.L2.State}

theorem Fresh.cols (h : Fresh fs) {m : W → W} (hG : ld64 C m GFUEL = some (burnW none)) : Cols C gh0 m I fs where
  zero := fun _ _ _ => rfl
  wcc := fun v r h0 hv => absurd (h.v1 hv).1 (by omega)
  w := fun v r h0 hv => absurd (h.v1 hv).1 (by omega)
  red := fun v _ => by rw [h.c]; rfl
  unf := fun v _ => by rw [h.c]; rfl
  rwcc := by rw [h.c]; intro p hp; exact nomatch hp
  rw := by rw [h.c]; intro p hp; exact nomatch hp
  rred := by rw [h.c]; intro p hp; exact nomatch hp
  runf := by rw [h.c]; intro p hp; exact nomatch hp
  fixC := by rw [h.c]; intro k r hk; exact nomatch hk
  fixW := by rw [h.c]; intro k r hk; exact nomatch hk
  dom := fun v n f hv => nomatch (h.v1 hv).2
  rdom := by rw [h.c]; intro p hp; exact nomatch hp
  ldom := fun n f => by rw [h.c]; rfl
  rlam := by rw [h.c]; intro p hp; exact nomatch hp
  burn := by rw [h.c]; exact hG
  burnLt := by rw [h.c]; intro k hk; exact nomatch hk

/-- **The engine's invariant after `region_reset`.** -/
theorem epre_start {m0 : W → W} {s : St σ} {b : W} (h : Region.Post C m0 s.mem) (hC : Region.Dom C) (dv : DomV C) (df : DomF C)
    (hT : s.mem Memo.TYT = 188175351808) (h0 : I.V 0 = 0) (hT0 : ∀ n f, I.T n f = 0) (hF : Fresh fs) (ha : fs.atoms.OK) (hn : NM.L2.NodesOK fs.atoms fs.nodes)
    (hNr : NodeRep C s.mem I nn fs.nodes) (hN : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32)
    (hNi : ∀ n n', n < nn → n' < nn → I.N n = I.N n' → n = n') (hL : L.Rep s.mem fs.atoms)
    (hK0 : KvOld m0) (hK : ∀ c, c < 2 ^ 27 → s.mem (KVE c) = m0 (KVE c)) (hE : EvC L I nn) (hb : TopOK b) (hS : s.mem GSS = b)
    (hf : DropOk s.ffi relName) (hG : s.mem GFUEL = burnW none) (hJ : T.J gh0 s.mem s.ffi I fs) : EPre L T nn gh0 b s I fs := by
  obtain ⟨S, F, hM⟩ := h.mach hC dv df hT I h0 hT0 fs hF.vals hF.frames (by rw [hF.c]) (by rw [hF.c]) hN hNi fun n hn e => by
    have := hNr.lo n hn
    rw [e] at this; exact absurd this (by decide)
  have eg : s.mem GEP = m0 GEP + 4294967296 := h.ctr.epoch
  have eg2 : (s.mem GEP).toNat = (m0 GEP).toNat + 2 ^ 32 := by
    have q := h.ctr.epoch_lt
    have q2 : (m0 GEP + 4294967296).toNat < 9223372032559808512 := q
    rw [eg]; rw [BitVec.toNat_add, show (4294967296 : W).toNat = 2 ^ 32 from rfl] at q2 ⊢
    have q4 := hK0.1.2
    omega
  have glt : (s.mem GEP).toNat < 2 ^ 63 := by
    have q2 : (m0 GEP + 4294967296).toNat < 9223372032559808512 := h.ctr.epoch_lt
    rw [eg]; omega
  have hc0 : ∀ {c : Nat} {x : FCell}, 0 < c → noCells[c]? = some x → False := fun h0 hx => absurd (noCells_get hx) (by omega)
  refine ⟨⟨noCells, ⟨{
    mach := ⟨S, F, hM⟩
    far := ⟨by decide, fun c x h0 hx => (hc0 h0 hx).elim⟩
    frc := fun j hj key hk hne => ?_
    nod := hNr
    lc := fun j hj => ⟨fun _ => ?_, by rw [hF.c]; intro i n v hq; exact nomatch hq⟩
    kv := ⟨⟨by rw [eg2]; have := hK0.1; omega, glt⟩, fun c hc => ⟨fun _ => ?_, by rw [hF.c]; intro v hq; exact nomatch hq⟩⟩
    lvl := hL
    ss := hS
    hint := hf }, hE, hb, hF.wf ha hn, hF.cok⟩, ?_⟩, hF.cols ?_, hJ⟩
  · have := h.cach.frc j hj
    have e : s16 Region.FRCB (2 * j) = FRC j := by
      apply BitVec.eq_of_toNat_eq
      rw [FRC_toNat hj, Region.frcb_toNat (by omega)]; omega
    rw [e] at this
    unfold ld64 at hk
    split at hk
    · exact absurd ((Option.some.inj hk).symm.trans this) hne
    · exact nomatch hk
  · have := h.cach.lc j hj
    have e : s16 Region.LCB j = LCE j := by
      apply BitVec.eq_of_toNat_eq
      rw [(LCE_toNat hj).1, Region.lcb_toNat (by omega)]
    rwa [e] at this
  · rw [hK c hc, eg2]; exact hK0.2 c hc
  · refine ⟨h.ctr.fcn, fun _ => 0, ?_, fun k q => absurd rfl q, fun c x h0 hx => (hc0 h0 hx).elim⟩
    exact (h.tabs Region.tFAR (by decide)).2 (by decide)
  · rw [ld64, ite_eq_left (hC.glob GFUEL (by decide) (by decide) (by decide)), hG]

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.epre_start
