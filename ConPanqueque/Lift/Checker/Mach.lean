import ConPanqueque.Lift.Checker.Dep
import ConPanqueque.Lift.Checker.MemoFlat
import ConPanqueque.Lift.Checker.MTy

/-!
# the stores and the value memo together

`Mach`: the invariant of the evaluator's memory: both stores (`Stores`) and the memo of values and types (`MemoFlat`),
whose entries lie in the frames' own cells and in the table.  A new value, a new spine, a new frame and a new entry
keep it; a new frame has no entries.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat ld32_congr addK lo32_small pair pair_hi pair_lo
  MemoFlat Cell Cells cellA IdR optW Fld slot4 slot4_toNat put_own memo_put_flat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open ConPanqueque.Lift.Model
open NM.L2 (VRec FRec FW FCell FRep FarOK internV internF mkApp2 evPut)

variable {σ : Type}

/-- The words of the memo table: the descriptor with the place of the rows, the slots, the rows. -/
def AreaM (a : W) : Prop :=
  (68719481344 ≤ a.toNat ∧ a.toNat < 68719481416) ∨ (186027868160 ≤ a.toNat ∧ a.toNat < 188175351808) ∨
    (188175351808 ≤ a.toNat ∧ a.toNat < 190322835456)

/-- Where the words of the value store are. -/
def WV (a : W) : Prop :=
  (2 ^ 32 ≤ a.toNat ∧ a.toNat < 12884901888) ∨ a = VN ∨ a = SPP ∨ (313532612608 ≤ a.toNat ∧ a.toNat < 314069483520) ∨
    (68719481216 ≤ a.toNat ∧ a.toNat < 68719481280) ∨ (181732900864 ≤ a.toNat ∧ a.toNat < 183880384512)

/-- Where the words of the frame store are. -/
def WF (a : W) : Prop :=
  (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) ∨ a = FWP ∨ (68719481280 ≤ a.toNat ∧ a.toNat < 68719481344) ∨
    (183880384512 ≤ a.toNat ∧ a.toNat < 186027868160)

theorem WV.notM {a : W} (h : WV a) : ¬ AreaM a := by
  have eN : VN.toNat = 68719477768 := rfl
  have eS : SPP.toNat = 68719477776 := rfl
  intro q; unfold AreaM at q
  rcases h with h | rfl | rfl | h | h | h <;> omega

theorem WF.notM {a : W} (h : WF a) : ¬ AreaM a := by
  have eW : FWP.toNat = 68719477784 := rfl
  intro q; unfold AreaM at q
  rcases h with h | rfl | h | h <;> omega

/-- The words of the three together: no operation of the stores writes elsewhere. -/
def AreaS (a : W) : Prop := WV a ∨ WF a ∨ AreaM a

/-- **The ghost columns of a machine**: words that the operations of the stores and the evaluator keep as they are.  `ty`: the type cell of a
frame and node.  `col`: the memo words of a value row (`rowW`).  What they mean is the business of the functions that write them.
`sp` and `pool`: the spine pool up to a mark, which no operation changes; a caller chooses the mark (`Mach.pin`).
`pool.ms`: objects of the head machine, which stay as they are (`MInv.lean`). -/
structure Gh where
  ty : Nat → Nat → W
  col : Nat → Nat → W
  sp : Nat
  pool : Pinned
  /-- the word `VWCC` of the λ-type rows (`pi_dom`) -/
  lcol : Nat → Nat → W

/-- The memo words of a value row: `VUNF`, `VWCC`, `VW`, `VTY`, `VRED`, `VTYF`, and the flags. -/
noncomputable def rowW (C : Ctx) (m : W → W) (i : W) : Nat → Option W
  | 0 => ld32 C m (rowV i + 16)
  | 1 => ld32 C m (rowV i + 24)
  | 2 => ld32 C m (rowV i + 28)
  | 3 => ld32 C m (auxV i + 8)
  | 4 => ld32 C m (auxV i + 12)
  | 5 => ld32 C m (tyA i)
  | _ => ld8 C m (rowV i + 21)

/-- Where these words are. -/
theorem rowW_addr {i : W} (h : i.toNat < 402653184) :
    (rowV i + 16).toNat = 32 * i.toNat + 16 ∧ (rowV i + 24).toNat = 32 * i.toNat + 24 ∧ (rowV i + 28).toNat = 32 * i.toNat + 28 ∧
    (rowV i + 21).toNat = 32 * i.toNat + 21 ∧ (auxV i + 8).toNat = 16 * i.toNat + 8 ∧ (auxV i + 12).toNat = 16 * i.toNat + 12 ∧
    align8 (rowV i + 16) = rowV i + 16 ∧ align8 (rowV i + 24) = rowV i + 24 ∧ align8 (rowV i + 28) = rowV i + 24 ∧
    align8 (rowV i + 21) = rowV i + 16 ∧ align8 (auxV i + 8) = auxV i + 8 ∧ align8 (auxV i + 12) = auxV i + 8 := by
  have r0 := rowV_toNat h; have a0 := auxV_toNat h
  have k : ∀ (x : W) (n : Nat), x.toNat < 2 ^ 34 → n < 32 → (x + BitVec.ofNat 64 n).toNat = x.toNat + n := fun x n h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : (rowV i + 16).toNat = _ := k (rowV i) 16 (by omega) (by decide)
  have e2 : (rowV i + 24).toNat = _ := k (rowV i) 24 (by omega) (by decide)
  have e3 : (rowV i + 28).toNat = _ := k (rowV i) 28 (by omega) (by decide)
  have e4 : (rowV i + 21).toNat = _ := k (rowV i) 21 (by omega) (by decide)
  have e5 : (auxV i + 8).toNat = _ := k (auxV i) 8 (by omega) (by decide)
  have e6 : (auxV i + 12).toNat = _ := k (auxV i) 12 (by omega) (by decide)
  rw [r0] at e1 e2 e3 e4; rw [a0] at e5 e6
  refine ⟨e1, e2, e3, e4, e5, e6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)

theorem rowW_congr {C : Ctx} {m m' : W → W} {i : W} (h : i.toNat < 402653184) (h1 : m' (rowV i + 16) = m (rowV i + 16))
    (h2 : m' (rowV i + 24) = m (rowV i + 24)) (h3 : m' (auxV i + 8) = m (auxV i + 8)) (h4 : ld32 C m' (tyA i) = ld32 C m (tyA i)) (c : Nat) :
    rowW C m' i c = rowW C m i c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, a1, a2, a3, a4, a5, a6⟩ := rowW_addr h
  unfold rowW
  split
  · exact ld32_congr (by omega) (by rw [a1]; exact h1)
  · exact ld32_congr (by omega) (by rw [a2]; exact h2)
  · exact ld32_congr (by omega) (by rw [a3]; exact h2)
  · exact ld32_congr (by omega) (by rw [a5]; exact h3)
  · exact ld32_congr (by omega) (by rw [a6]; exact h3)
  · exact h4
  · exact ld8_congr (by rw [a4]; exact h1)

/-- The memo words of the value rows are the ghost's; a value not yet made has none. -/
structure ColOK (C : Ctx) (m : W → W) (I : IdMap) (n : Nat) (g : Gh) : Prop where
  rd : ∀ v, 0 < v → v < n → ∀ c, rowW C m (I.V v) c = some (g.col c v)
  zero : ∀ c v, n ≤ v → g.col c v = 0
  lrd : ∀ n f, I.T n f ≠ 0 → rowW C m (I.T n f) 1 = some (g.lcol n f) ∧ ∃ w, rowW C m (I.T n f) 2 = some w

/-- The spine pool below the mark is the ghost's. -/
structure PoolOK (C : Ctx) (m : W → W) (sp : Nat) (g : Gh) : Prop where
  le : g.sp ≤ sp
  rd : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * g.sp → ld32 C m a = some (g.pool a)

theorem PoolOK.step {C : Ctx} {m m' : W → W} {sp sp' : Nat} {g : Gh} (h : PoolOK C m sp g) (hs : sp ≤ sp')
    (hm : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * sp → ld32 C m' a = ld32 C m a) : PoolOK C m' sp' g :=
  ⟨Nat.le_trans h.le hs, fun a a1 a2 a3 => (hm a a1 a2 (by have := h.le; omega)).trans (h.rd a a1 a2 a3)⟩

theorem PoolOK.frame {C : Ctx} {m m' : W → W} {sp : Nat} {g : Gh} (h : PoolOK C m sp g) (hs : sp ≤ 1879048192)
    (hm : ∀ a : W, 6442450944 ≤ a.toNat → a.toNat < 7516192768 → m' a = m a) : PoolOK C m' sp g :=
  h.step (Nat.le_refl _) fun a a1 a2 a3 => ld32_congr a1 (hm _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))

/-- The word of an origin: 0 for none, else frame and node. -/
def orgE (I : IdMap) : Option (Nat × Nat) → W
  | none => 0
  | some (f, n) => pair (I.F f) (I.N n)

/-- The origin column of the value rows holds the origins of the model. -/
structure OrgOK (m : W → W) (I : IdMap) (fs : NM.L2.State) : Prop where
  rd : ∀ v, 0 < v → v < fs.vals.size → m (auxV (I.V v)) = orgE I (NM.assoc v fs.c.org)
  lt : ∀ p ∈ fs.c.org, p.1 < fs.vals.size ∧ p.2.1 < fs.frames.size

structure Mach (C : Ctx) (m : W → W) (I : IdMap) (S : ValSt) (F : FrSt) (cells : Array FCell) (nn : Nat)
    (fs : NM.L2.State) (ty : Gh) : Prop where
  st : Stores C m I S F cells nn fs
  memo : MemoFlat C AreaM I fs.frames.size nn m fs.c.ev ty.ty
  inV : ∀ a, AreaV S a → WV a
  inF : ∀ a, AreaF F a → WF a
  evOK : ∀ p ∈ fs.c.ev, p.1.1 < fs.frames.size ∧ p.2 < fs.vals.size
  tyOK : ∀ f n, fs.frames.size ≤ f → ty.ty f n = 0
  n0 : ∀ n, n < nn → I.N n ≠ 0
  v0 : I.V 0 = 0
  org : OrgOK m I fs
  col : ColOK C m I fs.vals.size ty
  pool : PoolOK C m S.sp ty
  dep : Deps C m I cells fs

theorem Stores.vpos {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) : 0 < fs.vals.size :=
  (Array.getElem?_eq_some_iff.mp h.vf.v0).1

theorem Mach.sepV {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) (a : W) (ha : AreaM a) :
    ¬ AreaV S a := fun q => (h.inV a q).notM ha

theorem Mach.sepF {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) (a : W) (ha : AreaM a) :
    ¬ AreaF F a := fun q => (h.inF a q).notM ha

theorem assoc_in {κ ν : Type} [DecidableEq κ] {k : κ} {v : ν} : ∀ {l : List (κ × ν)}, NM.assoc k l = some v → (k, v) ∈ l
  | [], h => nomatch h
  | (k', v') :: l, h => by
    rw [NM.assoc] at h
    split at h
    · rename_i e; obtain rfl := Option.some.inj h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (assoc_in h)

/-! ### The origin column -/

/-- Where the origin of a value is. -/
theorem Stores.aux {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {v : Nat} (h0 : 0 < v) (hv : v < fs.vals.size) :
    (auxV (I.V v)).toNat = 16 * (I.V v).toNat ∧ 2 ^ 28 < (I.V v).toNat ∧ (I.V v).toNat < S.n ∧ S.n < 402653184 := by
  have h1 := h.vf.ids.V_lo v h0 hv
  have h2 := h.vf.lt v h0 hv
  have h3 := h.val.n1
  exact ⟨auxV_toNat (by omega), by omega, h2, h3⟩

theorem OrgOK.frame {m m' : W → W} {I I' : IdMap} {fs fs' : NM.L2.State} (h : OrgOK m I fs) (hx : IdExt I I' fs)
    (hv : fs'.vals.size = fs.vals.size) (hf : fs.frames.size ≤ fs'.frames.size) (hc : fs'.c.org = fs.c.org)
    (hm : ∀ v, 0 < v → v < fs.vals.size → m' (auxV (I.V v)) = m (auxV (I.V v))) : OrgOK m' I' fs' := by
  refine ⟨fun v h0 h1 => ?_, fun p hp => ?_⟩
  · rw [hv] at h1
    rw [hx.V v h1, hm v h0 h1, h.rd v h0 h1, hc]
    cases e : NM.assoc v fs.c.org with
    | none => rfl
    | some p => show pair _ _ = pair _ _; rw [hx.N, hx.F p.1 (h.lt _ (assoc_in e)).2]
  · rw [hc] at hp; have := h.lt p hp; exact ⟨by omega, by omega⟩

/-- One new value, without an origin. -/
theorem OrgOK.push {m m' : W → W} {I I' : IdMap} {fs fs' : NM.L2.State} (h : OrgOK m I fs) (hx : IdExt I I' fs)
    (hv : fs'.vals.size = fs.vals.size + 1) (hf : fs.frames.size ≤ fs'.frames.size) (hc : fs'.c.org = fs.c.org)
    (hm : ∀ v, 0 < v → v < fs.vals.size → m' (auxV (I.V v)) = m (auxV (I.V v)))
    (hn : m' (auxV (I'.V fs.vals.size)) = 0) : OrgOK m' I' fs' := by
  refine ⟨fun v h0 h1 => ?_, fun p hp => ?_⟩
  · rw [hc]
    by_cases e : v = fs.vals.size
    · subst e
      rw [hn]
      cases e : NM.assoc fs.vals.size fs.c.org with
      | none => rfl
      | some p => exact absurd (h.lt _ (assoc_in e)).1 (Nat.lt_irrefl _)
    · have h1 : v < fs.vals.size := by omega
      rw [hx.V v h1, hm v h0 h1, h.rd v h0 h1]
      cases e : NM.assoc v fs.c.org with
      | none => rfl
      | some p => show pair _ _ = pair _ _; rw [hx.N, hx.F p.1 (h.lt _ (assoc_in e)).2]
  · rw [hc] at hp; have := h.lt p hp; exact ⟨by omega, by omega⟩

/-- The memo words are words of the value store. -/
theorem ColOK.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : NM.L2.State}
    {g : Gh} (h : ColOK C m I fs.vals.size g) (hs : Stores C m I S F cells nn fs) (hx : ∀ v, v < fs.vals.size → I'.V v = I.V v)
    (hm : ∀ a, (2 ^ 32 ≤ a.toNat ∧ a.toNat < 12884901888 ∧ (a.toNat < 6442450944 → a.toNat % 16 ≠ 0)) ∨ (313532612608 ≤ a.toNat ∧ a.toNat < 314069483520) →
      m' a = m a) (hT : I'.T = I.T := by rfl) : ColOK C m' I' fs.vals.size g := by
  refine ⟨fun v h0 h1 c => ?_, h.zero, fun n f h0 => ?_⟩
  rotate_right
  · rw [hT] at h0 ⊢
    obtain ⟨a2, a3, a4, -⟩ := hs.taux h0
    obtain ⟨e1, e2, -, -, e5, -⟩ := rowW_addr (i := I.T n f) (by omega)
    have t := tyA_toNat (i := I.T n f) (by omega)
    have t' := align8_toNat (tyA (I.T n f))
    have q := rowW_congr (C := C) (m := m) (m' := m') (i := I.T n f) (by omega) (hm _ (.inl (by omega))) (hm _ (.inl (by omega))) (hm _ (.inl (by omega))) (ld32_congr (by omega) (hm _ (.inr (by omega))))
    rw [q, q]; exact h.lrd n f h0
  obtain ⟨-, a2, a3, a4⟩ := hs.aux h0 h1
  obtain ⟨e1, e2, -, -, e5, -⟩ := rowW_addr (i := I.V v) (by omega)
  have t := tyA_toNat (i := I.V v) (by omega)
  have t' := align8_toNat (tyA (I.V v))
  rw [hx v h1, rowW_congr (by omega) (hm _ (.inl (by omega))) (hm _ (.inl (by omega))) (hm _ (.inl (by omega))) (ld32_congr (by omega) (hm _ (.inr (by omega))))]
  exact h.rd v h0 h1 c

/-- One new value, without memo words. -/
theorem ColOK.push {C : Ctx} {m m' : W → W} {I I' : IdMap} {n : Nat} {g : Gh} (h : ColOK C m I n g)
    (hx : ∀ v, v < n → I'.V v = I.V v) (ho : ∀ v, 0 < v → v < n → ∀ c, rowW C m' (I.V v) c = rowW C m (I.V v) c)
    (hn : ∀ c, rowW C m' (I'.V n) c = some 0) (ht : ∀ n f, I.T n f ≠ 0 → ∀ c, rowW C m' (I.T n f) c = rowW C m (I.T n f) c) (hT : I'.T = I.T) :
    ColOK C m' I' (n + 1) g := by
  refine ⟨fun v h0 h1 c => ?_, fun c v hv => h.zero c v (by omega), fun n f h0 => ?_⟩
  rotate_right
  · rw [hT] at h0 ⊢
    rw [ht n f h0, ht n f h0]; exact h.lrd n f h0
  by_cases e : v = n
  · subst e; rw [hn, h.zero c v (Nat.le_refl _)]
  · rw [hx v (by omega), ho v h0 (by omega)]; exact h.rd v h0 (by omega) c

/-! ### Where the frames' cells are -/

theorem chain_gap {key : W → FKey} : ∀ {l : List Nat} {a n i j : Nat}, Chain key a l n → i ∈ l → j ∈ l → i < j →
    i + 5 ≤ j
  | i' :: l, a, n, i, j, h, hi, hj, hij => by
    obtain ⟨rfl, h2⟩ := h
    have q := fsize_pos (key (BitVec.ofNat 64 i'))
    rcases List.mem_cons.mp hi with e | hi' <;> rcases List.mem_cons.mp hj with e' | hj'
    · omega
    · have := (chain_mem h2 hj').1; omega
    · have := (chain_mem h2 hi').1; omega
    · exact chain_gap h2 hi' hj' hij

theorem chain_gap' {key : W → FKey} : ∀ {l : List Nat} {a n i j : Nat}, Chain key a l n → i ∈ l → j ∈ l → i < j →
    i + fsize (key (BitVec.ofNat 64 i)) ≤ j
  | i' :: l, a, n, i, j, h, hi, hj, hij => by
    obtain ⟨rfl, h2⟩ := h
    rcases List.mem_cons.mp hi with e | hi' <;> rcases List.mem_cons.mp hj with e' | hj'
    · omega
    · subst e; exact (chain_mem h2 hj').1
    · have := (chain_mem h2 hi').1; omega
    · exact chain_gap' h2 hi' hj' hij

def Off (o : W) : Prop := o = 24 ∨ o = 28 ∨ o = 32

theorem Off.nat {o : W} (h : Off o) : o.toNat = 24 ∨ o.toNat = 28 ∨ o.toNat = 32 := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem cellA_toNat {I : IdMap} {f : Nat} {o : W} (h : (I.F f).toNat < 2 ^ 32) (ho : Off o) :
    (cellA I f o).toNat = 8 * (I.F f).toNat + o.toNat := by
  have h1 := ho.nat
  unfold cellA
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The place of a frame in use. -/
theorem Stores.fr_id {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {f : Nat} (hf : f < fs.frames.size) :
    (I.F f).toNat ∈ F.ids ∧ 2147483648 < (I.F f).toNat ∧ (I.F f).toNat + 5 ≤ F.n ∧ F.n < 2415919040 := by
  obtain ⟨i, -, e, hi⟩ := h.ff.get h.fra hf
  have q := chain_mem h.fra.chain hi
  have := fsize_pos (F.key (BitVec.ofNat 64 i))
  have := h.fra.n1
  rw [e]; exact ⟨hi, by omega, by omega, by omega⟩

theorem Mach.idr {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) : IdR I fs.frames.size nn :=
  ⟨h.st.vf.ids.F_lt, h.st.vf.ids.F_inj, h.st.vf.ids.N_lt, h.st.vf.ids.N_inj, h.n0⟩

theorem Stores.cell_in {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {f : Nat} (hf : f < fs.frames.size) {o : W} (ho : Off o) :
    (cellA I f o).toNat = 8 * (I.F f).toNat + o.toNat ∧ AreaF F (align8 (cellA I f o)) := by
  obtain ⟨-, i1, i2, i3⟩ := h.fr_id hf
  have e := cellA_toNat (I := I) (f := f) (by omega) ho
  have q := align8_toNat (cellA I f o)
  have := ho.nat
  exact ⟨e, .inl (by omega)⟩

theorem Mach.cells {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) :
    Cells C AreaM I fs.frames.size where
  al := fun f hf o ho => by
    have := (h.st.cell_in hf ho).1; have := Off.nat ho; omega
  dom := fun f hf o ho => by
    obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
    have := (h.st.cell_in hf ho).1; have := Off.nat ho
    have q := align8_toNat (cellA I f o)
    exact h.st.fra.dom.reg _ (by omega) (by omega) (by omega)
  out := fun f hf o ho ha => h.sepF _ ha (h.st.cell_in hf ho).2
  inj := fun f hf f' hf' o ho o' ho' e => by
    have e1 := (h.st.cell_in hf ho).1; have e2 := (h.st.cell_in hf' ho').1
    have n1 := Off.nat ho; have n2 := Off.nat ho'
    obtain ⟨m1, -⟩ := h.st.fr_id hf; obtain ⟨m2, -⟩ := h.st.fr_id hf'
    rw [e, e2] at e1
    have ei : (I.F f).toNat = (I.F f').toNat := by
      rcases Nat.lt_trichotomy (I.F f).toNat (I.F f').toNat with hl | hl | hl
      · have := chain_gap h.st.fra.chain m1 m2 hl; omega
      · exact hl
      · have := chain_gap h.st.fra.chain m2 m1 hl; omega
    exact ⟨h.st.vf.ids.F_inj f f' hf hf' (BitVec.eq_of_toNat_eq ei), BitVec.eq_of_toNat_eq (by omega)⟩

/-! ### What keeps the memo -/

theorem _root_.ConPanqueque.Lift.Memo.MemoFlat.frame {C : Ctx} {A : W → Prop} {I I' : IdMap} {nf nn : Nat} {m m' : W → W}
    {ev : List ((Nat × Nat) × Nat)} {ty : Nat → Nat → W} (h : MemoFlat C A I nf nn m ev ty)
    (hF : ∀ f, f < nf → I'.F f = I.F f) (hN : I'.N = I.N) (hV : ∀ p ∈ ev, I'.V p.2 = I.V p.2)
    (hA : ∀ a, A a → m' a = m a)
    (hc : ∀ f, f < nf → ∀ o, Off o → ld32 C m' (cellA I f o) = ld32 C m (cellA I f o)) :
    MemoFlat C A I' nf nn m' ev ty := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have hcell : ∀ f, f < nf → ∀ o, cellA I' f o = cellA I f o := fun f hf o => by unfold cellA; rw [hF f hf]
  refine ⟨g, h1.frame hA, fun o k ho hk => ?_, fun f hf => ?_⟩
  · obtain ⟨f, n, hf, hn, e⟩ := h2 o k ho hk; exact ⟨f, n, hf, hn, by rw [hF f hf, hN]; exact e⟩
  · obtain ⟨mn, me, mt, c⟩ := h3 f hf
    have hg : ∀ n, optW I'.V (NM.assoc (f, n) ev) = optW I.V (NM.assoc (f, n) ev) := fun n => by
      cases hx : NM.assoc (f, n) ev with
      | none => rfl
      | some v => exact hV _ (assoc_in hx)
    exact ⟨mn, me, mt, {
      r1 := by rw [hcell f hf, hc f hf 24 (.inl rfl)]; exact c.r1
      r2 := by rw [hcell f hf, hc f hf 28 (.inr (.inl rfl))]; exact c.r2
      r3 := by rw [hcell f hf, hc f hf 32 (.inr (.inr rfl))]; exact c.r3
      emp := fun e => by rw [hF f hf, hN]; exact c.emp e
      own := by rw [hN]; exact c.own
      hev := fun n hn => by rw [hF f hf, hN]; exact (c.hev n hn).trans (hg n).symm
      hty := fun n hn => by rw [hF f hf, hN]; exact c.hty n hn }⟩

/-- **A step on the values keeps the memo.** -/
theorem Mach.value {C : Ctx} {m m' : W → W} {I I' : IdMap} {S S' : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs fs' : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty)
    (h' : Stores C m' I' S' F cells nn fs') (hx : IdExt I I' fs) (hm : ∀ a, ¬ AreaV S a → m' a = m a)
    (hS : ∀ a, AreaV S' a → AreaV S a) (hf : fs'.frames = fs.frames) (hv : fs.vals.size ≤ fs'.vals.size)
    (hc : fs'.c = fs.c) (ho : OrgOK m' I' fs') (hg : ColOK C m' I' fs'.vals.size ty) (hp : PoolOK C m' S'.sp ty)
    (hd : Deps C m' I' cells fs') : Mach C m' I' S' F cells nn fs' ty where
  st := h'
  memo := by
    rw [hf, hc]
    refine h.memo.frame hx.F hx.N (fun p hp => hx.V _ (h.evOK p hp).2) (fun a ha => hm a (h.sepV a ha)) fun f hf o ho => ?_
    have q := h.st.cell_in hf ho
    exact ld32_congr (h.cells.al f hf o ho) (hm _ fun q' => h.st.sep _ q' q.2)
  inV := fun a q => h.inV a (hS a q)
  inF := h.inF
  evOK := fun p hp => by
    rw [hc] at hp; have := h.evOK p hp; rw [hf]; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hv⟩
  tyOK := fun f n h1 => h.tyOK f n (by rwa [hf] at h1)
  n0 := fun n hn => by rw [hx.N]; exact h.n0 n hn
  v0 := (hx.V 0 h.st.vpos).trans h.v0
  org := ho
  col := hg
  pool := hp
  dep := hd

/-- **A new frame has no entries.** -/
theorem Mach.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {S : ValSt} {F F' : FrSt} {cells : Array FCell} {nn : Nat}
    {fs fs' : NM.L2.State} {ty : Gh} {fr : FRec} {k : FKey} {vd : W} (h : Mach C m I S F cells nn fs ty)
    (h' : Stores C m' I' S F' cells nn fs') (hx : IdExt I I' fs) (hV : I'.V = I.V) (hT : I'.T = I.T) (hfr : FreshF C m m' F k vd)
    (hfs : fs' = { fs with frames := fs.frames.push fr }) (hF : I'.F fs.frames.size = nw F.n)
    (hA : ∀ a, AreaF F' a → AreaF F a)
    (hvd : ∃ dv df, DepV C m I fs dv df ∧ FarD C m cells fs.vals.size dv ∧ depL dv fr.slots < 2 ^ 32 ∧ vd = nw (depL dv fr.slots)) :
    Mach C m' I' S F' cells nn fs' ty := by
  obtain ⟨⟨S1, hS1, -, hn1, -⟩, z0, z1, z2, hout⟩ := hfr
  have n2 := hS1.n1
  rw [hn1] at n2
  have n1 := h.st.fra.n1
  have n0 := chain_le h.st.fra.chain
  have eFWP : FWP.toNat = 68719477784 := rfl
  have hn : (nw F.n).toNat = F.n := nw_toNat (by omega)
  have hl1 := h.st.fra.lb.hi; have hl2 := h.st.fra.lnb.hi
  have low : ∀ a : W, a.toNat < 2 ^ 34 + 2 ^ 31 → ¬ IxOwnF F a := fun a ha q => by
    unfold IxOwnF FTn at q; omega
  have old : ∀ f, f < fs.frames.size → ∀ o, Off o → ld32 C m' (cellA I f o) = ld32 C m (cellA I f o) :=
    fun f hf o ho => by
      obtain ⟨-, i1, i2, -⟩ := h.st.fr_id hf
      have e := (h.st.cell_in hf ho).1; have := Off.nat ho
      have q := align8_toNat (cellA I f o)
      exact ld32_congr (h.cells.al f hf o ho) (hout _ (low _ (by omega)) (ne_of_toNat (by omega)) (by omega))
  subst hfs
  have key := h.memo.frame (I' := I') (m' := m') hx.F hx.N (fun p _ => by rw [hV]) (fun a ha => by
    have hq := h.sepF a ha
    simp only [AreaF, not_or] at hq
    exact hout a hq.2.2 hq.2.1 (by have := hq.1; have := fsize_pos k; omega)) old
  refine ⟨h', ?_, h.inV, fun a q => h.inF a (hA a q), fun p hp => ?_, fun f n h1 => ?_, fun n hn => ?_, by rw [hV]; exact h.v0,
    h.org.frame hx rfl (by show _ ≤ (fs.frames.push fr).size; rw [Array.size_push]; omega) rfl fun v h0 h1 => ?_,
    h.col.frame h.st (fun v hv => by rw [hV]) (fun a ha => ?_) hT, h.pool.frame h.st.val.sp1 fun a a1 a2 => ?_, ?_⟩
  rotate_right
  · obtain ⟨dv, df, d1, d2, d3, rfl⟩ := hvd
    have hFC : ∀ a, AreaFC a → m' a = m a := fun a ha => by
      have q : ¬ AreaF F a := fun q => by have := h.inF a q; unfold WF at this; unfold AreaFC at ha; rcases this with c | rfl | c | c <;> omega
      simp only [AreaF, not_or] at q
      exact hout a q.2.2 q.2.1 (by have := q.1; unfold AreaFC at ha; omega)
    obtain ⟨df', d4⟩ := d1.pushF (fs' := { fs with frames := fs.frames.push fr }) h.st hx hV rfl
      (by rw [hF]; exact z0.trans (congrArg some (lo32_small (by rw [nw_toNat d3]; exact d3)))) (hT := hT) fun a ha => by
        rcases ha with ha | ⟨f, hf, rfl⟩ | ha
        · have hq := h.st.sep a (.inl (by omega))
          simp only [AreaF, not_or] at hq
          exact hout a hq.2.2 hq.2.1 (by have := hq.1; have := fsize_pos k; omega)
        · obtain ⟨-, i1, i2, -⟩ := h.st.fr_id hf
          obtain ⟨r0, -, -⟩ := h.st.fw_al hf
          exact hout _ (low _ (by omega)) (ne_of_toNat (by omega)) (by omega)
        · exact hFC a ha
    exact ⟨dv, df', d4, d2.frame hFC⟩
  rotate_right
  · have hq := h.st.sep a (.inl (by omega))
    simp only [AreaF, not_or] at hq
    exact hout a hq.2.2 hq.2.1 (by have := hq.1; have := fsize_pos k; omega)
  rotate_right
  · have hq := h.st.sep a (by rcases ha with ha | ha
                              · exact .inl (by omega)
                              · exact .inr (.inr (.inr (.inl ha))))
    simp only [AreaF, not_or] at hq
    exact hout a hq.2.2 hq.2.1 (by have := hq.1; have := fsize_pos k; omega)
  rotate_right
  · obtain ⟨e1, e2, e3, e4⟩ := h.st.aux h0 h1
    exact hout _ (low _ (by omega)) (ne_of_toNat (by omega)) (by omega)
  · show MemoFlat C AreaM I' (fs.frames.push fr).size nn m' fs.c.ev ty.ty
    rw [Array.size_push]
    obtain ⟨g, h1, h2, h3⟩ := key
    refine ⟨g, h1, fun o k ho hk => ?_, fun f hf => ?_⟩
    · obtain ⟨f, n, hf, hn', e⟩ := h2 o k ho hk; exact ⟨f, n, by omega, hn', e⟩
    by_cases hf' : f < fs.frames.size
    · exact h3 f hf'
    obtain rfl : f = fs.frames.size := by omega
    have hrow : rowF (BitVec.ofNat 64 F.n) = I'.F fs.frames.size <<< (3 : Nat) := by rw [hF]; rfl
    have r0 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by
      have := rowF_toNat (i := BitVec.ofNat 64 F.n) (by rw [show (BitVec.ofNat 64 F.n).toNat = F.n from hn]; omega)
      rw [this]; congr 1
    have r24 : (rowF (BitVec.ofNat 64 F.n) + 24).toNat = 8 * F.n + 24 := by rw [← r0]; exact addK _ 24 (by omega)
    have r28 : (rowF (BitVec.ofNat 64 F.n) + 28).toNat = 8 * F.n + 28 := by rw [← r0]; exact addK _ 28 (by omega)
    have a28 : align8 (rowF (BitVec.ofNat 64 F.n) + 28) = rowF (BitVec.ofNat 64 F.n) + 24 :=
      BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
    have a24 : align8 (rowF (BitVec.ofNat 64 F.n) + 24) = rowF (BitVec.ofNat 64 F.n) + 24 :=
      BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
    have dd : C.dom (rowF (BitVec.ofNat 64 F.n) + 24) = true :=
      h.st.fra.dom.reg _ (by omega) (by omega) (by omega)
    have hz : ∀ o n, n < nn → Fld o → g o (pair (I'.F fs.frames.size) (I'.N n)) = 0 := fun o n hn' ho =>
      Decidable.byContradiction fun hne => by
        obtain ⟨f, n1, hf1, hn1', e⟩ := h2 o _ ho hne
        have e := congrArg (fun x : W => x >>> (32 : Nat)) e
        rw [pair_hi (by rw [hF, hn]; omega) (by rw [hx.N]; exact h.st.vf.ids.N_lt n hn'),
          pair_hi (by rw [hx.F f hf1]; exact h.st.vf.ids.F_lt f hf1) (by rw [hx.N]; exact h.st.vf.ids.N_lt n1 hn1'),
          hF, hx.F f hf1] at e
        obtain ⟨-, -, i2, -⟩ := h.st.fr_id hf1
        rw [← e, hn] at i2; omega
    have hl : ∀ o n, n < nn → Fld o → Memo.look g 0 0 o (pair (I'.F fs.frames.size) (I'.N n)) = 0 := fun o n hn' ho => by
      unfold Memo.look
      split
      · rfl
      · first
        | rfl
        | exact hz o n hn' ho
        | (split <;> first | rfl | exact hz o n hn' ho)
    refine ⟨0, 0, 0, {
      r1 := ?_
      r2 := ?_
      r3 := by unfold cellA; rw [← hrow]; exact z2
      emp := fun _ => ⟨rfl, rfl, hz⟩
      own := .inl rfl
      hev := fun n hn' => ?_
      hty := fun n hn' => (hl 12 n hn' (.inr rfl)).trans (h.tyOK _ n (Nat.le_refl _)).symm }⟩
    · unfold cellA; rw [← hrow, ld32_eq C _ (by omega), a24, ite_eq_left dd, z1, ite_eq_left (by omega)]; rfl
    · unfold cellA; rw [← hrow, ld32_eq C _ (by omega), a28, ite_eq_left dd, z1, ite_eq_right (by omega)]; rfl
    · rw [hl 8 n hn' (.inl rfl)]
      cases hq : NM.assoc (fs.frames.size, n) fs.c.ev with
      | none => rfl
      | some v => exact absurd (h.evOK _ (assoc_in hq)).1 (Nat.lt_irrefl _)
  · have := h.evOK p hp
    exact ⟨by show _ < (fs.frames.push fr).size; rw [Array.size_push]; omega, this.2⟩
  · have h1 : (fs.frames.push fr).size ≤ f := h1
    rw [Array.size_push] at h1; exact h.tyOK f n (by omega)
  · rw [hx.N]; exact h.n0 n hn

/-- A new frame writes inside the frame store. -/
theorem frame_out {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} {k : FKey} {vd : W} (h : Mach C m I S F cells nn fs ty)
    (hfr : FreshF C m m' F k vd) (a : W) (ha : ¬ AreaS a) : m' a = m a := by
  obtain ⟨⟨S1, hS1, -, hn1, -⟩, -, z1, z2, hout⟩ := hfr
  have n2 := hS1.n1
  rw [hn1] at n2
  have n1 := h.st.fra.n1
  have n0 := chain_le h.st.fra.chain
  have hn : (nw F.n).toNat = F.n := nw_toNat (by omega)
  have hq : ¬ AreaF F a := fun q => ha (.inr (.inl (h.inF a q)))
  simp only [AreaF, not_or] at hq
  exact hout a hq.2.2 hq.2.1 (by have := hq.1; have := fsize_pos k; omega)

/-! ### The operations -/

theorem internV_c {r : VRec} {fs fs' : NM.L2.State} {v : Nat} (h : internV r fs = .ok (v, fs')) : fs'.c = fs.c := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

theorem mkApp2_c {f : Nat} {more : List Nat} {fs fs' : NM.L2.State} {v : Nat}
    (h : mkApp2 f more fs = .ok (v, fs')) : fs'.c = fs.c := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · split at h
      · exact internV_c h
      · exact nomatch h
    · split at h
      · exact internV_c h
      · exact nomatch h
    · exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- The origins of the old values lie outside what a new value writes. -/
theorem Mach.aux_old {m m' : W → W} (h : Mach C m I S F cells nn fs ty) {i : W} (a1 : (auxV i).toNat = 16 * i.toNat)
    (a2 : 2 ^ 28 < i.toNat) (a3 : i.toNat < S.n) (a4 : S.n < 402653184)
    (hm : ∀ a : W, 2 ^ 32 ≤ a.toNat ∧ a.toNat < 6442450944 → ¬ IxOwn S a → a ≠ VN → a ≠ align8 (tyA (BitVec.ofNat 64 S.n)) → ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
      ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) → m' a = m a) : m' (auxV i) = m (auxV i) := by
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by rw [BitVec.toNat_ofNat]; omega)
  have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
  have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have eN : VN.toNat = 68719477768 := rfl
  have eT : VT.toNat = 68719481216 := rfl
  exact hm _ (by omega) (fun c => by unfold IxOwn at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega)

/-- Two stores of one memory have the same pool mark. -/
theorem sp_eq {C : Ctx} {m m' : W → W} {S S' : ValSt} (h : ValRep C m S) (h' : ValRep C m' S') (e : m' SPP = m SPP) : S.sp = S'.sp := by
  have q := congrArg BitVec.toNat (h.spw.symm.trans (e.symm.trans h'.spw))
  have a := h.sp1; have b := h'.sp1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q; omega

/-- So does the pool. -/
theorem Mach.pool_old {m m' : W → W} (h : Mach C m I S F cells nn fs ty) {a : W} (a1 : 6442450944 ≤ a.toNat) (a2 : a.toNat < 7516192768)
    (hm : ∀ a : W, ¬ IxOwn S a → a ≠ VN → a ≠ align8 (tyA (BitVec.ofNat 64 S.n)) → ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
      ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) → m' a = m a) : m' a = m a := by
  have n0 := h.st.val.n0; have n1 := h.st.val.n1
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by rw [BitVec.toNat_ofNat]; omega)
  have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
  have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have eN : VN.toNat = 68719477768 := rfl
  have eT : VT.toNat = 68719481216 := rfl
  exact hm a (fun c => by unfold IxOwn at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega)

/-- **A caller pins the pool as it is**: what holds afterwards for the pinned ghost holds for the old one, and the pool has kept its words. -/
def Gh.pin (g : Gh) (sp : Nat) (p : W → W) : Gh := { g with sp := sp, pool := ⟨p, g.pool.ms⟩ }

theorem Mach.pin {m : W → W} (h : Mach C m I S F cells nn fs ty) (p : W → W)
    (hp : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * S.sp → ld32 C m a = some (p a)) :
    Mach C m I S F cells nn fs (ty.pin S.sp p) :=
  { h with pool := ⟨Nat.le_refl _, hp⟩, col := ⟨h.col.rd, h.col.zero, h.col.lrd⟩ }

theorem Mach.unpin {m : W → W} {sp : Nat} {p : W → W} (h : Mach C m I S F cells nn fs (ty.pin sp p)) (hs : ty.sp ≤ sp)
    (hp : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * ty.sp → p a = ty.pool a) : Mach C m I S F cells nn fs ty :=
  { h with col := ⟨h.col.rd, h.col.zero, h.col.lrd⟩, pool := ⟨Nat.le_trans hs h.pool.le, fun a a1 a2 a3 => by
      rw [← hp a a1 a2 a3]; exact h.pool.rd a a1 a2 (Nat.lt_of_lt_of_le a3 (Nat.mul_le_mul_left _ hs))⟩ }

/-- So do the memo words. -/
theorem Mach.col_old {m m' : W → W} (h : Mach C m I S F cells nn fs ty) {i : W} (a2 : 2 ^ 28 < i.toNat) (a3 : i.toNat < S.n) (a4 : S.n < 402653184)
    (ht : ∀ a : W, a.toNat % 4 = 0 → 313532612608 ≤ a.toNat → a.toNat < 314069483520 → a ≠ tyA (BitVec.ofNat 64 S.n) →
      ld32 C m' a = ld32 C m a)
    (hm : ∀ a : W, 2 ^ 32 ≤ a.toNat ∧ a.toNat < 12884901888 ∧ ¬ (6442450944 ≤ a.toNat ∧ a.toNat < 7516192768) → ¬ IxOwn S a → a ≠ VN → a ≠ align8 (tyA (BitVec.ofNat 64 S.n)) → ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
      ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) → m' a = m a) (c : Nat) : rowW C m' i c = rowW C m i c := by
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by rw [BitVec.toNat_ofNat]; omega)
  have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
  have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have q4 := tyA_toNat (i := i) (by omega)
  have eN : VN.toNat = 68719477768 := rfl
  have eT : VT.toNat = 68719481216 := rfl
  obtain ⟨e1, e2, -, -, e5, -⟩ := rowW_addr (i := i) (by omega)
  have key : ∀ a : W, 2 ^ 32 ≤ a.toNat ∧ a.toNat < 12884901888 ∧ ¬ (6442450944 ≤ a.toNat ∧ a.toNat < 7516192768) → ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
      ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) → m' a = m a := fun a b1 b2 b3 =>
    hm a b1 (fun c => by unfold IxOwn at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) b2 b3
  exact rowW_congr (by omega) (key _ (by omega) (by omega) (by omega)) (key _ (by omega) (by omega) (by omega)) (key _ (by omega) (by omega) (by omega))
    (ht _ (by omega) (by omega) (by omega) (ne_of_toNat (by omega))) c

/-- **The depth words after a new row.** -/
theorem Mach.dep_push {m m' : W → W} {I' : IdMap} {fs' : NM.L2.State} {r : VRec} (h : Mach C m I S F cells nn fs ty) (hx : IdExt I I' fs)
    (hr : Rng fs.vals.size fs.frames.size nn r) (hl : ∀ l ty, r = .var l ty → l < fs.vals.size) (hv : fs'.vals = fs.vals.push r)
    (hf : fs'.frames = fs.frames) (hn : I'.V fs.vals.size = BitVec.ofNat 64 S.n) (hd : C.dom (rowV (BitVec.ofNat 64 S.n) + 8) = true)
    (hw : ∀ {dv df}, DepV C m I fs dv df → ∃ k : W, k.toNat < 2 ^ 32 ∧ m' (rowV (BitVec.ofNat 64 S.n) + 8) = k ||| nw (rowDep dv df r) <<< (32 : Nat))
    (ho : ∀ a, ¬ AreaV S a → m' a = m a)
    (hm : ∀ a : W, 2 ^ 33 ≤ a.toNat ∧ a.toNat < 12884901888 → ¬ IxOwn S a → a ≠ VN → a ≠ align8 (tyA (BitVec.ofNat 64 S.n)) → ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
      ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) → m' a = m a) (hT : I'.T = I.T) : Deps C m' I' cells fs' := by
  obtain ⟨dv, df, d1, d2⟩ := h.dep
  obtain ⟨k, k1, k2⟩ := hw d1
  have n0 := h.st.val.n0; have n1 := h.st.val.n1
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by rw [BitVec.toNat_ofNat]; omega)
  have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
  have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have eN : VN.toNat = 68719477768 := rfl
  have eT : VT.toNat = 68719481216 := rfl
  have r0 := rowV_toNat (i := BitVec.ofNat 64 S.n) (by omega)
  have r8 : (rowV (BitVec.ofNat 64 S.n) + 8).toNat = (rowV (BitVec.ofNat 64 S.n)).toNat + 8 := addK _ 8 (by omega)
  have hsz : 2 ^ 28 + fs.vals.size ≤ S.n + 1 := by
    by_cases e : fs.vals.size = 1
    · omega
    · obtain ⟨-, -, a3, -⟩ := h.st.aux (v := fs.vals.size - 1) (by have := h.st.vpos; omega) (by have := h.st.vpos; omega)
      have := h.st.vf.ids.V_lo (fs.vals.size - 1) (by have := h.st.vpos; omega) (by have := h.st.vpos; omega); omega
  have hle : rowDep dv df r < 2 ^ 32 := by have := d1.rle h.st hr hl; omega
  have hFC : ∀ a, AreaFC a → m' a = m a := fun a ha => ho a fun q => by
    have := h.inV a q; unfold WV at this; unfold AreaFC at ha
    have eS : SPP.toNat = 68719477776 := rfl
    rcases this with c | rfl | rfl | c | c | c <;> omega
  obtain ⟨dv', e1, e2⟩ := d1.push h.st hx hr hl hv hf (by
      rw [hn, show rowV (BitVec.ofNat 64 S.n) + 12 = rowV (BitVec.ofNat 64 S.n) + 8 + 4 from BitVec.eq_of_toNat_eq (by
        have u1 : (rowV (BitVec.ofNat 64 S.n) + 12).toNat = _ := addK _ 12 (by omega)
        have u2 : (rowV (BitVec.ofNat 64 S.n) + 8 + 4).toNat = _ := addK _ 4 (by omega)
        omega)]
      exact ld32_hiW (by omega) hd (by omega) k2 k1 (by rw [nw_toNat hle]; exact hle))
    (fun i b2 a3 => by
      have r1 := rowV_toNat (i := i) (by omega)
      have b1 : (rowV i + 12).toNat = 32 * i.toNat + 12 := by rw [← r1]; exact addK _ 12 (by omega)
      have q5 := align8_toNat (rowV i + 12)
      exact ld32_congr (by omega) (hm _ (by omega) (fun c => by unfold IxOwn at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega)))
    (fun f h1 => ho _ fun q => h.st.sep _ q (.inl (by
      obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id h1
      obtain ⟨r0, -, -⟩ := h.st.fw_al h1
      omega))) hT
  exact ⟨dv', df, e2, d2.push hFC (by rw [hv, Array.size_push]; omega) e1⟩

/-- A new row has no memo words. -/
theorem rowW_new {m : W → W} {i t : W} (hd : DomV C) (h1 : 2 ^ 28 < i.toNat) (h2 : i.toNat < 402653184) (ht : t.toNat / 256 % 256 = 0)
    (e1 : m (rowV i + 16) = t <<< (32 : Nat)) (e2 : m (rowV i + 24) = 0) (e3 : m (auxV i + 8) = 0) (e4 : ld32 C m (tyA i) = some 0) (c : Nat) :
    rowW C m i c = some 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6⟩ := rowW_addr h2
  have d1 := hd.lo (rowV i + 16) (by omega) (by omega) (by omega)
  have d2 := hd.lo (rowV i + 24) (by omega) (by omega) (by omega)
  have d3 := hd.lo (auxV i + 8) (by omega) (by omega) (by omega)
  have z : ∀ x : W, (if x.toNat % 8 = 0 then lo32 0 else hi32 0) = (0 : W) := fun x => by split <;> rfl
  have w : (t <<< (32 : Nat)).toNat = t.toNat % 2 ^ 32 * 2 ^ 32 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  unfold rowW
  split
  · rw [ld32_eq C _ (by omega), b1, ite_eq_left d1, e1, ite_eq_left (by omega)]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    simp only [lo32, BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl, w]; omega
  · rw [ld32_eq C _ (by omega), b2, ite_eq_left d2, e2, z]
  · rw [ld32_eq C _ (by omega), b3, ite_eq_left d2, e2, z]
  · rw [ld32_eq C _ (by omega), b5, ite_eq_left d3, e3, z]
  · rw [ld32_eq C _ (by omega), b6, ite_eq_left d3, e3, z]
  · exact e4
  · rw [ld8_eq, b4, ite_eq_left d1, e1, w, a4, show (32 * i.toNat + 21) % 8 = 5 from by omega]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl, show 256 ^ 5 = 2 ^ 32 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by decide)]
    omega

/-- The flags of a new spine are 0. -/
theorem spine_flag (n : W) : ((11 : W) ||| n <<< (16 : Nat)).toNat / 256 % 256 = 0 := by
  have : (((11 : W) ||| n <<< (16 : Nat)) >>> (8 : Nat)) &&& (255 : W) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · have h11 : (11 : W).getLsbD (8 + i) = false := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h11]; simp; omega
    · have : (255 : W).getLsbD i = false := by
        have e : (255 : W) = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
        rw [e, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp; omega
      rw [this]; simp
  have := congrArg BitVec.toNat this
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (255 : W).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  exact this

theorem toKey_tag {nv nf : Nat} {r : VRec} {tag a b k : W} (hr : Rng nv nf nn r) (h : toKey I r = .row tag a b k) : tag.toNat < 14 := by
  cases r <;> simp only [toKey, VKey.row.injEq, reduceCtorEq] at h
  case lit k x => obtain ⟨rfl, -⟩ := h; rw [nw_toNat (by have := hr.2.1; omega)]; have := hr.2.1; omega
  case none => exact hr.elim
  all_goals obtain ⟨rfl, -⟩ := h; decide

/-- **`intern`** is `internV` and keeps the machine. -/
theorem intern_mach (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {r : VRec} {tag a b k vd : W}
    (h : Mach C s.mem I S F cells nn fs ty) (hr : Rng fs.vals.size fs.frames.size nn r)
    (hk : toKey I r = .row tag a b k) (hvd : VdIs C s.mem tag a b vd) (hf : HintOk s.ffi relName)
    (hl : ∀ l ty, r = .var l ty → l < fs.vals.size := by exact fun _ _ q => nomatch q) :
    wp (Nm.l_intern C tag a b k) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ v fs' I' S',
      internV r fs = .ok (v, fs') ∧ w = I'.V v ∧ IdExt I I' fs ∧ I'.F = I.F ∧
      Mach C s'.mem I' S' F cells nn fs' ty ∧ ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  refine (intern_stores hX h.st hr hk hvd hf).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, v, fs', I', S', e2, e3, e4, ⟨e5, eT⟩, e6, e7, e8⟩
  have hout : ∀ a, ¬ AreaV S a → s'.mem a = s.mem a := fun a ha => by
    rcases e8 with ⟨e, -⟩ | e
    · rw [e]
    · exact fresh_area h.st.val.n0 h.st.val.n1 e.2 a ha
  have horg : OrgOK s'.mem I' fs' := by
    rcases e8 with ⟨e, rfl⟩ | ⟨⟨z1, z2⟩, -, -, -, -, z3, -, -, -, z4⟩
    · rw [e]; exact h.org.frame e4 rfl (Nat.le_refl _) rfl fun _ _ _ => rfl
    · refine h.org.push e4 z1 (by rw [(internV_st e2).1]; exact Nat.le_refl _) (by rw [internV_c e2]) (fun v h0 h1 => ?_) (by rw [z2]; exact z3)
      obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
      exact h.aux_old a1 a2 a3 a4 fun a _ => z4 a
  have hcol : ColOK C s'.mem I' fs'.vals.size ty := by
    rcases e8 with ⟨e, rfl⟩ | ⟨⟨z1, z2⟩, -, -, c1, c2, z3, c3, c4, c5, z4⟩
    · rw [e]; exact h.col.frame h.st e4.V (fun _ _ => rfl) eT
    · rw [z1]
      have n0 := h.st.val.n0; have n1 := h.st.val.n1
      have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
      refine h.col.push e4.V (fun v h0 h1 c => ?_) (fun c => ?_) (fun n f h0 c => ?_) eT
      rotate_right
      · obtain ⟨a2, a3, a4, -⟩ := h.st.taux h0
        exact h.col_old a2 a3 a4 c5 (fun a _ => z4 a) c
      · obtain ⟨-, a2, a3, a4⟩ := h.st.aux h0 h1
        exact h.col_old a2 a3 a4 c5 (fun a _ => z4 a) c
      · rw [z2]
        exact rowW_new h.st.val.dom (by omega) (by omega) (by have := toKey_tag hr hk; omega) c1 c2 c3 c4 c
  have hpool : PoolOK C s'.mem S'.sp ty := by
    have n0 := h.st.val.n0; have n1 := h.st.val.n1; have sp1 := h.st.val.sp1
    rcases e8 with ⟨e, -⟩ | ⟨-, ⟨S1, r1, -, -, r2, -⟩, -, -, -, -, -, -, -, z4⟩
    · exact h.pool.step (Nat.le_of_eq (sp_eq h.st.val e6.val (by rw [e]))) fun _ _ _ _ => by rw [e]
    · refine h.pool.step (Nat.le_of_eq (r2.symm.trans (sp_eq r1 e6.val rfl))) fun a a1 a2 a3 => ld32_congr a1 ?_
      have q := align8_toNat a
      exact h.pool_old (a := align8 a) (by omega) (by omega) z4
  have hdep : Deps C s'.mem I' cells fs' := by
    have n0 := h.st.val.n0; have n1 := h.st.val.n1
    rcases e8 with ⟨e, rfl⟩ | ⟨⟨z1, z2⟩, -, w1, -, -, -, -, -, -, z4⟩
    · exact h.dep.frame h.st e4 rfl rfl (fun a _ => by rw [e]) eT
    · rcases internV_push e2 with rfl | ⟨p1, p2⟩
      · omega
      have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
      have r0 := rowV_toNat (i := BitVec.ofNat 64 S.n) (by omega)
      have r8 : (rowV (BitVec.ofNat 64 S.n) + 8).toNat = (rowV (BitVec.ofNat 64 S.n)).toNat + 8 := addK _ 8 (by omega)
      refine h.dep_push e4 hr hl p1 p2 z2 (h.st.val.dom.lo _ (by omega) (by omega) (by omega)) (fun d => ⟨k, ?_, ?_⟩) hout (fun a _ => z4 a) eT
      · exact (plain_of h.st.vf.ids hr hk).2.2.2.2.1
      · rw [w1, d.vd_row hr hk hvd]
  exact ⟨e1, v, fs', I', S', e2, e3, e4, e5, h.value e6 e4 hout e7 (internV_st e2).1 (internV_st e2).2 (internV_c e2) horg hcol hpool hdep,
    fun a ha => hout a fun q => ha (.inl (h.inV a q))⟩

/-- The machine after a new λ-type row. -/
theorem Mach.valueT {m m' : W → W} {S' : ValSt} {n f : Nat} {vd : W}
    (h : Mach C m I S F cells nn fs ty) (hfr : f < fs.frames.size) (hz : I.T n f = 0 → ty.lcol n f = 0)
    (hvd : ld32 C m (rowF (I.F f) + 4) = some vd) (z : I.T n f = 0)
    (e4 : IdExt I (I.addT n f (BitVec.ofNat 64 S.n)) fs) (e7 : Stores C m' (I.addT n f (BitVec.ofNat 64 S.n)) S' F cells nn fs)
    (e8 : ∀ a, AreaV S' a → AreaV S a)
    (hfresh : Fresh C m m' S (.row 10 (I.N n) (I.F f) 0) (0 ||| vd <<< (32 : Nat)) (10 <<< (32 : Nat))) :
    Mach C m' (I.addT n f (BitVec.ofNat 64 S.n)) S' F cells nn fs ty ∧ ∀ a, ¬ AreaS a → m' a = m a := by
  have hout := fresh_area h.st.val.n0 h.st.val.n1 hfresh
  obtain ⟨⟨S1, r1, -, -, r2, -⟩, w1, c1, c2, z3, c3, c4, c5, z4⟩ := hfresh
  have n0 := h.st.val.n0; have n1 := h.st.val.n1; have sp1 := h.st.val.sp1
  have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have eN : VN.toNat = 68719477768 := rfl
  have eT : VT.toNat = 68719481216 := rfl
  have new : (I.addT n f (BitVec.ofNat 64 S.n)).T n f = BitVec.ofNat 64 S.n := by simp only [IdMap.addT, and_self, ite_true]
  have r0 := rowV_toNat (i := BitVec.ofNat 64 S.n) (by omega)
  have r8 : (rowV (BitVec.ofNat 64 S.n) + 8).toNat = (rowV (BitVec.ofNat 64 S.n)).toNat + 8 := addK _ 8 (by omega)
  have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by omega)
  have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
  have t10 : (10 : W).toNat = 10 := rfl
  have hrow : ∀ c, rowW C m' (BitVec.ofNat 64 S.n) c = some 0 := fun c => rowW_new (t := 10) h.st.val.dom (by omega) (by omega) (by omega) c1 c2 c3 c4 c
  have hvl : vd.toNat < 2 ^ 32 := ConPanqueque.Lift.Vals.ld32_lt (by have := h.st.fw_al hfr; omega) hvd
  refine ⟨h.value e7 e4 hout e8 rfl (Nat.le_refl _) rfl ⟨fun v h0 h1 => ?_, h.org.lt⟩
    ⟨fun v h0 h1 c => ?_, h.col.zero, fun n' f' h0 => ?_⟩ ?_ ?_, fun a ha => hout a fun q => ha (.inl (h.inV a q))⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
    exact (h.aux_old a1 a2 a3 a4 fun a _ => z4 a).trans (h.org.rd v h0 h1)
  · obtain ⟨-, a2, a3, a4⟩ := h.st.aux h0 h1
    exact (h.col_old a2 a3 a4 c5 (fun a _ => z4 a) c).trans (h.col.rd v h0 h1 c)
  · by_cases c : n' = n ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := c
      rw [new, hz z]; exact ⟨hrow 1, 0, hrow 2⟩
    · simp only [IdMap.addT, c, ite_false] at h0 ⊢
      obtain ⟨a2, a3, a4, -⟩ := h.st.taux h0
      rw [h.col_old a2 a3 a4 c5 (fun a _ => z4 a) 1, h.col_old a2 a3 a4 c5 (fun a _ => z4 a) 2]; exact h.col.lrd n' f' h0
  · refine h.pool.step (Nat.le_of_eq (r2.symm.trans (sp_eq r1 e7.val rfl))) fun a a1 a2 a3 => ld32_congr a1 ?_
    have q := align8_toNat a
    exact h.pool_old (a := align8 a) (by omega) (by omega) z4
  · refine h.dep.pushT h.st hfr hvd ?_ (fun i i1 i2 => ?_) fun a ha => ?_
    · rw [show rowV (BitVec.ofNat 64 S.n) + 12 = rowV (BitVec.ofNat 64 S.n) + 8 + 4 from BitVec.eq_of_toNat_eq (by
        have u1 : (rowV (BitVec.ofNat 64 S.n) + 12).toNat = _ := addK _ 12 (by omega)
        have u2 : (rowV (BitVec.ofNat 64 S.n) + 8 + 4).toNat = _ := addK _ 4 (by omega)
        omega)]
      exact ld32_hiW (by omega) (h.st.val.dom.lo _ (by omega) (by omega) (by omega)) (by omega) w1 (by decide) hvl
    · have r1 := rowV_toNat (i := i) (by omega)
      have b1 : (rowV i + 12).toNat = 32 * i.toNat + 12 := by rw [← r1]; exact addK _ 12 (by omega)
      have q5 := align8_toNat (rowV i + 12)
      exact ld32_congr (by omega) (z4 _ (fun c => by unfold IxOwn at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega))
    · refine hout a fun q => ?_
      rcases ha with ⟨g, hg, rfl⟩ | ha
      · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hg
        obtain ⟨r0, -, -⟩ := h.st.fw_al hg
        exact h.st.sep _ q (.inl (by omega))
      · have := h.inV a q; unfold WV at this; unfold AreaFC at ha
        have eS : SPP.toNat = 68719477776 := rfl
        rcases this with c | rfl | rfl | c | c | c <;> omega

/-- **`intern` of a λ-type row** keeps the machine; a row made now has no domain yet. -/
theorem intern_ty_mach (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {n f : Nat} {vd : W}
    (h : Mach C s.mem I S F cells nn fs ty) (hn : n < nn) (hfr : f < fs.frames.size) (hz : I.T n f = 0 → ty.lcol n f = 0)
    (hvd : ld32 C s.mem (rowF (I.F f) + 4) = some vd) (hf : HintOk s.ffi relName) :
    wp (Nm.l_intern C 10 (I.N n) (I.F f) 0) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ I' S',
      w = I'.T n f ∧ w ≠ 0 ∧ IdExt I I' fs ∧ I'.V = I.V ∧ I'.F = I.F ∧
      Mach C s'.mem I' S' F cells nn fs ty ∧ ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  have hvi : VdIs C s.mem 10 (I.N n) (I.F f) vd := ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => hvd, fun _ q => absurd q (by decide)⟩
  refine (intern_ty_stores hX h.st hn hfr hvi hf).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, I', S', e2, e3, e4, e5, e6, e7, e8, ⟨m1, rfl, rfl⟩ | ⟨⟨z, rfl⟩, hfresh⟩⟩
  · exact ⟨e1, I', S', e2, e3, e4, e5, e6, (by rw [m1]; exact h), fun a _ => by rw [m1]⟩
  exact ⟨e1, _, S', e2, e3, e4, e5, e6, h.valueT hfr hz hvd z e4 e7 e8 hfresh⟩

/-- **`mk_app`** is `mkApp2` and keeps the machine. -/
theorem mk_app_mach (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {f : Nat} {more : List Nat} {b : W}
    (h : Mach C s.mem I S F cells nn fs ty) (f0 : 0 < f) (f1 : f < fs.vals.size)
    (hm : ∀ x ∈ more, 0 < x ∧ x < fs.vals.size) (hx : ArgsAt C s.mem b (more.map I.V)) (hmo : MoreOK S b more.length)
    (hfo : HintOk s.ffi relName) :
    wp (Nm.l_mk_app C (I.V f) b (BitVec.ofNat 64 more.length)) (fun w s' => SameF s.ffi s'.ffi ∧
      ∃ v fs' I' S', mkApp2 f more fs = .ok (v, fs') ∧ w = I'.V v ∧ IdExt I I' fs ∧ I'.F = I.F ∧
      Mach C s'.mem I' S' F cells nn fs' ty ∧ ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  refine (mk_app_stores hX h.st f0 f1 hm hx hmo hfo).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, v, fs', I', S', e2, e3, e4, ⟨e5, eT⟩, e6, e7, e8⟩
  have hout : ∀ a, ¬ AreaV S a → s'.mem a = s.mem a := fun a ha => by
    rcases e8 with ⟨e, -⟩ | ⟨-, hd, as, e⟩
    · rw [e]
    · exact freshA_area h.st.val.n0 h.st.val.n1 e a ha
  have horg : OrgOK s'.mem I' fs' := by
    rcases e8 with ⟨e, rfl⟩ | ⟨⟨z1, z2⟩, hd, as, -, -, -, -, -, z3, -, -, -, -, z4⟩
    · rw [e]; exact h.org.frame e4 rfl (Nat.le_refl _) rfl fun _ _ _ => rfl
    · refine h.org.push e4 z1 (by rw [(mkApp2_st e2).1]; exact Nat.le_refl _) (by rw [mkApp2_c e2]) (fun v h0 h1 => ?_) (by rw [z2]; exact z3)
      obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
      exact h.aux_old a1 a2 a3 a4 fun a b0 b1 b2 b3 b4 b5 => z4 a b1 b2 (ne_of_toNat (by have : SPP.toNat = 68719477776 := rfl; omega)) b3 b4 b5 (by omega)
  have hcol : ColOK C s'.mem I' fs'.vals.size ty := by
    rcases e8 with ⟨e, rfl⟩ | ⟨⟨z1, z2⟩, hd, as, -, -, -, c1, c2, z3, c3, c4, c5, -, z4⟩
    · rw [e]; exact h.col.frame h.st e4.V (fun _ _ => rfl) eT
    · rw [z1]
      have n0 := h.st.val.n0; have n1 := h.st.val.n1
      have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
      refine h.col.push e4.V (fun v h0 h1 c => ?_) (fun c => ?_) (fun n f h0 c => ?_) eT
      rotate_right
      · obtain ⟨a2, a3, a4, -⟩ := h.st.taux h0
        exact h.col_old a2 a3 a4 c5 (fun a b0 b1 b2 b3 b4 b5 =>
          z4 a b1 b2 (ne_of_toNat (by have : SPP.toNat = 68719477776 := rfl; omega)) b3 b4 b5 (by omega)) c
      · obtain ⟨-, a2, a3, a4⟩ := h.st.aux h0 h1
        exact h.col_old a2 a3 a4 c5 (fun a b0 b1 b2 b3 b4 b5 =>
          z4 a b1 b2 (ne_of_toNat (by have : SPP.toNat = 68719477776 := rfl; omega)) b3 b4 b5 (by omega)) c
      · rw [z2]
        exact rowW_new h.st.val.dom (by omega) (by omega) (spine_flag _) c1 c2 c3 c4 c
  have hpool : PoolOK C s'.mem S'.sp ty := by
    rcases e8 with ⟨e, -⟩ | ⟨-, hd, as, ⟨S1, r1, -, -, r2, -⟩, -, -, -, -, -, -, -, -, z4, -⟩
    · exact h.pool.step (Nat.le_of_eq (sp_eq h.st.val e6.val (by rw [e]))) fun _ _ _ _ => by rw [e]
    · exact h.pool.step (Nat.le_trans r2 (Nat.le_of_eq (sp_eq r1 e6.val rfl))) z4
  have hdep : Deps C s'.mem I' cells fs' := by
    have n0 := h.st.val.n0; have n1 := h.st.val.n1
    rcases e8 with ⟨e, rfl⟩ | ⟨⟨z1, z2⟩, hd, as, ⟨S1, r1, -, hn1, -, -, hkey, -⟩, -, w1, -, -, -, -, -, -, -, z4⟩
    · exact h.dep.frame h.st e4 rfl rfl (fun a _ => by rw [e]) eT
    · rcases mkApp2_push e2 h.st f0 f1 hm with rfl | ⟨hd', as', p1, p2, p3, p4⟩
      · omega
      have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
      have r0 := rowV_toNat (i := BitVec.ofNat 64 S.n) (by omega)
      have r8 : (rowV (BitVec.ofNat 64 S.n) + 8).toNat = (rowV (BitVec.ofNat 64 S.n)).toNat + 8 := addK _ 8 (by omega)
      refine h.dep_push e4 p3 (fun _ _ q => nomatch q) p1 p2 z2 (h.st.val.dom.lo _ (by omega) (by omega) (by omega)) (fun d => ⟨hd, ?_, ?_⟩) hout
        (fun a b0 b1 b2 b3 b4 b5 => z4 a b1 b2 (ne_of_toNat (by have : SPP.toNat = 68719477776 := rfl; omega)) b3 b4 b5 (by omega)) eT
      · have q := r1.rows (BitVec.ofNat 64 S.n) (by omega) (by rw [hn1]; omega)
        rw [hkey] at q
        simp only [updK, ite_true] at q
        obtain ⟨p, -, -, -, -, -, q, -⟩ := q
        exact ConPanqueque.Lift.Vals.ld32_lt (by omega) q
      · rw [w1, p4 d]
        have dl : ∀ x, x < fs.vals.size → _ := fun x hx => d.lt h.st hx
        have dg : ∀ x, 0 < x → x < fs.vals.size → depM C s.mem (I.V x) = nw _ := fun x x0 x1 => by
          unfold depM; rw [d.vw x x0 x1]; rfl
        rw [dg f f0 f1, mstep_fold (dl f f1) (fun x hx => dl x (hm x hx).2) fun x hx => dg x (hm x hx).1 (hm x hx).2]
  exact ⟨e1, v, fs', I', S', e2, e3, e4, e5, h.value e6 e4 hout e7 (mkApp2_st e2).1 (mkApp2_st e2).2 (mkApp2_c e2) horg hcol hpool hdep,
    fun a ha => hout a fun q => ha (.inl (h.inV a q))⟩

/-- **`fr_commit`** is `internF` and keeps the machine. -/
theorem fr_commit_mach (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {w : FW} {fr : FRec} {fd : W} {g : W → W}
    (h : Mach C s.mem I S F cells nn fs ty) (hw : FRep cells w fr) (hfr : FrOK fs.vals.size fr)
    (he : ArgsAt C s.mem (rowF (BitVec.ofNat 64 F.n) + 36) (w.ents.map I.V))
    (hfd : nw w.far ≠ 0 → ld32 C s.mem (142807662592 + nw w.far <<< (5 : Nat) + 16) = some fd)
    (hg : ∀ x ∈ w.ents, ld32 C s.mem (rowV (I.V x) + 12) = some (g (I.V x)))
    (hfo : HintOk s.ffi relName) :
    wp (Nm.l_fr_commit C (BitVec.ofNat 64 w.ents.length) (nw w.inst) (BitVec.ofNat 64 w.mask)
        (nw w.far) (fkey I w).pre)
      (fun x s' => SameF s.ffi s'.ffi ∧ ∃ f fs' I' F', internF fr fs = .ok (f, fs') ∧ x = I'.F f ∧
        IdExt I I' fs ∧ I'.V = I.V ∧ Mach C s'.mem I' S F' cells nn fs' ty ∧
        ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  refine (fr_commit_stores hX h.st hw hfr he hfd hg hfo).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, f, fs', I', F', e2, e3, e4, ⟨e5, eT⟩, e6, e7, e8⟩
  refine ⟨e1, f, fs', I', F', e2, e3, e4, e5, ?_⟩
  rcases e8 with ⟨e8, rfl, rfl⟩ | ⟨e8, e9, e10⟩
  · refine ⟨⟨e6, ?_, h.inV, fun a q => h.inF a (e7 a q), h.evOK, h.tyOK, h.n0, h.v0, by rw [e8]; exact h.org, by rw [e8]; exact h.col, by rw [e8]; exact h.pool, by rw [e8]; exact h.dep⟩, fun a _ => by rw [e8]⟩
    rw [e8]; exact h.memo
  · exact ⟨h.frame e6 e4 e5 eT e10 e8 e9 e7 (h.dep.frame_vd h.st hw hfr hfd hg), frame_out h e10⟩

/-- **`ev_get`** reads the flat machine's memo. -/
theorem ev_get_mach (h : Mach C s.mem I S F cells nn fs ty) {f n : Nat} (hf : f < fs.frames.size) (hn : n < nn) :
    wp (Nm.l_ev_get C (pair (I.F f) (I.N n))) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      w = optW I.V (NM.assoc (f, n) fs.c.ev)) (fun _ _ _ => False) s :=
  Memo.ev_get_flat h.idr h.memo hf hn

end

/-! ### A new entry -/

/-- The stores do not read the word with a frame's node and value. -/
theorem Stores.cell {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {f : Nat} (hf : f < fs.frames.size)
    (hm : ∀ a, a.toNat ≠ 8 * (I.F f).toNat + 24 → m' a = m a) : Stores C m' I S F cells nn fs := by
  obtain ⟨f0, f1, f2, f3⟩ := h.fr_id hf
  have low : ∀ a, ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) → m' a = m a := fun a ha => hm a (by omega)
  have hl1 := h.fra.lb.hi; have hl2 := h.fra.lnb.hi
  have eFWP : FWP.toNat = 68719477784 := rfl
  have eFT : FT.toNat = 68719481280 := rfl
  have hpc : 2 ^ F.bits ≤ 2 ^ F.cap := Nat.pow_le_pow_right (by decide) h.fra.two.le
  have hbf := h.fra.idx.fits; have hba := h.fra.idx.al
  refine { h with
    val := h.val.frame fun a ha => hm a fun e => h.sep a ha (.inl (by omega))
    fra := { h.fra with
      two := h.fra.two.frame (fun a a1 a2 _ => low a (by omega)) (fun a a1 a2 => low a (by omega))
        (fun a a1 a2 => low a (by omega))
      idx := h.fra.idx.frame (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) fun j hj => low _ ?_
      nxt := (low FWP (by decide)).trans h.fra.nxt
      cnt := (low _ (by decide)).trans h.fra.cnt
      rows := fun i hi => ?_ } }
  · have q1 := align8_toNat (slot4 F.b j)
    have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
    omega
  · obtain ⟨i1, i2, i3⟩ := h.fra.id_range hi
    have hgap : i.toNat + 5 ≤ (I.F f).toNat ∨ i.toNat = (I.F f).toNat ∨ (I.F f).toNat + 5 ≤ i.toNat := by
      rcases Nat.lt_trichotomy i.toNat (I.F f).toNat with hl | hl | hl
      · exact .inl (chain_gap h.fra.chain hi f0 hl)
      · exact .inr (.inl hl)
      · exact .inr (.inr (chain_gap h.fra.chain f0 hi hl))
    have hgap' : i.toNat < (I.F f).toNat → i.toNat + fsize (F.key i) ≤ (I.F f).toNat := fun hl =>
      by have := chain_gap' h.fra.chain hi f0 hl; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have hfd : 36 + 4 * (F.key i).ents.length ≤ 8 * fsize (F.key i) := by unfold fsize; omega
    refine (h.fra.rows i hi).frame i3 (fun a a1 a2 => hm a (by omega))
      fun a a1 a2 a3 => ld32_congr a1 (hm _ ?_)
    rw [align8_toNat]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- The invariant after an entry, from its two parts. -/
theorem Mach.put {m m' : W → W} (h : Mach C m I S F cells nn fs ty) {f n v : Nat} (hf : f < fs.frames.size)
    (hv : v < fs.vals.size) (hs : Stores C m' I S F cells nn fs)
    (hm : MemoFlat C AreaM I fs.frames.size nn m' (((f, n), v) :: fs.c.ev) ty.ty)
    (ho : ∀ a : W, (2 ^ 32 ≤ a.toNat ∧ a.toNat < 12884901888) ∨ (313532612608 ≤ a.toNat ∧ a.toNat < 314069483520) → m' a = m a)
    (ho' : ∀ a : W, (∃ f, f < fs.frames.size ∧ a = rowF (I.F f)) ∨ AreaFC a → m' a = m a) :
    Mach C m' I S F cells nn (evPut f n v fs) ty where
  st := { hs with }
  memo := hm
  inV := h.inV
  inF := h.inF
  evOK := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hf, hv⟩
    · exact h.evOK p hp
  tyOK := h.tyOK
  n0 := h.n0
  v0 := h.v0
  org := h.org.frame (.refl _ _) rfl (Nat.le_refl _) rfl fun v h0 h1 => by
    obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
    exact ho _ (.inl (by omega))
  col := h.col.frame h.st (fun _ _ => rfl) fun a ha => ho a (ha.imp (fun q => ⟨by omega, q.2.1⟩) id)
  pool := h.pool.frame h.st.val.sp1 fun a a1 a2 => ho a (.inl (by omega))
  dep := h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => ha.elim (fun q => ho a (.inl (by omega))) (ho' a)

theorem Mach.V_lt {m : W → W} (h : Mach C m I S F cells nn fs ty) {v : Nat} (h0 : 0 < v) (hv : v < fs.vals.size) :
    (I.V v).toNat < 2 ^ 32 := by have := h.st.vf.ids.V_hi v h0 hv; omega

/-- **An entry in the frame's own cell**, free or this node's: node and value are stored. -/
theorem own_mach {m : W → W} (h : Mach C m I S F cells nn fs ty) {f n v : Nat} {mn : W} (hf : f < fs.frames.size)
    (hn : n < nn) (h0 : 0 < v) (hv : v < fs.vals.size) (hmn : ld32 C m (cellA I f 24) = some mn)
    (hw : mn = 0 ∨ mn = I.N n) :
    ∃ m1 m2, st32 C m (cellA I f 24) (I.N n) = some m1 ∧ st32 C m1 (cellA I f 28) (I.V v) = some m2 ∧
      Mach C m2 I S F cells nn (evPut f n v fs) ty ∧ ∀ a, ¬ AreaS a → m2 a = m a := by
  obtain ⟨m1, m2, e1, e2, e3, -, e4⟩ := put_own h.idr h.cells h.memo hf hn (h.V_lt h0 hv) fun mn' e => by
    obtain rfl := Option.some.inj (hmn.symm.trans e); exact hw
  obtain ⟨q1, q2⟩ := h.st.cell_in hf (o := 24) (.inl rfl)
  obtain ⟨q3, q4⟩ := h.st.cell_in hf (o := 28) (.inr (.inl rfl))
  have o24 : (24 : W).toNat = 24 := rfl
  have o28 : (28 : W).toNat = 28 := rfl
  obtain ⟨-, g1, g2, g3⟩ := h.st.fr_id hf
  refine ⟨m1, m2, e1, e2, h.put hf hv (h.st.cell hf fun a ha => e4 a ?_ ?_) e3 (fun a a1 => e4 a ?_ ?_) ?_,
    fun a ha => e4 a (fun e => ha (.inr (.inl (h.inF a (e ▸ q2))))) (fun e => ha (.inr (.inl (h.inF a (e ▸ q4)))))⟩
  rotate_right
  · have u1 := align8_toNat (cellA I f 24)
    have u2 := align8_toNat (cellA I f 28)
    rintro a (⟨f', hf', rfl⟩ | ha)
    · obtain ⟨i0, -, -, -⟩ := h.st.fr_id hf
      obtain ⟨j0, -, -, -⟩ := h.st.fr_id hf'
      obtain ⟨r0, -, -⟩ := h.st.fw_al hf'
      have hgap : (I.F f').toNat + 5 ≤ (I.F f).toNat ∨ (I.F f').toNat = (I.F f).toNat ∨ (I.F f).toNat + 5 ≤ (I.F f').toNat := by
        rcases Nat.lt_trichotomy (I.F f').toNat (I.F f).toNat with hl | hl | hl
        · exact .inl (chain_gap h.st.fra.chain j0 i0 hl)
        · exact .inr (.inl hl)
        · exact .inr (.inr (chain_gap h.st.fra.chain i0 j0 hl))
      exact e4 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
    · unfold AreaFC at ha
      exact e4 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  all_goals
  · refine ne_of_toNat ?_
    rw [align8_toNat]; omega

/-- **The same when the cell is this node's already**: only the value is stored. -/
theorem same_mach {m : W → W} (h : Mach C m I S F cells nn fs ty) {f n v : Nat} (hf : f < fs.frames.size)
    (hn : n < nn) (h0 : 0 < v) (hv : v < fs.vals.size) (hmn : ld32 C m (cellA I f 24) = some (I.N n)) :
    ∃ m2, st32 C m (cellA I f 28) (I.V v) = some m2 ∧ Mach C m2 I S F cells nn (evPut f n v fs) ty ∧
      ∀ a, ¬ AreaS a → m2 a = m a := by
  obtain ⟨m1, m2, e1, e2, e3⟩ := own_mach h hf hn h0 hv hmn (.inr rfl)
  obtain ⟨q1, -⟩ := h.st.cell_in hf (o := 24) (.inl rfl)
  have o24 : (24 : W).toNat = 24 := rfl
  have q8 : (cellA I f 24).toNat % 8 = 0 := by omega
  have hd := h.cells.dom f hf 24 (.inl rfl)
  rw [align8_of_aligned _ q8] at hd
  rw [ld32_lo C m _ q8, ite_eq_left hd] at hmn
  rw [st32_lo C m _ _ q8, ite_eq_left hd] at e1
  have : m1 = m := by
    rw [← Option.some.inj e1]
    funext a
    by_cases ha : a = cellA I f 24
    · subst ha
      rw [upd1_self, ← Option.some.inj hmn]
      apply BitVec.eq_of_toNat_eq
      have := (m (cellA I f 24)).isLt
      simp only [setLo, lo32, BitVec.toNat_ofNat]; omega
    · exact upd1_ne _ _ ha
  subst this
  exact ⟨m2, e2, e3⟩

/-- **An entry in the table**, when the cell is another node's. -/
theorem memo_put_mach {s : St σ} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Mach C s.mem I S F cells nn fs ty)
    (hh : HintOk s.ffi relName) {f n v : Nat} {mn : W} (hf : f < fs.frames.size) (hn : n < nn) (h0 : 0 < v)
    (hv : v < fs.vals.size) (hmn : ld32 C s.mem (cellA I f 24) = some mn) (h1 : mn ≠ 0) (h2 : mn ≠ I.N n) :
    wp (Nm.l_memo_put C (pair (I.F f) (I.N n)) 8 (I.V v)) (fun w s' => w = I.V v ∧ SameF s.ffi s'.ffi ∧
      Mach C s'.mem I S F cells nn (evPut f n v fs) ty ∧ ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  refine (show wp (Memo.l_memo_put C _ _ _) _ _ _ from (memo_put_flat hX h.idr h.cells h.memo hh hf hn (h.V_lt h0 hv)
    hmn h1 h2).imp ?_ fun _ _ _ x => x)
  rintro w s' ⟨e1, e2, e3, e4⟩
  refine ⟨e1, e2, ?_, fun a ha => e4 a fun q => ha (.inr (.inr q))⟩
  refine h.put hf hv { h.st with
    val := h.st.val.frame fun a ha => e4 a fun q => h.sepV a q ha
    fra := h.st.fra.frame fun a ha => e4 a fun q => h.sepF a q ha } e3 (fun a a1 => e4 a fun q => by unfold AreaM at q; omega) fun a a1 => e4 a fun q => by
      rcases a1 with ⟨f', hf', rfl⟩ | a1
      · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf'
        obtain ⟨r0, -, -⟩ := h.st.fw_al hf'
        unfold AreaM at q; omega
      · unfold AreaFC at a1; unfold AreaM at q; omega

end

/-- The machine stays when its own words do; the far cells may change if the frames and the depth words say the same of the new ones. -/
theorem Mach.own_dep {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells cells' : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) (hm : ∀ a, AreaS a → m' a = m a)
    (hff : FrFlat I cells' F fs.vals.size fs.frames) (hd : Deps C m' I cells' fs) : Mach C m' I S F cells' nn fs ty :=
  { h with
    st := { h.st with
      ff := hff
      val := h.st.val.frame fun a ha => hm a (.inl (h.inV a ha))
      fra := h.st.fra.frame fun a ha => hm a (.inr (.inl (h.inF a ha))) }
    memo := h.memo.frame (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun a ha => hm a (.inr (.inr ha)))
      fun f hf o ho => ld32_congr (h.cells.al f hf o ho) (hm _ (.inr (.inl (h.inF _ (h.st.cell_in hf ho).2))))
    org := h.org.frame (.refl _ _) rfl (Nat.le_refl _) rfl fun v h0 h1 => by
      obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
      exact hm _ (.inl (.inl (by omega)))
    col := h.col.frame h.st (fun _ _ => rfl) fun a ha => hm a (.inl (ha.elim (fun q => .inl (by omega)) fun q => .inr (.inr (.inr (by omega)))))
    pool := h.pool.frame h.st.val.sp1 fun a a1 a2 => hm a (.inl (.inl (by omega)))
    dep := hd }

/-- The depth words of the rows are the stores'. -/
theorem Mach.depA {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) {a : W} (ha : DepA I fs a) : AreaS a ∨ AreaFC a := by
  rcases ha with ha | ⟨f, hf, rfl⟩ | ha
  · exact .inl (.inl (.inl (by omega)))
  · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
    obtain ⟨r0, -, -⟩ := h.st.fw_al hf
    exact .inl (.inr (.inl (.inl (by omega))))
  · exact .inr ha

/-- **The machine stays when its own words do.** -/
theorem Mach.own_same {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} {ty : Gh} (h : Mach C m I S F cells nn fs ty) (hm : ∀ a, AreaS a ∨ AreaFC a → m' a = m a) :
    Mach C m' I S F cells nn fs ty :=
  h.own_dep (fun a ha => hm a (.inl ha)) h.st.ff (h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => hm a (h.depA ha))

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.intern_mach
#print axioms ConPanqueque.Lift.Stores.mk_app_mach
#print axioms ConPanqueque.Lift.Stores.fr_commit_mach
#print axioms ConPanqueque.Lift.Stores.ev_get_mach
#print axioms ConPanqueque.Lift.Stores.Stores.cell
#print axioms ConPanqueque.Lift.Stores.own_mach
#print axioms ConPanqueque.Lift.Stores.same_mach
#print axioms ConPanqueque.Lift.Stores.memo_put_mach
