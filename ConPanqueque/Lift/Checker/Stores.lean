import ConPanqueque.Lift.Checker.FrameCommit
import ConPanqueque.Lift.Checker.SpineFlat
import ConPanqueque.NM.L2.RepF

/-!
# the value store and the frame store together

`FrFlat`: the frames in memory are the frames of the flat machine, packed (`NM.L2.FRep`).
`Stores`: both stores, in areas that do not meet.  `intern_stores`, `mk_app_stores`,
`fr_commit_stores`: each operation does what the flat machine does and keeps the whole invariant.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat slot4 slot4_toNat align8_toNat ld32_congr Apart)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FW FCell FRep FarOK fPack NoTrail internV internF mkApp2 findIx findIx_some
  findIx_none vCap fCap)

variable {σ : Type}

/-! ### Which words belong to which store -/

/-- The words that value operations write or read. -/
def AreaV (S : ValSt) (a : W) : Prop :=
  (2 ^ 32 ≤ a.toNat ∧ a.toNat < 12884901888) ∨ a = VN ∨ a = SPP ∨
    (313532612608 ≤ a.toNat ∧ a.toNat < 314069483520) ∨ IxOwn S a

/-- The words that frame operations write or read. -/
def AreaF (F : FrSt) (a : W) : Prop :=
  (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) ∨ a = FWP ∨ IxOwnF F a

theorem _root_.ConPanqueque.Lift.Vals.ValRep.frame {C : Ctx} {m m' : W → W} {S : ValSt} (h : ValRep C m S)
    (hm : ∀ a, AreaV S a → m' a = m a) : ValRep C m' S := by
  have eVT : VT.toNat = 68719481216 := rfl
  have n0 := h.n0; have n1 := h.n1; have sp1 := h.sp1
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.two.le
  have hbf := h.idx.fits; have hba := h.idx.al
  have ix : ∀ a, IxOwn S a → m' a = m a := fun a ha => hm a (.inr (.inr (.inr (.inr ha))))
  have low : ∀ a : W, 2 ^ 32 ≤ a.toNat → a.toNat < 12884901888 → m' a = m a :=
    fun a a1 a2 => hm a (.inl ⟨a1, a2⟩)
  refine { h with
    two := h.two.frame (fun a a1 a2 _ => ix a (.inl ⟨a1, a2⟩))
      (fun a a1 a2 => ix a (.inr (.inl ⟨by omega, a2⟩))) (fun a a1 a2 => ix a (.inr (.inr ⟨a1, a2⟩)))
    idx := h.idx.frame (ix _ (.inl (by decide))) (ix _ (.inl (by decide))) (ix _ (.inl (by decide)))
      fun j hj => ix _ (.inr (.inl ?_))
    nxt := (hm VN (.inr (.inl rfl))).trans h.nxt
    spw := (hm SPP (.inr (.inr (.inl rfl)))).trans h.spw
    cnt := (ix _ (.inl (by decide))).trans h.cnt
    rows := fun i i1 i2 => (h.rows i i1 i2).frame (by omega) (Nat.le_refl _) sp1
      (fun a a1 a2 a3 => ld32_congr a1 (low _ ?_ ?_)) fun a a1 a2 => low a (by omega) (by omega) }
  · have q1 := align8_toNat (slot4 S.b j)
    have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
    omega
  · rw [align8_toNat]; omega
  · rw [align8_toNat]; omega

theorem _root_.ConPanqueque.Lift.Frames.FrRep.frame {C : Ctx} {m m' : W → W} {F : FrSt} (h : FrRep C m F)
    (hm : ∀ a, AreaF F a → m' a = m a) : FrRep C m' F := by
  have eFT : FT.toNat = 68719481280 := rfl
  have n1 := h.n1
  have f0 : F0.toNat = 2147483648 := rfl
  have hpc : 2 ^ F.bits ≤ 2 ^ F.cap := Nat.pow_le_pow_right (by decide) h.two.le
  have hbf := h.idx.fits; have hba := h.idx.al
  have ix : ∀ a, IxOwnF F a → m' a = m a := fun a ha => hm a (.inr (.inr ha))
  have low : ∀ a : W, 2 ^ 34 ≤ a.toNat → a.toNat < 2 ^ 34 + 2 ^ 31 → m' a = m a :=
    fun a a1 a2 => hm a (.inl ⟨a1, a2⟩)
  refine { h with
    two := h.two.frame (fun a a1 a2 _ => ix a (.inl ⟨a1, a2⟩))
      (fun a a1 a2 => ix a (.inr (.inl ⟨by omega, a2⟩))) (fun a a1 a2 => ix a (.inr (.inr ⟨a1, a2⟩)))
    idx := h.idx.frame (ix _ (.inl (by decide))) (ix _ (.inl (by decide))) (ix _ (.inl (by decide)))
      fun j hj => ix _ (.inr (.inl ?_))
    nxt := (hm FWP (.inr (.inl rfl))).trans h.nxt
    cnt := (ix _ (.inl (by decide))).trans h.cnt
    rows := fun i hi => ?_ }
  · have q1 := align8_toNat (slot4 F.b j)
    have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
    omega
  · obtain ⟨i1, i2, i3⟩ := h.id_range hi
    have hfd : 36 + 4 * (F.key i).ents.length ≤ 8 * fsize (F.key i) := by unfold fsize; omega
    refine (h.rows i hi).frame i3 (fun a a1 a2 => low a (by omega) (by omega))
      fun a a1 a2 a3 => ld32_congr a1 (low _ ?_ ?_) <;> rw [align8_toNat] <;> omega

/-! ### Frames, packed -/

/-- The words of a packed frame. -/
def fkey (I : IdMap) (w : FW) : FKey :=
  ⟨nw w.inst, BitVec.ofNat 64 w.mask, nw w.far, w.ents.map I.V⟩

/-- A frame that may be stored: canonical, and its slots are values in use. -/
structure FrOK (nv : Nat) (fr : FRec) : Prop where
  canon : NoTrail fr.slots
  slots : ∀ x ∈ fr.slots, x < nv
  inst : fr.inst < 2 ^ 32

theorem FrOK.mono {nv nv' : Nat} {fr : FRec} (h : FrOK nv fr) (hv : nv ≤ nv') : FrOK nv' fr :=
  ⟨h.canon, fun x hx => Nat.lt_of_lt_of_le (h.slots x hx) hv, h.inst⟩

theorem ents_range {cells : Array FCell} {w : FW} {fr : FRec} {nv : Nat} (h : FRep cells w fr)
    (hfr : FrOK nv fr) : ∀ x ∈ w.ents, 0 < x ∧ x < nv := fun x hx => by
  rw [h.2.2.1] at hx
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  exact ⟨Nat.pos_of_ne_zero (by simpa using h2), hfr.slots x (List.mem_of_mem_take h1)⟩

theorem mask_lt {cells : Array FCell} {w : FW} {fr : FRec} (h : FRep cells w fr) :
    w.mask < 2 ^ 64 := by
  have := NM.L2.fPack_low_lt fr.slots
  rw [h.2.1]; unfold NM.L2.FPk.word; split <;> omega

theorem fkey_inj {I : IdMap} {nv nf nn : Nat} (hI : IdOK I nv nf nn) {cells : Array FCell}
    (hc : cells.size ≤ 2 ^ 32) {w w' : FW} {fr fr' : FRec} (h : FRep cells w fr)
    (h' : FRep cells w' fr') (hfr : FrOK nv fr) (hfr' : FrOK nv fr') (e : fkey I w = fkey I w') :
    w = w' := by
  injection e with e1 e2 e3 e4
  have r := ents_range h hfr; have r' := ents_range h' hfr'
  have q1 := nw_inj (by rw [h.1]; exact hfr.inst) (by rw [h'.1]; exact hfr'.inst) e1
  have q3 := nw_inj (Nat.lt_of_lt_of_le h.2.2.2.1 hc) (Nat.lt_of_lt_of_le h'.2.2.2.1 hc) e3
  have q2 : w.mask = w'.mask := by
    have m1 := mask_lt h; have m2 := mask_lt h'
    have e2 := congrArg BitVec.toNat e2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1, Nat.mod_eq_of_lt m2] at e2
    exact e2
  have q4 := map_inj_on (fun x hx y hy exy => hI.V_inj (r x hx).1 (r x hx).2 (r' y hy).1
    (r' y hy).2 exy) e4
  cases w; cases w'; simp only at q1 q2 q3 q4; rw [q1, q2, q3, q4]

theorem fkey_congr {I I' : IdMap} {cells : Array FCell} {w : FW} {fr : FRec} {nv : Nat}
    (h : FRep cells w fr) (hfr : FrOK nv fr) (hV : ∀ v, v < nv → I'.V v = I.V v) :
    fkey I' w = fkey I w := by
  unfold fkey
  rw [List.map_congr_left fun x hx => hV x (ents_range h hfr x hx).2]

structure FrFlat (I : IdMap) (cells : Array FCell) (F : FrSt) (nv : Nat) (frames : Array FRec) :
    Prop where
  csz : cells.size ≤ 2 ^ 32
  far : FarOK cells
  len : F.ids.length = frames.size
  idF : ∀ (f i : Nat), F.ids[f]? = some i → I.F f = nw i
  ok : ∀ (f : Nat) fr, frames[f]? = some fr → FrOK nv fr
  row : ∀ (f : Nat) fr, frames[f]? = some fr → ∃ w, FRep cells w fr ∧ F.key (I.F f) = fkey I w

/-- Two ids of the store have different keys. -/
theorem _root_.ConPanqueque.Lift.Frames.FrRep.key_inj {C : Ctx} {m : W → W} {F : FrSt} (h : FrRep C m F) {i j : W}
    (hi : i.toNat ∈ F.ids) (hj : j.toNat ∈ F.ids) (e : F.key i = F.key j) : i = j := by
  obtain ⟨p, hp⟩ := (h.mem i).mpr hi
  obtain ⟨q, hq⟩ := (h.mem j).mpr hj
  obtain rfl := h.inv.uniq p q i j hp hq e
  rw [hp] at hq; exact Option.some.inj (Option.some.inj hq)

/-- The position of a frame's id. -/
theorem FrFlat.get {I : IdMap} {cells : Array FCell} {F : FrSt} {nv : Nat} {frames : Array FRec}
    (h : FrFlat I cells F nv frames) {C : Ctx} {m : W → W} (hR : FrRep C m F) {f : Nat}
    (hf : f < frames.size) : ∃ i, F.ids[f]? = some i ∧ (I.F f).toNat = i ∧ i ∈ F.ids := by
  have hl : f < F.ids.length := by rw [h.len]; exact hf
  have hg : F.ids[f]? = some F.ids[f] := List.getElem?_eq_getElem hl
  have hm : F.ids[f] ∈ F.ids := List.getElem_mem hl
  have q := chain_mem hR.chain hm
  have := hR.n1
  exact ⟨_, hg, by rw [h.idF f _ hg, nw_toNat (by omega)], hm⟩

theorem FrFlat.hit {I : IdMap} {cells : Array FCell} {F : FrSt} {nv nf nn : Nat}
    {frames : Array FRec} (h : FrFlat I cells F nv frames) (hI : IdOK I nv nf nn) {C : Ctx}
    {m : W → W} (hR : FrRep C m F) {w : FW} {fr : FRec} (hw : FRep cells w fr) (hfr : FrOK nv fr)
    {x : W} (hx : x.toNat ∈ F.ids) (hk : F.key x = fkey I w) :
    ∃ f, I.F f = x ∧ f < frames.size ∧ findIx fr frames.toList 0 = some f := by
  have key : ∀ f, frames[f]? = some fr → I.F f = x := fun f hf => by
    obtain ⟨i, -, e, hi⟩ := h.get hR (Array.getElem?_eq_some_iff.mp hf).1
    obtain ⟨w', hw', hk'⟩ := h.row f fr hf
    rw [FRep.det h.far hw' hw] at hk'
    exact hR.key_inj (by rw [e]; exact hi) hx (hk'.trans hk.symm)
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hx
  have hgl : g < frames.size := by rw [← h.len]; exact (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨fr2, hfr2⟩ : ∃ r, frames[g]? = some r := ⟨_, Array.getElem?_eq_getElem hgl⟩
  obtain ⟨w2, hw2, hk2⟩ := h.row g fr2 hfr2
  have hgx : I.F g = x := by rw [h.idF g _ hg, nw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hgx, hk] at hk2
  obtain rfl := fkey_inj hI h.csz hw hw2 hfr (h.ok g fr2 hfr2) hk2
  obtain rfl := FRep.inj hw2 hw (h.ok g fr2 hfr2).canon hfr.canon
  cases hf : findIx fr2 frames.toList 0 with
  | none => exact absurd (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfr2)) (findIx_none hf)
  | some f =>
    obtain ⟨j, hj, hg'⟩ := findIx_some hf
    rw [Array.getElem?_toList] at hg'
    obtain rfl : f = j := by omega
    exact ⟨f, key f hg', (Array.getElem?_eq_some_iff.mp hg').1, rfl⟩

theorem FrFlat.miss {I : IdMap} {cells : Array FCell} {F : FrSt} {nv : Nat}
    {frames : Array FRec} (h : FrFlat I cells F nv frames) {C : Ctx} {m : W → W} (hR : FrRep C m F)
    {w : FW} {fr : FRec} (hw : FRep cells w fr)
    (hk : ∀ i : W, i.toNat ∈ F.ids → F.key i ≠ fkey I w) : findIx fr frames.toList 0 = none := by
  cases hf : findIx fr frames.toList 0 with
  | none => rfl
  | some f =>
    obtain ⟨j, hj, hg⟩ := findIx_some hf
    rw [Array.getElem?_toList] at hg
    obtain rfl : f = j := by omega
    obtain ⟨i, -, e, hi⟩ := h.get hR (Array.getElem?_eq_some_iff.mp hg).1
    obtain ⟨w', hw', hk'⟩ := h.row f fr hg
    rw [FRep.det h.far hw' hw] at hk'
    exact absurd hk' (hk _ (by rw [e]; exact hi))

/-- The translation with one more frame id. -/
def _root_.ConPanqueque.Lift.Vals.IdMap.addF (I : IdMap) (f : Nat) (w : W) : IdMap :=
  { I with F := fun u => if u = f then w else I.F u }

theorem FrFlat.push {I : IdMap} {cells : Array FCell} {F F' : FrSt} {nv : Nat}
    {frames : Array FRec} (h : FrFlat I cells F nv frames) {C : Ctx} {m : W → W} (hR : FrRep C m F)
    {w : FW} {fr : FRec} (hw : FRep cells w fr) (hfr : FrOK nv fr) (hids : F'.ids = F.ids ++ [F.n])
    (hkey : F'.key = updF F.key (BitVec.ofNat 64 F.n) (fkey I w)) :
    FrFlat (I.addF frames.size (nw F.n)) cells F' nv (frames.push fr) := by
  have hn := hR.n1
  have hget : ∀ (f : Nat) r, (frames.push fr)[f]? = some r →
      (f < frames.size ∧ frames[f]? = some r) ∨ (f = frames.size ∧ r = fr) := fun f r hv => by
    rw [Array.getElem?_push] at hv
    split at hv
    · rename_i e; exact .inr ⟨e, (Option.some.inj hv).symm⟩
    · exact .inl ⟨(Array.getElem?_eq_some_iff.mp hv).1, hv⟩
  have old : ∀ f, f < frames.size → (I.addF frames.size (nw F.n)).F f = I.F f := fun f hf => by
    simp only [IdMap.addF]; exact ite_eq_right (by omega)
  have new : (I.addF frames.size (nw F.n)).F frames.size = nw F.n := by
    simp only [IdMap.addF, ite_true]
  refine ⟨h.csz, h.far, ?_, fun f i hf => ?_, fun f r hf => ?_, fun f r hf => ?_⟩
  · rw [hids, List.length_append, h.len, Array.size_push]; rfl
  · rw [hids] at hf
    by_cases hl : f < F.ids.length
    · rw [List.getElem?_append_left hl] at hf
      rw [old f (by rw [← h.len]; exact hl)]; exact h.idF f i hf
    · rw [List.getElem?_append_right (by omega)] at hf
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hf
      rw [List.length_singleton] at h1
      obtain rfl : f = frames.size := by rw [← h.len]; omega
      rw [new, ← h2, List.getElem_singleton]
  · rcases hget f r hf with ⟨-, hf⟩ | ⟨-, rfl⟩
    · exact h.ok f r hf
    · exact hfr
  · rcases hget f r hf with ⟨hl, hf⟩ | ⟨rfl, rfl⟩
    · obtain ⟨w', hw', hk'⟩ := h.row f r hf
      obtain ⟨i, -, e, hi⟩ := h.get hR hl
      have q := (chain_mem hR.chain hi).2
      have := fsize_pos (F.key (BitVec.ofNat 64 i))
      refine ⟨w', hw', ?_⟩
      rw [old f hl, hkey]
      simp only [updF]
      rw [ite_eq_right (ne_of_toNat (by rw [e, BitVec.toNat_ofNat]; omega)), hk']; rfl
    · refine ⟨w, hw, ?_⟩
      rw [new, hkey]; simp only [updF, nw, ite_true]; rfl

/-- A new value: the frames stay. -/
theorem FrFlat.values {I I' : IdMap} {cells : Array FCell} {F : FrSt} {nv nv' : Nat}
    {frames : Array FRec} (h : FrFlat I cells F nv frames) (hv : nv ≤ nv') (hF : I'.F = I.F)
    (hV : ∀ v, v < nv → I'.V v = I.V v) : FrFlat I' cells F nv' frames :=
  ⟨h.csz, h.far, h.len, fun f i hf => by rw [hF]; exact h.idF f i hf,
    fun f r hf => (h.ok f r hf).mono hv, fun f r hf => by
      obtain ⟨w, hw, hk⟩ := h.row f r hf
      exact ⟨w, hw, by rw [hF, hk, fkey_congr hw (h.ok f r hf) hV]⟩⟩

theorem toKey_addF {I : IdMap} {nv nf nn : Nat} {r : VRec} {x : W} (h : Rng nv nf nn r) :
    toKey (I.addF nf x) r = toKey I r := by
  cases r <;> simp only [Rng, toKey, IdMap.addF] at h ⊢ <;> try rfl
  all_goals rw [ite_eq_right (by omega)]

theorem Rng.monoF {nv nf nf' nn : Nat} {r : VRec} (h : Rng nv nf nn r) (hf : nf ≤ nf') :
    Rng nv nf' nn r := by
  cases r <;> simp only [Rng] at h ⊢ <;> first | exact h | omega

/-- A new frame: the values stay. -/
theorem _root_.ConPanqueque.Lift.Vals.VFlat.addF {I : IdMap} {S : ValSt} {nf nn : Nat} {vals : Array VRec} {x : W}
    (h : VFlat I S nf nn vals) (h1 : x.toNat < 2 ^ 32) (h2 : ∀ f, f < nf → I.F f ≠ x) :
    VFlat (I.addF nf x) S (nf + 1) nn vals := by
  have old : ∀ f, f ≠ nf → (I.addF nf x).F f = I.F f := fun f hf => by
    simp only [IdMap.addF]; exact ite_eq_right hf
  have new : (I.addF nf x).F nf = x := by simp only [IdMap.addF, ite_true]
  refine { h with
    ids := { h.ids with
      F_lt := fun f hf => ?_
      F_inj := fun f f' hf hf' e => ?_ }
    rng := fun v r v0 hr => Rng.monoF (h.rng v r v0 hr) (Nat.le_succ _)
    row := fun v r v0 hr => (h.row v r v0 hr).trans (toKey_addF (h.rng v r v0 hr)).symm
    tys := fun n f h0 => by
      obtain ⟨t1, t2, t3⟩ := h.tys n f h0
      exact ⟨t1, ⟨t2.1, by omega⟩, by rw [old f (by omega)]; exact t3⟩ }
  · by_cases e : f = nf
    · rw [e, new]; exact h1
    · rw [old f e]; exact h.ids.F_lt f (by omega)
  · by_cases e1 : f = nf <;> by_cases e2 : f' = nf
    · rw [e1, e2]
    · rw [e1, new, old f' e2] at e; exact absurd e.symm (h2 f' (by omega))
    · rw [e2, new, old f e1] at e; exact absurd e (h2 f (by omega))
    · rw [old f e1, old f' e2] at e; exact h.ids.F_inj f f' (by omega) (by omega) e

/-! ### Both stores -/

structure Stores (C : Ctx) (m : W → W) (I : IdMap) (S : ValSt) (F : FrSt) (cells : Array FCell)
    (nn : Nat) (fs : NM.L2.State) : Prop where
  val : ValRep C m S
  sv : SlackV S
  fra : FrRep C m F
  sf : SlackF F
  sep : ∀ a, AreaV S a → ¬ AreaF F a
  vf : VFlat I S fs.frames.size nn fs.vals
  ff : FrFlat I cells F fs.vals.size fs.frames

/-- The translation after a step: old ids keep their words. -/
structure IdExt (I I' : IdMap) (fs : NM.L2.State) : Prop where
  V : ∀ v, v < fs.vals.size → I'.V v = I.V v
  F : ∀ f, f < fs.frames.size → I'.F f = I.F f
  N : I'.N = I.N
  T : ∀ n f, I.T n f ≠ 0 → I'.T n f = I.T n f

theorem IdExt.refl (I : IdMap) (fs : NM.L2.State) : IdExt I I fs :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩

theorem internV_st {r : VRec} {fs fs' : NM.L2.State} {v : Nat} (h : internV r fs = .ok (v, fs')) :
    fs'.frames = fs.frames ∧ fs.vals.size ≤ fs'.vals.size := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨rfl, Nat.le_refl _⟩
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, by simp only [Array.size_push]; omega⟩
    · exact nomatch h

theorem mkApp2_st {f : Nat} {more : List Nat} {fs fs' : NM.L2.State} {v : Nat}
    (h : mkApp2 f more fs = .ok (v, fs')) :
    fs'.frames = fs.frames ∧ fs.vals.size ≤ fs'.vals.size := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨rfl, Nat.le_refl _⟩
  · split at h
    · split at h
      · exact internV_st h
      · exact nomatch h
    · split at h
      · exact internV_st h
      · exact nomatch h
    · exact nomatch h

/-- A step on the values keeps the rest. -/
theorem Stores.value {C : Ctx} {m m' : W → W} {I I' : IdMap} {S S' : ValSt} {F : FrSt}
    {cells : Array FCell} {nn : Nat} {fs fs' : NM.L2.State} (h : Stores C m I S F cells nn fs)
    (hv : ValRep C m' S') (hs : SlackV S') (hix : ∀ a, IxOwn S' a ↔ IxOwn S a)
    (hm : ∀ a, ¬ AreaV S a → m' a = m a) (hfr : fs'.frames = fs.frames)
    (hsz : fs.vals.size ≤ fs'.vals.size) (hF : I'.F = I.F)
    (hV : ∀ v, v < fs.vals.size → I'.V v = I.V v)
    (hvf : VFlat I' S' fs.frames.size nn fs'.vals) : Stores C m' I' S' F cells nn fs' where
  val := hv
  sv := hs
  fra := h.fra.frame fun a ha => hm a fun hv => h.sep a hv ha
  sf := h.sf
  sep := fun a ha => h.sep a (by simp only [AreaV, hix] at ha ⊢; exact ha)
  vf := by rw [hfr]; exact hvf
  ff := by rw [hfr]; exact h.ff.values hsz hF hV

theorem fresh_area {C : Ctx} {m m' : W → W} {S : ValSt} {k : VKey} {w1 w2 : W} (n0 : 2 ^ 28 < S.n)
    (n1 : S.n < 402653184) (h : Fresh C m m' S k w1 w2) : ∀ a, ¬ AreaV S a → m' a = m a :=
  fun a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, h⟩ := h
    simp only [AreaV, not_or] at ha
    obtain ⟨a1, a2, a3, a4, a5⟩ := ha
    have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by rw [BitVec.toNat_ofNat]; omega)
    have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
    have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
    exact h a a5 a2 (ne_of_toNat (by omega)) (by omega) (by omega)

theorem freshA_area {C : Ctx} {m m' : W → W} {S : ValSt} {hd vd : W} {as : List W}
    (n0 : 2 ^ 28 < S.n) (n1 : S.n < 402653184) (h : FreshA C m m' S hd as vd) :
    ∀ a, ¬ AreaV S a → m' a = m a :=
  fun a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := h
    simp only [AreaV, not_or] at ha
    obtain ⟨a1, a2, a3, a4, a5⟩ := ha
    have q := tyA_toNat (i := BitVec.ofNat 64 S.n) (by rw [BitVec.toNat_ofNat]; omega)
    have q2 := align8_toNat (tyA (BitVec.ofNat 64 S.n))
    have q3 : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
    exact h a a5 a2 a3 (ne_of_toNat (by omega)) (by omega) (by omega) (by omega)

/-- **`fr_commit` is `internF`**, and both stores stay as they should be. -/
theorem fr_commit_stores {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {I : IdMap} {S : ValSt} {F : FrSt}
    {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {w : FW} {fr : FRec} {fd : W} {g : W → W}
    (h : Stores C s.mem I S F cells nn fs) (hw : FRep cells w fr) (hfr : FrOK fs.vals.size fr)
    (he : ArgsAt C s.mem (rowF (BitVec.ofNat 64 F.n) + 36) (w.ents.map I.V))
    (hfd : nw w.far ≠ 0 → ld32 C s.mem (142807662592 + nw w.far <<< (5 : Nat) + 16) = some fd)
    (hg : ∀ x ∈ w.ents, ld32 C s.mem (rowV (I.V x) + 12) = some (g (I.V x)))
    (hfo : HintOk s.ffi relName) :
    wp (Nm.l_fr_commit C (BitVec.ofNat 64 w.ents.length) (nw w.inst) (BitVec.ofNat 64 w.mask)
        (nw w.far) (fkey I w).pre)
      (fun x s' => SameF s.ffi s'.ffi ∧ ∃ f fs' I' F', internF fr fs = .ok (f, fs') ∧ x = I'.F f ∧
        IdExt I I' fs ∧ (I'.V = I.V ∧ I'.T = I.T) ∧ Stores C s'.mem I' S F' cells nn fs' ∧
        (∀ a, AreaF F' a → AreaF F a) ∧
        ((s'.mem = s.mem ∧ fs' = fs ∧ I' = I) ∨ (fs' = { fs with frames := fs.frames.push fr } ∧
          I'.F fs.frames.size = nw F.n ∧ FreshF C s.mem s'.mem F (fkey I w)
          ((fkey I w).ents.foldl (mstep g) (if nw w.far = 0 then 0 else fd))))) X s := by
  have hel : (fkey I w).ents.length = w.ents.length := List.length_map ..
  have hl : (fkey I w).ents.length ≤ 64 := by
    rw [hel, hw.2.2.1]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [List.length_take]; omega
  have hinst : w.inst < 2 ^ 32 := by rw [hw.1]; exact hfr.inst
  have hfar : w.far < 2 ^ 32 := Nat.lt_of_lt_of_le hw.2.2.2.1 h.ff.csz
  have hsp := fr_commit_spec (K := fkey I w) hX h.fra h.sf hl
    (by show (nw w.inst).toNat < _; rw [nw_toNat hinst]; exact hinst)
    (by show (nw w.far).toNat < _; rw [nw_toNat hfar]; exact hfar) he rfl hfd
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hg y hy) hfo
  rw [hel] at hsp
  refine hsp.imp ?_ fun _ _ _ hx => hx
  rintro x s' ⟨hff, ⟨hmem, hx, hk⟩ | ⟨hno, rfl, hfresh⟩⟩
  · obtain ⟨f, hf, -, hfi⟩ := h.ff.hit h.vf.ids h.fra hw hfr hx hk
    exact ⟨hff, f, fs, I, F, by simp only [internF, hfi], hf.symm, .refl _ _, ⟨rfl, rfl⟩,
      by rw [hmem]; exact h, fun _ q => q, .inl ⟨hmem, rfl, rfl⟩⟩
  · have hfi := h.ff.miss h.fra hw hno
    obtain ⟨⟨F', hR', hS', hn', hids, hcap, hkey', hown⟩, -, -, -, hout⟩ := id hfresh
    have n0 := chain_le h.fra.chain; have n1 := h.fra.n1; have n1' := hR'.n1
    rw [hn'] at n1'
    have hsl : fs.frames.size < fCap := by
      have h1 := h.sf; unfold SlackF at h1
      have h2 : 2 ^ (F.bits - 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide)
        (by have := h.fra.idx.bits_le; omega)
      rw [h.ff.len] at h1; unfold fCap; omega
    have hnn : (nw F.n).toNat = F.n := nw_toNat (by omega)
    have harea : ∀ a, ¬ AreaF F a → s'.mem a = s.mem a := fun a ha => by
      simp only [AreaF, not_or] at ha
      obtain ⟨a1, a2, a3⟩ := ha
      exact hout a a3 a2 (by omega)
    refine ⟨hff, fs.frames.size, { fs with frames := fs.frames.push fr },
      I.addF fs.frames.size (nw F.n), F', by simp only [internF, hfi, hsl, ite_true],
      by simp only [IdMap.addF, ite_true]; rfl, ⟨fun _ _ => rfl, fun f hf => by
        simp only [IdMap.addF]; exact ite_eq_right (by omega), rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl⟩, ?_,
      fun a ha => by simp only [AreaF, hown] at ha ⊢; exact ha,
      .inr ⟨rfl, by simp only [IdMap.addF, ite_true], hfresh⟩⟩
    refine {
      val := h.val.frame fun a ha => harea a (h.sep a ha)
      sv := h.sv
      fra := hR'
      sf := hS'
      sep := fun a ha hb => h.sep a ha (by simp only [AreaF, hown] at hb ⊢; exact hb)
      vf := ?_
      ff := h.ff.push h.fra hw hfr hids hkey' }
    show VFlat _ S (fs.frames.push fr).size nn fs.vals
    rw [Array.size_push]
    refine h.vf.addF (by omega) fun f hf e => ?_
    obtain ⟨i, -, e', hi⟩ := h.ff.get h.fra hf
    have q := (chain_mem h.fra.chain hi).2
    have := fsize_pos (F.key (BitVec.ofNat 64 i))
    rw [e, hnn] at e'; omega

/-- **`intern` is `internV`**, and both stores stay as they should be. -/
theorem intern_stores {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {I : IdMap} {S : ValSt} {F : FrSt}
    {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {r : VRec} {tag a b k vd : W}
    (h : Stores C s.mem I S F cells nn fs) (hr : Rng fs.vals.size fs.frames.size nn r)
    (hk : toKey I r = .row tag a b k) (hvd : VdIs C s.mem tag a b vd)
    (hf : HintOk s.ffi relName) :
    wp (Nm.l_intern C tag a b k) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ v fs' I' S',
      internV r fs = .ok (v, fs') ∧ w = I'.V v ∧ IdExt I I' fs ∧ (I'.F = I.F ∧ I'.T = I.T) ∧
      Stores C s'.mem I' S' F cells nn fs' ∧ (∀ a, AreaV S' a → AreaV S a) ∧
      ((s'.mem = s.mem ∧ fs' = fs) ∨ (fs'.vals.size = fs.vals.size + 1 ∧ I'.V fs.vals.size = BitVec.ofNat 64 S.n) ∧
        Fresh C s.mem s'.mem S (.row tag a b k)
        (k ||| vd <<< (32 : Nat)) (tag <<< (32 : Nat)))) X s := by
  have hsp := intern_spec hX h.val h.sv (plain_of h.vf.ids hr hk) hvd hf
  show wp (l_intern C tag a b k) _ _ _
  refine hsp.imp ?_ fun _ _ _ hx => hx
  rintro w s' ⟨hff, ⟨hmem, w1, w2, hw⟩ | ⟨hno, rfl, hfresh⟩⟩
  · obtain ⟨v, hv, hfi⟩ := h.vf.hit h.val hr w1 w2 (hw.trans hk.symm)
    exact ⟨hff, v, fs, I, S, by simp only [internV, hfi], hv.symm, .refl _ _, ⟨rfl, rfl⟩,
      by rw [hmem]; exact h, fun _ q => q, .inl ⟨hmem, rfl⟩⟩
  · have hfi := h.vf.miss hr (fun i i1 i2 => by rw [hk]; exact hno i i1 i2)
    obtain ⟨⟨S', hR', hS', hn', -, -, hkey', hown⟩, -⟩ := id hfresh
    have n1 := hR'.n1
    obtain ⟨hcap, hF'⟩ := h.vf.push h.val.n0 (by omega) hr hn' (by rw [hkey', hk])
    have hV : ∀ u, u < fs.vals.size →
        (I.addV fs.vals.size (BitVec.ofNat 64 S.n)).V u = I.V u := fun u hu => by
      simp only [IdMap.addV]; exact ite_eq_right (by omega)
    exact ⟨hff, fs.vals.size, { fs with vals := fs.vals.push r },
      I.addV fs.vals.size (BitVec.ofNat 64 S.n), S', by simp only [internV, hfi, hcap, ite_true],
      by simp only [IdMap.addV, ite_true], ⟨hV, fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl⟩,
      h.value hR' hS' hown (fresh_area h.val.n0 h.val.n1 hfresh) rfl
        (by simp only [Array.size_push]; omega) rfl hV hF',
      fun a ha => by simp only [AreaV, hown] at ha ⊢; exact ha,
      .inr ⟨⟨Array.size_push _, by simp only [IdMap.addV, ite_true]⟩, hfresh⟩⟩

/-- The translation with one more λ-type row. -/
def _root_.ConPanqueque.Lift.Vals.IdMap.addT (I : IdMap) (n f : Nat) (w : W) : IdMap :=
  { I with T := fun n' f' => if n' = n ∧ f' = f then w else I.T n' f' }

/-- **A new λ-type row.** -/
theorem _root_.ConPanqueque.Lift.Vals.VFlat.pushT {I : IdMap} {S S' : ValSt} {nf nn : Nat} {vals : Array VRec} (h : VFlat I S nf nn vals)
    (n0 : 2 ^ 28 < S.n) (n1 : S.n + 1 < 402653184) {n f : Nat} (hn : n < nn) (hf : f < nf) (hN : S'.n = S.n + 1)
    (hkey : S'.key = updK S.key (BitVec.ofNat 64 S.n) (.row 10 (I.N n) (I.F f) 0)) (hz : I.T n f = 0) :
    VFlat (I.addT n f (BitVec.ofNat 64 S.n)) S' nf nn vals := by
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have new : (I.addT n f (BitVec.ofNat 64 S.n)).T n f = BitVec.ofNat 64 S.n := by simp only [IdMap.addT, and_self, ite_true]
  have old : ∀ n' f', ¬ (n' = n ∧ f' = f) → (I.addT n f (BitVec.ofNat 64 S.n)).T n' f' = I.T n' f' := fun n' f' q => by
    simp only [IdMap.addT]; exact ite_eq_right q
  have ke : ∀ i : W, i.toNat < S.n → S'.key i = S.key i := fun i hi => by
    rw [hkey]; simp only [updK]; exact ite_eq_right (ne_of_toNat (by omega))
  refine ⟨h.v0, { h.ids with }, fun v v0 v1 => ?_, h.rng, fun v r v0 hr => ?_, fun i i1 i2 => ?_, fun n' f' h0 => ?_⟩
  · have := h.lt v v0 v1; rw [hN]; exact Nat.lt_succ_of_lt this
  · have hl := (Array.getElem?_eq_some_iff.mp hr).1
    show S'.key (I.V v) = _
    rw [ke _ (h.lt v v0 hl), h.row v r v0 hr]
    exact (toKey_congr (h.rng v r v0 hr) (fun _ _ => rfl) rfl rfl).symm
  · rw [hN] at i2
    by_cases e : i.toNat = S.n
    · exact .inr ⟨n, f, by rw [new]; exact BitVec.eq_of_toNat_eq (by omega)⟩
    · rcases h.all i i1 (by omega) with q | ⟨n', f', q⟩
      · exact .inl q
      · refine .inr ⟨n', f', (old n' f' fun c => ?_).trans q⟩
        obtain ⟨rfl, rfl⟩ := c
        rw [hz] at q; rw [← q] at i1; exact absurd i1 (by decide)
  · by_cases c : n' = n ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := c
      rw [new, hin, hN]
      exact ⟨⟨n0, Nat.lt_succ_self _⟩, ⟨hn, hf⟩, by rw [hkey]; simp only [updK, ite_true]; rfl⟩
    · rw [old n' f' c] at h0 ⊢
      obtain ⟨⟨t1, t2⟩, t3, t4⟩ := h.tys n' f' h0
      exact ⟨⟨t1, by omega⟩, t3, (ke _ t2).trans t4⟩

/-- Where a λ-type row is. -/
theorem Stores.taux {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {n f : Nat} (h0 : I.T n f ≠ 0) :
    2 ^ 28 < (I.T n f).toNat ∧ (I.T n f).toNat < S.n ∧ S.n < 402653184 ∧ f < fs.frames.size := by
  obtain ⟨⟨t1, t2⟩, t3, -⟩ := h.vf.tys n f h0
  exact ⟨t1, t2, h.val.n1, t3.2⟩

/-- A λ-type row is no value of the flat machine. -/
theorem Stores.tne {C : Ctx} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat}
    {fs : NM.L2.State} (h : Stores C m I S F cells nn fs) {n f : Nat} (h0 : I.T n f ≠ 0) {v : Nat} (v0 : 0 < v) (v1 : v < fs.vals.size) :
    (I.T n f).toNat ≠ (I.V v).toNat := fun e => by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt v1
  have q := congrArg ktag (h.vf.tys n f h0).2.2
  rw [BitVec.eq_of_toNat_eq e, h.vf.row v r v0 hr] at q
  exact ConPanqueque.Lift.Vals.toKey_tag (h.vf.rng v r v0 hr) q

/-- **`intern` of a λ-type row**: the flat machine has no row for it. -/
theorem intern_ty_stores {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {I : IdMap} {S : ValSt} {F : FrSt}
    {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {n f : Nat} {vd : W}
    (h : Stores C s.mem I S F cells nn fs) (hn : n < nn) (hfr : f < fs.frames.size)
    (hvd : VdIs C s.mem 10 (I.N n) (I.F f) vd) (hf : HintOk s.ffi relName) :
    wp (Nm.l_intern C 10 (I.N n) (I.F f) 0) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ I' S',
      w = I'.T n f ∧ w ≠ 0 ∧ IdExt I I' fs ∧ I'.V = I.V ∧ I'.F = I.F ∧
      Stores C s'.mem I' S' F cells nn fs ∧ (∀ a, AreaV S' a → AreaV S a) ∧
      ((s'.mem = s.mem ∧ I' = I ∧ S' = S) ∨ (I.T n f = 0 ∧ I' = I.addT n f (BitVec.ofNat 64 S.n)) ∧
        Fresh C s.mem s'.mem S (.row 10 (I.N n) (I.F f) 0)
        (0 ||| vd <<< (32 : Nat)) (10 <<< (32 : Nat)))) X s := by
  have hpl : Plain 10 (I.N n) (I.F f) 0 := ⟨by decide, by decide, h.vf.ids.N_lt _ hn, h.vf.ids.F_lt _ hfr, by decide, fun _ => rfl⟩
  have hsp := intern_spec hX h.val h.sv hpl hvd hf
  show wp (l_intern C 10 (I.N n) (I.F f) 0) _ _ _
  refine hsp.imp ?_ fun _ _ _ hx => hx
  rintro w s' ⟨hff, ⟨hmem, w1, w2, hw⟩ | ⟨hno, rfl, hfresh⟩⟩
  · have hT : I.T n f = w := by
      rcases h.vf.all w w1 w2 with ⟨v, v0, v1, rfl⟩ | ⟨n', f', rfl⟩
      · obtain ⟨r, hr⟩ := NM.L2.get_of_lt v1
        have q := congrArg ktag hw
        rw [h.vf.row v r v0 hr] at q
        exact absurd q (ConPanqueque.Lift.Vals.toKey_tag (h.vf.rng v r v0 hr))
      · obtain ⟨-, t3, t4⟩ := h.vf.tys n' f' fun e => by rw [e] at w1; exact absurd w1 (by decide)
        rw [t4] at hw
        injection hw with _ e1 e2
        rw [h.vf.ids.N_inj _ _ t3.1 hn e1, h.vf.ids.F_inj _ _ t3.2 hfr e2]
    exact ⟨hff, I, S, hT.symm, fun e => by rw [e] at w1; exact absurd w1 (by decide), .refl _ _, rfl, rfl,
      by rw [hmem]; exact h, fun _ q => q, .inl ⟨hmem, rfl, rfl⟩⟩
  · have hz : I.T n f = 0 := Classical.byContradiction fun h0 => by
      obtain ⟨⟨t1, t2⟩, -, t4⟩ := h.vf.tys n f h0
      exact hno _ t1 t2 t4
    obtain ⟨⟨S', hR', hS', hn', -, -, hkey', hown⟩, -⟩ := id hfresh
    have n1 := hR'.n1; have n0 := h.val.n0
    have hF' := h.vf.pushT n0 (by omega) hn hfr hn' hkey' hz
    refine ⟨hff, I.addT n f (BitVec.ofNat 64 S.n), S', by simp only [IdMap.addT, and_self, ite_true],
      ne_of_toNat (by rw [BitVec.toNat_ofNat]; show _ ≠ 0; omega), ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun n' f' h0 => ?_⟩, rfl, rfl,
      h.value hR' hS' hown (fresh_area h.val.n0 h.val.n1 hfresh) rfl (Nat.le_refl _) rfl (fun _ _ => rfl) hF',
      fun a ha => by simp only [AreaV, hown] at ha ⊢; exact ha, .inr ⟨⟨hz, rfl⟩, hfresh⟩⟩
    simp only [IdMap.addT]
    refine ite_eq_right fun c => h0 ?_
    obtain ⟨rfl, rfl⟩ := c; exact hz

/-- **`mk_app` is `mkApp2`**, and both stores stay as they should be. -/
theorem mk_app_stores {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {I : IdMap} {S : ValSt} {F : FrSt}
    {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {f : Nat} {more : List Nat} {b : W}
    (h : Stores C s.mem I S F cells nn fs)
    (f0 : 0 < f) (f1 : f < fs.vals.size) (hm : ∀ x ∈ more, 0 < x ∧ x < fs.vals.size)
    (hx : ArgsAt C s.mem b (more.map I.V)) (hmo : MoreOK S b more.length)
    (hfo : HintOk s.ffi relName) :
    wp (Nm.l_mk_app C (I.V f) b (BitVec.ofNat 64 more.length)) (fun w s' => SameF s.ffi s'.ffi ∧
      ∃ v fs' I' S', mkApp2 f more fs = .ok (v, fs') ∧ w = I'.V v ∧ IdExt I I' fs ∧ (I'.F = I.F ∧ I'.T = I.T) ∧
      Stores C s'.mem I' S' F cells nn fs' ∧ (∀ a, AreaV S' a → AreaV S a) ∧
      ((s'.mem = s.mem ∧ fs' = fs) ∨ (fs'.vals.size = fs.vals.size + 1 ∧ I'.V fs.vals.size = BitVec.ofNat 64 S.n) ∧ ∃ hd as,
        FreshA C s.mem s'.mem S hd as
          ((more.map I.V).foldl (mstep (depM C s.mem)) (depM C s.mem (I.V f))))) X s := by
  refine (mk_app_flat hX h.val h.sv h.vf f0 f1 hm hx hmo hfo).imp ?_ fun _ _ _ hx => hx
  rintro w s' ⟨hff, v, fs', I', S', hap, hw, hF, hN, hT, hV, hR', hS', hvf, hix, hcase⟩
  obtain ⟨hfr, hsz⟩ := mkApp2_st hap
  refine ⟨hff, v, fs', I', S', hap, hw, ⟨hV, fun _ _ => by rw [hF], hN, fun _ _ _ => by rw [hT]⟩, ⟨hF, hT⟩, ?_,
    fun a ha => by simp only [AreaV, hix] at ha ⊢; exact ha, hcase⟩
  refine h.value hR' hS' hix ?_ hfr hsz hF hV hvf
  rcases hcase with ⟨hmem, -⟩ | ⟨-, hd, as, hfresh⟩
  · intro a _; rw [hmem]
  · exact freshA_area h.val.n0 h.val.n1 hfresh

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.fr_commit_stores
#print axioms ConPanqueque.Lift.Stores.intern_stores
#print axioms ConPanqueque.Lift.Stores.mk_app_stores
