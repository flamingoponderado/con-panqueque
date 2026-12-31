import ConPanqueque.Lift.Trial.BkMm
import ConPanqueque.Lift.Trial.InsEnd

/-!
# Trial: the block as numbers

The checks speak of terms and names; the installation of the numbers that stand for them.  **`Kx.nod`**: a closed term's node is a node of the model.  **`Kx.Np.nums`**, **`Kx.Ts.nums`**: an array of names, of terms, as an array of numbers.
**`Kx.newC`**: a new constant of the block; **`Kx.instTy`**: a former of the block is stored.
-/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf NR)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The number in the half word at `a`. -/
noncomputable def numAt (C : Ctx) (m : W → W) (a : W) : Nat := ((ld32 C m a).getD 0).toNat

/-- A list from its members. -/
theorem list_of {P : Nat → Nat → Prop} : ∀ (n : Nat), (∀ k, k < n → ∃ v, P k v) → ∃ l : List Nat, l.length = n ∧ ∀ (k : Nat) v, l[k]? = some v → P k v
  | 0, _ => ⟨[], rfl, fun k v h => by simp at h⟩
  | n + 1, h => by
    obtain ⟨l, h1, h2⟩ := list_of n fun k hk => h k (by omega)
    obtain ⟨v, hv⟩ := h n (by omega)
    refine ⟨l ++ [v], by simp [h1], fun k u hu => ?_⟩
    rcases Nat.lt_or_ge k l.length with c | c
    · rw [List.getElem?_append_left c] at hu; exact h2 k u hu
    · have hk := (List.getElem?_eq_some_iff.1 hu).1
      rw [List.length_append, List.length_singleton] at hk
      obtain rfl : k = l.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hu
      obtain rfl : v = u := by simpa using hu
      rw [h1]; exact hv

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

theorem Kx.numA {x : Kx V G g0 s} {a w : W} {n : Name} (h : ld32 C s.mem a = some w) (hn : x.Nm w n) : w = nw (numAt C s.mem a) ∧ numAt C s.mem a < 2 ^ 27 ∧ x.Q.fs.atoms.name (numAt C s.mem a) = n := by
  obtain ⟨j, rfl, j1, j2⟩ := hn
  have e : numAt C s.mem a = j := by unfold numAt; rw [h]; exact nw_toNat (by omega)
  rw [e]; exact ⟨rfl, j1, j2⟩

/-- **A closed term's node is a node of the model.** -/
theorem Kx.nod (x : Kx V G g0 s) {w : W} {t : Expr} (h : x.D w t) (hf : t.hasFvar = false) : ∃ n, n < x.Q.nn ∧ x.Q.I.N n = w ∧ NR x.Q.fs n t := by
  obtain ⟨n, h1, h2⟩ := x.Q.inv.sur w t h hf
  exact ⟨n, h1, h2, by rw [x.Q.inv.sz]; exact h1, Bst.D.uniq (Q := x.Q) (w := x.Q.I.N n) (by rw [h2]; exact h) (x.Q.dn h1)⟩

theorem Kx.Np.nums {x : Kx V G g0 s} {o n : W} {l : List Name} (h : x.Np pl o n l) (hp : pl ≤ 134217728) :
    ∃ (k : Nat) (xs : List Nat), o = nw k ∧ n = nw xs.length ∧ k + xs.length ≤ pl ∧ xs.map x.Q.fs.atoms.name = l ∧ (∀ v ∈ xs, v < 2 ^ 27) ∧ ArgsAt C s.mem (plP k) (xs.map nw) := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  obtain ⟨xs, l1, l2⟩ := list_of (P := fun j v => ∃ hj : j < l.length, ld32 C s.mem (plP (k + j)) = some (nw v) ∧ v < 2 ^ 27 ∧ x.Q.fs.atoms.name v = l[j]) l.length fun j hj => by
    obtain ⟨w, w1, v, rfl, v1, v2⟩ := h4 j hj
    exact ⟨v, hj, w1, v1, v2⟩
  refine ⟨k, xs, h1, by rw [l1]; exact h2, by omega, List.ext_getElem (by simp [l1]) fun j j1 j2 => ?_, fun v hv => ?_, ?_⟩
  · rw [List.getElem_map]
    obtain ⟨_, -, -, q⟩ := l2 j _ (List.getElem?_eq_getElem (by omega)); exact q
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
    obtain ⟨_, -, q, -⟩ := l2 j v hj; exact q
  · by_cases c : xs.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 c
      have a := pl_at (o := k) (by omega)
      exact ⟨by omega, by rw [List.length_map]; omega, fun j v hj => by simp at hj⟩
    · have a := pl_at (o := k) (by omega)
      refine ⟨by omega, by rw [List.length_map]; omega, fun j v hj => ?_⟩
      rw [List.getElem?_map] at hj
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hj
      obtain ⟨hj', q, -, -⟩ := l2 j u hu
      rw [← slot4_shl, show plP k + nw j <<< (2 : Nat) = plP (k + j) from pl_add (by omega)]; exact q

theorem Kx.Ts.nums {x : Kx V G g0 s} {p : W} {ts : List Expr} (h : x.Ts p ts) (hf : ∀ t ∈ ts, t.hasFvar = false) :
    ∃ l : List Nat, l.length = ts.length ∧ ∀ (k : Nat) n, l[k]? = some n → ∃ hk : k < ts.length, n < x.Q.nn ∧ NR x.Q.fs n ts[k] ∧ (p + nw k <<< (2 : Nat)).toNat % 4 = 0 ∧ 171798691840 ≤ (p + nw k <<< (2 : Nat)).toNat ∧
      ld32 C s.mem (p + nw k <<< (2 : Nat)) = some (x.Q.I.N n) := by
  refine list_of ts.length fun k hk => ?_
  obtain ⟨w, w1, w2⟩ := h.ld hk
  obtain ⟨n, n1, n2, n3⟩ := x.nod w2 (hf _ (List.getElem_mem hk))
  obtain ⟨ws, h1, h2, -⟩ := h
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h1 k (by omega)
  have th := x.th
  have e : (p + nw k <<< (2 : Nat)).toNat = p.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  exact ⟨n, hk, n1, n3, by omega, by omega, by rw [n2]; exact w1⟩

theorem Kx.insF (x : Kx V G g0 s) : InsF C x.Q.I x.Q.nn x.Q.fs s.mem s.ffi := by
  obtain ⟨cells, hp, -⟩ := x.Q.inv.pre.far
  exact ⟨hp.evm.nod, fun n hn => (x.Q.dn hn).lt.2, x.Q.inv.pre.wf, hp.evm.nod.cap, x.Q.inv.drop, x.Q.inv.room⟩

/-- **A new constant of the block.** -/
theorem Kx.newC (x : Kx V G g0 s) {a w wt : W} {ci : ConstantInfo} {xs : List Nat} (h : ld32 C s.mem a = some w) (hn : x.Nm w ci.name) (h0 : w ≠ 0) (hnew : G.env.find? ci.name = none) (ht : x.D wt ci.toConstantVal.type) (hf : ci.toConstantVal.type.hasFvar = false)
    (hx : xs.map x.Q.fs.atoms.name = ci.toConstantVal.levelParams) (hx27 : ∀ v ∈ xs, v < 2 ^ 27) (hl : xs.length < 2 ^ 28) : ∃ tn, x.Q.I.N tn = wt ∧ NewC x.Q.fs x.Q.nn (numAt C s.mem a) tn xs ci := by
  obtain ⟨n1, n2, n3⟩ := x.numA h hn
  obtain ⟨tn, t1, t2, t3⟩ := x.nod ht hf
  refine ⟨tn, t2, n2, fun e => h0 (by rw [n1, e]; rfl), ?_, t1, t3, hx.symm, fun v hv => by have := hx27 v hv; omega, hl⟩
  rw [x.Q.inv.ct.kind, n3, hnew]; rfl

/-- The former `i` as it is stored. -/
def iT (B : BlE) (P : BlockShape) (ir : Bool) (i : Nat) : ConstantInfo := .indInfo (B.tv i) (blockCapsAt P i ir)

theorem gpu_mlt {f : Nat → Option Nat} {n m j : Nat} (h : j ∈ gpu f n m) : j < n := by
  unfold gpu at h; exact List.mem_range.1 (List.mem_filter.1 h).1

theorem gpu_len {f : Nat → Option Nat} {n m : Nat} : (gpu f n m).length ≤ n := by
  have : (gpu f n m).length ≤ (List.range n).length := List.length_filter_le _ _
  rwa [List.length_range] at this

theorem gpo_ltG {f : Nat → Option Nat} {n nt i : Nat} (hi : i < nt) : gpo f n i + (gpu f n i).length ≤ gpo f n nt := by
  rw [← gpo]; exact gpo_mono hi

theorem BlE.ctv_at {B : BlE} {j : Nat} (hj : j < B.cts.length) : B.ctv j = B.cts[j].cv := by
  unfold BlE.ctv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem Kx.Tab.ctN {x : Kx V G g0 s} (h : x.Tab pl B) {j : Nat} (hj : j < B.cts.length) :
    ld32 C s.mem (rwC j + 0) = some (nw (numAt C s.mem (rwC j + 0))) ∧ numAt C s.mem (rwC j + 0) < 2 ^ 27 ∧ x.Q.fs.atoms.name (numAt C s.mem (rwC j + 0)) = (B.ctv j).1.name := by
  obtain ⟨w, w1, w2, -⟩ := (h.ct j hj).nm
  obtain ⟨n1, n2, n3⟩ := x.numA w1 w2
  exact ⟨w1.trans (congrArg some n1), n2, n3.trans (by rw [BlE.ctv_at hj]; rfl)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **A former of the block is stored.** -/
theorem Kx.instTy {x : Kx V G g0 s} (h : x.Phb pl B ns) {s0 : Level} {ir : Bool} (hP : x.PrS B ns cv ((B.shc ns cv).withSort s0) ir) {i : Nat} (hi : i < B.tys.length) (hnew : G.env.find? (B.tv i).name = none) (hf : (B.tv i).type.hasFvar = false)
    {S0 : SPar} {D : List (Nat × ConstantInfo)} {s1 : St σ} (hQ : InsQ C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi D s1) (hD : numAt C s.mem (rwT i + 0) ∉ D.map (·.1)) :
    wp (Nm.l_ind_inst_type C (nw i)) (fun _ s2 => InsQ C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi (D ++ [(numAt C s.mem (rwT i + 0), iT B ((B.shc ns cv).withSort s0) ir i)]) s2) X s1 := by
  have hT := h.tab
  have hnt := hT.ntl; have hnc := hT.ncl; have hbd := h.bd; have hnp := hT.npl; have hil := h.il i hi
  have dm := x.dm s.mem
  obtain ⟨w, w1, w2, w0⟩ := (hT.ty i hi).nm
  obtain ⟨wt, t1, t2⟩ := (hT.ty i hi).ty
  have e1 : (B.tv i) = B.tys[i].cv := B.tv_at hi
  have eT := h.eT _ (List.getElem_mem hi)
  have eT0 := h.eT _ (List.getElem_mem h.nt0)
  -- the level parameters
  obtain ⟨o, n, p1, p2, p3⟩ := (hT.ty 0 h.nt0).lp
  obtain ⟨k, xs, rfl, rfl, k1, k2, k3, k4⟩ := p3.nums hT.pll
  obtain ⟨o', q1, q2⟩ := h.lps.ptr
  obtain rfl : nw k = o' := Option.some.inj (p1.symm.trans q1)
  have hxl : xs.length = B.lps.length := by rw [← eT0, ← k2, List.length_map]
  have hpll := hT.pll
  obtain ⟨tn, tn1, hN⟩ := x.newC (ci := iT B ((B.shc ns cv).withSort s0) ir i) (xs := xs) w1 (by rw [show (iT B ((B.shc ns cv).withSort s0) ir i).name = (B.tv i).name from rfl, e1]; exact w2) w0 hnew
    (by rw [show (iT B ((B.shc ns cv).withSort s0) ir i).toConstantVal = B.tv i from rfl, e1]; exact t2) hf (by rw [show (iT B ((B.shc ns cv).withSort s0) ir i).toConstantVal = B.tv i from rfl, e1, k2, eT0]; exact eT.symm) k3 (by omega)
  have em : ((B.shc ns cv).withSort s0).members.getD i default = B.mbr ns i (cvZ cv i) := by
    show (List.map _ (List.range _)).getD i default = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  have eg : (B.mbr ns i (cvZ cv i)).ctors = (gpu B.gm B.cts.length i).map B.ctv := by rw [← BlE.grp_eq hi]; rfl
  obtain ⟨c0, -⟩ := hP.mb i hi
  have gl := gpu_len (f := B.gm) (n := B.cts.length) (m := i)
  have go := gpo_ltG (f := B.gm) (n := B.cts.length) hi
  have gt : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  have apl := pl_at (o := k) (by omega)
  have a8 : (prT i + 8).toNat = 294003933184 + 16 * i + 8 := prT_at (by omega) (by decide)
  have z8 : ld64 C s.mem (prT i + 8) = some (s.mem (prT i + 8)) := ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have rl : ((gpu B.gm B.cts.length i).map fun j => numAt C s.mem (rwC j + 0)).length = (gpu B.gm B.cts.length i).length := List.length_map _
  refine inst_type_q G.hctx G.hA G.hE hQ x.insF (i := i) (by omega) (cs := (gpu B.gm B.cts.length i).map fun j => numAt C s.mem (rwC j + 0)) (o := pl + gpo B.gm B.cts.length i) (np := B.np) (ni := ns.getD i 0) (p := plP k) hN hD ⟨rfl, rfl, by rw [capsAt_eq]; rfl, ?_, ?_⟩
    (w1.trans (congrArg some (x.numA w1 w2).1)) (t1.trans (congrArg some tn1.symm)) (h.ix i hi) (h.of i hi) ((h.ln i hi).trans (by rw [rl])) ?_ ((dm _ (by decide)).trans (congrArg some q2)) ((dm _ (by decide)).trans ?_)
    ((dm _ (by decide)).trans (congrArg some hT.np)) (fun k' y hy => ?_) (by rw [rl]; omega) (by omega) k4 (by omega) (by omega)
  · rw [capsAt_eq, em]; rfl
  · rw [capsAt_eq, em, eg, List.map_map, List.map_map]
    exact List.map_congr_left fun j hj => (hT.ctN (gpu_mlt hj)).2.2
  · exact z8.trans (congrArg some c0)
  · rw [h.lps.nlp, hxl]
  · rw [List.getElem?_map] at hy
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨hk, hj⟩ := List.getElem?_eq_some_iff.1 hj
    have hjn : j < B.cts.length := gpu_mlt (hj ▸ List.getElem_mem hk)
    obtain ⟨c1, c2, -⟩ := hT.ctN hjn
    refine ⟨c2, j, by omega, ?_, c1⟩
    rw [show (292326211584 + nw (pl + gpo B.gm B.cts.length i) <<< (2 : Nat) + nw k' <<< (2 : Nat) : W) = plP (pl + gpo B.gm B.cts.length i + k') from pl_add (by omega), h.pg i hi k' hk, hj]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.instTy
