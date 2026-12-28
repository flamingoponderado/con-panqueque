import ConPanqueque.Lift.Trial.RawD
import ConPanqueque.Lift.Trial.AllPut

/-!
# Trial: `ind_install`

**`Kx.install`**: from the checked block and what `ind_prep` has computed to the invariant between records at the environment with the block's constants and tables.
-/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms absN)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The words that the installation writes. -/
def InA (q : W) : Prop := InsV q ∨ LlOwn q ∨ IaW q

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

/-- What is stored after the block, at a name. -/
theorem find_block {env : Env} {L : List ConstantInfo} {Q : List ProjTable} (hL : (L.map (·.name)).Nodup) {n : Name} {ci : ConstantInfo} (h : (env.pushDelta L Q).find? n = some ci) : (n ∉ L.map (·.name) ∧ env.find? n = some ci) ∨ (ci ∈ L ∧ ci.name = n) := by
  by_cases c : n ∈ L.map (·.name)
  · obtain ⟨c', h1, rfl⟩ := List.mem_map.1 c
    rw [NM.L2.push_new hL h1] at h
    obtain rfl := Option.some.inj h
    exact .inr ⟨h1, rfl⟩
  · rw [NM.L2.push_old c] at h; exact .inl ⟨c, h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_install`.** -/
theorem Kx.install {x : Kx V G g0 s} (h : x.Phb pl B ns) {s0 : Level} {P : BlockShape} (hPd : P = (B.shc ns cv).withSort s0) (hP : x.PrS B ns cv P (blockIsRec P)) {Q : List ProjTable} (hQ : blockTables P P.projMembers = some Q)
    (hnd : ((blockConstants P).map (·.name)).Nodup) (hfr : ∀ ci ∈ blockConstants P, G.env.find? ci.name = none) (hwf : EnvWF (G.env.pushDelta (blockConstants P) Q)) (hof : OfI (G.env.pushDelta (blockConstants P) Q))
    (hal : AlsR C s.mem x.Q.fs.atoms.name G.env) :
    wp (Nm.l_ind_install C) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ InA q → s'.mem q = s.mem q) ∧ AlsR C s'.mem x.Q.fs.atoms.name (G.env.pushDelta (blockConstants P) Q) ∧
      ∃ S Lp Rl fs', (∀ p ps, x.Q.S p ps → S p ps) ∧ fs'.atoms.name = x.Q.fs.atoms.name ∧ (∀ n, n < x.Q.nn → absN fs'.atoms fs'.nodes n = absN x.Q.fs.atoms x.Q.fs.nodes n) ∧
        FInv G.hctx G.hA (G.hE 11) x.Q.slot G.cmp x.Q.B G.nnm (G.env.pushDelta (blockConstants P) Q) S Lp Rl x.Q.nn x.Q.ty x.Q.b s' x.Q.I fs' x.g x.Q.l x.Q.c) X s := by
  have hT := h.tab
  have hnt := hT.ntl; have hnr := hT.nrl; have hnc := hT.ncl
  have hinv := x.Q.inv
  let nT : Nat → Nat := fun i => numAt C s.mem (rwT i + 0)
  let nC : Nat → Nat := fun j => numAt C s.mem (rwC j + 0)
  let nR : Nat → Nat := fun r => numAt C s.mem (rwR r + 0)
  have hsnd := dL_snd (nT := nT) (nC := nC) (nR := nR) hPd
  have hmem : ∀ y ∈ dL nT nC nR B P (blockIsRec P), y.2 ∈ blockConstants P := fun y hy => hsnd ▸ List.mem_map_of_mem hy
  have mT : ∀ i, i < B.tys.length → (nT i, iT B P (blockIsRec P) i) ∈ dL nT nC nR B P (blockIsRec P) := fun i hi => dL_mem.2 (.inl ⟨i, hi, rfl⟩)
  have mR : ∀ r, r < B.rcs.length → (nR r, iR B P r) ∈ dL nT nC nR B P (blockIsRec P) := fun r hr => dL_mem.2 (.inr (.inr ⟨r, hr, rfl⟩))
  -- the numbers' names
  have numT : ∀ i, i < B.tys.length → ld32 C s.mem (rwT i + 0) = some (nw (nT i)) ∧ nT i < 2 ^ 27 ∧ nT i ≠ 0 ∧ x.Q.fs.atoms.name (nT i) = (B.tv i).name := fun i hi => by
    obtain ⟨w, w1, w2, w0⟩ := (hT.ty i hi).nm
    obtain ⟨n1, n2, n3⟩ := x.numA w1 w2
    exact ⟨w1.trans (congrArg some n1), n2, fun e => w0 (by rw [n1, show numAt C s.mem (rwT i + 0) = 0 from e]; rfl), n3.trans (by rw [B.tv_at hi]; rfl)⟩
  have hnum : ∀ y ∈ dL nT nC nR B P (blockIsRec P), x.Q.fs.atoms.name y.1 = y.2.name ∧ y.1 < 2 ^ 27 ∧ y.1 ≠ 0 := fun y hy => by
    rcases dL_mem.1 hy with ⟨i, hi, rfl⟩ | ⟨t, j, ht, hj, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨-, a, b, c⟩ := numT i hi; exact ⟨c, a, b⟩
    · have hj := gpu_mlt hj
      obtain ⟨w, w1, w2, w0⟩ := (hT.ct j hj).nm
      obtain ⟨n1, n2, n3⟩ := x.numA w1 w2
      exact ⟨n3.trans (by show _ = (B.ctv j).1.name; rw [BlE.ctv_at hj]; rfl), n2, fun e => w0 (by rw [n1, show numAt C s.mem (rwC j + 0) = 0 from e]; rfl)⟩
    · obtain ⟨w, w1, w2, w0⟩ := (hT.rc r hr).nm
      obtain ⟨n1, n2, n3⟩ := x.numA w1 w2
      exact ⟨n3.trans (by show _ = (B.rcD r).nm; rw [BlE.rcD_eq hr]), n2, fun e => w0 (by rw [n1, show numAt C s.mem (rwR r + 0) = 0 from e]; rfl)⟩
  have hndN : ((dL nT nC nR B P (blockIsRec P)).map (·.1)).Nodup := dL_nd (f := x.Q.fs.atoms.name) (fun y hy => (hnum y hy).1) (by rw [hsnd]; exact hnd)
  -- closed terms
  have hcl : ∀ y ∈ dL nT nC nR B P (blockIsRec P), ConstWF (G.env.pushDelta (blockConstants P) Q) y.2 := fun y hy =>
    hwf.consts _ (List.mem_append_left _ (List.mem_reverse.2 (hmem y hy)))
  obtain ⟨pb, rb, hM0⟩ := InsM.start hinv
  have hQ0 : InsQ C x.Q.S x.Q.I x.Q.nn x.Q.fs s.mem s.ffi [] s := ⟨.refl _, _, _, _, _, _, _, _, hM0, ⟨fun _ q => (nomatch q), fun _ _ => rfl⟩⟩
  have hinB := insB_of (env := G.env) (fs := x.Q.fs) hPd hQ hnd hfr hnum
  have hndA := hndN
  unfold dL at hndA
  rw [List.map_append, List.map_append] at hndA
  have hndB := List.nodup_append.1 hndA
  have hndC := List.nodup_append.1 hndB.1
  have hinj : ∀ i j, i < B.tys.length → j < B.tys.length → nT i = nT j → i = j := fun i j hi hj e => by
    have := List.pairwise_iff_getElem.1 hndC.1
    rcases Nat.lt_trichotomy i j with c | c | c
    · refine absurd ?_ (this i j (by simpa [seqL] using hi) (by simpa [seqL] using hj) c)
      simp only [seqL, List.getElem_map, List.getElem_range]; exact e
    · exact c
    · refine absurd ?_ (this j i (by simpa [seqL] using hj) (by simpa [seqL] using hi) c)
      simp only [seqL, List.getElem_map, List.getElem_range]; exact e.symm
  have hinR : ∀ i j, i < B.rcs.length → j < B.rcs.length → nR i = nR j → i = j := fun i j hi hj e => by
    have := List.pairwise_iff_getElem.1 hndB.2.1
    rcases Nat.lt_trichotomy i j with c | c | c
    · refine absurd ?_ (this i j (by simpa [seqL] using hi) (by simpa [seqL] using hj) c)
      simp only [seqL, List.getElem_map, List.getElem_range]; exact e
    · exact c
    · refine absurd ?_ (this j i (by simpa [seqL] using hj) (by simpa [seqL] using hi) c)
      simp only [seqL, List.getElem_map, List.getElem_range]; exact e.symm
  have sm : ∀ {c : Nat → Nat} {ci : Nat → ConstantInfo} {n k : Nat}, k ∈ (seqL c ci n).map (·.1) → ∃ i, i < n ∧ k = c i := fun {c ci n k} q => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 q
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact ⟨i, List.mem_range.1 hi, rfl⟩
  refine install_wp G.hA hQ0 (nt := B.tys.length) (nr := B.rcs.length) (cT := nT) (cR := nR) (iT := iT B P (blockIsRec P)) (iR := iR B P) (Dc := ctL nC (iC B) 0 ((List.range B.tys.length).map (gpu B.gm B.cts.length))) (tb := tbO B ns cv P) (by omega) (by omega)
    ((x.dm s.mem _ (by decide)).trans (congrArg some hT.nt)) ((x.dm s.mem _ (by decide)).trans (congrArg some hT.nr)) hinj (fun i hi s1 h1 => ?_) (fun s1 h1 => ?_) (fun r hr s1 h1 => ?_) (fun i hi => ?_) (fun s1 h1 => ?_)
  · have := hcl _ (mT i hi)
    rw [hPd] at hP h1 this ⊢
    exact x.instTy h hP hi (hfr _ (hmem _ (mT i hi))) this.1 h1 fun q => by
      obtain ⟨j, hj, e⟩ := sm q
      have := hinj i j hi (by omega) e; omega
  · exact x.instCt h (fun t j ht hj => ⟨hfr _ (hmem _ (dL_mem.2 (.inr (.inl ⟨t, j, ht, hj, rfl⟩)))), (hcl _ (dL_mem.2 (.inr (.inl ⟨t, j, ht, hj, rfl⟩)))).1⟩) h1 (by rw [List.map_append]; exact hndB.1)
  · have hc := hcl _ (mR r hr)
    refine x.instRc h hP hr (hfr _ (hmem _ (mR r hr))) hc.1 (fun ru hru => ?_) h1 fun q => ?_
    · exact (hc.2.2.2.2.2 _ _ _ _ _ rfl _ (List.mem_map_of_mem hru)).1
    · rw [List.map_append] at q
      rcases List.mem_append.1 q with q | q
      · exact hndB.2.2 _ (by rw [← List.map_append]; exact q) _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.2 hr))) rfl
      · obtain ⟨j, hj, e⟩ := sm q
        have := hinR r j hr (by omega) e; omega
  · refine x.instTb h hP (by rw [hPd]; rfl) ?_ hi (hfr _ (hmem _ (mT i hi))) (fun t ht b hb => ?_) (mT i hi)
    · rw [hPd]
      show (((List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i)).head?.map _).getD [] = _
      rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_range h.nt0]
      show (B.tv 0).levelParams = _
      rw [B.tv_at h.nt0]; exact h.eT _ (List.getElem_mem h.nt0)
    · have hq := (tbO_mem hPd hQ t).2 ⟨i, hi, ht⟩
      obtain ⟨-, -, w3⟩ := hwf.tables t (List.mem_append_left _ (List.mem_reverse.2 hq))
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hb
      exact (w3 k b (by simpa using hk)).1
  · -- the flags, and the lists of the families
    obtain ⟨hφ, S, Lp, Rl, a, ct, pb', rb', hM, hTT⟩ := h1
    have hlit := ins_lits (X := X) hinv (s' := s1.dec) hM hTT hinB hwf
    refine hlit.imp (fun _ s2 ⟨f2, ⟨m0, hm0, hM2⟩, hL2, u2⟩ => ?_) fun _ _ _ q => q
    have f2 : s2.ffi = s1.ffi := f2
    have hφ2 : SameF s.ffi s2.ffi := by rw [f2]; exact hφ
    have hF2 := ins_fin hinv hM2 hm0 hφ2 hTT hinB hwf hof hL2
    have hnm : a.name = x.Q.fs.atoms.name := hM.more.ext.name
    have fr2 : ∀ q, ¬ InsV q → ¬ LlOwn q → s2.mem q = s.mem q := fun q q1 q2 =>
      (hM2.out q (fun z => q1 (by unfold InsW at z; unfold InsV; omega)) q2).trans (hm0 q fun z => q1 (by unfold InsV; omega))
    have far : ∀ q : W, 224145702912 ≤ q.toNat → s2.mem q = s.mem q := fun q hq => fr2 q (fun z => by unfold InsV at z; omega) fun z => by have := llnm z; omega
    have ia : ∀ q, IaW q → s2.mem q = s.mem q := fun q hq => by
      rcases hq with hq | rfl | hq
      · have := ownIa hq
        exact fr2 q (fun z => by unfold InsV at z; omega) fun z => by have := llnm z; omega
      · exact fr2 _ (by unfold InsV; decide) fun z => by have := llnm z; revert this; decide
      · exact far q (by omega)
    have w32 : ∀ i, i < B.tys.length → ld32 C s2.mem (rwT i + 0) = some (nw (nT i)) := fun i hi => by
      have a1 := rw_at (T := 292058824704) (i := i) (o := 0) (by decide) (by omega) (by decide)
      have a2 := align8_toNat (rwT i + 0)
      have e : (292058824704 : W).toNat = 292058824704 := rfl
      have e0 : (0 : W).toNat = 0 := rfl
      have a3 : (rwT i + 0).toNat = 292058824704 + 64 * i := by rw [show rwT i + 0 = 292058824704 + nw i <<< (6 : Nat) + 0 from rfl]; omega
      exact (ld32_congr (by omega) (far _ (by omega))).trans (numT i hi).1
    have hall := all_put_wp (X := X) (s := s2.dec) G.hA (G.hE 11) (by show DropOk s2.ffi _; exact DropOk.same hinv.drop hφ2) (f := x.Q.fs.atoms.name) (env := G.env) (env' := G.env.pushDelta (blockConstants P) Q) (cs := (List.range B.tys.length).map nT)
      (by rw [List.length_map, List.length_range]; exact (ld64_congr' (far _ (by decide))).trans ((x.dm s.mem _ (by decide)).trans (congrArg some hT.nt))) (by simp; omega) (by simpa using h.nt0) (fun i hi => by simp only [List.getElem_map, List.getElem_range]; exact w32 i (by simpa using hi))
      (fun c hc => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc; exact (numT i (List.mem_range.1 hi)).2.1) hinv.inj.name (hal.move G.hA ia) (fun j cv' caps hj hf => ?_) (fun j hj => ?_) (NM.L2.EnvLe.push hfr)
    · refine hall.imp (fun _ s3 ⟨r1, r2, r3⟩ => ?_) fun _ _ _ q => q
      have r2 : SameF s2.ffi s3.ffi := r2
      have r3 : ∀ q, ¬ IaW q → s3.mem q = s2.mem q := r3
      refine ⟨hφ2.trans r2, fun q hq => (r3 q fun z => hq (.inr (.inr z))).trans (fr2 q (fun z => hq (.inl z)) fun z => hq (.inr (.inl z))), r1, ⟨S.nm, S.keep, s3.mem⟩, _, _, feSt ct (cfgF x.Q.fs.cfg (G.env.pushDelta (blockConstants P) Q)) a x.Q.fs, hM2.nml, hnm, ?_, hF2.blk r2 (fun q hq => r3 q fun z => hq ?_) ?_⟩
      · intro n hn
        have hnn : n < x.Q.fs.nodes.size := by rw [hinv.sz]; exact hn
        exact NM.L2.absN_ext hinv.wf.nodes hM.more.ext (fun _ _ q => q) n _ (Array.getElem?_eq_getElem hnn)
      · rcases z with z | rfl | z
        · have := ownIa z; unfold BvW; omega
        · unfold BvW; decide
        · unfold BvW; omega
      · refine hF2.xo.keep G.hA fun q hq => r3 q fun z => ?_
        unfold XoR at hq
        rcases z with z | rfl | z
        · have := ownIa z; omega
        · revert hq; decide
        · omega
    · -- a family of the new environment
      rcases find_block hnd hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine .inl ⟨fun hc => h1 ?_, h2⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        rw [(numT i (List.mem_range.1 hi)).2.2.2]
        exact List.mem_map.2 ⟨_, hmem _ (mT i (List.mem_range.1 hi)), rfl⟩
      · rw [← hsnd] at h1
        obtain ⟨y, hy, ey⟩ := List.mem_map.1 h1
        have hn := (hnum y hy).1
        rcases dL_mem.1 hy with ⟨i, hi, rfl⟩ | ⟨t, k, ht, hk, rfl⟩ | ⟨r, hr, rfl⟩
        · have ej : j = nT i := hinv.inj.name _ _ (by rw [hn, ey, h2])
          refine .inr ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, ej.symm⟩, ?_⟩
          have ey : ConstantInfo.indInfo (B.tv i) (blockCapsAt P i (blockIsRec P)) = .indInfo cv' caps := ey
          obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj ey
          rw [capsAt_eq]
          show P.memberNames = _
          rw [hPd]
          show ((List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i)).map (·.cvT.name) = _
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun k hk => (numT k (List.mem_range.1 hk)).2.2.2.symm
        · exact nomatch ey
        · exact nomatch ey
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      have hi := List.mem_range.1 hi
      have := NM.L2.push_new (env := G.env) (Q := Q) hnd (hmem _ (mT i hi))
      rw [(numT i hi).2.2.2]
      exact ⟨_, _, this⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.install
