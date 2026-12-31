import ConPanqueque.Lift.Checker.BkMs

/-!
# a block against the pinned blocks, by its names

**`Kx.basisNames`**: `pk_basis_names` ends normally only if the block is one of the pinned blocks (its names are theirs, and `pinListOk`), or none of its names is reserved.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN QP2)
open NM.Blk
open ConPanqueque.Lift.Txt (wp_for)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The block in packed rows. -/
def ScZ (q : W) : Prop := 302795194368 ≤ q.toNat ∧ q.toNat < 303063629824

/-- `pn_reserved`, for every name. -/
theorem reservedN {G : Gx σ C X} {s : St σ} {A : Atoms} {c : Nat} (h : CellK C s.mem A c) (hN : NamC C s.mem A G.nnm) (hc : c < G.nnm) :
    wp (Nm.l_pn_reserved C (nw c)) (fun w s' => s' = s ∧ (w = 0 → reservedBasisNames.contains (A.name c) = false)) X s := by
  obtain ⟨pw, hw, hs⟩ := hN.watch c hc
  by_cases c0 : pw >>> (48 : Nat) = 0
  · dsimp only [Nm.l_pn_reserved, Nm.s_pn_reserved]
    refine wp_ev hw (wp_ite (fun _ => wp_pure ⟨rfl, fun _ => ?_⟩) fun q => absurd c0 q)
    have := (hs c0).1
    simp only [NM.L2.special, Bool.or_eq_false_iff] at this
    grind
  · exact reserved_nm G.hA h hw c0

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The block is packed.** -/
theorem Kx.pack (x : Kx V G g0 s) {ts cs rs : List ConstantInfo} {N : Nat} (hs : SrcBlk C x.Q.fs.atoms.name G.nnm s.mem x.Q.fs.atoms x.Q.B ts cs rs N) :
    wp (Nm.l_pb_pack C 302795194368) (fun r s' => r = 0 ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k ScZ y) ∧ y.top = x.top ∧ y.PbK 302795194368 (ts ++ cs ++ rs)) X s := by
  refine pb_pack_wp (base := 302795194368) x.Q.inv rfl hs (by omega) (by omega) (by omega) fun s' P' fs' g1 g2 => ⟨rfl, ?_⟩
  obtain ⟨a, rfl, a2⟩ := g1.ats
  let Q' : Bst G x.g s' := ⟨x.Q.slot, x.Q.B, P', x.Q.Lp, x.Q.Rl, x.Q.nn, x.Q.ty, x.Q.b, x.Q.I, { x.Q.fs with atoms := a }, x.Q.l, x.Q.c, g1.inv⟩
  have hv : ∀ q, BvW q → ¬ ScZ q → s'.mem q = s.mem q := fun q h h' => g1.out q (fun c => by have := llNum c; unfold BvW at h; omega) (by unfold ScZ at h'; omega)
  have q1 : x.Q.Le VolA Q' := by
    refine ⟨g1.sf, a2.ext.name, g1.nms, g1.den (by omega), fun j hj => ⟨Nat.lt_of_lt_of_le hj a2.ext.nl, a2.ext.lvl j hj⟩, fun q q1 q2 q3 => g1.out q (fun c => q1 (.inr (.inl (.inl (show LvA q from .inr (.inl c.ls)))))) fun c => q2 (.inl (by unfold BvW; omega)), Nat.le_refl _, fun _ _ => rfl, fun n hn => ?_,
      fun j hj => ⟨Nat.lt_of_lt_of_le hj a2.ext.nls, a2.ext.lvls j hj⟩, fun j hj => ⟨Nat.lt_of_lt_of_le hj a2.ext.nin, a2.ext.inst j hj⟩⟩
    exact NM.L2.absN_ext x.Q.inv.wf.nodes a2.ext (fun _ _ h => h) n _ (Array.getElem?_eq_getElem (by rw [x.Q.inv.sz]; exact hn))
  refine ⟨⟨x.g, x.sg, x.P, Q', x.top, x.qp, fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => ?_, (hv _ (by unfold BvW; decide) (by unfold ScZ; decide)).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move q1.den fun a ha => hv a ha.bv (by unfold SeA at ha; unfold ScZ; omega)⟩,
    fun k => ⟨q1, fun _ p => p, Nat.le_refl _, fun q h _ => hv q (.arn h) (by unfold Arn at h; unfold ScZ; omega), fun q h h' => hv q h.bk h', fun _ => rfl⟩, rfl, by unfold Kx.PbK; show PbAt C P'.nm a.name _ _ _ _ _; rw [a2.ext.name]; exact g2⟩
  have := mOwn ht ha
  exact hv a (by unfold BvW; omega) (by unfold ScZ; omega)

/-- **What the names of an accepted block say**: it is a pinned block, or it takes no reserved name. -/
def BkNm (block : List ConstantInfo) : Prop := (∃ kind, basisNameHit block = some kind ∧ pinListOk block kind.decls = true) ∨ ∀ c ∈ block, reservedBasisNames.contains c.name = false

theorem hit_all : ∀ k, ∀ hk : k < kinds.length, ([BasisKind.eqK, .natK, .emptyK, .falseK].find? fun k' => k'.decls.map (·.name) == kinds[k].decls.map (·.name)) = some kinds[k] := by decide +kernel

theorem hit_of {k : Nat} (hk : k < kinds.length) {block : List ConstantInfo} (h : kinds[k].decls.map (·.name) = block.map (·.name)) : basisNameHit block = some kinds[k] := by
  unfold basisNameHit
  rw [← h]
  exact hit_all k hk

theorem kinds48 : ∀ k, ∀ h : k < kinds.length, ∀ i, ∀ h' : i < kinds[k].decls.length, (kinds[k].decls[i]'h').toConstantVal.levelParams.length ≤ 48 := by decide +kernel

theorem kindsN : ∀ k, ∀ h : k < kinds.length, kinds[k].decls.length ≤ 98304 := by decide +kernel

theorem Kx.cellK (x : Kx V G g0 s) (hw : x.Wc) (c : Nat) (hc : c < G.nnm) : CellK C s.mem x.Q.fs.atoms c := fun a n h => by
  obtain ⟨i, i1, i2, i3⟩ := hw a n h
  have bd := x.Q.inv.nam.bd
  refine ⟨nw i, i2, ?_⟩
  constructor
  · intro e; rw [nw_inj (by omega) (by omega) e]; exact i3
  · intro e; rw [x.Q.inv.inj.name _ _ (e.trans i3.symm)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`pk_basis_names`.** -/
theorem Kx.basisNames (x : Kx V G g0 s) (hw : x.Wc) (h4 : s.mem 68719478856 = nw 4) (hp : ∀ j (h : j < kinds.length), x.PbK (pbP j) kinds[j].decls) {ts cs rs : List ConstantInfo} {N : Nat} (hs : SrcBlk C x.Q.fs.atoms.name G.nnm s.mem x.Q.fs.atoms x.Q.B ts cs rs N)
    {ns : List Name} (hn : NmE C s.mem x.Q.fs.atoms.name G.nnm ns) (hns : ns = (ts ++ cs ++ rs).map (·.name)) :
    wp (Nm.l_pk_basis_names C nmsP (nw ns.length)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top ScZ y ∧ BkNm (ts ++ cs ++ rs)) X s := by
  have hl : ns.length ≤ 98304 := by have := hs.ntl; have := hs.ncl; have := hs.nrl; rw [hns, List.length_map, List.length_append, List.length_append]; omega
  have k4 : kinds.length = 4 := rfl
  have bd := x.Q.inv.nam.bd
  have pB : ∀ k, k < 4 → PbB (pbP k) := fun k h => ⟨by unfold pbP; omega, by unfold pbP; omega, by unfold pbP; omega⟩
  have eb : ∀ k, k < 4 → (300647710720 : W) + 1073741824 + nw k <<< (28 : Nat) = nw (pbP k) := fun k h => by
    rw [nw_shl, show (300647710720 : W) + 1073741824 = nw 301721452544 from rfl, Stores.nw_add]; congr 1; unfold pbP; omega
  have ea : ∀ (b i : Nat), nw b + 64 + nw i <<< (6 : Nat) = nw (b + 64 + 64 * i) := fun b i => by
    rw [nw_shl, show nw b + 64 = nw (b + 64) from Stores.nw_add _ _, Stores.nw_add]; congr 1; omega
  dsimp only [Nm.l_pk_basis_names, Nm.s_pk_basis_names]
  refine wp_ev (a := nw 4) (by rw [← h4]; exact glb G.hA _ _ (by decide) (by decide) (by decide)) (wp_retS (wp_seqI (fun vs s1 => vs = [nw 4, nw 4, nmsP, nw ns.length] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi)
    (wp_for (fun k vs s1 => vs = [nw 4, nw k, nmsP, nw ns.length] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) 4 (by omega) ?_ ?_ ?_ ⟨rfl, rfl, rfl⟩) ?_))
  · rintro k vs s1 ⟨rfl, -⟩; rfl
  · rintro k vs s1 hk ⟨rfl, m1, f1⟩
    have hk' : k < kinds.length := hk
    have P := hp k hk'
    have B1 := pB k hk
    have b1 := B1.lo; have b2 := B1.hi; have b3 := B1.b8
    have w1 : (300647710720 : W) + 1073741824 + [nw 4, nw k, nmsP, nw ns.length].getD 1 0 <<< (28 : Nat) = nw (pbP k) := eb k hk
    have n1 := P.nle
    rw [w1]
    refine wp_ev (a := nw kinds[k].decls.length) (by show ld64 C s1.mem _ = _; rw [m1]; exact (glb G.hA _ _ (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega)).trans (congrArg some P.n)) (wp_popS ?_)
    refine wp_seqI (fun vs s2 => vs = [nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) (wp_ite (fun e => wp_popS ?_) fun _ => wp_pure ⟨rfl, m1, f1⟩) ?_
    rotate_left
    · rintro _ s2 ⟨rfl, m2, f2⟩
      exact show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show [_, nw k + 1, _, _] = _; rw [nwPl1], m2, f2⟩
    have L : kinds[k].decls.length = ns.length := nw_inj (by omega) (by omega) e
    refine wp_seqI (fun vs s2 => ∃ a b : W, vs = [a, b, nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ (a = 0 ∨ kinds[k].decls.map (·.name) = ns)) ?_ ?_
    · refine wp_for (fun i vs s2 => vs = [1, nw i, nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∀ j (h : j < ns.length) (h' : j < kinds[k].decls.length), j < i → kinds[k].decls[j].name = ns[j]) ns.length (by omega) ?_ ?_ ?_ ⟨rfl, m1, f1, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · rintro i vs s2 ⟨rfl, -⟩; rfl
      · rintro i vs s2 hi ⟨rfl, m2, f2, hN⟩
        have hi' : i < kinds[k].decls.length := by omega
        obtain ⟨c, c1, c2, c3⟩ := ((P.row i hi').cv).1.name
        obtain ⟨d, d1, d2, d3⟩ := hn i hi
        refine wp_ev (a := nw c) (by show ld32 C s2.mem (nw (pbP k) + 64 + nw i <<< (6 : Nat) + 4) = _; rw [ea, m2, show nw (pbP k + 64 + 64 * i) + 4 = nw (pbP k + 64 + 64 * i + 4) from Stores.nw_add _ _]; exact c3) (wp_ev (a := nw d) (by show ld32 C s2.mem (ad4 nmsP i) = _; rw [m2]; exact d2) ?_)
        refine wp_seqI (fun vs s3 => vs = [1, nw i, nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ s3.mem = s.mem ∧ s3.ffi = s.ffi ∧ c = d) (wp_ite (fun _ => ?_) fun e2 => ?_) ?_
        · exact show wp (PM.pure (SR.brk _)) _ X _ from wp_pure (X := X) ⟨0, nw i, rfl, m2, f2, .inl rfl⟩
        · exact wp_pure (X := X) ⟨rfl, m2, f2, nw_inj (by omega) (by omega) (Classical.byContradiction e2)⟩
        · rintro _ s3 ⟨rfl, m3, f3, rfl⟩
          refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show [_, nw i + 1, _, _, _, _, _] = _; rw [nwPl1], m3, f3, fun j h h' hj => ?_⟩
          by_cases c0 : j = i
          · subst c0; exact c2.symm.trans d3
          · exact hN j h h' (by omega)
      · rintro vs s2 ⟨rfl, m2, f2, hN⟩
        exact ⟨_, _, rfl, m2, f2, .inr (List.ext_getElem (by rw [List.length_map]; exact L) fun j h1 h2 => by rw [List.getElem_map]; exact hN j h2 (by omega) h2)⟩
    rintro _ s2 ⟨a, b, rfl, m2, f2, hE⟩
    refine wp_ite (fun _ => wp_pure (X := X) ⟨rfl, m2, f2⟩) fun a0 => ?_
    have E : kinds[k].decls.map (·.name) = ns := hE.resolve_left a0
    let y := x.still m2 f2
    have y1 : ∀ k, x.Le k NoW y := fun k => x.le_still m2 f2
    have y2 : y.top = x.top := rfl
    have src : SrcBlk C x.Q.fs.atoms.name G.nnm s2.mem x.Q.fs.atoms x.Q.B ts cs rs N := by rw [m2]; exact hs
    refine wp_seqI (fun vs s3 => vs = [a, b, nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ ∃ z : Kx V G g0 s3, (∀ k, x.Le k ScZ z) ∧ z.top = x.top ∧ z.PbK 302795194368 (ts ++ cs ++ rs)) ?_ ?_
    · refine wp_call ((y.dec.pack src).imp (fun r s3 ⟨_, z, z1, z2, z3⟩ => wp_pure (X := X) ⟨rfl, z, fun k => (y1 k).no.trans (y.le_dec.trans (z1 k) (Nat.le_refl _)) (Nat.le_refl _), z2.trans y2, z3⟩) fun _ _ _ q => wp_throw q)
    rintro _ s3 ⟨rfl, z, z1, z2, z3⟩
    refine wp_ev (a := nw (ts ++ cs ++ rs).length) ((glb G.hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some z3.n)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun _ => ?_)
    have L2 : (ts ++ cs ++ rs).length = ns.length := by rw [hns, List.length_map]
    have Pz : z.PbK (pbP k) kinds[k].decls := by
      have := PbAt.keep (m' := s3.mem) (D' := z.D) (nl' := z.Q.S.nm) P (by omega) (by omega) (fun p ps => (z1 0).q.nml p ps) (fun w e => (z1 0).den) fun q q1 q2 => ?_
      · unfold Kx.PbK; rw [(z1 0).q.name]; exact this
      · have h4 : q.toNat < 302795194368 := by unfold pbP at q2; omega
        have h3 : PbZ q := ⟨by unfold pbP at q1; omega, by omega⟩
        refine (z1 0).q.mem q (fun q1 => ?_) (h3.vol h4) (by unfold PbZ at h3; unfold AreaG; omega)
        unfold QuW at q1; unfold PbZ at h3
        rcases q1 with q1 | q1 | q1 | q1 | q1
        · have q1 := q1.1; unfold NW at q1; omega
        · have := q1.num'; omega
        · omega
        · omega
        · omega
    have B0 : PbB 302795194368 := ⟨by decide, by decide, by decide⟩
    have LL : (ts ++ cs ++ rs).length = kinds[k].decls.length := by omega
    refine wp_seqI (fun vs s4 => vs = [a, nw ns.length, nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ ∃ u : Kx V G g0 s4, z.Le z.top NoW u ∧ ∀ j (h : j < (ts ++ cs ++ rs).length) (h' : j < kinds[k].decls.length), pinCopyOk (ts ++ cs ++ rs)[j] kinds[k].decls[j] = true) ?_ ?_
    · refine wp_for (fun i vs s4 => vs = [a, nw i, nw (pbP k), nw 4, nw k, nmsP, nw ns.length] ∧ ∃ u : Kx V G g0 s4, z.Le z.top NoW u ∧ ∀ j (h : j < (ts ++ cs ++ rs).length) (h' : j < kinds[k].decls.length), j < i → pinCopyOk (ts ++ cs ++ rs)[j] kinds[k].decls[j] = true) ns.length (by omega) ?_ ?_ ?_ ⟨rfl, z, .refl _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · rintro i vs s4 ⟨rfl, -⟩; rfl
      · rintro i vs s4 hi ⟨rfl, u, u1, hN⟩
        have zu : z.Le z.top NoW u.dec := u1.trans u.le_dec u1.top
        have key := u.dec.dec.pinCopy B0 B1 ((zu.trans u.dec.le_dec zu.top).pbk z3 B0) ((zu.trans u.dec.le_dec zu.top).pbk Pz B1) (i := i) (by omega) (by omega) (kinds48 k hk' i (by omega))
        rw [← ea, ← ea] at key
        refine wp_call (key.imp (fun w s5 ⟨v, v1, hv⟩ => ?_) fun _ _ _ q => wp_throw q)
        refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
        refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show [_, nw i + 1, _, _, _, _, _] = _; rw [nwPl1], v, u1.trans (u.le_dec.trans (u.dec.le_dec.trans v1 (Nat.le_refl _)) (Nat.le_refl _)) u1.top, fun j h h' hj => ?_⟩
        by_cases c0 : j = i
        · subst c0; exact hv w0
        · exact hN j h h' (by omega)
      · rintro vs s4 ⟨rfl, u, u1, hN⟩
        exact ⟨rfl, u, u1, fun j h h' => hN j h h' (by omega)⟩
    · rintro _ s4 ⟨rfl, u, u1, hN⟩
      refine wp_call ((u.dec.links B0 B1 ((u1.trans u.le_dec u1.top).pbk z3 B0) ((u1.trans u.le_dec u1.top).pbk Pz B1) LL hN (kinds48 k hk')).imp (fun w s5 ⟨v, v1, hv⟩ => ?_) fun _ _ _ q => wp_throw q)
      refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
      refine show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨v, (z1 _).trans ((u1.trans (u.le_dec.trans v1 (Nat.le_refl _)) u1.top).no) (Nat.le_of_eq z2.symm), .inl ⟨kinds[k], hit_of hk' (by rw [E, hns]), ?_⟩⟩
      unfold pinListOk
      rw [listBeq_of LL hN, hv w0]; rfl
  · rintro vs s1 ⟨rfl, m1, f1⟩
    exact ⟨rfl, m1, f1⟩
  · rintro _ s1 ⟨rfl, m1, f1⟩
    refine wp_seqI (fun vs s2 => s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∀ j (h : j < ns.length), reservedBasisNames.contains ns[j] = false) (wp_popS (wp_for (fun i vs s2 => vs = [nw i, nw 4, nw 4, nmsP, nw ns.length] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∀ j (h : j < ns.length), j < i → reservedBasisNames.contains ns[j] = false) ns.length (by omega) ?_ ?_ ?_ ⟨rfl, m1, f1, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩)) ?_
    · rintro i vs s2 ⟨rfl, -⟩; rfl
    · rintro i vs s2 hi ⟨rfl, m2, f2, hN⟩
      obtain ⟨d, d1, d2, d3⟩ := hn i hi
      have hc : CellK C s2.dec.dec.mem x.Q.fs.atoms d := by show CellK C s2.mem _ _; rw [m2]; exact x.cellK hw d d1
      have hN' : NamC C s2.dec.dec.mem x.Q.fs.atoms G.nnm := by show NamC C s2.mem _ _; rw [m2]; exact x.Q.inv.nam
      refine wp_ev (a := nw d) (by show ld32 C s2.mem (ad4 nmsP i) = _; rw [m2]; exact d2) (wp_call ((reservedN hc hN' d1).imp (fun w s3 ⟨e, hr⟩ => ?_) fun _ _ _ q => wp_throw q))
      subst e
      refine wp_ite (fun e => ?_) fun _ => wp_throw (G.hE _ _)
      refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show [nw i + 1, _, _, _, _] = _; rw [nwPl1], m2, f2, fun j h hj => ?_⟩
      by_cases c0 : j = i
      · subst c0; rw [← d3]; exact hr e
      · exact hN j h (by omega)
    · rintro vs s2 ⟨rfl, m2, f2, hN⟩
      exact ⟨m2, f2, fun j h => hN j h h⟩
    · rintro vs s2 ⟨m2, f2, hN⟩
      refine show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨x.still m2 f2, x.le_still m2 f2, .inr fun c hc => ?_⟩
      have : c.name ∈ ns := by rw [hns]; exact List.mem_map_of_mem hc
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem this
      rw [← e]; exact hN j hj
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.pack
#print axioms ConPanqueque.Lift.Front.reservedN
#print axioms ConPanqueque.Lift.Front.Kx.basisNames
