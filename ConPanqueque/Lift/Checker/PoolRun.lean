import ConPanqueque.Lift.Checker.PoolFfi
import ConPanqueque.Lift.Checker.VMain
import ConPanqueque.Lift.Checker.BkMw
import ConPanqueque.NM.Gate
import ConPanqueque.NM.Records

/-!
# a pool of processes

Every process of a pool runs the whole program from the same memory; the outsides agree but for the answers to `claim`.  At a position that is another's a process may store the declaration unchecked.

**`run_one`**: a process whose skipped positions are good (after good ones) ends well only if the declarations that it has passed are good.  **`pool_sound`**: if for each position some accepting process was told that it is its own, before any stop, then the input is sound.
The argument is by the first bad position: its owner has skipped good positions only, so what is proved of its run holds, and it cannot have accepted.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Model ConLeche.SetModel SetTheory
open NM NM.L2

universe w
variable {V : Type w} [SetTheory V] {σ : Type}

/-- **What an accepted input satisfies**: con-leche's parser reads it (its first line is a header, the rest are records), and there is a stream with all its declarations whose records have a model (`IsModel`, con-leche's own statement); the environment of the stream has a model too (`EnvModel`), and no constant of type `False`. -/
def Sound (V : Type w) [SetTheory V] (l : List UInt8) : Prop :=
  ∃ (st : StateD) (Ds : List Declaration), parseLines StateD.init l 0 = some st ∧ (∀ D ∈ st.decls, D ∈ Ds) ∧ (∃ model, IsModel V model (· ∈ constantsOf Ds)) ∧
    Nonempty (EnvModel V (streamEnv Ds)) ∧ ∀ c ∈ (streamEnv Ds).consts, c.toConstantVal.type = .const falseName [] → False

/-- The record checkers' answers are as the model of the pool asks. -/
theorem rels_ok : RelsOk V (RecS cmpC) (Oth2 V) (TyS cmpC) where
  hR := fun _ _ _ _ _ _ _ ⟨slot, hr⟩ _ hI hT _ hag => rec2_run (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok cmpC_ok hr hI hT _ hag
  hQ := fun _ _ _ _ _ _ h => h
  hTy := fun _ _ _ _ _ ⟨slot, hr⟩ _ hI hT _ hag => ty2_run (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok cmpC_ok hr hI hT _ hag

/-- Where a run ends is where it ends. -/
theorem wp_eqn {α : Type} {m : PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m Q X s) : wp m (fun a t => Q a t ∧ m s = .ret a t) X s := by
  unfold wp at h ⊢
  cases e : m s with
  | ret a t => rw [e] at h; exact ⟨⟨h.1, rfl⟩, h.2⟩
  | exn i w t => rw [e] at h; exact h
  | timeout t => trivial
  | final e t => trivial
  | fault => rw [e] at h; exact h

/-- The declaration at a position of the order. -/
noncomputable def ordOf (C : Ctx) (T : Nat → RowD) (m : W → W) (i : Nat) : Declaration := (T ((ld32 C m (311921999872 + nw i <<< (2 : Nat))).getD 0).toNat).D

/-- **What an accepting process has found**: what it has told the outside passed there (`Ann`), and the declarations up to the position `i` are good, where it met the end or was stopped. -/
def Fnd (V : Type w) [SetTheory V] (C : Ctx) (PA PS : W → W → Prop) (T : Nat → RowD) (m : W → W) (n : Nat) (N : W) (ans : W → BitVec 8) (st : StateD) : Prop :=
  Ann C PA PS m 5 n ∧ ∃ i, i ≤ (m 68719478424).toNat ∧ (∀ k, k < i → ans (nw k) ≠ 2) ∧ (i = (m 68719478424).toNat ∨ (m 68719478424 = N ∧ ans (nw i) = 2)) ∧ AllG V (Pfx (ordOf C T m) i) ∧
    (i = (m 68719478424).toNat → ∀ D ∈ st.decls, D ∈ Pfx (ordOf C T m) i)

theorem ordOf_eq {C : Ctx} {T : Nat → RowD} {m : W → W} (i : Nat) : ordOf C T m i = (T (rdO C m i)).D := rfl

/-- The declaration of a record is the one that has been read. -/
theorem Rdy.at {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {f : Nat → Name} {T : Nat → RowD} {nb n : Nat} {Dx : List Declaration} {st : StateD} {s : St σ} (h : Rdy R f T nb n Dx st s) {r : Nat} (h1 : nb ≤ r) (h2 : r < n) :
    ∃ hj : r - nb < st.decls.size, (T r).D = st.decls[r - nb] := by
  have hj : r - nb < st.decls.size := by have := h.num; omega
  exact ⟨hj, by have := h.dcl _ hj; rwa [show nb + (r - nb) = r by omega] at this⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **`run`**, for one process of a pool. -/
theorem run_one (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hS : Start.DomS C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {s t0 : St σ} {l pl : List UInt8} (hm : InMem s.mem l pl) (hf : FfiOk s.ffi)
    {R : Tb3 σ C X} {f : Nat → Name} {T : Nat → RowD} {n : Nat} {Dx : List Declaration} {st : StateD} (hR : Rdy R f T 5 n Dx st t0) (hc : R.cmp = cmpC) (hsame : ∀ a t, Nm.l_prep C s.dec = .ret a t → t.mem = t0.mem)
    {ans : W → BitVec 8} {N : W} (h1 : AnsOk ans N s.ffi claimN) {PA PS : W → W → Prop} (hag : TwoOk PA s.ffi agreeN) (hsp : TwoOk PS s.ffi spawnN)
    (hsk : Ann C PA PS t0.mem 5 n → ∀ i, i < (t0.mem 68719478424).toNat → t0.mem 68719478424 = N → ans (nw i) = 0 → AllG V (Pfx (ordOf C T t0.mem) i) → GoodAt V (Pfx (ordOf C T t0.mem) i) (ordOf C T t0.mem i)) :
    wp (Nm.l_run C) (fun _ _ => Fnd V C PA PS T t0.mem n N ans st) X s := by
  have qP : QuietM (Nm.l_prep C : PM σ W) := F_quiet prog_noVd (by decide) (Nm.F_prep hctx)
  dsimp only [Nm.l_run, Nm.s_run]
  rw [Fd_prep hctx, Fd_rk_run_all hctx]
  refine wp_retS (wp_seqS (wp_call ((wp_eqn (prep_wp (s := s.dec) hctx hA hS (fun _ _ => hE _ _) (fun _ => hE _ _) hm hf)).imp (fun a t ⟨⟨R', _, _, _, _, _, _, _, _, _, _, _, _, z⟩, e⟩ => ?_) fun _ _ _ x => wp_throw x)))
  have et := hsame a t e
  have eo : t.ffi.oracle = s.ffi.oracle := by have := qP s.dec; rw [e] at this; exact this.1
  have r1 : Rdy R f T 5 n Dx st t.dec := hR.ffi (s' := t.dec) et z.iv.dropOk z.iv.kpF
  refine wp_pure (show wp _ _ _ _ from wp_seqS (wp_call ((runall_any (V := V) (Qr := Oth2 V) (pins := []) (s := t.dec) (ans := ans) (N := N) (PA := PA) (PS := PS) (ord := ordOf C T t0.mem) (g := fsI f) (Q := fun _ _ => Fnd V C PA PS T t0.mem n N ans st) (fun q => q) (by rw [hc]; exact rels_ok) (fsI_inv r1.inj) rfl r1.iv r1.nnm r1.rows r1.cnt
    (h1.same eo) (hag.same eo) (hsp.same eo) (fun i w _ hw => ?_) (by rw [show t.dec.mem = t0.mem from et]; exact hsk) (fun r _ e1 g1 s1 kd a1 a2 a3 a4 a5 a6 a7 => oddOk_of (gateOk_of (ibOk (V := V) (pins := []) (R := R))) r (T r) e1 g1 s1 kd a1 a2 a3 a4 a5 a6 a7)
    fun hAn s' i b1 _ b2 b3 b4 b5 => ?_).imp (fun _ t2 q => wp_pure ?_) fun _ _ _ x => wp_throw x)))
  · show (T w.toNat).D = (T ((ld32 C t0.mem _).getD 0).toNat).D
    rw [← et, show ld32 C t.mem _ = some w from hw]; rfl
  · rw [show t.dec.mem = t0.mem from et] at b1 b3 b5 hAn
    refine ⟨hAn, i, b1, b2, b3, b4, fun e D hD => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hD
    have := b5 e (5 + j) (Nat.le_add_right _ _) (by have := hR.num; omega)
    rwa [hR.dcl j hj] at this
  · refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hE _ _)) fun _ => ?_)
    exact wp_pure q
end

/-- **What the outside lets pass at `spawn`** for the process that has `M` positions and tells the flag `F`. -/
def SpwP (M F : W) (m f : W) : Prop := m = M ∧ f = F

/-- **What is asked of the outsides of a pool.**  `K b` is the record in the built-in slot `b`: a process with another one is ended (`agree`).  `M p` and `F p` are what the process `p` announces before its walk (`spawn`): the number of its positions, and 1 if its order is the input's, plus 2 if
it has not read the whole input (a process that announces something else is ended).  Those that have read all of the input (`F p < 2`) agree with one another in everything but the answers to `claim`, and so in the announcement (`M0`, `F0`).  The others count only if `F p` is 3 and the
order of the first ones is the input's too. -/
structure PoolOk {ι : Type} (φ : ι → HolFfiState σ) (ans : ι → W → BitVec 8) (K : W → W) (M F : ι → W) (M0 F0 : W) : Prop where
  ok : ∀ p, FfiOk (φ p)
  ans : ∀ p, AnsOk (ans p) (M p) (φ p) claimN
  agr : ∀ p, TwoOk (fun b r => r = K b) (φ p) agreeN
  spw : ∀ p, TwoOk (SpwP (M p) (F p)) (φ p) spawnN
  full : ∀ p, F p = 0 ∨ F p = 1 → M p = M0 ∧ F p = F0
  same : ∀ p q, (F p = 0 ∨ F p = 1) → (F q = 0 ∨ F q = 1) → RelOF (φ p) (φ q)
  part : ∀ p, ¬ (F p = 0 ∨ F p = 1) → F p = 3 ∧ F0 = 1

/-- **What is asked of an accepting pool**: some process that has read the whole input has accepted, and of each position some accepting process was told that it is its own, before any stop. -/
structure PoolAcc {ι : Type} (ans : ι → W → BitVec 8) (M F : ι → W) (M0 : W) (A : ι → Prop) : Prop where
  one : ∃ p, A p ∧ (F p = 0 ∨ F p = 1)
  own : ∀ i, i < M0.toNat → ∃ p, A p ∧ i < (M p).toNat ∧ ans p (nw i) ≠ 0 ∧ ∀ j, j ≤ i → ans p (nw j) ≠ 2

/-- **That the program has accepted**, with the outside `φ` and any time: whatever is proved of its accepting is true. -/
def Acptd (C : Ctx) (m : W → W) (φ : HolFfiState σ) : Prop := ∀ P : Prop, (∀ k, vwp φ P (Nm.l_main C) (fun _ s' => Vd φ P s'.ffi) (⟨m, k, φ⟩ : St σ)) → P

theorem pfx_get {ord : Nat → Declaration} {i j : Nat} (h : j < i) : (Pfx ord i)[j]? = some (ord j) ∧ (Pfx ord i).take j = Pfx ord j := by
  unfold Pfx
  constructor
  · rw [List.getElem?_map, List.getElem?_range h]; rfl
  · rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt h)]

theorem pfx_congr {ord ord' : Nat → Declaration} {i : Nat} (h : ∀ j, j < i → ord j = ord' j) : Pfx ord i = Pfx ord' i := List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

/-- The announcement tells whether the input was read to its end. -/
theorem ann_flag {x v F : W} (h : v = 0 ∨ v = 1) (e : (if x = 0 then v else v + 2) = F) : (x = 0 → F = 0 ∨ F = 1) ∧ (x ≠ 0 → F = 2 ∨ F = 3) ∧ (F = 1 ∨ F = 3 → v = 1) := by
  by_cases c : x = 0
  · rw [ite_eq_left c] at e; subst e
    refine ⟨fun _ => h, fun q => absurd c q, fun q => ?_⟩
    rcases h with rfl | rfl
    · exact absurd q (by decide)
    · rfl
  · rw [ite_eq_right c] at e; subst e
    refine ⟨fun q => absurd q c, fun _ => ?_, fun q => ?_⟩
    · rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rcases h with rfl | rfl
      · exact absurd q (by decide)
      · rfl

set_option maxHeartbeats 1000000 in
/-- **A pool that accepts has read a sound input.** -/
theorem pool_sound {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hS : Start.DomS C) {m : W → W} {l pl : List UInt8} (hm : InMem m l pl) {ι : Type} {φ : ι → HolFfiState σ} {ans : ι → W → BitVec 8} {K : W → W} {M F : ι → W} {M0 F0 : W} (hP : PoolOk φ ans K M F M0 F0)
    {A : ι → Prop} (hN : PoolAcc ans M F M0 A) (hac : ∀ p, A p → Acptd C m (φ p)) : Sound V l := by
  let X : MlS → W → St σ → Prop := fun i _ _ => i = nm [69, 114, 114]
  -- in an accepting process the preparation ends
  have prep : ∀ p, A p → ∃ k a t, (Nm.l_prep C : PM σ W) ⟨m, k, φ p⟩ = .ret a t := fun p hp => by
    refine Classical.byContradiction fun hn => ?_
    refine hac p hp False fun k => main_of hctx hA (s := ⟨m, k, φ p⟩) ?_
    dsimp only [Nm.l_run, Nm.s_run]
    rw [Fd_prep hctx]
    exact wp_retS (wp_seqS (wp_call ((wp_eqn (prep_wp (X := X) (s := (⟨m, k, φ p⟩ : St σ).dec.dec) hctx hA hS (fun _ _ => rfl) (fun _ => rfl) hm (hP.ok p))).imp (fun a t ⟨_, e⟩ => absurd ⟨_, a, t, e⟩ hn) fun _ _ _ x => wp_throw x)))
  have prd : ∀ p k a t, (Nm.l_prep C : PM σ W) ⟨m, k, φ p⟩ = .ret a t → Prd (C := C) (X := X) l t := fun p k a t e => by
    have := wp_eqn (prep_wp (X := X) (s := ⟨m, k, φ p⟩) hctx hA hS (fun _ _ => rfl) (fun _ => rfl) hm (hP.ok p))
    unfold wp at this
    rw [e] at this
    exact this.1.1
  have hs := Fd_same (σ := σ) (C := C) (f := nm [112, 114, 101, 112]) (by decide) []
  rw [Fd_prep hctx] at hs
  -- a process that accepts, from what one end of its preparation is
  have fnd : ∀ p, A p → ∀ {q k1 a1 t0}, (Nm.l_prep C : PM σ W) ⟨m, k1, φ q⟩ = .ret a1 t0 → RelOF (φ q) (φ p) → ∀ {R : Tb3 σ C X} {f T n Dx st}, Rdy R f T 5 n Dx st t0 → R.cmp = cmpC →
      (Ann C (fun b r => r = K b) (SpwP (M p) (F p)) t0.mem 5 n → ∀ i, i < (t0.mem 68719478424).toNat → t0.mem 68719478424 = M p → ans p (nw i) = 0 → AllG V (Pfx (ordOf C T t0.mem) i) → GoodAt V (Pfx (ordOf C T t0.mem) i) (ordOf C T t0.mem i)) →
      Fnd V C (fun b r => r = K b) (SpwP (M p) (F p)) T t0.mem n (M p) (ans p) st := fun p hp {q k1 a1 t0} e0 hq {R f T n Dx st} hR hc hsk => by
    refine hac p hp _ fun k => main_of hctx hA (s := ⟨m, k, φ p⟩) ?_
    refine run_one (X := X) (s := (⟨m, k, φ p⟩ : St σ).dec) hctx hA hS (fun _ _ => rfl) hm (hP.ok p) hR hc (fun a t e => ?_) (hP.ans p) (hP.agr p) (hP.spw p) hsk
    exact (hs.ret (s := ⟨m, k1, φ q⟩) (s' := (⟨m, k, φ p⟩ : St σ).dec.dec) rfl hq e0 e).2.1
  -- one that has read the whole input
  obtain ⟨p1, hp1, f1⟩ := hN.one
  obtain ⟨k1, a1, t0, e0⟩ := prep p1 hp1
  obtain ⟨R, f, T, n, Dx, st, l1, c1, c0, hhd, hpa, hl1, hc, hR⟩ := prd _ _ _ _ e0
  obtain ⟨M1, F1⟩ := hP.full p1 f1
  -- what it has announced; that is known of it even if its positions are bad: it has passed the call
  have ann0 : Ann C (fun b r => r = K b) (SpwP M0 F0) t0.mem 5 n := by
    refine Classical.byContradiction fun hn => ?_
    have := (fnd p1 hp1 e0 ⟨rfl, fun _ _ _ _ _ => rfl⟩ hR hc fun h => absurd (by rw [M1, F1] at h; exact h) hn).1
    rw [M1, F1] at this; exact hn this
  obtain ⟨hK0, v0, hv0, hM0, hF0⟩ := ann0
  have hF0 : (if t0.mem 68719484776 = 0 then v0 else v0 + 2) = F0 := hF0
  have fl0 := ann_flag (hv0.imp id (·.1)) hF0
  have z0 : t0.mem 68719484776 = 0 := Classical.byContradiction fun c => by
    have h := fl0.2.1 c
    rw [← F1] at h
    rcases f1 with e | e <;> rw [e] at h <;> exact absurd h (by decide)
  obtain rfl := hl1 z0
  have hpa : parseLines StateD.init (bodyL l) 1 = some st := by rw [← hpa]; unfold parseLines; rfl
  obtain ⟨ord, eO⟩ : ∃ ord, ord = ordOf C T t0.mem := ⟨_, rfl⟩
  have srt0 : F0 = 1 → SrtO (rdO C t0.mem) 5 n M0.toNat := fun h => by
    have := fl0.2.2 (.inl h)
    rcases hv0 with q | q
    · rw [q] at this; exact absurd this (by decide)
    · rw [← hM0]; exact q.2
  -- **what an accepting process knows of the common order**, if the positions that it leaves to others are good
  have key : ∀ p, A p → (∀ i, i < (M p).toNat → i < M0.toNat → ans p (nw i) = 0 → AllG V (Pfx ord i) → GoodAt V (Pfx ord i) (ord i)) →
      (M p).toNat ≤ M0.toNat ∧ ∃ e, e ≤ (M p).toNat ∧ (e = (M p).toNat ∨ ans p (nw e) = 2) ∧ AllG V (Pfx ord e) ∧ ((F p = 0 ∨ F p = 1) → e = (M p).toNat → ∀ D ∈ st.decls, D ∈ Pfx ord e) := fun p hp hsk => by
    by_cases fp : F p = 0 ∨ F p = 1
    · -- it has the same order
      obtain ⟨M2, F2⟩ := hP.full p fp
      obtain ⟨-, e, e1, e2, e3, e4, e5⟩ := fnd p hp e0 (hP.same p1 p f1 fp) hR hc fun _ i i1 _ i3 i4 => by
        rw [hM0] at i1; rw [← eO] at i4 ⊢; exact hsk i (by rw [M2]; exact i1) i1 i3 i4
      rw [hM0] at e1 e3 e5; rw [← eO] at e4 e5
      exact ⟨by rw [M2]; exact Nat.le_refl _, e, by rw [M2]; exact e1, e3.imp (fun x => by rw [M2]; exact x) (·.2), e4, fun _ x => e5 (by rw [M2] at x; exact x)⟩
    · -- it has read a part: its order is the beginning of the common one
      obtain ⟨F2, F3⟩ := hP.part p fp
      obtain ⟨k2, a2, t2, e2⟩ := prep p hp
      obtain ⟨R2, f2, T2, n2, Dx2, st2, l2, c2, -, -, hpb, -, hc2, hR2⟩ := prd _ _ _ _ e2
      have dp := decls_pre (hpb.trans hpa)
      have hn2 := hR2.num; have hn := hR.num
      have pre : Ann C (fun b r => r = K b) (SpwP (M p) (F p)) t2.mem 5 n2 → (M p).toNat ≤ M0.toNat ∧ ∀ i, i < (M p).toNat → ordOf C T2 t2.mem i = ord i := fun ⟨hK2, v, hv, hM2, hF2⟩ => by
        have hF2 : (if t2.mem 68719484776 = 0 then v else v + 2) = F p := hF2
        have fl := (ann_flag (hv.imp id (·.1)) hF2).2.2 (.inr F2)
        have hv : SrtO (rdO C t2.mem) 5 n2 (M p).toNat := by
          rcases hv with q | q
          · rw [q] at fl; exact absurd fl (by decide)
          · rw [← hM2]; exact q.2
        have s0 := srt0 F3
        have cp := hR.rows.cap; have cp2 := hR2.rows.cap
        have pr := hv.pre s0 (by omega) (by omega) fun b hb => by
          have x := (hK2 b hb).trans (hK0 b hb).symm
          have b1 := hv.bd b hb; have b2 := s0.bd b hb
          exact Txt.nw_inj (by omega) (by omega) x
        refine ⟨pr.1, fun i hi => ?_⟩
        obtain ⟨r1, r2⟩ := hv.lt hi
        obtain ⟨j1, d1⟩ := hR2.at r1 r2
        obtain ⟨j2, d2⟩ := hR.at (r := rdO C t2.mem i) r1 (by omega)
        rw [eO, ordOf_eq, ordOf_eq, ← pr.2 i hi, d1, d2]
        exact (dp.2 _ j1 j2).symm
      obtain ⟨hAn, e, e1, e3, e4, e5, -⟩ := fnd p hp e2 ⟨rfl, fun _ _ _ _ _ => rfl⟩ hR2 hc2 fun hAn i i1 i2 i3 i4 => by
        obtain ⟨q1, q2⟩ := pre hAn
        rw [i2] at i1
        have q3 := pfx_congr fun j (hj : j < i) => q2 j (by omega)
        rw [q3] at i4 ⊢; rw [q2 i i1]
        exact hsk i i1 (by omega) i3 i4
      have hM2 : t2.mem 68719478424 = M p := hAn.spw.elim fun _ h => h.2.1
      obtain ⟨q1, q2⟩ := pre hAn
      rw [hM2] at e1 e4
      exact ⟨q1, e, e1, e4.imp id (·.2), by rw [← pfx_congr fun j (hj : j < e) => q2 j (by omega)]; exact e5, fun x => absurd x fp⟩
  -- every position is good: the first bad one has an owner
  have good : ∀ i, i ≤ M0.toNat → AllG V (Pfx ord i) := by
    intro i
    induction i with
    | zero => exact fun _ i d e => nomatch e
    | succ i ih =>
      intro hi
      have hG := ih (by omega)
      rw [Pfx.succ]
      refine hG.snoc (Classical.byContradiction fun bad => ?_)
      obtain ⟨p, hp, o0, o1, o2⟩ := hN.own i (by omega)
      obtain ⟨-, e, e1, e3, e4, -⟩ := key p hp fun j _ _ j2 j3 => by
        rcases Nat.lt_trichotomy j i with c | c | c
        · have := pfx_get (ord := ord) c
          have h := hG j _ this.1; rwa [this.2] at h
        · subst c; exact absurd j2 o1
        · have := pfx_get (ord := ord) c
          have h := j3 i _ this.1; rw [this.2] at h; exact absurd h bad
      have lt : i < e := Classical.byContradiction fun c => by
        rcases e3 with e3 | e3
        · omega
        · exact o2 e (by omega) e3
      have := pfx_get (ord := ord) lt
      have h := e4 i _ this.1; rw [this.2] at h; exact bad h
  have all := good _ (Nat.le_refl _)
  have sk : ∀ p, ∀ i, i < (M p).toNat → i < M0.toNat → ans p (nw i) = 0 → AllG V (Pfx ord i) → GoodAt V (Pfx ord i) (ord i) := fun p i _ hi _ _ => by
    have := pfx_get (ord := ord) hi
    have h := all i _ this.1; rwa [this.2] at h
  -- every declaration has a position
  refine ⟨st, _, (parse_hd hhd _).trans hpa, ?_, good_isModel all, all_good all⟩
  by_cases hF : F0 = 1
  · -- the order is the input's: it has them all
    have s0 := srt0 hF
    intro D hD
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hD
    have hn := hR.num
    obtain ⟨i, i1, i2⟩ := s0.all (r := 5 + j) (by omega) (by omega)
    refine List.mem_map.2 ⟨i, List.mem_range.2 i1, ?_⟩
    rw [eO, ordOf_eq, i2]; exact hR.dcl j hj
  · -- all processes have read the whole input, and one has walked to the end
    have ful : ∀ p, F p = 0 ∨ F p = 1 := fun p => Classical.byContradiction fun c => hF (hP.part p c).2
    obtain ⟨p, hp, o2⟩ : ∃ p, A p ∧ ∀ j, j < M0.toNat → ans p (nw j) ≠ 2 := by
      by_cases z : M0.toNat = 0
      · exact ⟨p1, hp1, fun j hj => by omega⟩
      · obtain ⟨p, hp, -, -, o2⟩ := hN.own (M0.toNat - 1) (by omega); exact ⟨p, hp, fun j hj => o2 j (by omega)⟩
    obtain ⟨-, e, e1, e3, -, e5⟩ := key p hp (sk p)
    have M2 := (hP.full p (ful p)).1
    rw [M2] at e1 e3 e5
    have e3 : e = M0.toNat := by
      rcases e3 with e3 | e3
      · exact e3
      · exact Classical.byContradiction fun c => o2 e (by omega) e3
    subst e3; exact e5 (ful p) rfl
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.run_one
#print axioms ConPanqueque.Lift.Front.pool_sound
