import ConPanqueque.Lift.Checker.Rk3Rec
import ConPanqueque.Lift.Checker.Rk3Ord
import ConPanqueque.Lift.Checker.Fst0

/-!
# from the first reading to the last phase

`rkTl` is the end of `rk_main`: a test of the names' number, the rest of the input and the map of the expression lines are given back, the records are ordered, and the last phase runs.  **`RdI.tail`**: when the first reading ends with con-leche's state, the end of `rk_main` returns only when every declaration of the input is in a run of the checker.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Rec2 Ty2 Snap Atoms NEnt absN)

universe w
variable {σ : Type}

/-- **The pins at the start**, but for their types. -/
structure Pn0 (C : Ctx) (m0 : W → W) (f : Nat → Name) (n0 : Nat) (nl : Nat → List Name → Prop) : Prop where
  cell : ∀ a n, (a, n) ∈ pinCells → ∃ i, i < n0 ∧ ld64 C m0 a = some (nw i) ∧ f i = n
  name : ∀ a p, (a, p) ∈ cvPins → ∃ i, i < n0 ∧ ld32 C m0 a = some (nw i) ∧ f i = p.name
  lps : ∀ a p, (a, p) ∈ cvPins → ∃ q, ld32 C m0 (a + 4) = some (nw q) ∧ q < 2 ^ 28 ∧ nl q p.levelParams
  nlps : ∀ a p, (a, p) ∈ cvPins → ld32 C m0 (a + 12) = some (nw p.levelParams.length)

/-- **The terms of the pins**: the types of the constants, the pinned blocks, the pins of the Nat operations; `m0` has the rows, `m` the terms. -/
structure PnD (C : Ctx) (m0 : W → W) (f : Nat → Name) (n0 : Nat) (nl : Nat → List Name → Prop) (m : W → W) (A : Atoms) (B : Nat) : Prop where
  type : ∀ a p, (a, p) ∈ cvPins → ∃ w, ld32 C m0 (a + 8) = some w ∧ Den C m A B w p.type
  nblk : m0 68719478856 = 4
  blk : ∀ j (h : j < kinds.length), PbAt C nl f n0 m0 (Den C m A B) (pbP j) kinds[j].decls
  tbl : PaI C m0 (DenK C m A B)
  v0 : ∃ w, ld32 C m0 300647845888 = some w ∧ Den C m A B w reduceNatDeclPin
  v1 : ∃ w, ld32 C m0 300647845892 = some w ∧ Den C m A B w reduceBoolDeclPin

theorem cvPins_closed : ∀ x ∈ cvPins, x.2.type.hasFvar = false := by decide +kernel

/-- **A built-in record**: its text is with the other records', its names have the last places of the names' table. -/
structure Br0 (C : Ctx) (m0 : W → W) (f : Nat → Name) (n0 : Nat) (m : W → W) (A : Atoms) (B r : Nat) (t : RowD) : Prop where
  fl : ∃ fl, ld32 C m (rkrA r + 28) = some fl
  adr : m (rkrA r) = nw t.a
  lo : 314606354432 ≤ t.a
  al : t.a % 8 = 0
  hi : t.a + t.l.length + 9 ≤ 317827579904
  ln : LnAt m (nw t.a) t.l (.decl t.d)
  z : Bt m (nw t.a) (t.l.length + 1) = 0
  dc : declOf t.st.lk t.d = .ok (.inl t.D)
  nms : ∀ cv, cvD t.d = some cv → ∀ u ∈ cv.name :: cv.levelParams, 240000000 ≤ u ∧ u < 268435456 ∧ ∃ c, c < n0 ∧ ld32 C m0 (nmxA u) = some (nw c) ∧ t.st.name u = .ok (f c)
  x0 : ld32 C m (rkxoA r) = some (nw t.k)
  x1 : ld32 C m (rkxoA (r + 1)) = some (nw (t.k + (dcEs t.d).length))
  cap : t.k + (dcEs t.d).length ≤ 33554416
  idx : ∀ i ∈ dcEs t.d, i < 1000000000
  prs : ∀ j (h : j < (dcEs t.d).length), ∃ w e, m (pxA (t.k + j)) = pairW (dcEs t.d)[j] w ∧ t.st.expr (dcEs t.d)[j] = .ok e ∧ e.hasFvar = false ∧ Den C m A B w e
  nmk : ∀ tys cts rcs, t.d = .ind tys cts rcs → MnP (fun u => 240000000 ≤ u) tys cts rcs
  nmj : ∀ u n, 240000000 ≤ u → t.st.name u = .ok n → u < 268435456 ∧ ∃ c, c < n0 ∧ ld32 C m0 (nmxA u) = some (nw c) ∧ n = f c

/-- The words that change between the two phases. -/
def Md3 (q : W) : Prop := OrW q ∨ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q.toNat = 68719483616

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ} {T : Nat → RowD} {nb n b : Nat} {Ds : List Declaration} {m m' : W → W}

/-- The invariant of the last phase does not see them, … -/
theorem Iv3.mid (h : Iv3 R env g s) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ Md3 q → s'.mem q = s.mem q) (hT : ∃ f, T64.Map64 C s'.mem 68719482176 224145702912 24 f) : Iv3 R env g s' := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5, io, ix, i6⟩ := h
  have nu : ∀ q, Md3 q → NmU q ∧ ¬ PinA q ∧ ¬ (115964116992 ≤ q.toNat ∧ q.toNat < 118111600640) := fun q hq => by
    rcases hq with x | x
    · have := x.num; unfold NmU NmV RkW PinA; omega
    · unfold NmU NmV RkW PinA; omega
  exact ⟨slot, B, Rl, nn, { S with fe := s'.mem }, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5.keep (fun q hq => o q fun x => (nu q x).2.1 hq) rfl (fun _ _ => rfl) rfl (fun _ _ x => x), ⟨io.of, hT⟩,
    ix.keep R.hA fun q hq => o q fun x => by
      unfold ExW at hq
      rcases x with x | x
      · have := x.num; omega
      · omega,
    i6.namesU hφ (fun q hq => o q fun x => hq (nu q x).1) (i6.nam.move rfl fun q q1 q2 => o q fun x => (nu q x).2.2 ⟨q1, q2⟩)⟩

/-- … and the rows neither, but for the flags. -/
theorem RowsI.mid (h : RowsI R T nb n 314606354432 Ds m) (o : ∀ q, ¬ Md3 q → m' q = m q) : RowsI R T nb n 314606354432 ((List.range n).map fun r => (T r).D) m' := by
  have cp := h.cap
  have nu : ∀ q : W, Md3 q → ¬ (q.toNat = 68719478368 ∨ q.toNat = 68719478448 ∨ (114890375168 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136 ∧ q.toNat % 32 = 0) ∨ 312995741696 ≤ q.toNat) := fun q hq => by
    rcases hq with x | x
    · have := x.num; omega
    · omega
  refine ⟨(o _ fun x => nu _ x (.inl rfl)).trans h.num, (o _ fun x => nu _ x (.inr (.inl rfl))).trans h.bas, h.le, h.cap, h.plc, fun r hr => ?_, fun r hr hb => ?_, fun r _ hr _ _ _ => List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩
  · have r1 := rkrA_nat (r := r) (by omega)
    exact (o _ fun x => nu _ x (by omega)).trans (h.adr r hr)
  · have w := h.row r hr hb
    exact w.same (by omega) fun q _ hq => o q fun x => nu q x (by have := w.lo; unfold RwA at hq; omega)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat}
variable {hE : ∀ v s, X (nm [69, 114, 114]) v s} {hPr : ∀ s, X (nm [69, 114, 114]) 11 s} {hcmp : R.cmp.OK} {hz : ∀ (a b : Atoms) (l : Nat), R.cmp.zero (mix a b) l = R.cmp.zero a l}

/-- **The pins at the end of the first reading.** -/
theorem RdI.pinC (h : RdI R S l st p s slot B P nn ty I fs NE NL) (h0 : Pn0 C R.m0 R.f R.n0 R.nl) (hd : PnD C R.m0 R.f R.n0 R.nl s.mem fs.atoms B) : PinC C s.mem fs.atoms fs.nodes I nn S.nn P.nm := by
  have hle := h.le
  have h1 : PinC C R.m0 fs.atoms fs.nodes I nn S.nn P.nm := by
    have nd : ∀ w e, Den C s.mem fs.atoms B w e → e.hasFvar = false → NdD fs.atoms fs.nodes I nn w e := fun w e x y => by
      obtain ⟨n, n1, n2, n3⟩ := h.node x y
      exact ⟨n, n1, n2.symm, n3⟩
    refine ⟨fun a n hx => ?_, fun a q hx => ⟨?_, by rw [h.nl]; exact h0.lps a q hx, ?_, h0.nlps a q hx⟩, hd.nblk, fun j hj => ?_, hd.tbl.keep (fun w e x => nd w e x.1 x.2) fun _ _ => rfl, hd.v0.imp fun w ⟨a, b⟩ => ⟨a, nd _ _ b (by decide +kernel)⟩, hd.v1.imp fun w ⟨a, b⟩ => ⟨a, nd _ _ b (by decide +kernel)⟩⟩
    · obtain ⟨i, i1, i2, i3⟩ := h0.cell a n hx
      exact ⟨i, by omega, i2, by rw [h.name]; exact i3⟩
    · obtain ⟨i, i1, i2, i3⟩ := h0.name a q hx
      exact ⟨i, by omega, i2, by rw [h.name]; exact i3⟩
    · obtain ⟨w, w1, w2⟩ := hd.type a q hx
      obtain ⟨n, n1, n2, n3⟩ := h.node w2 (cvPins_closed _ hx)
      exact ⟨n, n1, by rw [n2]; exact w1, n3⟩
    · rw [h.name, h.nl]; exact (hd.blk j hj).map hle (fun _ _ x => x) nd (kinds_cl j hj)
  exact h1.keep (fun q hq => h.kw q (by unfold PinA at hq; unfold KpW; omega)) rfl (fun _ _ => rfl) rfl fun _ _ x => x

/-- **A built-in record at the end of the first reading.** -/
theorem RdI.built (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hup : ∀ u w, u < 268435456 → ld32 C R.m0 (nmxA u) = some w → w.toNat < R.n0) (hN : S.N ≤ 240000000) {r : Nat} {t : RowD} (b : Br0 C R.m0 R.f R.n0 s.mem fs.atoms B r t) :
    Rw3 (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) s.mem r t.D t.a t.k t.l t.d t.st := by
  have hle := h.le
  have b3 := b.hi
  refine ⟨b.fl, b.adr, by have := b.lo; omega, by omega, b.ln, b.z, b.dc, fun cv hc u hu => ?_, b.x0, b.x1, b.cap, b.idx, fun j hj => ?_, fun u w hu hw => ?_, h.nmU hup, fun x y z q => ⟨_, b.nmk x y z q, fun u n w hp hn hu hw => ?_⟩, fun i hi e he => ?_⟩
  · obtain ⟨u1, u2, c, c1, c2, c3⟩ := b.nms cv hc u hu
    refine ⟨u2, fun w hw => ⟨c, Nat.lt_of_lt_of_le c1 hle, ?_, c3⟩⟩
    exact Option.some.inj (hw.symm.trans ((h.hi u (by omega) u2).trans c2))
  · obtain ⟨w, e, a1, a2, a3, a4⟩ := b.prs j hj
    obtain ⟨n, n1, n2, n3⟩ := h.node a4 a3
    exact ⟨n, n1, by rw [a1]; show _ = pairW _ (I.N n); rw [n2], a2.trans (congrArg Except.ok n3.symm)⟩
  · have := h.nmU hup u w hu hw; obtain ⟨A, e, hM⟩ := h.nms.mem; have := hM.tab.n1; omega
  · obtain ⟨u2, c, c1, c2, c3⟩ := b.nmj u n hp hn
    obtain ⟨A, e, hM⟩ := h.nms.mem
    have n1 := hM.tab.n1
    rw [Option.some.inj (hw.symm.trans ((h.hi u (by omega) u2).trans c2)), nw64 (by omega)]; exact c3
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨w, e', -, a2, a3, -⟩ := b.prs j hj
    rw [← Except.ok.inj (a2.symm.trans he)]; exact a3

/-- Every node has its term. -/
theorem RdI.dens (h : RdI R S l st p s slot B P nn ty I fs NE NL) (n : Nat) (hn : n < nn) : (I.N n).toNat < 2 ^ 32 ∧ Den C s.mem fs.atoms B (I.N n) (absN fs.atoms fs.nodes n) := by
  have h' := h.inv
  obtain ⟨cnt, ps, k, Q, sl, hn', rfl, hM⟩ := h'.ndm
  obtain ⟨cells, hp, -⟩ := h'.pre.far
  exact ⟨by have := h'.hi n hn; have := h'.bB; omega, den_of_rep R.hA hp.evm.nod h'.wf.nodes (B := 2 ^ 31 + 16 * cnt) (fun n hn => ⟨by have := h'.hi n hn; have := h'.bB; omega, h'.hi n hn⟩) h'.mono n hn⟩
end

/-- **The end of `rk_main`.** -/
noncomputable def rkTl (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68719483144) fun v =>
    if 240000000 ≤ v then PM.throw (nm [69, 114, 114]) 11
    else
              PM.ev (fun x => ld64 C x.mem 68719483616) fun v =>
                PM.ev (fun x => ld64 C x.mem 68719483480) fun v_1 =>
                  (if v < v_1 then
                        PM.popS (fun vs => vs.tail.tail)
                          ((PM.ffi C (nm [102, 101, 114, 101, 108]) 0 0 v (v_1 - v)
                                (PM.pure (SR.norm (v_1 :: v :: x)))).seqS
                            fun x =>
                            PM.upd (fun x_1 => st64 C x_1 68719483616 (x.getD 0 0))
                              (PM.pure (SR.norm x)))
                      else PM.pure (SR.norm x)).seqS
                    fun x =>
                    PM.ev (fun s => ld64 C s.mem 68719483136) fun v =>
                      (if v <<< (2 : Nat) &&& 0 - 4096 = 0 then PM.pure (SR.norm x)
                          else
                            PM.popS List.tail
                              (PM.ffi C (nm [114, 101, 108, 101, 97, 115, 101]) 0 0 108447924224
                                (v <<< (2 : Nat) &&& 0 - 4096)
                                (PM.pure (SR.norm ((v <<< (2 : Nat) &&& 0 - 4096) :: x))))).seqS
                        fun x =>
                        ((Fd C Nm.prog (nm [114, 107, 95, 111, 114, 100, 101, 114]) []).call
                              (fun x_1 => PM.pure (SR.norm x)) PM.throw).seqS
                          fun x => PM.pure (SR.retv 0)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {st : StateD} {p : W} {s : St σ}
variable {hE : ∀ v s, X (nm [69, 114, 114]) v s} {hPr : ∀ s, X (nm [69, 114, 114]) 11 s} {hcmp : R.cmp.OK} {hz : ∀ (a b : Atoms) (l : Nat), R.cmp.zero (mix a b) l = R.cmp.zero a l}

theorem Fd_rk_order (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [114, 107, 95, 111, 114, 100, 101, 114]) [] : PM σ W) = Nm.l_rk_order C := by
  unfold Fd; rw [Nm.F_rk_order hctx]; rfl

theorem Fd_rk_run_all (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [114, 107, 95, 114, 117, 110, 95, 97, 108, 108]) [] : PM σ W) = Nm.l_rk_run_all C := by
  unfold Fd; rw [Nm.F_rk_run_all hctx]; rfl

/-- **What holds before the records are checked**: the invariant at the empty environment, the saved rows, and that those behind the first `nb` are the declarations that have been read, in their order. -/
structure Rdy {C : Ctx} {X : MlS → W → St σ → Prop} (R : Tb3 σ C X) (f : Nat → Name) (T : Nat → RowD) (nb n : Nat) (Dx : List Declaration) (st : StateD) (s : St σ) : Prop where
  inj : ∀ i j, f i = f j → i = j
  iv : Iv3 R Env.empty (fsI f) s
  nnm : (s.mem 68719483144).toNat ≤ 268435456
  rows : RowsI R T nb n 314606354432 Dx s.mem
  cnt : (s.mem 68719478424).toNat ≤ 33554432
  num : n = nb + st.decls.size
  dcl : ∀ j (h : j < st.decls.size), (T (nb + j)).D = st.decls[j]

/-- **The odd records can be checked** by their second reading. -/
def OddOk {C : Ctx} {X : MlS → W → St σ → Prop} (V : Type w) [ConLeche.SetTheory V] (pins : List NatOpPinSet) (R : Tb3 σ C X) : Prop :=
  ∀ r (t : RowD) env g s1 kd, MdAt V env g → Iv3 R env g s1 → Rw3 R s1.mem r t.D t.a t.k t.l t.d t.st → P3 s1.mem t.k (t.k + (dcEs t.d).length) → (∃ fl, ld32 C s1.mem (rkrA r + 28) = some fl ∧ kd = fl &&& 255) →
    Odd3 t.D t.d → (s1.mem 68719484768 ≠ 0 → StoOk env t.D) →
    wp (Nm.l_fe_rread C (nw t.a) kd) (fun _ s2 => ∃ env' g', StpM V (RecS R.cmp) (NM.L2.Oth2 V) (TyS R.cmp) pins (s1.mem 68719484768 = 0) env g t.D env' g' ∧ Iv3 R env' g' s2 ∧
      SameF s1.ffi s2.ffi ∧ ∀ q, Kp3 q → s2.mem q = s1.mem q) X s1

include hE hPr hcmp hz in
/-- **After the first reading.** -/
theorem RdI.tail {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat} {l : List UInt8} {x : List W} {Q : W → St σ → Prop} (h : RdI R S l st p s slot B P nn ty I fs NE NL)
    (hof : OfI R.env) (hpn : Pn0 C R.m0 R.f R.n0 R.nl) (hpd : ∀ m A B, R.Pv m A B → PnD C R.m0 R.f R.n0 R.nl m A B) (hb0 : R.m0 68719478448 = nw R.nb) (hbr : ∀ m A B, R.Pv m A B → ∀ r, r < R.nb → ∃ t, Br0 C R.m0 R.f R.n0 m A B r t)
    (hT : ∃ f, T64.Map64 C R.m0 68719482176 224145702912 24 f) (hX0 : Tx0 C R.m0) (hup : ∀ u w, u < 268435456 → ld32 C R.m0 (nmxA u) = some w → w.toNat < R.n0)
    (hst0 : R.env = Env.empty ∧ ∃ f : Nat → Name, (∀ i j, f i = f j → i = j) ∧ R.g = fsI f)
    (hQ : ∀ s' (R3 : Tb3 σ C X) f T n Dx, s'.mem 68719484776 = s.mem 68719484776 → R3.cmp = R.cmp → Rdy R3 f T R.nb n Dx st s' → Q 0 s') : wp (rkTl C x) (retQ Q) X s := by
  have hA := R.hA
  have hpv : R.Pv s.mem fs.atoms B := h.z.pv
  have t1 := h.txt.lo; have t2 := h.txt.hi; obtain ⟨t3, t4⟩ := h.txt.rel
  have eE : s.mem 68719483480 = p + nw l.length := h.txt.e
  have eEn : (p + nw l.length).toNat = p.toNat + l.length := off_nat (by omega)
  obtain ⟨A, e, hM⟩ := h.nms.mem
  have cN : s.mem 68719483144 = nw S.N := hM.cnt
  have n1 := hM.n1
  unfold rkTl
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hE _ _)) fun c2 => ?_)
  have hN : S.N < 240000000 := by
    rw [cN, BitVec.le_def, nw64 (by omega), show (240000000 : W).toNat = 240000000 from rfl] at c2; omega
  have hNE : (s.mem 68719483136).toNat ≤ 1000000000 := by have := h.ex.lim; rw [h.ex.cnt, nw64 (by omega)]; exact this
  -- the state of the last phase
  have hI0 := h.iv3 (hE := hE) (hPr := hPr) (hcmp := hcmp) (hz := hz) (h.pinC hpn (hpd _ _ _ hpv)) ⟨hof, hT.imp fun _ q => q.frame (layXO hA) fun q hq => h.kw q (by have := ownXO hq; unfold KpW; omega)⟩
    (by rw [hst0.1]; exact (hX0.keep hA fun q hq => h.kw q (by unfold TxQ at hq; unfold KpW; omega)).ex ⟨S.K, A, e, hM.tab.rows, h.nms.good.now⟩ h.nms.inj)
  obtain ⟨T, Dx, hR0, hTd⟩ := h.rows hup (hE := hE) (hPr := hPr) (hcmp := hcmp) (hz := hz) ((h.kw _ (by unfold KpW; decide)).trans hb0) fun r hr => by
    obtain ⟨t, b⟩ := hbr _ _ _ hpv r hr
    exact ⟨t, .inr ⟨b.lo, b.al, b.hi⟩, b.adr, h.built hup (Nat.le_of_lt hN) b⟩
  have cp := hR0.cap
  have hdrop : DropOk s.ffi relName := h.inv.drop
  have hkp : KpF s.ffi := h.inv.stat
  -- the rest of the input is given back
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  refine wp_seqM (fun vs s1 => vs = x ∧ SameF s.ffi s1.ffi ∧ ∀ q : W, ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → q.toNat ≠ 68719483616 → s1.mem q = s.mem q) ?_ ?_
  · refine wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, .refl _, fun _ _ _ => rfl⟩
    rw [eE] at c ⊢
    have c' : (s.mem 68719483616).toNat < p.toNat + l.length := by rw [BitVec.lt_def, eEn] at c; exact c
    have ln : (p + nw l.length - s.mem 68719483616).toNat = p.toNat + l.length - (s.mem 68719483616).toNat := by rw [BitVec.toNat_sub, eEn]; have := (s.mem 68719483616).isLt; omega
    refine wp_popS (wp_seqS (wp_call_any (hkp.free _ (by simp [freeNames])) (MapB.zero C 0) ⟨by omega, fun t t1 t2 => ?_⟩ fun m' f' q1 q2 => wp_pure ?_))
    · have := align8_toNat t; exact hA _ (by omega) (by omega) (by omega)
    · refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, q1, fun q h1 h2 => ?_⟩)
      refine (upd1_ne _ _ (ne_of_toNat h2)).trans (q2 q fun y y1 y2 e => h1 ?_)
      have := align8_toNat y; rw [← e]; omega
  rintro _ s1 ⟨rfl, f1, o1⟩
  have eNE : s1.mem 68719483136 = s.mem 68719483136 := o1 _ (by decide) (by decide)
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [eNE]
  have pg := pg_nat (s.mem 68719483136 <<< (2 : Nat))
  rw [shl_nat] at pg
  generalize s.mem 68719483136 <<< (2 : Nat) &&& 0 - 4096 = u at pg ⊢
  refine wp_seqM (fun _ s2 => SameF s1.ffi s2.ffi ∧ ∀ q : W, ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → s2.mem q = s1.mem q) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨.refl _, fun _ _ => rfl⟩) fun _ => ?_
    have k : (108447924224 : W).toNat = 108447924224 := rfl
    refine wp_popS (wp_call_drop (name := relName) (hdrop.same f1) ⟨by omega, fun t t1 t2 => ?_⟩ fun m' f' q1 _ q2 => wp_pure ⟨q1, fun q h1 => q2 q fun y y1 y2 e => h1 ?_⟩)
    · have := align8_toNat t; exact hA _ (by omega) (by omega) (by omega)
    · have := align8_toNat y; rw [← e]; omega
  rintro x2 s2 ⟨f2, o2⟩
  have o12 : ∀ q : W, ¬ Md3 q → s2.mem q = s.mem q := fun q hq => by
    unfold Md3 at hq
    exact (o2 q (by omega)).trans (o1 q (by omega) (by omega))
  have f12 := f1.trans f2
  have hR2 := hR0.mid o12
  -- the ordering
  have kd : ∀ w t, Den C s.mem fs.atoms B w t → Den C s2.mem fs.atoms B w t := fun w t hd => Nd.den_mem (fun q q1 q2 => o12 q fun x => by
    rcases x with x | x
    · have := x.num; omega
    · omega) hd
  have hOr : OrH C fs.atoms B (R.nb + st.decls.size) R.nb s2.dec := by
    refine ⟨hR2.num, hR2.bas, hR2.le, by omega, hdrop.same f12, fun r hr => ?_⟩
    have w := hR2.row r hr (by have := hR2.plc r hr; omega)
    have wc := w.cap
    refine ⟨_, _, w.x0, w.x1, by omega, wc, fun j j1 j2 => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le j1
    obtain ⟨n, n1, n2, -⟩ := w.prs j (by omega)
    obtain ⟨d1, d2⟩ := h.dens n n1
    have ix := w.idx _ (List.getElem_mem (l := dcEs (T r).d) (n := j) (by omega))
    refine ⟨absN fs.atoms fs.nodes n, ?_⟩
    · rw [show s2.dec.mem (pxA ((T r).k + j)) = _ from n2, show pairW _ ((R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms).N n) &&& 4294967295 = I.N n from (pairW_out (by omega) d1).2]
      exact kd _ _ d2
  have hT2 : ∃ f, T64.Map64 C s2.dec.mem 68719482176 224145702912 24 f := by
    obtain ⟨f, hf⟩ := hT
    refine ⟨f, hf.frame (layXO hA) fun q hq => ?_⟩
    have := ownXO hq
    have k : KpW q := by unfold KpW; omega
    exact ((o2 q (by omega)).trans (o1 q (by omega) (by omega))).trans (h.kw q k)
  rw [Fd_rk_order R.hctx]
  refine wp_seqS (wp_call ((rkord_wp R.hctx hA hE hOr hT2).imp (fun _ s3 ⟨f3, o3, hT3, m3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  have o13 : ∀ q : W, ¬ Md3 q → s3.mem q = s.mem q := fun q hq => (o3 q fun x => hq (.inl x)).trans (o12 q hq)
  have f13 : SameF s.ffi s3.ffi := f12.trans f3
  have cc : ∀ q : W, q.toNat = 68719483144 ∨ q.toNat = 68719484776 → s3.mem q = s.mem q := fun q hq => o13 q fun x => by
    rcases x with x | x
    · have := x.num; omega
    · omega
  obtain ⟨he, f, hfi, hg⟩ := hst0
  have hI3 : Iv3 (R.tb hE hPr hcmp hz S.nn nn I.N fs.nodes fs.atoms) R.env R.g s3 := hI0.mid f13 o13 hT3
  rw [he, hg] at hI3
  refine wp_pure (hQ s3 _ f T (R.nb + st.decls.size) _ (cc _ (.inr rfl)) rfl ⟨hfi, hI3, ?_, hR0.mid o13, Nat.le_trans m3 (by omega), rfl, hTd⟩)
  · rw [cc _ (.inl rfl), cN, nw64 (by omega)]; omega
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.tail
