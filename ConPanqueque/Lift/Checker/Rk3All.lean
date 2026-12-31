import ConPanqueque.Lift.Checker.Rk3Run
import ConPanqueque.Lift.Checker.CallAns
import ConPanqueque.Lift.Checker.SrtOrd

/-!
# The records in their order

`Stps`: several declarations, in the order in which they were checked or stored.  The order itself is not specified: the program tests at the end that every record of the input is marked.

**`runall_wp`**: the record loop of one of several processes.  `ans` is what the outside answers for a position: 0, another process checks it; 2, stop; anything else, it is this process's.  If the positions that it leaves to others are good after good ones
(`GoodAt`), then all positions are good up to where it stops; and if it is never stopped, every record of the input has a position.
Before the loop the process tells the outside what its order is like (`Ann`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Snap AllG GoodAt RelsOk Inv)
open ConLeche.Model (EnvModel OffBase LfpCover)
open ConLeche (SetTheory)

universe w

section
variable {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}
  {env env₁ env₂ : Env} {g g₁ g₂ : State} {Ds : List Declaration} {D : Declaration} {V : Type w} [SetTheory V]

/-- Several declarations, one after the other: checked, or only stored. -/
def Stps (V : Type w) [SetTheory V] (Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop) (Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop) (Tr : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet)
    (env : Env) (g : State) (Ds : List Declaration) (env' : Env) (g' : State) : Prop :=
  ∃ L, NM.L2.Chn (NM.L2.StepK V Rr Qr Tr pins) env g Ds env' g' L

theorem Stps.nil : Stps V Rr Qr Tr pins env g [] env g := ⟨[], .nil⟩

/-- One more record. -/
theorem Stps.snoc (h : Stps V Rr Qr Tr pins env g Ds env₁ g₁) (h' : StpK V Rr Qr Tr pins env₁ g₁ D env₂ g₂) : Stps V Rr Qr Tr pins env g (Ds ++ [D]) env₂ g₂ := by
  obtain ⟨L, h⟩ := h
  obtain ⟨L', h'⟩ := h'
  exact ⟨_, .snoc h h'⟩

/-- **What the machine's queries establish is true at a model** of the environment that extends as far as the checks need. -/
def MdAt (V : Type w) [SetTheory V] (env : Env) (g : State) : Prop :=
  ∀ (g' : State) (sg : List (List Snap)) (P : EnvModel V env → Prop), NM.L2.QP2 V env g g' sg P → ∃ m : EnvModel V env, OffBase env m.M ∧ LfpCover m [] ∧ ConLeche.Model.NatFacts env ∧ P m

/-- It is so after good declarations. -/
theorem Stps.mdl (hK : RelsOk V Rr Qr Tr) (hg : Inv g) (hg0 : g.c = {}) (h : Stps V Rr Qr Tr pins Env.empty g Ds env₁ g₁) (hG : AllG V Ds) : MdAt V env₁ g₁ := by
  obtain ⟨L, h⟩ := h
  exact fun _ _ _ hq => h.model hK hg hg0 hG hq

/-- A good declaration after these can be stored. -/
theorem Stps.sto (hK : RelsOk V Rr Qr Tr) (hg : Inv g) (hg0 : g.c = {}) (h : Stps V Rr Qr Tr pins Env.empty g Ds env₁ g₁) (hG : AllG V Ds) (hD : GoodAt V Ds D) : StoOk env₁ D := by
  obtain ⟨L, h⟩ := h
  obtain ⟨-, -, -, -, e⟩ := h.tbl hK hg hg0 hG (fun i => L.flatten[i]?) fun i x hx => by rw [Nat.zero_add]; exact hx
  exact ⟨e ▸ hD.grd, h.stored e hD, by rw [e]; exact hD.wf hG⟩

/-- The declarations of the first `i` positions. -/
def Pfx (ord : Nat → Declaration) (i : Nat) : List Declaration := (List.range i).map ord

theorem Pfx.succ (ord : Nat → Declaration) (i : Nat) : Pfx ord (i + 1) = Pfx ord i ++ [ord i] := by unfold Pfx; rw [List.range_succ, List.map_append]; rfl
end

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {T : Nat → RowD} {nb n b r : Nat} {m m' : W → W} {s s' : St σ} {Ds : List Declaration} {D : Declaration} {env : Env} {g : State}

/-- The rows do not see the scratch words. -/
theorem RowsI.scr (h : RowsI R T nb n b Ds m) (o : ∀ q, ¬ Sc3 q → m' q = m q) : RowsI R T nb n b Ds m' := by
  have cp := h.cap
  have o' : ∀ q : W, ((68719478448 ≤ q.toNat ∧ q.toNat < 68719478480) ∨ q.toNat = 68719478368 ∨ (114890375168 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ 309237645312 ≤ q.toNat) → m' q = m q := fun q hq => o q fun x => by
    rcases x with x | x | x | x
    · have := x.num; omega
    · unfold D3 at x; omega
    · unfold IdW at x; omega
    · omega
  refine ⟨(o' _ (by decide)).trans h.num, (o' _ (by decide)).trans h.bas, h.le, h.cap, h.plc, fun j hj => ?_, fun j hj hb => ?_, fun j h1 h2 fl hfl hne => ?_⟩
  · have r1 := rkrA_nat (r := j) (by omega)
    exact (o' _ (by omega)).trans (h.adr j hj)
  · have w := h.row j hj hb
    have lo := w.lo
    exact w.same (by omega) fun q _ hq => o' q (by unfold RwA at hq; omega)
  · have e8 := rkrA_28 (r := j) (by omega)
    have a8 := align8_toNat (rkrA j + 28)
    refine h.don j h1 h2 fl ?_ hne
    rw [← hfl]
    exact ld32_congr (by omega) (o' _ (by omega)).symm

/-- Without marks nothing is claimed. -/
theorem RowsI.clear (h : RowsI R T nb n b Ds m) (hz : ∀ r, nb ≤ r → r < n → ∀ fl, ld32 C m (rkrA r + 28) = some fl → fl &&& 2048 = 0) : RowsI R T nb n b [] m :=
  ⟨h.num, h.bas, h.le, h.cap, h.plc, h.adr, h.row, fun r h1 h2 fl hfl hne => absurd (hz r h1 h2 fl hfl) hne⟩

theorem unmark (v : W) : lo32 (v &&& 2047) &&& 2048 = 0 := by
  have e : (v &&& 2047).toNat < 2048 := by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [Memo.lo32_small (by omega), BitVec.and_assoc]
  show v &&& (2047 &&& 2048) = 0
  rw [show (2047 &&& 2048 : W) = 0 by decide]; simp

/-- The driver's cells do not see the pool's. -/
theorem Ru3.keep (h : Ru3 m) (o : ∀ q : W, q = 68719478344 ∨ q = 68719483144 ∨ q = 68719478440 → m' q = m q) : Ru3 m' :=
  ⟨(o _ (.inl rfl)).trans h.ph, by rw [o _ (.inr (.inl rfl))]; exact h.nn, by rw [o _ (.inr (.inr rfl))]; exact h.rl⟩

theorem Iv3.kpF (h : Iv3 R env g s) : KpF s.ffi := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h6⟩ := h; exact h6.stat

/-- The two words of the pool's answers. -/
theorem pool_sc {q : W} (h : 68719484736 ≤ q.toNat ∧ q.toNat < 68719484784) : Sc3 q := .inr (.inr (.inr (by omega)))

/-- **What a process has told the outside** before it walks over the records, and what passed there: the records in the built-in slots (`PA`), and the number of positions with a flag (`PS`): 1 if the order is the input's, and 2 more if the process was told to stop reading. -/
structure Ann (C : Ctx) (PA PS : W → W → Prop) (m : W → W) (nb n : Nat) : Prop where
  agr : ∀ b, b < nb → PA (nw b) (nw (rdO C m b))
  spw : ∃ v : W, (v = 0 ∨ v = 1 ∧ SrtO (rdO C m) nb n (m 68719478424).toNat) ∧ PS (m 68719478424) (if m 68719484776 = 0 then v else v + 2)

/-- What holds between two records. -/
structure Lp3 (R : Tb3 σ C X) (T : Nat → RowD) (nb n : Nat) (Ds : List Declaration) (env : Env) (g : State) (s0 s : St σ) : Prop where
  iv : Iv3 R env g s
  ru : Ru3 s.mem
  sf : SameF s0.ffi s.ffi
  rw : RowsI R T nb n (s.mem 68719478440).toNat Ds s.mem
  /-- the order of the records -/
  od : ∀ q : W, 311921999872 ≤ q.toNat → q.toNat < 312056217600 → s.mem q = s0.mem q

/-- The pool's cells, `RK_RUN` and the count are scratch. -/
theorem Lp3.scr {s0 : St σ} (h : Lp3 R T nb n Ds env g s0 s) (hφ : SameF s.ffi s'.ffi) (o : ∀ q : W, q ≠ 68719478432 → ¬ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484776) → s'.mem q = s.mem q) : Lp3 R T nb n Ds env g s0 s' := by
  have o3 : ∀ q, ¬ Sc3 q → s'.mem q = s.mem q := fun q hq => o q (fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide))))) fun x => hq (pool_sc ⟨x.1, by omega⟩)
  have e := o 68719478440 (by decide) (by decide)
  exact ⟨h.iv.scr hφ o3, h.ru.keep fun q hq => o q (by rcases hq with rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl <;> decide), h.sf.trans hφ, by rw [e]; exact h.rw.scr o3,
    fun q q1 q2 => (o q (ne_of_toNat (by rw [show (68719478432 : W).toNat = 68719478432 from rfl]; omega)) (by omega)).trans (h.od q q1 q2)⟩

theorem Fd_rk_run (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [114, 107, 95, 114, 117, 110]) [a] = Nm.l_rk_run C a := by unfold Fd; rw [Nm.F_rk_run hctx]; rfl

variable {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}

set_option maxRecDepth 8000 in
/-- **`rk_run_all`**: the records in their order, checked or only stored. -/
theorem runall_wp {V : Type w} [SetTheory V] {ans : W → BitVec 8} {ord : Nat → Declaration} {Q : W → St σ → Prop} {Dx : List Declaration} (hK : RelsOk V Rr Qr Tr) (hg : Inv g) (hg0 : g.c = {})
    (h : Iv3 R Env.empty g s) (hnn : (s.mem 68719483144).toNat ≤ 268435456) (hI : RowsI R T nb n 314606354432 Dx s.mem) (hM : (s.mem 68719478424).toNat ≤ 33554432)
    {N : W} (h1 : AnsOk ans N s.ffi (nm [99, 108, 97, 105, 109])) {PA PS : W → W → Prop} (hag : TwoOk PA s.ffi (nm [97, 103, 114, 101, 101])) (hsp : TwoOk PS s.ffi (nm [115, 112, 97, 119, 110]))
    (ho : ∀ i w, i < (s.mem 68719478424).toNat → ld32 C s.mem (311921999872 + nw i <<< (2 : Nat)) = some w → (T w.toNat).D = ord i)
    (hsk : Ann C PA PS s.mem nb n → ∀ i, i < (s.mem 68719478424).toNat → s.mem 68719478424 = N → ans (nw i) = 0 → AllG V (Pfx ord i) → GoodAt V (Pfx ord i) (ord i))
    (hR : ∀ r, r < n → ∀ Dy e1 g1 s1 kd, Stps V Rr Qr Tr pins Env.empty g Dy e1 g1 → AllG V Dy → (s1.mem 68719484768 ≠ 0 → GoodAt V Dy (T r).D) → Iv3 R e1 g1 s1 → Rw3 R s1.mem r (T r).D (T r).a (T r).k (T r).l (T r).d (T r).st →
      P3 s1.mem (T r).k ((T r).k + (dcEs (T r).d).length) → (∃ fl, ld32 C s1.mem (rkrA r + 28) = some fl ∧ kd = fl &&& 255) →
      wp (Nm.l_fe_rread C (nw (T r).a) kd) (fun _ s2 => ∃ env' g', StpM V Rr Qr Tr pins (s1.mem 68719484768 = 0) e1 g1 (T r).D env' g' ∧ Iv3 R env' g' s2 ∧ SameF s1.ffi s2.ffi ∧ ∀ q, Kp3 q → s2.mem q = s1.mem q) X s1)
    (hQ : Ann C PA PS s.mem nb n → ∀ s' i, i ≤ (s.mem 68719478424).toNat → (i = 0 ∨ s.mem 68719478424 = N) → (∀ k, k < i → ans (nw k) ≠ 2) → (i = (s.mem 68719478424).toNat ∨ (s.mem 68719478424 = N ∧ ans (nw i) = 2)) → AllG V (Pfx ord i) → (i = (s.mem 68719478424).toNat → ∀ r, nb ≤ r → r < n → (T r).D ∈ Pfx ord i) → Q 0 s') :
    wp (Nm.l_rk_run_all C) Q X s := by
  have hA := R.hA
  have cn := hI.cap
  dsimp only [Nm.l_rk_run_all, Nm.s_rk_run_all]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  refine wp_gen (P := fun t => Lp3 R T nb n Dx Env.empty g s t ∧ t.mem 68719478440 = 314606354432 ∧ t.mem 68719478424 = s.mem 68719478424 ∧ t.mem 68719484776 = s.mem 68719484776) ?_ fun s1 ⟨p1, l1, k1, z1⟩ => ?_
  · obtain ⟨mm, em⟩ : ∃ mm, mm = upd1 (upd1 s.mem 68719478344 3) 68719478440 314606354432 := ⟨_, rfl⟩
    have o : ∀ q : W, q ≠ 68719478344 → q ≠ 68719478440 → mm q = s.mem q := fun q q1 q2 => by rw [em]; exact (upd1_ne _ _ q2).trans (upd1_ne _ _ q1)
    have o3 : ∀ q, ¬ Sc3 q → mm q = s.mem q := fun q hq => o q (fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide))))) (fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide)))))
    have e1 : mm 68719478440 = 314606354432 := by rw [em]; exact upd1_self _ _ _
    have e2 : mm 68719478344 = 3 := by rw [em, upd1_ne _ _ (show (68719478344 : W) ≠ 68719478440 by decide)]; exact upd1_self _ _ _
    show Lp3 R T nb n Dx Env.empty g s { s with mem := upd1 (upd1 s.mem 68719478344 3) 68719478440 314606354432 } ∧ upd1 (upd1 s.mem 68719478344 3) 68719478440 314606354432 68719478440 = 314606354432 ∧ upd1 (upd1 s.mem 68719478344 3) 68719478440 314606354432 68719478424 = s.mem 68719478424 ∧
      upd1 (upd1 s.mem 68719478344 3) 68719478440 314606354432 68719484776 = s.mem 68719484776
    rw [← em]
    refine ⟨⟨h.scr (.refl _) o3, ⟨e2, ?_, ?_⟩, .refl _, ?_, fun q q1 q2 => o q (ne_of_toNat (by rw [show (68719478344 : W).toNat = 68719478344 from rfl]; omega)) (ne_of_toNat (by rw [show (68719478440 : W).toNat = 68719478440 from rfl]; omega))⟩, e1, o _ (by decide) (by decide), o _ (by decide) (by decide)⟩
    · show (mm 68719483144).toNat ≤ _; rw [o _ (by decide) (by decide)]; exact hnn
    · show _ ≤ (mm 68719478440).toNat ∧ (mm 68719478440).toNat ≤ _; rw [e1]; decide
    · show RowsI R T nb n (mm 68719478440).toNat Dx mm; rw [e1]; exact hI.scr o3
  obtain ⟨M, eM⟩ : ∃ M, M = s1.mem 68719478424 := ⟨_, rfl⟩
  have hM : M.toNat ≤ 33554432 := by rw [eM, k1]; exact hM
  refine wp_ev (a := M) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some eM.symm)) (wp_ev (a := nw nb) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some p1.rw.bas)) ?_)
  have hle := hI.le
  -- the pool's two words
  have pc : ∀ {a : W}, a.toNat = 68719484736 ∨ a.toNat = 68719484752 → MapB C a 16 := fun {a} h => ⟨by omega, fun t t1 t2 => by have := align8_toNat t; exact hA _ (by omega) (by omega) (by omega)⟩
  have po : ∀ {a : W} {m m' : W → W}, a.toNat = 68719484736 ∨ a.toNat = 68719484752 → (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + 16 → align8 x ≠ c) → m' c = m c) → ∀ q : W, ¬ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484776) → m' q = m q :=
    fun {a m m'} h o q hq => o q fun y y1 y2 e => hq (by have := align8_toNat y; rw [e] at this; omega)
  -- the records in the built-in slots are told
  refine wp_retS ?_
  refine wp_seqI (fun vs t => vs = [1, 0, M] ∧ Lp3 R T nb n Dx Env.empty g s t ∧ t.mem 68719478440 = 314606354432 ∧ t.mem 68719484776 = s.mem 68719484776 ∧ ∀ b, b < nb → PA (nw b) (nw (rdO C s.mem b))) ?_ ?_
  · refine wp_popS (wp_while (fun vs t => ∃ b, vs = [nw nb, nw b, 1, 0, M] ∧ b ≤ nb ∧ Lp3 R T nb n Dx Env.empty g s t ∧ t.mem 68719478440 = 314606354432 ∧ t.mem 68719484776 = s.mem 68719484776 ∧ ∀ b', b' < b → PA (nw b') (nw (rdO C s.mem b'))) ?_
      ⟨0, rfl, Nat.zero_le _, p1, l1, z1, fun b hb => absurd hb (Nat.not_lt_zero _)⟩)
    rintro _ t ⟨b, rfl, hb, pt, lt, zt, hP⟩
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · have : ¬ b < nb := fun c => by simp [(lt_ww (by omega) (by omega)).2 c] at e
      obtain rfl : b = nb := by omega
      exact ⟨rfl, pt, lt, zt, hP⟩
    have hb : b < nb := by
      by_cases c : nw b < nw nb
      · exact (lt_ww (by omega) (by omega)).1 c
      · simp [c] at e
    clear e
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
    have o1 : ∀ q : W, ¬ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484776) → upd1 t.dec.mem 68719484752 (nw b) q = t.mem q := fun q hq => upd1_ne _ _ fun e => hq (by rw [e]; decide)
    refine wp_ev (a := nw (rdO C s.mem b)) ?_ (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
    · rw [← rdO_congr (C := C) (m := s.mem) (i := b) (by omega) pt.od, ← rdO_congr (C := C) (m := t.mem) (i := b) (by omega) fun q q1 q2 => o1 q (by omega)]
      exact (rdO_ld hA _ (by omega)).1
    refine wp_gen (P := fun u => Lp3 R T nb n Dx Env.empty g s u ∧ u.mem 68719478440 = 314606354432 ∧ u.mem 68719484776 = s.mem 68719484776 ∧ u.mem 68719484752 = nw b ∧ u.mem (68719484752 + 8) = nw (rdO C s.mem b)) ?_ fun u ⟨pu, lu, zu, u1, u2⟩ => ?_
    · have o : ∀ q : W, ¬ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484776) → upd1 (upd1 t.dec.mem 68719484752 (nw b)) (68719484752 + 8) (nw (rdO C s.mem b)) q = t.mem q := fun q hq => (upd1_ne _ _ fun e => hq (by rw [e]; decide)).trans (o1 q hq)
      have v2 : upd1 (upd1 t.dec.mem 68719484752 (nw b)) (68719484752 + 8) (nw (rdO C s.mem b)) (68719484752 + 8) = nw (rdO C s.mem b) := upd1_self _ _ _
      have v1 : upd1 (upd1 t.dec.mem 68719484752 (nw b)) (68719484752 + 8) (nw (rdO C s.mem b)) 68719484752 = nw b := (upd1_ne _ _ (show (68719484752 : W) ≠ 68719484752 + 8 by decide)).trans (upd1_self _ _ _)
      exact ⟨pt.scr (.refl _) fun q _ hq => o q hq, (o _ (by decide)).trans lt, (o _ (by decide)).trans zt, v1, v2⟩
    refine wp_seqI (fun vs t => vs = [nw nb, nw b, 1, 0, M] ∧ Lp3 R T nb n Dx Env.empty g s t ∧ t.mem 68719478440 = 314606354432 ∧ t.mem 68719484776 = s.mem 68719484776 ∧ PA (nw b) (nw (rdO C s.mem b))) ?_ ?_
    · refine wp_call_two (hag.same pu.sf.1) (by decide) (pc (.inr rfl)) (by decide) fun hp m2 f2 q3 q4 => wp_pure ?_
      rw [u1, u2] at hp
      have o := po (.inr rfl) q4
      exact ⟨rfl, pu.scr q3 fun q _ hq => o q hq, (o _ (by decide)).trans lu, (o _ (by decide)).trans zu, hp⟩
    rintro _ v ⟨rfl, pv, lv, zv, hp⟩
    refine wp_pure ⟨b + 1, ?_, hb, pv, lv, zv, fun b' hb' => ?_⟩
    · show [nw nb, nw b + 1, 1, 0, M] = _; rw [Txt.nw_succ]
    · by_cases e : b' = b
      · rw [e]; exact hp
      · exact hP b' (by omega)
  rintro _ s2 ⟨rfl, p2, l2, z2, hPA⟩
  -- the order is tested, and the announcement made
  refine wp_call ((srt_wp (s := s2.dec) (nb := nb) (n := n) hA p2.rw.bas p2.rw.num hle (Nat.le_succ_of_le cn) (m := M) hM fun fl t mt ft hfl => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have hfl : fl = 0 ∨ fl = 1 ∧ SrtO (rdO C s.mem) nb n M.toNat := hfl.imp (fun x => x) fun x => ⟨x.1, by
    have h := x.2
    have e : ∀ i, i < M.toNat → rdO C s2.dec.mem i = rdO C s.mem i := fun i hi => rdO_congr (by omega) p2.od
    exact h.congr e⟩
  have pt : Lp3 R T nb n Dx Env.empty g s t := p2.scr (by rw [ft]; exact .refl _) fun q _ _ => by rw [mt]; rfl
  have lt : t.mem 68719478440 = 314606354432 := by rw [mt]; exact l2
  have zt : t.mem 68719484776 = s.mem 68719484776 := by rw [mt]; exact z2
  clear mt ft
  refine wp_ev (a := s.mem 68719484776) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some zt)) (wp_popS ?_)
  refine wp_seqI (fun vs u => vs = [if s.mem 68719484776 = 0 then fl else fl + 2, 1, 0, M] ∧ t = u) ?_ ?_
  · exact wp_ite (fun c => wp_pure ⟨by rw [ite_eq_right c], rfl⟩) fun c => wp_pure ⟨by rw [ite_eq_left (Decidable.not_not.mp c)], rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨F, eF⟩ : ∃ F, F = if s.mem 68719484776 = 0 then fl else fl + 2 := ⟨_, rfl⟩
  rw [← eF]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  refine wp_gen (P := fun u => Lp3 R T nb n Dx Env.empty g s u ∧ u.mem 68719478440 = 314606354432 ∧ u.mem 68719484736 = M ∧ u.mem (68719484736 + 8) = F) ?_ fun u ⟨pu, lu, u1, u2⟩ => ?_
  · have o : ∀ q : W, ¬ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484776) → upd1 (upd1 t.mem 68719484736 M) (68719484736 + 8) F q = t.mem q := fun q hq =>
      (upd1_ne _ _ fun e => hq (by rw [e]; decide)).trans (upd1_ne _ _ fun e => hq (by rw [e]; decide))
    have v2 : upd1 (upd1 t.mem 68719484736 M) (68719484736 + 8) F (68719484736 + 8) = F := upd1_self _ _ _
    have v1 : upd1 (upd1 t.mem 68719484736 M) (68719484736 + 8) F 68719484736 = M := (upd1_ne _ _ (show (68719484736 : W) ≠ 68719484736 + 8 by decide)).trans (upd1_self _ _ _)
    exact ⟨pt.scr (.refl _) fun q _ hq => o q hq, (o _ (by decide)).trans lt, v1, v2⟩
  refine wp_seqI (fun vs t => vs = [F, 1, 0, M] ∧ Lp3 R T nb n Dx Env.empty g s t ∧ t.mem 68719478440 = 314606354432 ∧ PS M F) ?_ ?_
  · refine wp_call_two (hsp.same pu.sf.1) (by decide) (pc (.inl rfl)) (by decide) fun hp m2 f2 q3 q4 => wp_pure ?_
    rw [u1, u2] at hp
    have o := po (.inl rfl) q4
    exact ⟨rfl, pu.scr q3 fun q _ hq => o q hq, (o _ (by decide)).trans lu, hp⟩
  rintro _ s3 ⟨rfl, p3, l3, hPS⟩
  have hMs : s.mem 68719478424 = M := by rw [eM, k1]
  have hAn : Ann C PA PS s.mem nb n := ⟨hPA, fl, hfl.imp (fun x => x) fun x => ⟨x.1, by rw [hMs]; exact x.2⟩, by rw [hMs, ← eF]; exact hPS⟩
  replace hsk := hsk hAn
  replace hQ := hQ hAn
  clear hAn hPA hPS hfl
  nrm
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (R.hE _ _)) fun _ => ?_)
  refine wp_ev (a := nw nb) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some p3.rw.bas)) (wp_ev (a := nw n) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some p3.rw.num)) ?_)
  have fd : ∀ r, r < n → C.dom (align8 (rkrA r + 28)) = true := fun r hr => by
    have := rkrA_28 (r := r) (by omega); have a8 := align8_toNat (rkrA r + 28)
    exact hA _ (by omega) (by omega) (by omega)
  -- the marks are cleared
  refine wp_seqI (fun vs t => vs = [F, 1, 0, M] ∧ Lp3 R T nb n [] Env.empty g s t) ?_ ?_
  · refine wp_popS (wp_while (fun vs t => ∃ j Dy, vs = [nw n, nw j, F, 1, 0, M] ∧ nb ≤ j ∧ j ≤ n ∧ Lp3 R T nb n Dy Env.empty g s t ∧ (∀ r, nb ≤ r → r < j → ∀ fl, ld32 C t.mem (rkrA r + 28) = some fl → fl &&& 2048 = 0)) ?_
      ⟨nb, Dx, rfl, Nat.le_refl _, hle, p3, fun r r1 r2 => absurd r2 (by omega)⟩)
    rintro vs t ⟨j, Dy, rfl, j1, j2, pt, zt⟩
    have nj := nw64 (k := j) (by omega); have nn := nw64 (k := n) (by omega)
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · have hj : ¬ j < n := fun x => by
        have : nw j < nw n := BitVec.lt_def.2 (by omega)
        simp [this] at e
      obtain rfl : j = n := by omega
      exact ⟨rfl, pt.iv, pt.ru, pt.sf, pt.rw.clear zt, pt.od⟩
    · have hj : j < n := by
        by_cases x : nw j < nw n
        · have := BitVec.lt_def.1 x; omega
        · simp [x] at e
      clear e
      nrm
      have e8 := rkrA_28 (r := j) (by omega); have e4 := rkrA_24 (r := j) (by omega); have a8 := align8_toNat (rkrA j + 28)
      obtain ⟨fl, hfl⟩ : ∃ fl, ld32 C t.mem (rkrA j + 28) = some fl := ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left (fd j hj)]⟩
      refine wp_ev (a := fl) hfl ?_
      obtain ⟨m9, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := t.mem) (a := rkrA j + 28) (fl &&& 2047) (by omega) (fd j hj)
      refine wp_upd (m := m9) w1 (wp_pure ⟨j + 1, Dy ++ [(T j).D], ?_, by omega, by omega, ?_, fun r r1 r2 gl hgl => ?_⟩)
      · show [nw n, nw j + 1, F, 1, 0, M] = _; rw [Txt.nw_succ]
      · have al : align8 (rkrA j + 28) = rkrA j + 24 := BitVec.eq_of_toNat_eq (by omega)
        rw [al] at w4
        have ne : ∀ c : W, c.toNat < 309237645312 → m9 c = t.mem c := fun c hc => w4 c (ne_of_toNat (by omega))
        have el := ne 68719478440 (by decide)
        refine ⟨pt.iv.rk (.refl _) fun q _ q2 _ => w4 q (ne_of_toNat (by omega)), pt.ru.keep fun q hq => ne q (by rcases hq with rfl | rfl | rfl | rfl <;> decide), pt.sf, ?_, fun q q1 q2 => (w4 q (ne_of_toNat (by omega))).trans (pt.od q q1 q2)⟩
        show RowsI R T nb n (m9 68719478440).toNat _ m9
        rw [el]
        exact pt.rw.step (v := m9 (rkrA j + 24)) hj rfl (Nat.le_refl _) fun q _ => by
          by_cases e : q = rkrA j + 24
          · rw [e, upd1_self]
          · rw [upd1_ne _ _ e]; exact w4 q e
      · by_cases e : r = j
        · subst e
          have : some gl = some (lo32 (fl &&& 2047)) := hgl.symm.trans w2
          rw [Option.some.inj this]; exact unmark fl
        · have r8 := rkrA_28 (r := r) (by omega)
          exact zt r r1 (by omega) gl ((w3 _ (by omega) (ne_of_toNat (by omega))).symm.trans hgl)
  rintro vs s4 ⟨rfl, p4⟩
  -- one record after the other
  rw [hMs] at ho hsk hQ
  refine wp_seqI (fun vs t => ∃ i, i ≤ M.toNat ∧ (i = 0 ∨ M = N) ∧ (∀ k, k < i → ans (nw k) ≠ 2) ∧ AllG V (Pfx ord i) ∧
    ((vs = [F, 1, nw i, M] ∧ i = M.toNat ∧ ∃ env' g', Lp3 R T nb n (Pfx ord i) env' g' s t) ∨ (vs = [F, 0, nw i, M] ∧ (M = N ∧ ans (nw i) = 2) ∧ i < M.toNat))) ?_ ?_
  · refine wp_while (fun vs t => ∃ i env' g', vs = [F, 1, nw i, M] ∧ i ≤ M.toNat ∧ (i = 0 ∨ M = N) ∧ (∀ k, k < i → ans (nw k) ≠ 2) ∧ AllG V (Pfx ord i) ∧ Stps V Rr Qr Tr pins Env.empty g (Pfx ord i) env' g' ∧ Lp3 R T nb n (Pfx ord i) env' g' s t) ?_
      ⟨0, Env.empty, g, rfl, Nat.zero_le _, .inl rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun i d e => (nomatch e), .nil, p4⟩
    rintro vs t ⟨i, env1, g1, rfl, hi, iN, nst, hG, hS, pt⟩
    have ni := nw64 (k := i) (by omega)
    refine ⟨_, rfl, fun e => ⟨i, hi, iN, nst, hG, .inl ⟨rfl, ?_, env1, g1, pt⟩⟩, fun e => ?_⟩
    · refine Classical.byContradiction fun x => ?_
      have : nw i < M := BitVec.lt_def.2 (by omega)
      simp [this] at e
    have hi : i < M.toNat := by
      by_cases x : nw i < M
      · have := BitVec.lt_def.1 x; omega
      · simp [x] at e
    clear e
    have pt : Lp3 R T nb n (Pfx ord i) env1 g1 s t.dec := pt.scr (.refl _) fun _ _ _ => rfl
    -- whose is it?
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
    refine wp_gen (P := fun t => Lp3 R T nb n (Pfx ord i) env1 g1 s t ∧ t.mem 68719484752 = nw i ∧ t.mem (68719484752 + 8) = M)
      ⟨pt.scr (.refl _) fun q _ hq => (upd1_ne _ _ fun e => hq (by rw [e]; decide)).trans (upd1_ne _ _ fun e => hq (by rw [e]; decide)), by show upd1 (upd1 t.dec.mem 68719484752 (nw i)) (68719484752 + 8) M 68719484752 = nw i; rw [upd1_ne _ _ (by decide), upd1_self], upd1_self (upd1 t.dec.mem 68719484752 (nw i)) (68719484752 + 8) M⟩ fun t0 ⟨pt, a0, a00⟩ => ?_
    refine wp_seqI (fun vs t => vs = [F, 1, nw i, M] ∧ M = N ∧ Lp3 R T nb n (Pfx ord i) env1 g1 s t ∧ t.mem 68719484752 = BitVec.ofNat 64 (ans (nw i)).toNat) ?_ ?_
    · refine wp_call_ans (h1.same pt.sf.1) (by decide) ⟨by decide, fun x t1 t2 => ?_⟩ (by decide) fun qN m2 f2 q3 q5 q4 => wp_pure ⟨rfl, a00.symm.trans qN, ?_, q5.trans (by rw [a0])⟩
      · have t2 : x.toNat < (68719484752 : W).toNat + 16 := t2
        have t1 : (68719484752 : W).toNat ≤ x.toNat := t1
        have := align8_toNat x; have k : (68719484752 : W).toNat = 68719484752 := rfl
        exact hA _ (by omega) (by omega) (by omega)
      · exact pt.scr q3 fun q _ hq => q4 q fun y y1 y2 e => hq (by
          have y2 : y.toNat < (68719484752 : W).toNat + 16 := y2
          have y1 : (68719484752 : W).toNat ≤ y.toNat := y1
          have k : (68719484752 : W).toNat = 68719484752 := rfl
          have := align8_toNat y; rw [e] at this; omega)
    rintro vs t1 ⟨rfl, eN, pt1, a1⟩
    nrm
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (R.hE _ _)) fun _ => ?_)
    obtain ⟨a, ea⟩ : ∃ a, a = BitVec.ofNat 64 (ans (nw i)).toNat := ⟨_, rfl⟩
    have an : a.toNat = (ans (nw i)).toNat := by rw [ea, BitVec.toNat_ofNat]; have := (ans (nw i)).isLt; omega
    refine wp_ev (a := a) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some (a1.trans ea.symm))) (wp_popS ?_)
    refine wp_seqI (fun vs t => vs = [a, F, 1, nw i, M] ∧ t1 = t ∧ a ≠ 2) (wp_ite (fun c => ?_) fun c => wp_pure ⟨rfl, rfl, c⟩) ?_
    · -- stop
      refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨i, Nat.le_of_lt hi, iN, nst, hG, .inr ⟨rfl, ⟨eN, ?_⟩, hi⟩⟩)))
      exact BitVec.eq_of_toNat_eq (by rw [← an, c]; rfl)
    rintro vs t ⟨rfl, rfl, a2⟩
    nrm
    have na2 : ans (nw i) ≠ 2 := fun e => a2 (BitVec.eq_of_toNat_eq (by rw [an, e]; rfl))
    refine wp_seqI (fun vs t => vs = [a, F, 1, nw i, M] ∧ Lp3 R T nb n (Pfx ord i) env1 g1 s t ∧ (t.mem 68719484768 = 0 ↔ ans (nw i) ≠ 0)) ?_ ?_
    · have k : ∀ v : W, Lp3 R T nb n (Pfx ord i) env1 g1 s { t1 with mem := upd1 t1.mem 68719484768 v } := fun v => pt1.scr (.refl _) fun q _ hq => upd1_ne _ _ fun e => hq (by rw [e]; decide)
      refine wp_ite (fun c => wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, k _, ?_⟩)) fun c => wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, k _, ?_⟩)
      · show upd1 t1.mem 68719484768 _ 68719484768 = 0 ↔ _
        exact ⟨fun e => absurd ((upd1_self t1.mem 68719484768 1).symm.trans e) (by decide), fun e => absurd (BitVec.eq_of_toNat_eq (by rw [← an, c]; rfl)) e⟩
      · show upd1 t1.mem 68719484768 _ 68719484768 = 0 ↔ _
        rw [upd1_self]
        exact ⟨fun _ e => c (BitVec.eq_of_toNat_eq (by rw [an, e]; rfl)), fun _ => rfl⟩
    rintro vs t2 ⟨rfl, pt2, a2⟩
    nrm
    have ro : (311921999872 + nw i <<< (2 : Nat) : W).toNat = 311921999872 + 4 * i := by rw [BitVec.toNat_add, shl_nat, ni, show (311921999872 : W).toNat = 311921999872 from rfl]; omega
    have a8 := align8_toNat (311921999872 + nw i <<< (2 : Nat))
    obtain ⟨w, hw⟩ : ∃ w, ld32 C t2.mem (311921999872 + nw i <<< (2 : Nat)) = some w := ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left (hA _ (by omega) (by omega) (by omega))]⟩
    have od : ∀ r, r < n → w = nw r → (T r).D = ord i := fun r hr e => by
      have := ho i w hi ((ld32_congr (by omega) (pt2.od _ (by omega) (by omega))).symm.trans hw)
      rwa [e, nw64 (by omega)] at this
    refine wp_ev (a := w) hw ?_
    have pt3 : Lp3 R T nb n (Pfx ord i) env1 g1 s t2.dec := pt2.scr (.refl _) fun _ _ _ => rfl
    rw [Fd_rk_run R.hctx]
    refine wp_seqS (wp_call ((run3_wp (s := t2.dec) (T := T) (nb := nb) (n := n) (Ds := Pfx ord i) (K := StpM V Rr Qr Tr pins (ans (nw i) ≠ 0))
      (Q := fun _ s' => ∃ env' g', AllG V (Pfx ord (i + 1)) ∧ Stps V Rr Qr Tr pins Env.empty g (Pfx ord (i + 1)) env' g' ∧ Lp3 R T nb n (Pfx ord (i + 1)) env' g' s s') pt3.iv pt3.ru pt3.rw ?_ ?_).imp (fun _ s5 ⟨env2, g2, u0, u1, u2⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    · intro r hr ew s1 kd i1 i2 i3 i4 ⟨fl, i5, i6⟩
      have e8 := rkrA_28 (r := r) (by omega); have b8 := align8_toNat (rkrA r + 28)
      have eo : s1.mem 68719484768 = t2.mem 68719484768 := i4 _ (by unfold Pr3; decide)
      refine (hR r hr (Pfx ord i) env1 g1 s1 kd hS hG (fun c => ?_) i1 i2 i3 ⟨fl, (ld32_congr (by omega) (i4 _ (by unfold Pr3; omega))).trans i5, i6⟩).imp (fun _ s2 ⟨e', g', ⟨v1, v2⟩, v3⟩ => ⟨e', g', ⟨v1, fun c => v2 (eo.trans (a2.2 c))⟩, v3⟩) fun _ _ _ x => x
      rw [od r hr ew]
      exact hsk i hi eN (Classical.byContradiction fun x => c (eo.trans (a2.2 x))) hG
    · intro r hr ew s' env2 g2 ⟨i1, i1'⟩ i2 i3 i4 i5 i6
      rw [od r hr ew] at i1 i1' i5
      refine ⟨env2, g2, ?_, ?_, i2, i3, pt3.sf.trans i4, ?_, fun q q1 q2 => (i6 q ⟨by unfold Kp3; omega, by omega, by omega, by omega, by omega⟩ (by omega)).trans (pt3.od q q1 q2)⟩
      · rw [Pfx.succ]
        refine hG.snoc ?_
        by_cases c : ans (nw i) = 0
        · exact hsk i hi eN c hG
        · obtain ⟨L, hS⟩ := hS
          obtain ⟨L', hs⟩ := i1' c
          exact NM.L2.own_good hK hg hg0 hS hG hs
      · rw [Pfx.succ]; exact hS.snoc i1
      · rw [Pfx.succ]; exact i5
    · refine wp_pure ⟨i + 1, env2, g2, by show [F, 1, nw i + 1, M] = _; rw [Txt.nw_succ], hi, .inr eN, fun k hk => ?_, u0, u1, u2⟩
      by_cases c : k = i
      · rw [c]; exact na2
      · exact nst k (by omega)
  rintro vs s5 ⟨i, hi, iN, nst, hG, ⟨rfl, eM', env1, g1, p5⟩ | ⟨rfl, st2, lt⟩⟩
  rotate_left
  · -- the process was stopped
    nrm
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_seqI (fun _ _ => True) (wp_pure trivial) fun _ t _ => wp_pure (hQ t i hi iN nst (.inr st2) hG fun e => absurd e (by omega)))
  nrm
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gen (P := fun t => Lp3 R T nb n (Pfx ord i) env1 g1 s t) (p5.scr (.refl _) fun q hq _ => upd1_ne _ _ hq) fun s6 p6 => ?_
  -- every record of the input is marked
  refine wp_seqI (fun _ t => Lp3 R T nb n (Pfx ord i) env1 g1 s t ∧ ∀ r, nb ≤ r → r < n → ∃ fl, ld32 C t.mem (rkrA r + 28) = some fl ∧ fl &&& 2048 ≠ 0) ?_ fun _ t ⟨pt, mt⟩ => wp_pure (hQ t i hi iN nst (.inl eM') hG fun _ => pt.rw.all mt)
  refine wp_ev (a := nw nb) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some p6.rw.bas)) (wp_ev (a := nw n) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some p6.rw.num)) ?_)
  refine wp_popS (wp_while (fun vs t => ∃ j, vs = [nw n, nw j, F, 1, nw i, M] ∧ nb ≤ j ∧ j ≤ n ∧ Lp3 R T nb n (Pfx ord i) env1 g1 s t ∧ ∀ r, nb ≤ r → r < j → ∃ fl, ld32 C t.mem (rkrA r + 28) = some fl ∧ fl &&& 2048 ≠ 0) ?_
    ⟨nb, rfl, Nat.le_refl _, hle, p6, fun r r1 r2 => absurd r2 (by omega)⟩)
  rintro vs t ⟨j, rfl, j1, j2, pt, zt⟩
  have nj := nw64 (k := j) (by omega); have nn := nw64 (k := n) (by omega)
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · have hj : ¬ j < n := fun x => by
      have : nw j < nw n := BitVec.lt_def.2 (by omega)
      simp [this] at e
    obtain rfl : j = n := by omega
    exact ⟨pt, zt⟩
  · have hj : j < n := by
      by_cases x : nw j < nw n
      · have := BitVec.lt_def.1 x; omega
      · simp [x] at e
    clear e
    nrm
    have e8 := rkrA_28 (r := j) (by omega)
    obtain ⟨fl, hfl⟩ : ∃ fl, ld32 C t.mem (rkrA j + 28) = some fl := ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left (fd j hj)]⟩
    refine wp_ev (a := fl) hfl (wp_ite (fun _ => wp_throw (R.hE _ _)) fun c => wp_pure ⟨j + 1, ?_, by omega, by omega, pt.scr (.refl _) fun _ _ _ => rfl, fun r r1 r2 => ?_⟩)
    · show [nw n, nw j + 1, F, 1, nw i, M] = _; rw [Txt.nw_succ]
    · by_cases e : r = j
      · subst e; exact ⟨fl, hfl, c⟩
      · exact zt r r1 (by omega)
end

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.runall_wp
