import ConPanqueque.Lift.Checker.BkRm
import ConPanqueque.Lift.Checker.BkOq
import ConPanqueque.NM.Blk.Inds

/-!
# the parameters of the members

The arena from `b` on belongs to the functions of the phase; below lie the array of the openings (`I_MPAR`) and the
telescope of the queries.  **`Kx.Lw`**: later, with the arena from `b` as it was.  **`Kx.Phw`**: the state of the phase
with the array of the openings.  **`Kx.Phw.par`**: `ind_member_params` = `openPisAtFvars` at 0.
**`Kx.Phw.const`**, **`Kx.Phw.eq`**, **`Kx.Phw.push`**: a header check, a comparison, one more constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ Asked)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s'' : St σ}

theorem Fd_ix_open_pis (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 111, 112, 101, 110, 95, 112, 105, 115]) [a, b, c, d] = Nm.l_ix_open_pis C a b c d := by unfold Fd; rw [Nm.F_ix_open_pis hctx]; rfl
theorem Fd_ix_inst_pis (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 105, 110, 115, 116, 95, 112, 105, 115]) [a, b, c, d] = Nm.l_ix_inst_pis C a b c d := by unfold Fd; rw [Nm.F_ix_inst_pis hctx]; rfl
theorem Fd_memPar (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 109, 101, 109, 98, 101, 114, 95, 112, 97, 114, 97, 109, 115]) [a] = Nm.l_ind_member_params C a := by unfold Fd; rw [Nm.F_ind_member_params hctx]; rfl

/-! ### Later, with the arena from `b` as it was -/

/-- **Later, with the arena from `b` as it was.** -/
structure Kx.Lw (b : Nat) (Z S : W → Prop) (x : Kx V G g0 s) (y : Kx V G g0 s') : Prop where
  lt : x.Lt 0 Z S y
  ar : ∀ q, Arn q → b ≤ q.toNat → q.toNat < x.top → s'.mem q = s.mem q

variable {b : Nat} {Z Z' S S' : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} {z : Kx V G g0 s''}

theorem Kx.Lt.lw {k : Nat} (h : x.Lt k Z S y) (hk : x.top ≤ k) : x.Lw b Z S y :=
  ⟨h.mono (Nat.zero_le _) (fun _ q => q) fun _ q => q, fun q q1 _ q3 => h.le.ar q q1 (Nat.lt_of_lt_of_le q3 hk)⟩

theorem Kx.Lw.refl (x : Kx V G g0 s) : x.Lw b Z S x := ⟨.refl _, fun _ _ _ _ => rfl⟩

theorem Kx.Lw.trans (h : x.Lw b Z S y) (h' : y.Lw b Z S z) : x.Lw b Z S z :=
  ⟨h.lt.trans h'.lt (Nat.le_refl _), fun q q1 q2 q3 => (h'.ar q q1 q2 (Nat.lt_of_lt_of_le q3 h.lt.top)).trans (h.ar q q1 q2 q3)⟩

theorem Kx.Lw.mono (h : x.Lw b Z S y) (hz : ∀ q, Z q → Z' q) (hS : ∀ q, S q → S' q) : x.Lw b Z' S' y := ⟨h.lt.mono (Nat.le_refl _) hz hS, h.ar⟩

/-- A half word of the arena from `b` on. -/
theorem Kx.Lw.rd (h : x.Lw b Z S y) (b8 : b % 8 = 0) {a : W} (h4 : a.toNat % 4 = 0) (h0 : 283467841536 ≤ a.toNat) (h1 : b ≤ a.toNat) (h2 : a.toNat < x.top) : ld32 C s'.mem a = ld32 C s.mem a := by
  have := align8_toNat a; have := x.th; have := x.t8
  exact ld32_congr h4 (h.ar _ (by unfold Arn; omega) (by omega) (by omega))

theorem Kx.Lw.ts (h : x.Lw b Z S y) (b8 : b % 8 = 0) {p : W} {ts : List Expr} (hd : x.Ts p ts) (hb : b ≤ p.toNat) : y.Ts p ts := by
  obtain ⟨ws, h1, h2⟩ := hd
  refine ⟨ws, fun j hj => ?_, h.lt.le.dens h2⟩
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1 j hj
  have hx := x.th
  have e := ad4_toNat (p := p) (i := j) (by omega)
  exact ⟨⟨a1, a2, Nat.le_trans a3 h.lt.top⟩, (h.rd b8 (by omega) (by omega) (by omega) (by omega)).trans a4⟩

/-- **Levels in an array** with room for `n`. -/
def Kx.La (x : Kx V G g0 s) (p : W) (n : Nat) (us : List Level) : Prop := x.Buf p n ∧ us.length ≤ n ∧ ∀ j (h : j < us.length), ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ x.Lv w us[j]

theorem Kx.Lw.la (h : x.Lw b Z S y) (b8 : b % 8 = 0) {p : W} {n : Nat} {us : List Level} (hd : x.La p n us) (hb : b ≤ p.toNat) : y.La p n us := by
  obtain ⟨⟨a1, a2, a3⟩, h1, h2⟩ := hd
  have hx := x.th
  refine ⟨⟨a1, a2, Nat.le_trans a3 h.lt.top⟩, h1, fun j hj => ?_⟩
  obtain ⟨w, w1, w2⟩ := h2 j hj
  have e := ad4_toNat (p := p) (i := j) (by omega)
  exact ⟨w, (h.rd b8 (by omega) (by omega) (by omega) (by omega)).trans w1, h.lt.le.lv w2⟩

theorem Kx.Lv.lt32 {x : Kx V G g0 s} {w : W} {u : Level} (h : x.Lv w u) : w.toNat < 2 ^ 32 := by
  obtain ⟨j, rfl, hj, -⟩ := h
  have hj26 : j < 2 ^ 32 := by have := x.Q.inv.pre.rep.1.lv.cap; omega
  rw [nw_toNat hj26]; exact hj26

/-- **One more level.** -/
theorem Kx.La.put {x : Kx V G g0 s} {p : W} {n : Nat} {us : List Level} (h : x.La p n us) (hn : us.length < n) {w : W} {u : Level} (hw : x.Lv w u) {k : Nat} (hk : k ≤ p.toNat / 8 * 8) {Z : W → Prop} :
    ∃ m', ConPanqueque.Lift.st32 C s.mem (ad4 p us.length) w = some m' ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), x.Le k Z y ∧ y.top = x.top ∧ y.La p n (us ++ [u]) := by
  obtain ⟨⟨a1, a2, a3⟩, h1, h2⟩ := h
  have hx := x.th
  have e : ∀ {j}, j < n → (ad4 p j).toNat = p.toNat + 4 * j := fun {j} hj => ad4_toNat (by omega)
  have en := e hn
  obtain ⟨m', e1, e2, e3, y, y1, y2, -⟩ := x.st32 (Z := Z) (k := k) (a := ad4 p us.length) w (by omega) (by omega) (by omega) (by omega)
  refine ⟨m', e1, y, y1, y2, ⟨a1, a2, by rw [y2]; exact a3⟩, by rw [List.length_append]; exact hn, fun j hj => ?_⟩
  rw [List.length_append] at hj
  have hj : j < us.length + 1 := hj
  by_cases q : j = us.length
  · subst q
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨w, e2.trans (congrArg some (lo32_of hw.lt32)), y1.lv hw⟩
  · have hj : j < us.length := by omega
    rw [List.getElem_append_left hj]
    obtain ⟨v, v1, v2⟩ := h2 j hj
    have ej := e (j := j) (by omega)
    exact ⟨v, (e3 _ (by omega) fun q => by have := congrArg BitVec.toNat q; omega).trans v1, y1.lv v2⟩

/-- **A store of a word in the arena.** -/
theorem Kx.stA (x : Kx V G g0 s) {a : W} (v : W) (h8 : a.toNat % 8 = 0) (h1 : 283467841536 ≤ a.toNat) (h2 : a.toNat < 287762808832) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), x.Le a.toNat NoW y ∧ y.top = x.top := by
  refine ⟨st64_dom (G.hA a h8 (by omega) (by omega)), ?_⟩
  obtain ⟨y, y1, y2, -⟩ := x.pln (s' := ⟨upd1 s.mem a v, s.clock, s.ffi⟩) (Z := fun q => q = a) (k := a.toNat) (.refl _) (fun q hq => upd1_ne _ _ hq) (fun q hq => by subst hq; unfold Pln Cel BvW; omega) fun q hq _ => by subst hq; exact Nat.le_refl _
  exact ⟨y, { y1 with ps := fun q q1 _ => y1.ps q q1 fun e => by subst e; unfold Pst at q1; omega, se := fun _ => y1.se fun e => by have hs : (292057776656 : W).toNat = 292057776656 := rfl; rw [e] at hs; omega }, y2⟩

/-! ### The state with the openings -/

/-- **The telescope `T` opened at its `np` parameters**: the array of the variables, or 0 where it has fewer binders. -/
def Kx.Opn (x : Kx V G g0 s) (b np : Nat) (T : Expr) (o : W) : Prop :=
  (o = 0 ∧ openPisAtFvars np T 0 = none) ∨ (o ≠ 0 ∧ b ≤ o.toNat ∧ o.toNat < 2 ^ 40 ∧ ∃ fvs R, openPisAtFvars np T 0 = some (fvs, R) ∧ x.Ts o fvs ∧ x.Buf o fvs.length)

theorem Kx.Lw.opn (h : x.Lw b Z S y) (b8 : b % 8 = 0) {np : Nat} {T : Expr} {o : W} (hd : x.Opn b np T o) : y.Opn b np T o :=
  hd.imp id fun ⟨a1, a2, a3, fvs, R, a4, a5, a6⟩ => ⟨a1, a2, a3, fvs, R, a4, h.ts b8 a5 a2, a6.1, a6.2.1, Nat.le_trans a6.2.2 h.lt.top⟩

/-- A cell of the array of the openings. -/
def Kx.Mpe (x : Kx V G g0 s) (b np : Nat) (T : Expr) (v : W) : Prop := v = 0 ∨ ∃ o : W, v = o + 1 ∧ x.Opn b np T o

/-- The cells with the addresses of the two arrays: the openings, the members' names. -/
def MpA (q : W) : Prop := q = 292057776368 ∨ q = 292057776272

/-- **The array of the openings**, behind the array of the members' names: below the telescope of the queries, which is below `b`. -/
structure Kx.Mpr (x : Kx V G g0 s) (B : BlE) (cv : List Expr) (p : W) (cap b : Nat) : Prop where
  b8 : b % 8 = 0
  bt : b ≤ x.top
  tb : p.toNat + 8 * (cap + 1) ≤ b
  ar : ∃ mp : W, s.mem 292057776368 = mp ∧ mp.toNat % 8 = 0 ∧ 283467841536 ≤ mp.toNat ∧ mp.toNat + 8 * B.tys.length ≤ p.toNat ∧ ∀ i (h : i < cv.length), i < B.tys.length → x.Mpe b B.np cv[i] (s.mem (pr8 mp i))
  mn : ∃ a : W, s.mem 292057776272 = a ∧ x.Nma a B.names ∧ a.toNat + 4 * B.names.length ≤ (s.mem 292057776368).toNat ∧ (s.mem 292057776368).toNat ≤ p.toNat ∧ (s.mem 292057776368).toNat % 8 = 0

/-- The parameters of the last header check are the block's. -/
def QlK (m : W → W) : Prop := m 292057776672 = m 292057776192 ∧ m 292057776680 = m 292057776200

/-- The cells of the array and of the last header check. -/
def MpC (q : W) : Prop := MpA q ∨ q = 292057776672 ∨ q = 292057776680

/-- **The state of the block phase** with the openings of the members' parameters. -/
structure Kx.Phw (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (F : Name → Nat → W) (cv : List Expr) (p : W) (cap : Nat) (es : List QE) (b : Nat) : Prop where
  ph : x.Phs pl B ns F cv p cap es
  mp : x.Mpr B cv p cap b
  ql : es ≠ [] → QlK s.mem

variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

theorem Kx.Mpr.move (h : x.Mpr B cv p cap b) (hl : x.Lw b Z S y) (hlo : ∀ q, Arn q → q.toNat < p.toNat → s'.mem q = s.mem q) (hZ : ∀ q, Z q → ¬ MpA q) : y.Mpr B cv p cap b := by
  obtain ⟨mp, m1, m2, m3, m4, m5⟩ := h.ar
  have := h.tb; have := h.bt; have := x.th
  have c1 : s'.mem 292057776368 = s.mem 292057776368 := hl.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) fun q => hZ _ q (.inl rfl)
  have c2 : s'.mem 292057776272 = s.mem 292057776272 := hl.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) fun q => hZ _ q (.inr rfl)
  have hmn : ∃ a : W, s'.mem 292057776272 = a ∧ y.Nma a B.names ∧ a.toNat + 4 * B.names.length ≤ (s'.mem 292057776368).toNat ∧ (s'.mem 292057776368).toNat ≤ p.toNat ∧ (s'.mem 292057776368).toNat % 8 = 0 := by
    rw [c1, c2]
    obtain ⟨a, a1, ⟨⟨k1, k2, k3⟩, k4⟩, a3, a4, a5⟩ := h.mn
    refine ⟨a, a1, ⟨⟨k1, k2, Nat.le_trans k3 hl.lt.top⟩, fun j hj => ?_⟩, a3, a4, a5⟩
    obtain ⟨w, w1, w2⟩ := k4 j hj
    have e := ad4_toNat (p := a) (i := j) (by omega)
    have e8 := align8_toNat (ad4 a j)
    exact ⟨w, (ld32_congr (by omega) (hlo _ (by unfold Arn; omega) (by omega))).trans w1, hl.lt.le.nm w2⟩
  refine ⟨h.b8, Nat.le_trans h.bt hl.lt.top, h.tb, ⟨mp, c1.trans m1, m2, m3, m4, fun i hi hn => ?_⟩, hmn⟩
  by_cases c : 2 ^ 31 ≤ i
  · omega
  have e := (pr8_nat (p := mp) (j := i) (by omega) (by omega)).1
  rw [hlo _ (by unfold Arn; omega) (by omega)]
  exact (m5 i hi hn).imp id fun ⟨o, o1, o2⟩ => ⟨o, o1, hl.opn h.b8 o2⟩

/-- **The state stays.** -/
theorem Kx.Phw.move (h : x.Phw pl B ns F cv p cap es b) (hl : x.Lt x.top Z S y) (hZ : ∀ q, Z q → ¬ PhC q ∧ ¬ ImW q ∧ ¬ MpA q) (hS : ∀ q, S q → ¬ PhS B pl q ∧ ¬ Col 292058824704 8 B.tys.length q) (hq : es ≠ [] → QlK s'.mem) :
    y.Phw pl B ns F cv p cap es b :=
  ⟨h.ph.move hl (Nat.le_refl _) (fun q a => ⟨(hZ q a).1, (hZ q a).2.1⟩) hS,
   h.mp.move (hl.lw (Nat.le_refl _)) (fun q q1 q2 => hl.le.ar q q1 (by have := h.mp.tb; have := h.mp.bt; omega)) fun q z => (hZ q z).2.2, hq⟩

theorem Kx.Phw.le (h : x.Phw pl B ns F cv p cap es b) (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q) : y.Phw pl B ns F cv p cap es b := by
  have c : ∀ q, Pst q → (q = 292057776672 ∨ q = 292057776680 ∨ LpZ q) → s'.mem q = s.mem q := fun q q1 q2 => hl.ps q q1 fun z => by
    rcases q2 with q2 | q2 | q2
    · exact (hZ q z).2.2.2 (.inr (.inl q2))
    · exact (hZ q z).2.2.2 (.inr (.inr q2))
    · exact (hZ q z).1 (.inr (.inl q2))
  refine h.move (S := fun _ => False) (hl.lt fun q z => (hZ q z).2.2.1) (fun q z => ⟨(hZ q z).1, (hZ q z).2.1, fun e => (hZ q z).2.2.2 (.inl e)⟩) (fun _ q => q.elim) fun q => ⟨?_, ?_⟩
  · exact (c _ (by unfold Pst; decide) (.inl rfl)).trans ((h.ql q).1.trans (c _ (by unfold Pst; decide) (.inr (.inr (.inr (.inr (.inl rfl)))))).symm)
  · exact (c _ (by unfold Pst; decide) (.inr (.inl rfl))).trans ((h.ql q).2.trans (c _ (by unfold Pst; decide) (.inr (.inr (.inr (.inr (.inr rfl)))))).symm)

theorem Kx.Phw.no (h : x.Phw pl B ns F cv p cap es b) (hl : x.Le x.top NoW y) : y.Phw pl B ns F cv p cap es b := h.le hl fun _ q => q.elim

/-! ### Questions -/

/-- **The telescope of the queries, for a comparison.** -/
theorem Kx.Phs.qb {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) (hq : QlK s.mem) : ∃ Lp, QB x (qC es) (qT es) p (s.mem 292057776192) (s.mem 292057776200) Lp := by
  obtain ⟨Lp, l1, l2, l3, l4⟩ := h.lpb
  have st : ∀ i, i < Lp.length → x.Sty (align8 (ad4 (s.mem 292057776192) i)) := fun i hi => .inr (.inr (l4 i hi))
  exact ⟨Lp, h.tl.toQB h.im h.f8 h.s0 ⟨hq.1, hq.2, l2, fun i hi => (st i hi).kpa⟩ st⟩

theorem CsZ.mpa {q : W} (h : CsZ q) : ¬ MpA q := by
  unfold CsZ QsW at h; unfold MpA
  rcases h with rfl | rfl | rfl <;> decide

/-- **A header check.** -/
theorem Kx.Phw.const (h : x.Phw pl B ns F cv p cap es b) (Y : Gy G) {c ty : W} {n : Name} {t : Expr} (hc : x.Nm c n) (hcn : c.toNat < G.nnm) (hd : x.D ty t) :
    wp (Fd C Nm.prog (nm [113, 95, 99, 111, 110, 115, 116]) [c, ty, s.mem 292057776192, s.mem 292057776200]) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top CsZ y ∧ y.Phw pl B ns F cv p cap es b ∧ QlK s'.mem ∧ CvS G.env n B.lps t ∧ ∀ m, y.P m → x.P m ∧ CvQ G.env m.M (qC es) (qT es) B.lps t) X s := by
  rw [Fd_q_const G.hctx]
  refine (h.ph.const Y hc hcn hd).imp (fun _ s1 ⟨y, y1, y2, y3, ⟨Lp, y4⟩, y5⟩ => ?_) fun _ _ _ q => q
  have c : ∀ q, (q = 292057776192 ∨ q = 292057776200) → s1.mem q = s.mem q := fun q hq => y1.ps q (by rcases hq with rfl | rfl <;> (unfold Pst; decide)) fun z => by
    unfold CsZ QsW at z; rcases hq with rfl | rfl <;> revert z <;> decide
  have hq : QlK s1.mem := ⟨y4.lp.p.trans (c _ (.inl rfl)).symm, y4.lp.n.trans (c _ (.inr rfl)).symm⟩
  exact ⟨y, y1, h.move (S := fun _ => False) (y1.lt fun q z => z.ph.2.2) (fun q z => ⟨z.ph.1, z.ph.2.1, z.mpa⟩) (fun _ q => q.elim) fun _ => hq, hq, y3, y5⟩

theorem QsW.phw {q : W} (h : QsW q) : ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q := by
  have c : CsZ q := .inr (.inr h)
  exact ⟨c.ph.1, c.ph.2.1, c.ph.2.2, by unfold QsW at h; subst h; unfold MpC MpA; decide⟩

/-- **A comparison.** -/
theorem Kx.Phw.eq (h : x.Phw pl B ns F cv p cap es b) (hq : QlK s.mem) (Y : Gy G) {a c : W} {A D : Expr} (ha : x.D a A) (hb : x.D c D) :
    wp (Fd C Nm.prog (nm [113, 95, 101, 113]) [a, c]) (fun r s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ y.Phw pl B ns F cv p cap es b ∧ QlK s'.mem ∧
      ∀ m, y.P m → x.P m ∧ (r ≠ 0 → A = D ∨ ∃ cx d us, Asked G.env m.M (qC es) (qT es) cx d 1 us A D)) X s := by
  rw [Fd_q_eq G.hctx]
  obtain ⟨Lp, hB⟩ := h.ph.qb hq
  refine (x.qEq Y hB ha hb).imp (fun r s1 ⟨y, y1, _, y3⟩ => ⟨y, y1, h.le y1 fun q z => z.phw, ?_, y3⟩) fun _ _ _ q => q
  have c : ∀ q, Pst q → ¬ QsW q → s1.mem q = s.mem q := fun q q1 q2 => y1.ps q q1 q2
  exact ⟨(c _ (by unfold Pst; decide) (by unfold QsW; decide)).trans (hq.1.trans (c _ (by unfold Pst; decide) (by unfold QsW; decide)).symm),
    (c _ (by unfold Pst; decide) (by unfold QsW; decide)).trans (hq.2.trans (c _ (by unfold Pst; decide) (by unfold QsW; decide)).symm)⟩

/-- The words of a push. -/
def PuZ (q : W) : Prop := TlC q ∨ ImW q

/-- **One more constant.** -/
theorem Kx.Phw.push (h : x.Phw pl B ns F cv p cap es b) (hq : QlK s.mem) (hc : es.length < cap) {c ty l : W} {e : QE} (h1 : x.Nm c e.nm) (h2 : x.D ty e.ty) (h3 : x.Ls l e.ls) :
    wp (Nm.l_q_push C c ty l) (fun _ s' => ∃ y : Kx V G g0 s', x.Lw b PuZ NoW y ∧ y.Phw pl B ns (imSet F e.nm 8 (nw (es.length + 1))) cv p cap (es ++ [e]) b ∧ QlK s'.mem ∧ ∀ e' ∈ es, e'.nm ≠ e.nm) X s := by
  refine (x.qPush h.ph.tl hc h.ph.im h1 h2 h3).imp (fun _ s1 ⟨y, y1, y2, y3, y4, y5, y6⟩ => ?_) fun _ _ _ q => q
  have hn := qC_new (es := es) (by have := h.ph.tl.pl; have := h.ph.tl.le; have := x.th; omega) ((h.ph.f8 _).symm.trans y6)
  have nPu : ∀ q, PuZ q → ¬ TbA q := fun q z t => by
    rcases z with z | z
    · unfold TlC at z; unfold TbA at t; rcases z with rfl | rfl <;> revert t <;> decide
    · have := ownIm z; unfold TbA at t; omega
  have hl : x.Lt p.toNat PuZ (fun _ => False) y := y1.lt nPu
  have hw : x.Lw b PuZ (fun _ => False) y := ⟨hl.mono (Nat.zero_le _) (fun _ q => q) fun _ q => q, fun q q1 q2 _ => y5 q q1 (Nat.le_trans h.mp.tb q2)⟩
  have hZ : ∀ q, PuZ q → ¬ PhK q ∧ ¬ MpC q := fun q z => by
    rcases z with z | z
    · unfold TlC at z; rcases z with rfl | rfl <;> (unfold PhK TbC LpZ ElZ MpC MpA; decide)
    · exact ⟨fun k => (PhK.ph k).ntb.2.2 z, fun k => by have := ownIm z; unfold MpC MpA at k; rcases k with (rfl | rfl) | rfl | rfl <;> revert this <;> decide⟩
  have c : ∀ q, Pst q → ¬ PuZ q → s1.mem q = s.mem q := fun q q1 q2 => y1.ps q q1 q2
  have hq' : QlK s1.mem := by
    have l : ∀ q, LpZ q → ¬ PuZ q := fun q q1 q2 => (hZ q q2).1 (.inr (.inl q1))
    have l' : ∀ q, MpC q → ¬ PuZ q := fun q q1 q2 => (hZ q q2).2 q1
    exact ⟨(c _ (by unfold Pst; decide) (l' _ (.inr (.inl rfl)))).trans (hq.1.trans (c _ (by unfold Pst; decide) (l _ (.inr (.inr (.inl rfl))))).symm),
      (c _ (by unfold Pst; decide) (l' _ (.inr (.inr rfl)))).trans (hq.2.trans (c _ (by unfold Pst; decide) (l _ (.inr (.inr (.inr rfl))))).symm)⟩
  refine ⟨y, hw.mono (fun _ q => q) fun _ q => q.elim, ⟨h.ph.moveG hl (fun q z => (hZ q z).1) (fun _ q => q.elim) h.ph.cvl (fun i hi => ?_) y4 (fun n => ?_) (fun n => ?_) y3, h.mp.move hw (fun q q1 q2 => y1.ar q q1 q2) fun q z k => (hZ q z).2 (.inl k), fun _ => hq'⟩, hq', hn⟩
  · obtain ⟨w, w1, w2⟩ := h.ph.cv i hi
    have hnt := h.ph.tab.ntl
    have n := row_num (T := 292058824704) (i := i) (o := 8) (.inl rfl) (by have := h.ph.cvl; omega) (fun _ => by have := h.ph.cvl; omega) (by decide)
    exact ⟨w, (hl.hw _ (n.2.1 (by decide)) n.2.2 fun q => q).trans w1, y1.den w2⟩
  · unfold imSet; rw [ite_eq_right fun q => absurd q.2 (by decide)]; exact h.ph.f1 n
  · unfold imSet
    rw [qC_push hn]
    by_cases e' : n = e.nm
    · rw [ite_eq_left ⟨e', rfl⟩, ite_eq_left e']; rfl
    · rw [ite_eq_right fun q => e' q.1, ite_eq_right e']; exact h.ph.f8 n

/-! ### The parameters of a member -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_member_params`.** -/
theorem Kx.Phw.par (h : x.Phw pl B ns F cv p cap es b) {i : Nat} (hi : i < B.tys.length) :
    wp (Nm.l_ind_member_params C (nw i)) (fun o s' => ∃ y : Kx V G g0 s', x.Lw b NoW NoW y ∧ y.Phw pl B ns F cv p cap es b ∧ (QlK s.mem → QlK s'.mem) ∧ y.Opn b B.np (cv[i]'(h.ph.cvl ▸ hi)) o) X s := by
  have hnt := h.ph.tab.ntl
  have hnp := h.ph.tab.npl
  have hcl := h.ph.cvl
  have hci : i < cv.length := hcl ▸ hi
  have b8 := h.mp.b8; have bt := h.mp.bt; have tb := h.mp.tb; have xt := x.th
  obtain ⟨mp, m1, m2, m3, m4, m5⟩ := h.mp.ar
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have ea := (pr8_nat (p := mp) (j := i) (by omega) (by omega)).1
  dsimp only [Nm.l_ind_member_params, Nm.s_ind_member_params]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some m1)) (wp_ev (a := s.mem (pr8 mp i)) (ld64_dom (G.hA _ (by show (pr8 mp i).toNat % 8 = 0; omega) (by show _ ≤ (pr8 mp i).toNat; omega) (by show (pr8 mp i).toNat < _; omega))) ?_)
  refine wp_ite (fun v0 => ?_) fun v0 => ?_
  · refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.np)) (wp_retS ?_)
    rw [show nw B.np + 1 = nw (B.np + 1) by rw [← nwA]; rfl]
    refine wp_call ((x.dec.room (n := B.np + 1) (by omega)).imp (fun out s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
    have y2 : out.toNat = x.top := y2
    have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
    have hy := h.no xy
    obtain ⟨ty, t1, t2⟩ := hy.ph.cv i hci
    refine wp_ev t1 (wp_popS ?_)
    show wp (PM.call (Fd C Nm.prog _ [nw B.np, ty, nw 0, out]) _ _) _ _ _
    rw [Fd_ix_open_pis G.hctx]
    obtain ⟨c1, c2, c3⟩ := y3
    have xt8 := x.t8; have xtl := x.tl
    refine wp_call ((y.dec.openPis (n := B.np) (i := 0) (by omega) (by decide) ((y.le_dec (k := 0) (Z := NoW)).den t2) (out := out) ⟨c1, c2, by show _ ≤ y.top; omega⟩ (k := x.top) (by omega)).imp (fun r s2 ⟨z, z1, z2⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
    have xz : x.Le x.top NoW z := (xy.trans y.le_dec (Nat.le_refl _)).trans z1 (Nat.le_refl _)
    have hz := h.no xz
    have mz : s2.mem 292057776368 = mp := (xz.ps _ (by unfold Pst; decide) id).trans m1
    have fin : ∀ o : W, z.Opn b B.np cv[i] o → wp (PM.upd (fun x => ConPanqueque.Lift.st64 C x (pr8 mp i) (o + 1)) (PM.pure (SR.retv o))) (popQ List.tail (popQ List.tail (retQ fun o s' => ∃ y : Kx V G g0 s', x.Lw b NoW NoW y ∧ y.Phw pl B ns F cv p cap es b ∧ (QlK s.mem → QlK s'.mem) ∧ y.Opn b B.np cv[i] o))) X s2 := fun o ho => by
      obtain ⟨e1, u, u1, u2⟩ := z.stA (a := pr8 mp i) (o + 1) (by omega) (by omega) (by omega)
      refine wp_upd e1 (wp_pure ?_)
      have zu : z.Lw b NoW (fun _ => False) u := ⟨(u1.mono (Nat.zero_le _) fun _ q => q).lt fun _ q => q.elim, fun q q1 q2 _ => upd1_ne _ _ fun e => by subst e; omega⟩
      have hq' : ∀ q, ¬ Arn q → upd1 s2.mem (pr8 mp i) (o + 1) q = s2.mem q := fun q hq => upd1_ne _ _ fun e => hq (by subst e; unfold Arn; omega)
      have hS : ∀ b, (fun _ => False) b → ¬ PhS B pl b := fun _ q => q.elim
      have hql : QlK s2.mem → QlK (upd1 s2.mem (pr8 mp i) (o + 1)) := fun q => by
        unfold QlK
        rw [hq' _ (by unfold Arn; decide), hq' _ (by unfold Arn; decide), hq' _ (by unfold Arn; decide), hq' _ (by unfold Arn; decide)]; exact q
      have cz : ∀ q, Pst q → s2.mem q = s.mem q := fun q hq => xz.ps q hq id
      refine ⟨u, ((xz.lt fun _ q => q.elim).lw (Nat.le_refl _) |>.trans zu).mono (fun _ q => q) fun _ q => q.elim, ⟨hz.ph.moveG zu.lt (fun _ q => q.elim) hS hcl (fun j hj => ?_) (u1.im hz.ph.im noImW) hz.ph.f1 hz.ph.f8 (hz.ph.tl.moveA u1 (fun q q1 q2 q3 => upd1_ne _ _ fun e => by subst e; omega) fun _ q => q.elim), ⟨b8, Nat.le_trans hz.mp.bt zu.lt.top, tb, ⟨mp, (hq' _ (by unfold Arn; decide)).trans mz, m2, m3, m4, fun j hj hn => ?_⟩, ?_⟩, fun q => hql (hz.ql q)⟩, fun q => hql ?_, zu.opn b8 ho⟩
      · obtain ⟨w, w1, w2⟩ := hz.ph.cv j hj
        have n := row_num (T := 292058824704) (i := j) (o := 8) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
        exact ⟨w, (zu.lt.hw _ (n.2.1 (by decide)) n.2.2 fun q => q).trans w1, u1.den w2⟩
      · show u.Mpe b B.np cv[j] (upd1 s2.mem (pr8 mp i) (o + 1) (pr8 mp j))
        by_cases e : j = i
        · subst e
          rw [upd1_self s2.mem (pr8 mp j) (o + 1)]
          exact .inr ⟨o, rfl, zu.opn b8 ho⟩
        · have ej := (pr8_nat (p := mp) (j := j) (by omega) (by omega)).1
          rw [upd1_ne (a := pr8 mp i) s2.mem (o + 1) (show pr8 mp j ≠ pr8 mp i from fun q => by have := congrArg BitVec.toNat q; omega)]
          obtain ⟨mp', k1, -, -, -, k5⟩ := hz.mp.ar
          obtain rfl : mp' = mp := k1.symm.trans mz
          exact (k5 j hj hn).imp id fun ⟨o', o1, o2⟩ => ⟨o', o1, zu.opn b8 o2⟩
      · show ∃ a : W, upd1 s2.mem (pr8 mp i) (o + 1) 292057776272 = a ∧ u.Nma a B.names ∧ a.toNat + 4 * B.names.length ≤ (upd1 s2.mem (pr8 mp i) (o + 1) 292057776368).toNat ∧ (upd1 s2.mem (pr8 mp i) (o + 1) 292057776368).toNat ≤ p.toNat ∧ (upd1 s2.mem (pr8 mp i) (o + 1) 292057776368).toNat % 8 = 0
        rw [hq' _ (by unfold Arn; decide), hq' _ (by unfold Arn; decide)]
        obtain ⟨a, a1, ⟨⟨k1, k2, k3⟩, k4⟩, a3, a4, a5⟩ := hz.mp.mn
        refine ⟨a, a1, ⟨⟨k1, k2, Nat.le_trans k3 zu.lt.top⟩, fun j hj => ?_⟩, a3, a4, a5⟩
        obtain ⟨w, w1, w2⟩ := k4 j hj
        rw [mz] at a3
        have e := ad4_toNat (p := a) (i := j) (by omega)
        have e8 := align8_toNat (ad4 a j)
        exact ⟨w, (ld32_congr (by omega) (upd1_ne _ _ fun q => by have := congrArg BitVec.toNat q; omega)).trans w1, zu.lt.le.nm w2⟩
      · unfold QlK
        rw [cz _ (by unfold Pst; decide), cz _ (by unfold Pst; decide), cz _ (by unfold Pst; decide), cz _ (by unfold Pst; decide)]; exact q
    refine wp_seqS (wp_ite (fun r0 => wp_pure ?_) fun r0 => wp_pure ?_)
    · exact fin 0 (.inl ⟨rfl, (z2.resolve_right fun q => q.1 r0).2⟩)
    · obtain ⟨fvs, R, f1, f2, f3, f4⟩ := (z2.resolve_left fun q => r0 q.1).2
      exact fin out (.inr ⟨fun q => by have := congrArg BitVec.toNat q; rw [y2, show (0 : W).toNat = 0 from rfl] at this; omega, by omega, by omega, fvs, R, f1, f4, c1, c2, by rw [f2]; have := z1.top; have : y.top ≤ z.top := z1.top; omega⟩)
  · obtain ⟨o, o1, o2⟩ := (m5 i hci hi).resolve_left v0
    refine wp_pure ⟨x, .refl _, h, id, ?_⟩
    rw [o1, BitVec.add_sub_cancel]; exact o2
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phw.par
#print axioms ConPanqueque.Lift.Front.Kx.Phw.push
#print axioms ConPanqueque.Lift.Front.Kx.Phw.const
#print axioms ConPanqueque.Lift.Front.Kx.Phw.eq
