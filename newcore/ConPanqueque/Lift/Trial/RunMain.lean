import ConPanqueque.Lift.Trial.Vdck

/-!
# Trial: everything before the records are checked

**`prep_wp`**: `prep` of a blank memory with the pins' text and the input's text ends well only if con-leche's parser reads the input, and then the invariant of the record loop holds, with a saved row for every declaration of the input (`Prd`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart Carry Rec2 Ty2)
open NM.L2 (Snap)

variable {σ : Type}

/-- The comparisons of levels, as con-leche decides them. -/
def cmpC : LvlCmp where
  eq := fun a i j => Level.isEquiv (a.lvl i) (a.lvl j)
  eqs := fun a i j => Level.isEquivList (a.lvls i) (a.lvls j)
  zero := fun a i => Level.isEquiv (a.lvl i) .zero
  never := fun a i => (a.lvl i).isNeverZero
  zww := fun a i j => Level.zeroWhereZero (a.lvl i) (a.lvl j)

theorem cmpC_ok : cmpC.OK := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **What the start finds**: a blank memory, the lengths and the bytes of the two texts, no re-spelling. -/
structure InMem (m : W → W) (l pl : List UInt8) : Prop where
  blank : Blank m
  len : m 68719476736 = nw l.length
  lim : l.length + 1024 ≤ 17112760320
  txt : Ats (Bt m 69793218560) 0 l
  end0 : Bt m 69793218560 l.length = 0
  plen : m 68719478784 = nw pl.length
  plim : pl.length ≤ 50331648
  ptxt : Ats (Bt m auxT) 0 pl
  pend : Bt m auxT pl.length = 0
  resp : m 68719477960 = 0

/-- What is asked of the outside. -/
structure FfiOk (f : HolFfiState σ) : Prop where
  rel : DropOk f relName
  huge : KeepOk f hugeName
  kp : KpF f

/-- **What holds after the preparation**: con-leche's parser goes on from the state `st` with what is left (`l'`); nothing is left unless the process was told to stop. -/
def Prd {C : Ctx} {X : MlS → W → St σ → Prop} (l : List UInt8) (s : St σ) : Prop :=
  ∃ (R3 : Tb3 σ C X) (f : Nat → Name) (T : Nat → RowD) (n : Nat) (Dx : List Declaration) (st : StateD) (l' : List UInt8) (k : Nat), k ≠ 0 ∧ HdOk l ∧ parseLines st l' k = parseLines StateD.init (bodyL l) 1 ∧ (s.mem 68719484776 = 0 → l' = []) ∧ R3.cmp = cmpC ∧ Rdy R3 f T 5 n Dx st s

theorem Fd_pin_load {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [112, 105, 110, 95, 108, 111, 97, 100]) [] : PM σ W) = Nm.l_pin_load C := by unfold Fd; rw [Nm.F_pin_load hctx]; rfl
theorem Fd_rk_main {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [114, 107, 95, 109, 97, 105, 110]) [] : PM σ W) = Nm.l_rk_main C := by unfold Fd; rw [Nm.F_rk_main hctx]; rfl
theorem Fd_prep {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [112, 114, 101, 112]) [] : PM σ W) = Nm.l_prep C := by unfold Fd; rw [Nm.F_prep hctx]; rfl
theorem Fd_run {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [114, 117, 110]) [] : PM σ W) = Nm.l_run C := by unfold Fd; rw [Nm.F_run hctx]; rfl

set_option maxRecDepth 8000 in
theorem pin_kp : ∀ a n, (a, n) ∈ pinCells → KpW a ∧ ¬ PldW a := by
  have h : ∀ x ∈ pinCells, KpW x.1 ∧ ¬ PldW x.1 := by unfold KpW PldW; decide +kernel
  exact fun a n hx => h (a, n) hx

/-- The table of the watched names is one. -/
theorem smW_ok : SmOk smW := by
  refine ⟨by decide, rfl, rfl, fun i => ?_, fun i i1 i2 => ?_, fun i j i1 i2 j1 j2 e => ?_⟩
  · show (if i = 0 then 1 else 0) < 86
    split <;> omega
  · have i2 : i < 86 := i2
    obtain ⟨r, r1, r2, -, -, -, -, -, r9⟩ := wl_at (i := i - 1) (by omega)
    obtain ⟨-, r8, -⟩ := r9 (by omega)
    have k : Kw i = (r.pw, .str r.by) := by rw [← Kw_at r1, show i - 1 + 1 = i by omega]
    show (Kw i).1 < i ∧ ∀ l, (Kw i).2 = .str l → _
    rw [k]
    exact ⟨by show r.pw < i; omega, fun l q => ⟨_, (Cmpt.str.inj q).symm.trans r8⟩⟩
  · have i2 : i < 86 := i2
    have j2 : j < 86 := j2
    refine Classical.byContradiction fun c => ?_
    have := Kw_ne (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at this
    exact this e

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`prep`.** -/
theorem prep_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hS : Start.DomS C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hPr : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {l pl : List UInt8} (hm : InMem s.mem l pl) (hf : FfiOk s.ffi)
    : wp (Nm.l_prep C) (fun _ s' => Prd (C := C) (X := X) l s') X s := by
  have hTB : tabP s.mem = 153545080832 := by
    unfold tabP
    rw [if_pos]
    · rfl
    · exact hm.blank _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the names
  obtain ⟨S1, e1⟩ : ∃ S1, S1 = endS (Smre smW 1) pl := ⟨_, rfl⟩
  obtain ⟨S2, e2⟩ : ∃ S2, S2 = endS (Smre S1 1) basT := ⟨_, rfl⟩
  obtain ⟨S3, e3⟩ : ∃ S3, S3 = endS (Smre S2 260000001) preT := ⟨_, rfl⟩
  obtain ⟨S4, e4⟩ : ∃ S4, S4 = endS (Smre S3 1) (bodyL l) := ⟨_, rfl⟩
  have k0 : SmOk smW := smW_ok
  have re : ∀ {S : Sm} (N : Nat), SmOk S → SmOk (Smre S N) := fun N h => ⟨h.pos, h.z, h.k1, h.lt, h.pr, h.df⟩
  have k1 : SmOk S1 := e1 ▸ (re 1 k0).endS (by decide) pl
  have k2 : SmOk S2 := e2 ▸ (re 1 k1).endS (by decide : (1 : Nat) ≠ 0) basT
  have k3 : SmOk S3 := e3 ▸ (re 260000001 k2).endS (by decide : (260000001 : Nat) ≠ 0) preT
  have k4 : SmOk S4 := e4 ▸ (re 1 k3).endS (by decide : (1 : Nat) ≠ 0) (bodyL l)
  obtain ⟨f, f1, f2, f3⟩ := k4.ex
  have g4 : Good f (Smre S3 1) (bodyL l) := Good.endS (by rw [← e4]; exact f1)
  have n3 : NmD S3.K S3.nn f := g4.now
  have g3 : Good f (Smre S2 260000001) preT := Good.endS (by rw [← e3]; exact n3)
  have n2 : NmD S2.K S2.nn f := g3.now
  have g2 : Good f (Smre S1 1) basT := Good.endS (by rw [← e2]; exact n2)
  have n1 : NmD S1.K S1.nn f := g2.now
  have g1 : Good f (Smre smW 1) pl := Good.endS (by rw [← e1]; exact n1)
  have n0 : NmD Kw 86 f := g1.now
  dsimp only [Nm.l_prep, Nm.s_prep]
  refine wp_retS (boot_wp hA hS (hE 11) hm.blank hTB hf.rel hf.kp.stat hf.huge fun s1 B => ?_)
  have hbs := B.bs hctx hA hE hm.blank (hf.kp.free _ (by decide)) hf.rel hf.kp f2 n0 f3 cmpC
  have o1 : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → s1.mem q = s.mem q := fun q q1 q2 => B.same q (fun c => by unfold LbW at c; omega) (fun c => by have := c.num; omega) fun c => by unfold LatW at c; omega
  have o2 : ∀ q : W, q.toNat = 68719476736 ∨ q.toNat = 68719478784 ∨ q.toNat = 68719477960 → s1.mem q = s.mem q := fun q hq => B.same q (fun c => by unfold LbW at c; omega) (fun c => by have := c.num; omega) fun c => by unfold LatW at c; omega
  have bt : ∀ (p : W) k, 69793218560 ≤ p.toNat → p.toNat + k < 86973087744 → Bt s1.mem p k = Bt s.mem p k := fun p k p1 p2 => by
    have e := off_nat (p := p) (k := k) (by omega)
    have a8 := align8_toNat (p + nw k)
    unfold Bt byt; rw [o1 _ (by omega) (by omega)]
  have pa : auxT.toNat = 86905978880 := rfl
  have pb : (69793218560 : W).toNat = 69793218560 := rfl
  have pl0 := hm.plim
  have l0 := hm.lim
  rw [Fd_pin_load hctx, Fd_rk_main hctx]
  refine wp_seqS (wp_call ((pin_load_wp (Q := fun _ s2 => ∃ S' slot' B' P' nn' ty' I' fs', PlE (RdC.zero hctx hA hE cmpC f s1.mem) smW pl s1.dec (2 ^ 31 + 1) (fsI f) s2 S' slot' B' P' nn' ty' I' fs') (pl := pl) (hbs.frame (s' := s1.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) hE
    (B.l1z hA hm.blank) ((o2 _ (by decide)).trans hm.plen) pl0 (fun i hi => ?_) ?_ g1 (by rw [← e1]; exact g2) (B.pa hA hm.blank _) fun s2 S' slot' B' P' nn' ty' I' fs' h => ⟨S', slot', B', P', nn', ty', I', fs', h⟩).imp ?_ fun _ _ _ x => wp_throw x))
  · exact (bt _ _ (by omega) (by omega)).trans (hm.ptxt i hi)
  · exact (bt _ _ (by omega) (by omega)).trans hm.pend
  rintro _ s2 ⟨S', slot, B', P, nn, ty, I, fs, h⟩
  have eS : S' = S2 := by rw [h.tab, ← e1, ← e2]
  subst eS
  have kw : ∀ q, KpW q → ¬ PldW q → s2.mem q = s1.mem q := h.kw
  have kt : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86905978880 → s2.mem q = s1.mem q := h.kt
  have bt2 : ∀ k, k ≤ l.length → Bt s2.mem 69793218560 k = Bt s.mem 69793218560 k := fun k hk => by
    refine Eq.trans ?_ (bt _ _ (by omega) (by omega))
    have e := off_nat (p := 69793218560) (k := k) (by omega)
    have a8 := align8_toNat (69793218560 + nw k)
    unfold Bt byt; rw [kt _ (by omega) (by omega)]
  have n79 : 86 ≤ S'.nn := by
    have a1 := (endS_le (Smre smW 1) pl).1
    have a2 := (endS_le (Smre S1 1) basT).1
    rw [← e1] at a1; rw [← e2] at a2
    exact Nat.le_trans a1 a2
  have h' : PlE (RdC.zero hctx hA hE cmpC f s1.mem) smW pl s1.dec (2 ^ 31 + 1) (fsI f) s2.dec S' slot B' { P with fe := s2.dec.mem } nn ty I fs := { h with bs := h.bs.frame (s' := s2.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl }
  refine wp_pure (wp_seqS (wp_call ((rk_main_wp (R := RdC.zero hctx hA hE cmpC f s1.mem) (Q := fun _ s3 => Prd (C := C) (X := X) l s3) (l := l) h' hE hPr cmpC_ok (fun _ _ _ => rfl) OfI.empty (fun a n hx => ?_) ?_ ?_ ?_ ?_ l0 (fun i hi => ?_) ?_ g3 (by rw [← e3]; exact g4) ⟨rfl, f, f2, rfl⟩ ?_).imp ?_ fun _ _ _ x => wp_throw x)))
  · obtain ⟨i, i1, i2, i3⟩ := B.pcell hA n0 a n hx
    obtain ⟨p1, p2⟩ := pin_kp a n hx
    exact ⟨i, Nat.lt_of_lt_of_le i1 n79, (ld64_congr' (kw a p1 p2)).trans i2, i3⟩
  · refine ⟨_, T64.Map64.frame (layXO hA) (B.tabs nXO (by decide)) fun q hq => ?_⟩
    have := ownXO hq
    exact kw q (by unfold KpW; omega) (by unfold PldW; omega)
  · refine Tx0.keep hA (m := s1.mem) ⟨⟨_, B.tabs nTIX (by decide)⟩, ⟨_, B.tabs nIX2 (by decide)⟩, ⟨_, B.tabs nIMEM (by decide)⟩, B.tabs nIALL (by decide), B.zc hm.blank _⟩ fun q hq => ?_
    exact kw q (by unfold TxQ at hq; unfold KpW; omega) (by unfold TxQ at hq; unfold PldW; omega)
  · exact (kw _ (by unfold KpW; decide) (by unfold PldW; decide)).trans ((o2 _ (by decide)).trans hm.resp)
  · exact (kw _ (by unfold KpW; decide) (by unfold PldW; decide)).trans ((o2 _ (by decide)).trans hm.len)
  · exact (bt2 _ (by omega)).trans (hm.txt i hi)
  · exact (bt2 _ (Nat.le_refl _)).trans hm.end0
  · intro s3 st l' n R3 f T m Dx ah a1 a2 a0 a3 a4
    exact ⟨R3, f, T, m, Dx, st, l', n, a1, ah, a2, a0, a3, a4⟩
  · intro v s3 h
    exact wp_pure (wp_pure h)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.prep_wp
