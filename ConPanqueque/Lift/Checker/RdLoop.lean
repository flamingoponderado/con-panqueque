import ConPanqueque.Lift.Checker.RdConst
import ConPanqueque.Lift.Checker.LnLine
import ConPanqueque.Lift.Checker.LnOther

/-!
# the loop of the lines

**`RdI.line`**: a line, whatever it is, but for the records.  **`rd_loop`**: the whole input, from what the records' lines do.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} (h : CtxOK C Nm.prog Nm.exns)
include h
theorem Fd_line (a : W) : Nd.goLine (σ := σ) C a = Nm.l_fe_line C a := by unfold Nd.goLine Fd; rw [Nm.F_fe_line h]; rfl
theorem Fd_ie (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 105, 101]) [a] = Nm.l_fe_ie C a := by unfold Fd; rw [Nm.F_fe_ie h]; rfl
theorem Fd_pi (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 112, 105]) [a] = Nm.l_fe_pi C a := by unfold Fd; rw [Nm.F_fe_pi h]; rfl
theorem Fd_name (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101]) [a] = Nm.l_fe_name C a := by unfold Fd; rw [Nm.F_fe_name h]; rfl
theorem Fd_other (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 111, 116, 104, 101, 114]) [a] = Nm.l_fe_other C a := by unfold Fd; rw [Nm.F_fe_other h]; rfl
theorem Fd_let (a b c : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 108, 101, 116]) [a, b, c] = Nm.l_fe_let C a b c := by unfold Fd; rw [Nm.F_fe_let h]; rfl
theorem Fd_proj (a b c : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 112, 114, 111, 106]) [a, b, c] = Nm.l_fe_proj C a b c := by unfold Fd; rw [Nm.F_fe_proj h]; rfl
theorem Fd_nat (a b c : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 110, 97, 116]) [a, b, c] = Nm.l_fe_nat C a b c := by unfold Fd; rw [Nm.F_fe_nat h]; rfl
theorem Fd_str (a b c : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 115, 116, 114]) [a, b, c] = Nm.l_fe_str C a b c := by unfold Fd; rw [Nm.F_fe_str h]; rfl
theorem Fd_const (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 99, 111, 110, 115, 116]) [a] = Nm.l_fe_const C a := by unfold Fd; rw [Nm.F_fe_const h]; rfl
theorem Fd_bvar (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 98, 118, 97, 114]) [a] = Nm.l_fe_bvar C a := by unfold Fd; rw [Nm.F_fe_bvar h]; rfl
theorem Fd_level (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 108, 101, 118, 101, 108]) [a] = Nm.l_fe_level C a := by unfold Fd; rw [Nm.F_fe_level h]; rfl
theorem Fd_bytes (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 98, 121, 116, 101, 115]) [a] = Nm.l_fe_bytes C a := by unfold Fd; rw [Nm.F_fe_bytes h]; rfl
theorem Fd_record (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 101, 99, 111, 114, 100]) [a] = Nm.l_fe_record C a := by unfold Fd; rw [Nm.F_fe_record h]; rfl
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 s' : St σ}
  {slot slot' : Nat → Nat → Nat} {B B' : Nat} {P P' : SPar} {nn nn' : Nat} {ty ty' : Gh} {I I' : IdMap} {fs fs' : State} {NE NL n : Nat} {Q : W → St σ → Prop}

/-- What a record's line does: the reading stops, or goes on. -/
def RecW (C : Ctx) (X : MlS → W → St σ → Prop) (Q : W → St σ → Prop) (p : W) (s : St σ) : Prop :=
  wp (Nm.l_fe_record C p) (fun w s' => (s'.mem 68719484776 ≠ 0 → Q 0 s') ∧ (s'.mem 68719484776 = 0 → wp (goLine C w) Q X s'.dec)) X s

/-- The lambda lines. -/
theorem RdI.lam (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {ln : List UInt8} {i x t b : Nat} {bi : BinderInfoRec} {y z : W} (hl : LnAt s.mem p ln (.expr i (.lam x bi t b))) (hi : Fre C s.mem i)
    (hb : z ≠ 0 ∧ b < 1000000000) (ht : y ≠ 0 ∧ t < 1000000000) (i9 : i < 1000000000) (hy : ld32 C s.mem (108447924224 + nw t <<< (2 : Nat)) = some y) (hz : ld32 C s.mem (108447924224 + nw b <<< (2 : Nat)) = some z) : wp (Nm.l_fe_bind C (p + nw (ln.length + 1)) 5 y z (nw i)) Q X s0 := by
  obtain ⟨F, d1, v1, e1⟩ := h.exAt ht.2 hy ht.1
  obtain ⟨E, d2, v2, e2⟩ := h.exAt hb.2 hz hb.1
  have h0 := h.at hm hf
  refine bind_line h0.inv (k := 5) (.inl rfl) (by rw [hm]; exact d1) (by rw [hm]; exact d2) v1 v2 (by omega) fun s2 hs => ?_
  obtain ⟨st', l', e, a1, a2⟩ := h0.expr (r := .lam x bi t b) (by rw [hm]; exact hl) (by rw [hm]; exact hi) i9 (by exo; simp only [e1, e2]; rfl) (by show (Expr.lam F E).hasFvar = false; simp only [Expr.hasFvar, v1, v2, Bool.or_self]) hs hn
  exact hN.go h hn e hl.rc hl.nl a1 a2

/-- **A line of the input.** -/
theorem RdI.line (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi)
    (hend : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → l = [] → Q 0 s') (hrec : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → l ≠ [] → RecW C X Q p s') : wp (goLine C p) Q X s0 := by
  have hctx := R.hctx
  obtain ⟨r1, r2, r3, -⟩ := h.txt.rd R.hA
  have r3' : l.length < l.length + 1024 := Nat.lt_add_of_pos_right (by decide)
  rw [Fd_line hctx]
  have ends : ∀ s' : St σ, s'.mem = s.mem → (p = s'.mem 68719483480 ↔ l = []) := fun s' m' => by
    clear r1 r2 r3 r3'
    rw [m', h.txt.e]
    have t2 := h.txt.hi
    constructor
    · intro e
      have e := congrArg BitVec.toNat e
      rw [off_nat (by omega)] at e
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro rfl; exact (BitVec.add_zero p).symm
  refine fe_line_wp hctx R.hA R.hP r1 r2 (fun A F I a f i _ _ _ i9 hl hi y z hf' ha hy hz => ?_) (fun T0 => ?_) ?_ (fun T0 => ?_) ?_
  · rw [hm] at hl hi hy hz
    have q := h.app hN hn (s0 := s0.dec) hm hf hl hi i9 hf' ha hy hz
    have e : (appL A F I ++ ([10] : List UInt8)).length = (appL A F I).length + 1 := List.length_append
    rw [e]; exact q
  · rw [Fd_ie hctx]
    rw [hm] at T0
    refine fe_ie_wp hctx R.hA R.hP r1 r2 r3' (by show Bt s0.mem p _ = 0; rw [hm]; exact h.txt.z) (by show At (Bt s0.mem p) _ _; rw [hm]; exact T0) ?_ ?_ ?_ ?_ ?_ ?_
    · intro s' m' f' ln i x bi t b y z hl hi hb ht i9 hy hz
      have m2 : s'.mem = s.mem := m'.trans hm
      rw [show s0.dec.mem = s.mem from hm] at hl hi hy hz
      exact h.lam hN hn m2 (f'.trans hf) hl hi hb ht i9 hy hz
    · intro s' m' f' ln i u y hl hi i9 hu _ y0 hy
      rw [show s0.dec.mem = s.mem from hm] at hl hi hy hu
      exact h.sort hN hn (m'.trans hm) (f'.trans hf) hl hi i9 hu y0 hy
    · intro d i Yi Ii vi hd T hi
      rw [show s0.dec.mem = s.mem from hm] at T hi
      rw [Fd_let hctx]; exact h.lets (s0 := s0.dec.dec) hN hn hm hf Ii vi hd T hi
    · intro d i Yi Ii vi hd T hi
      rw [show s0.dec.mem = s.mem from hm] at T hi
      rw [Fd_proj hctx]; exact h.proj (s0 := s0.dec.dec) hN hn hm hf Ii vi hd T hi
    · intro d i Yi Ii vi hd T hi
      rw [show s0.dec.mem = s.mem from hm] at T hi
      rw [Fd_nat hctx]; exact h.nat (s0 := s0.dec.dec) hN hn hm hf Ii vi hd T hi
    · intro d i Yi Ii vi hd T hi
      rw [show s0.dec.mem = s.mem from hm] at T hi
      rw [Fd_str hctx]; exact h.str (s0 := s0.dec.dec) hN hn hm hf Ii vi hd T hi
  · rw [Fd_pi hctx]; exact h.pi (s0 := s0.dec) hN hn hm hf
  · rw [hm] at T0
    rw [Fd_name hctx]; exact h.names (s0 := s0.dec) hN hn hm hf T0
  · rw [Fd_other hctx]
    refine fe_other_wp R.hA r1 r2 ?_ (fun T0 => ?_) (fun T0 => ?_) (fun e => ?_) (fun e => ?_) fun e => ?_
    · rw [Fd_const hctx]; exact h.const (s0 := s0.dec.dec) hN hn hm hf
    · rw [show s0.dec.mem = s.mem from hm] at T0
      rw [Fd_bvar hctx]; exact h.bvar (s0 := s0.dec.dec) hN hn hm hf T0
    · rw [show s0.dec.mem = s.mem from hm] at T0
      rw [Fd_level hctx]; exact h.level (s0 := s0.dec.dec) hN hn hm hf T0
    · exact hend _ hm hf ((ends _ hm).1 e)
    · rw [Fd_bytes hctx]; exact h.bytes (s0 := s0.dec.dec) hN hn hm hf
    · rw [Fd_record hctx]; exact hrec _ hm hf fun c => e ((ends _ hm).2 c)

/-- **The loop.**  `out` is con-leche's result; what is asked: that a record's line goes on well. -/
theorem rd_loop {out : Option StateD} (hend : ∀ S st p s n, n ≠ 0 → parseLines st [] n = out → RdE R S [] st p s → Q 0 s)
    (hrec : ∀ S l st p s n, n ≠ 0 → l ≠ [] → p ≠ 69793218560 → parseLines st l n = out → Nxt R Q l st n → RdE R S l st p s → RecW C X Q p s) :
    ∀ (k : Nat) (S : Sm) (l : List UInt8) (st : StateD) (p : W) (s : St σ) (n : Nat), l.length ≤ k → n ≠ 0 → p ≠ 69793218560 → parseLines st l n = out → RdE R S l st p s → wp (goLine C p) Q X s := by
  intro k
  induction k with
  | zero =>
    intro S l st p s n hk hn hp ho ⟨slot, B, P, nn, ty, I, fs, NE, NL, h⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hk)
    refine h.line (fun _ _ _ _ _ _ c => absurd c (Nat.not_lt_zero _)) hn rfl rfl (fun s' m' f' _ => ?_) fun _ _ _ c => absurd rfl c
    exact hend S st p s' n hn ho ⟨_, _, _, _, _, _, _, _, _, h.at m' f'⟩
  | succ k ih =>
    intro S l st p s n hk hn hp ho ⟨slot, B, P, nn, ty, I, fs, NE, NL, h⟩
    have hN : Nxt R Q l st n := fun S' l' st' p' s' n' c hn' hp' e hE => ih S' l' st' p' s' n' (by omega) hn' hp' (e.trans ho) hE
    refine h.line hN hn rfl rfl (fun s' m' f' c => ?_) fun s' m' f' c => hrec S l st p s' n hn c hp ho hN ⟨_, _, _, _, _, _, _, _, _, h.at m' f'⟩
    subst c
    exact hend S st p s' n hn ho ⟨_, _, _, _, _, _, _, _, _, h.at m' f'⟩

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.line
#print axioms ConPanqueque.Lift.Front.rd_loop
