import ConPanqueque.Lift.Trial.RkAdd
import ConPanqueque.Lift.Trial.RdLoop

/-!
# Trial: a record's line in the loop

**`RdI.record`**: `fe_record` saves the record and the loop goes on, or the reading stops because a worker has failed (`RK_STOP`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The kind of a record, and that its first eight bytes hold no newline. -/
def RkK (w kd : W) : Prop := kd ≠ 0 → (kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6) ∧ ∀ k, k < 8 → w.toNat / 256 ^ k % 256 ≠ 10

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL n : Nat} {Q : W → St σ → Prop}

theorem rkind_wp (w : W) (hK : ∀ kd, RkK w kd → Q kd s) : wp (Nm.l_fe_rkind C w) Q X s := by
  dsimp only [Nm.l_fe_rkind, Nm.s_fe_rkind]
  have f : ∀ (c kd : W), (kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6) → (∀ k, k < 8 → c.toNat / 256 ^ k % 256 ≠ 10) → w = c → Q kd s := fun c kd h1 h2 e => hK _ fun _ => ⟨h1, by rw [e]; exact h2⟩
  refine wp_ite (fun c => wp_pure (f _ _ (by decide) (by decide +kernel) c)) fun _ => wp_ite (fun c => wp_pure (f _ _ (by decide) (by decide +kernel) c)) fun _ => wp_ite (fun c => wp_pure (f _ _ (by decide) (by decide +kernel) c)) fun _ =>
    wp_ite (fun c => wp_pure (f _ _ (by decide) (by decide +kernel) c)) fun _ => wp_ite (fun c => wp_pure (f _ _ (by decide) (by decide +kernel) c)) fun _ => wp_ite (fun c => wp_pure (f _ _ (by decide) (by decide +kernel) c)) fun _ => wp_pure (hK _ fun c => absurd rfl c)

/-- **`fe_record`.** -/
theorem RdI.record (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hne : l ≠ []) (hp : p = 69793218560 → W8 (Bt s.mem p) 0 ≠ 4189017755953734267) (hn : n ≠ 0) (hN : Nxt R Q l st n)
    (hS : ∀ S' l' st' p' s' n', n' ≠ 0 → parseLines st' l' n' = parseLines st l n → s'.mem 68719484776 ≠ 0 → RdE R S' l' st' p' s' → Q 0 s') (hI : IndOk R) : RecW C X Q p s := by
  have hA := R.hA
  have hP := R.hP
  have t1 := h.txt.lo; have t2 := h.txt.hi
  unfold RecW
  dsimp only [Nm.l_fe_record, Nm.s_fe_record]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gen (P := fun s1 => s1.mem = upd1 s.mem 68719483496 p ∧ s1.ffi = s.ffi) ⟨rfl, rfl⟩ fun s1 h1 => ?_
  obtain ⟨m1, f1⟩ := h1
  have h1 := h.frm (s' := s1) (by rw [f1]; exact .refl _) (fun q hq => by rw [m1, upd1_ne _ _ fun c => hq (.inr (.inr (.inr (.inr (by rw [c]; rfl)))))]) (fun j hj => by
    obtain ⟨x, ex, x1⟩ := h.xn
    rw [ex, nw64 (by omega)] at hj
    rw [m1, upd1_ne _ _ (ne_of_toNat (by have := pxA_nat (k := j) (by omega); rw [this, show (68719483496 : W).toNat = 68719483496 from rfl]; omega))])
  have hp : p = 69793218560 → W8 (Bt s1.mem p) 0 ≠ 4189017755953734267 := fun e => by
    have b : ∀ k, k < 8 → Bt s1.mem p (0 + k) = Bt s.mem p (0 + k) := fun k hk => by
      have e := off_nat (p := p) (k := 0 + k) (by omega)
      have a8 := align8_toNat (p + nw (0 + k))
      unfold Bt byt; rw [m1, upd1_ne _ _ (ne_of_toNat (by rw [show (68719483496 : W).toNat = 68719483496 from rfl]; omega))]
    rw [W8_congr b]; exact hp e
  clear m1 f1 h
  have a0 := align8_toNat p
  have a1 : (align8 p + 8).toNat = (align8 p).toNat + 8 := off_nat (p := align8 p) (k := 8) (by omega)
  rw [al_eq p]
  refine wp_ev (glb hA _ _ (by omega) (by omega) (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg1 p) c)
  refine wp_ev (glb hA _ _ (by omega) (by omega) (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg2 p) c)
  have w8 : (s1.mem (align8 p) >>> ((p &&& 7) <<< (3 : Nat)).toNat ||| s1.mem (align8 p + 8) <<< (1 : Nat) <<< (63 ^^^ (p &&& 7) <<< (3 : Nat)).toNat).toNat = W8 (Bt s1.mem p) 0 := by
    have w := (h1.txt.rd hA).1.win (m := s1.mem) (q := p) (d := 0) (BitVec.add_zero p).symm 0 8 rfl rfl (by omega)
    unfold wd at w
    rw [show (p + nw 0 : W) = p from BitVec.add_zero _, show (align8 p + nw 0 : W) = align8 p from BitVec.add_zero _] at w
    exact w
  generalize (s1.mem (align8 p) >>> ((p &&& 7) <<< (3 : Nat)).toNat ||| s1.mem (align8 p + 8) <<< (1 : Nat) <<< (63 ^^^ (p &&& 7) <<< (3 : Nat)).toNat) = w at w8 ⊢
  refine wp_retS (wp_seqS (wp_ite (fun cw => wp_ite (fun _ => bad_call hA hP _) fun c => absurd (w8.symm.trans (congrArg BitVec.toNat cw)) (hp (Decidable.not_not.1 c))) fun _ => wp_pure ?_))
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => bad_call hA hP _) fun _ => ?_)
  refine wp_call ((rkind_wp w fun kd hk => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  refine wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun hk0 => ?_
  obtain ⟨hk1, hk2⟩ := hk hk0
  show wp (PM.popS _ ((Fd C Nm.prog (nm [114, 107, 95, 97, 100, 100]) [p, kd]).call _ _)) _ _ _
  rw [Fd_rk_add R.hctx]
  have h2 := h1.at (s0 := s1.dec.dec) rfl rfl
  refine wp_popS (wp_call ((h2.rkadd hne (fun k hk c => ?_) hk1 hI).imp (fun w s4 h4 => ?_) fun _ _ _ x => wp_throw x))
  · refine hk2 k hk ?_
    rw [w8, W8_byte (Bt_lt _ _) 0 hk, Nat.zero_add]; exact c
  · obtain ⟨ln, l', d, D, e, rfl, e1, e2, e3, e4⟩ := h4
    obtain ⟨_, _, _, _, _, _, _, _, _, e5⟩ := e4
    refine wp_pure ⟨fun c => hS _ l' _ _ _ (n + 1) (Nat.succ_ne_zero _) (by rw [e]; exact parse_step e1 e2 (decl_apply e3 hn)) c ⟨_, _, _, _, _, _, _, _, _, e5⟩, fun _ => ?_⟩
    exact hN.go h2 hn e e1 e2 (decl_apply e3 hn) ⟨_, _, _, _, _, _, _, _, _, e5.at rfl rfl⟩

/-- **The first reading of an input.**  `out` is con-leche's result; if the process was not told to stop, nothing is left. -/
theorem rd_all {out : Option StateD} (hI : IndOk R) (hend : ∀ S l st p s n, n ≠ 0 → parseLines st l n = out → (s.mem 68719484776 = 0 → l = []) → RdE R S l st p s → Q 0 s) {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s : St σ} {n : Nat} (hn : n ≠ 0) (hp : p ≠ 69793218560)
    (ho : parseLines st l n = out) (h : RdE R S l st p s) : wp (goLine C p) Q X s :=
  rd_loop (fun S st p s n hn e h => hend S [] st p s n hn e (fun _ => rfl) h) (fun _ _ _ _ _ _ hn hne hp ho hN ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.record hne (fun c => absurd c hp) hn hN (fun S' l' st' p' s' n' q1 q2 q3 q4 => hend S' l' st' p' s' n' q1 (q2.trans ho) (fun c => absurd c q3) q4) hI) l.length S l st p s n (Nat.le_refl _) hn hp ho h
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rkind_wp
#print axioms ConPanqueque.Lift.Front.RdI.record
#print axioms ConPanqueque.Lift.Front.rd_all
