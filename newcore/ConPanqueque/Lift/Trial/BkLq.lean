import ConPanqueque.Lift.Trial.BkDp
import ConPanqueque.Lift.Trial.BkR3
import ConPanqueque.Lift.Trial.NfLs1

/-!
# Trial: equality up to levels

**`Kx.lvleq`**: when `ix_lvleq` answers 1, `Expr.lvlEq` holds.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)
open ConPanqueque.Lift.Nf (LeqSt LeqOwn)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The comparison of levels leaves the notes alone.** -/
theorem Kx.leqSt (x : Kx V G g0 s) (hs : LeqSt C x.Q.fs.atoms s.mem s.ffi s') : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ ∀ q, TbW tI2 q → s'.mem q = s.mem q := by
  obtain ⟨Q', q1, -⟩ := x.Q.leq hs
  obtain ⟨y, h1, -, -, h4⟩ := x.back (Z := NoW) (R := And2 NoR XoT) (P := fun _ => True) (L := []) ⟨x.g, [], Q', .nil fun _ => trivial, q1, Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, fun _ h => nomatch h⟩ (fun _ h => h.elim) fun _ _ _ h => h.2
  refine ⟨y, h1, h4, fun q hq => hs.out q fun z => ?_⟩
  have a1 : (68719482624 : W).toNat = 68719482624 := rfl
  have a2 : (227232710656 : W).toNat = 227232710656 := rfl
  have := LeqOwn.nu z
  unfold TbW T64.Own tI2 at hq; dsimp only at hq; omega

/-- A node with the tag of an application, a binder or a `let`. -/
theorem Kx.kdOf (x : Kx V G g0 s) {N : W} {t : Expr} {k : Nat} (hd : x.D N t) (h : ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw k)) (hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) : tgE t = k ∧ ∃ F Y o, kdE t = some (F, Y, o) := by
  obtain ⟨k', a, b, c, r, hk', v⟩ := Den.view hd
  obtain rfl : k' = k := nw_inj (by omega) (by omega) (Option.some.inj (r.tg.symm.trans h))
  cases v with
  | app | lam | pi | letE => exact ⟨rfl, _, _, _, rfl⟩
  | bvar | sort | const | lit | proj | fvar => omega

/-- The note of a comparison. -/
def LqN : Nt2 := fun D K v => ∃ (a b : W) (t u : Expr), K = a ||| (b - 2147483648) <<< (32 : Nat) ∧ a.toNat < 2 ^ 32 ∧ (b - 2147483648 : W).toNat < 2 ^ 28 ∧ D a t ∧ D b u ∧ (v = 1 ∨ v = 2 ∧ t.lvlEq u = true)

theorem LqN.mono : LqN.Mono := fun _ _ h _ _ ⟨a, b, t, u, h1, h2, h3, h4, h5, h6⟩ => ⟨a, b, t, u, h1, h2, h3, h _ _ h4, h _ _ h5, h6⟩

theorem lqK {a c : W} (h : a.toNat < 2 ^ 32) (h' : c.toNat < 2 ^ 28) : (a ||| c <<< (32 : Nat) : W).toNat = 2 ^ 32 * c.toNat + a.toNat := by
  have e1 : (c <<< (32 : Nat)).toNat = 2 ^ 32 * c.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, e1, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h]

/-- The answer of a comparison. -/
def LqA (t u : Expr) (w : W) : Prop := w = 0 ∨ w = 1 ∧ t.lvlEq u = true

/-- What a comparison leaves. -/
def Kx.LqP (x : Kx V G g0 s) (t u : Expr) (w : W) (s' : St σ) : Prop := LqA t u w ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Mm LqN

theorem lvlEq_refl (t : Expr) : t.lvlEq t = true := by unfold Expr.lvlEq; simp

theorem lvlEq_proj {S : Name} {i : Nat} {E E' : Expr} (h : E.lvlEq E' = true) : (Expr.proj S i E).lvlEq (.proj S i E') = true := by rw [Expr.lvlEq, h]; simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem lvleqGo_wp : ∀ (n : Nat) {s : St σ} (x : Kx V G g0 s) {a b : W} {t u : Expr}, a.toNat = n → x.D a t → x.D b u → x.Mm LqN → wp (Fd C Nm.prog (nm [105, 120, 95, 108, 118, 108, 101, 113, 95, 103, 111]) [a, b]) (x.LqP t u) X s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s x a b t u hn hd hd' hM
    have sub : ∀ {s1 : St σ} (y : Kx V G g0 s1) {M M' : W} {e e' : Expr} {α : Type} {κ : W → PM σ α} {Q : α → St σ → Prop}, M.toNat < n → y.D M e → y.D M' e' → y.Mm LqN →
        (∀ w s2 (z : Kx V G g0 s2), LqA e e' w → (∀ k, y.Le k NoW z) → z.top = y.top → z.Mm LqN → wp (κ w) Q X s2) → wp (PM.call (Fd C Nm.prog (nm [105, 120, 95, 108, 118, 108, 101, 113, 95, 103, 111]) [M, M']) κ PM.throw) Q X s1 := fun y M M' e e' α κ Q hM hu hu' hy hk =>
      wp_call ((ih _ hM y.dec rfl ((y.le_dec (k := 0) (Z := NoW)).den hu) ((y.le_dec (k := 0) (Z := NoW)).den hu') (hy.move LqN.mono y.le_dec fun _ _ => rfl)).imp (fun w s2 ⟨e, z, z1, z2, z3⟩ => hk w s2 z e (fun k => y.le_dec.trans (z1 k) (Nat.le_refl _)) z2 z3) fun _ _ _ q => wp_throw q)
    have hN := (x.dep_le _ rfl hd).2
    unfold Fd
    rw [Nm.F_ix_lvleq_go G.hctx]
    show wp (Nm.l_ix_lvleq_go C a b) _ _ _
    dsimp only [Nm.l_ix_lvleq_go, Nm.s_ix_lvleq_go]
    have no : x.LqP t u 0 s := ⟨.inl rfl, x, fun _ => .refl _, rfl, hM⟩
    refine wp_ite (fun e => wp_pure ⟨.inr ⟨rfl, ?_⟩, x, fun _ => .refl _, rfl, hM⟩) fun _ => ?_
    · subst e
      obtain rfl := Den.uniq (show Den C s.mem x.Q.fs.atoms x.Q.B a t from hd) hd'
      exact lvlEq_refl _
    -- the notes are asked, the parts compared, the note is made
    have big : ∀ {tg : W} {κ : List W → W → PM σ SR}, tg ≠ 2 → tg ≠ 3 → (tg < 4 → False) → (8 ≤ tg → tg = 12) → tg ≠ 13 →
        (∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → y.Mm LqN → wp (κ [tg, a, b] 0)
          (fun r s3 => ∃ m, r = .norm [m, 0, a ||| (b - 2147483648) <<< (32 : Nat), tg, a, b] ∧ LqA t u m ∧ ∃ z : Kx V G g0 s3, (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ z.Mm LqN) X s2) →
        ∀ {A B : PM σ W}, wp (if tg = 2 then A else if tg = 3 then B else if tg < 4 then PM.pure 0 else ((if 8 ≤ tg then if tg ≠ 12 then PM.pure (SR.retv 0) else PM.pure (SR.norm [tg, a, b]) else PM.pure (SR.norm [tg, a, b])).seqS fun x =>
          if x.getD 0 0 = 13 then PM.pure (SR.retv 0) else if 268435456 ≤ x.getD 2 0 - 2147483648 then PM.throw (nm [69, 114, 114]) 11 else
          PM.popS List.tail ((Nm.l_tab_get C 68719482624 (x.getD 1 0 ||| (x.getD 2 0 - 2147483648) <<< (32 : Nat))).call (fun w => if w = 0 then PM.popS (fun vs => vs.tail.tail) ((κ x w).seqS fun x =>
            ((Nm.l_tab_put C 68719482624 (x.getD 2 0) (x.getD 0 0 + 1)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) else PM.pure (SR.retv (w - 1))) PM.throw)).retS)
          (x.LqP t u) X s := fun {tg κ} t2 t3 t1 t12 t13 hk A B => by
      refine wp_ite (fun q => absurd q t2) fun _ => wp_ite (fun q => absurd q t3) fun _ => wp_ite (fun q => (t1 q).elim) fun _ => wp_retS (wp_seqS ?_)
      refine (?_ : wp _ (fun r s' => r = .norm [tg, a, b] ∧ s' = s) X s).imp ?_ fun _ _ _ q => q
      · refine wp_ite (fun q => wp_ite (fun q' => absurd (t12 q) q') fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩
      rintro _ s' ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd q t13) fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hb => wp_popS ?_
      have hb : (b - 2147483648 : W).toNat < 2 ^ 28 := Nat.lt_of_not_le fun q => hb (BitVec.le_def.2 q)
      have lo : 2 ^ 31 ≤ a.toNat := by obtain ⟨_, _, _, _, r, -⟩ := Den.view hd; exact r.lo
      have K0 : (a ||| (b - 2147483648) <<< (32 : Nat) : W) ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [lqK hN hb, show (0 : W).toNat = 0 from rfl] at this; omega
      refine x.callR ((hM.move LqN.mono (y := x.dec) x.le_dec fun _ _ => rfl).get K0) fun w s2 y y1 y2 y3 hw => ?_
      have yM := hM.move LqN.mono (y1 0 NoW) fun q _ => by rw [y3]
      refine wp_ite (fun w0 => ?_) fun w0 => wp_pure ?_
      · subst w0
        refine wp_popS (wp_seqS ((hk s2 y (fun k => y1 k _) y2 yM).imp ?_ fun _ _ _ q => q))
        rintro _ s3 ⟨m, rfl, em, z, z1, z2, z3⟩
        refine wp_seqS (wp_call (((z3.move LqN.mono (y := z.dec) z.le_dec fun _ _ => rfl).put LqN.mono (v := m + 1) K0 (by rcases em with rfl | ⟨rfl, -⟩ <;> decide)
          ⟨a, b, t, u, rfl, hN, hb, ((z1 0).trans z.le_dec (Nat.le_refl _)).den hd, ((z1 0).trans z.le_dec (Nat.le_refl _)).den hd', ?_⟩).imp (fun w s4 ⟨v, v1, v2, v3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q))
        · rcases em with rfl | ⟨rfl, e⟩
          · exact .inl rfl
          · exact .inr ⟨rfl, e⟩
        · exact ⟨em, v, fun k => ((z1 k).trans z.le_dec (Nat.le_refl _)).trans (v1 k) (Nat.le_refl _), v2.trans z2, v3⟩
      · obtain ⟨a', b', t', u', k1, k2, k3, k4, k5, k6⟩ := hw w0
        have e : (a ||| (b - 2147483648) <<< (32 : Nat) : W).toNat = _ := congrArg BitVec.toNat k1
        rw [lqK hN hb, lqK k2 k3] at e
        obtain rfl : a' = a := BitVec.eq_of_toNat_eq (by omega)
        obtain rfl : b' = b := by
          have : (b - 2147483648 : W) = b' - 2147483648 := BitVec.eq_of_toNat_eq (by omega)
          bv_omega
        obtain rfl := Den.uniq (show Den C s'.mem x.Q.fs.atoms x.Q.B a' t' from k4) hd
        obtain rfl := Den.uniq (show Den C s'.mem x.Q.fs.atoms x.Q.B b' u' from k5) hd'
        refine ⟨?_, y, fun k => y1 k _, y2, yM⟩
        rcases k6 with rfl | ⟨rfl, e⟩
        · exact .inl rfl
        · exact .inr ⟨rfl, e⟩
    cases hk : kdE t with
    | some q =>
      obtain ⟨F, Y, o⟩ := q
      obtain ⟨-, -, -, r1, r2, r3, -⟩ := x.kid hd hk
      obtain ⟨k', a', b', c', r', hk', -⟩ := Den.view hd'
      refine wp_ev r1 (wp_ev r'.tg (wp_ite (fun _ => wp_pure no) fun e => ?_))
      have e : tgE t = k' := nw_inj (by omega) (by omega) (Classical.not_not.1 e)
      obtain ⟨e2, F', Y', o', hk2⟩ := x.kdOf hd' r'.tg (by omega)
      have t1 : nw (tgE t) ≠ 2 ∧ nw (tgE t) ≠ 3 ∧ (nw (tgE t) < 4 → False) ∧ (8 ≤ nw (tgE t) → nw (tgE t) = 12) ∧ nw (tgE t) ≠ 13 ∧ nw (tgE t) ≠ 12 ∧ (nw (tgE t) = 7 ↔ tgE t = 7) := by rcases r2 with e | e | e | e <;> rw [e] <;> decide
      refine big t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1 t1.2.2.2.2.1 fun s2 y y1 y2 y3 => wp_ite (fun q => absurd q t1.2.2.2.2.2.1) fun _ => ?_
      obtain ⟨a1, -, -, -, -, -, i1, -, -, i2, -, i3, -⟩ := y.kid ((y1 0).den hd) hk
      obtain ⟨b1, -, -, -, -, -, j1, -, -, j2, -, -, -⟩ := y.kid ((y1 0).den hd') hk2
      have non : ∀ {s3 : St σ} (z : Kx V G g0 s3) {r : W} {L : List W}, r = 0 → (∀ k, x.Le k NoW z) → z.top = x.top → z.Mm LqN → ∃ m, SR.norm (r :: L) = SR.norm (m :: L) ∧ LqA t u m ∧ ∃ z : Kx V G g0 s3, (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ z.Mm LqN := fun z r L e z1 z2 z3 => ⟨r, rfl, .inl e, z, z1, z2, z3⟩
      refine wp_ev i1 (wp_ev j1 (wp_seqS (sub y (by omega) i2 j2 y3 fun r s3 z hr z1 z2 z3 => wp_pure (wp_seqS ?_))))
      have xz := fun k => (y1 k).trans (z1 k) (Nat.le_refl _)
      have ze := z2.trans y2
      refine wp_ite (fun q => wp_pure (wp_ite (fun _ => wp_pure ?_) fun q' => absurd q q')) fun q => ?_
      · obtain ⟨m, m1, m2⟩ := non z (L := [0, a ||| (b - 2147483648) <<< (32 : Nat), nw (tgE t), a, b]) q xz ze z3
        exact ⟨m, m1, m2⟩
      have hr := (hr.resolve_left q).2
      obtain ⟨-, a2, -, -, -, -, -, i1, -, -, i2, -, i3, -⟩ := z.kid ((xz 0).den hd) hk
      obtain ⟨-, b2, -, -, -, -, -, j1, -, -, j2, -, -, -⟩ := z.kid ((xz 0).den hd') hk2
      refine wp_ev i1 (wp_ev j1 (sub z (by omega) i2 j2 z3 fun r' s4 v hr' v1 v2 v3 => wp_pure ?_))
      have xv := fun k => (xz k).trans (v1 k) (Nat.le_refl _)
      have ve := v2.trans ze
      refine wp_ite (fun q => wp_pure ?_) fun q => ?_
      · obtain ⟨m, m1, m2⟩ := non v (L := [0, a ||| (b - 2147483648) <<< (32 : Nat), nw (tgE t), a, b]) q xv ve v3
        exact ⟨m, m1, m2⟩
      have hr2 := (hr'.resolve_left q).2
      refine wp_ite (fun q7 => ?_) fun q7 => wp_pure ?_
      · have q7 := t1.2.2.2.2.2.2.1 q7
        obtain ⟨Z, rfl⟩ := Option.ne_none_iff_exists'.1 (r3.1 q7)
        obtain ⟨-, -, -, -, -, k3, -⟩ := v.kid ((xv 0).den hd') hk2
        obtain ⟨Z', rfl⟩ := Option.ne_none_iff_exists'.1 (k3.1 (by omega))
        obtain ⟨-, -, a3, -, -, -, -, -, i1, -, -, -, -, i2⟩ := v.kid ((xv 0).den hd) hk
        obtain ⟨-, -, b3, -, -, -, -, -, j1, -, -, -, -, j2⟩ := v.kid ((xv 0).den hd') hk2
        obtain ⟨i2, i3⟩ := i2 Z rfl
        refine wp_ev i1 (wp_ev j1 (sub v (by omega) i2 (j2 Z' rfl).1 v3 fun r3 s5 u5 hr3 u1 u2 u3 => wp_pure ?_))
        refine ⟨r3, rfl, hr3.imp id fun ⟨h1, h2⟩ => ⟨h1, lvlEq_kd hk hk2 (by omega) hr hr2 fun A B e e' => ?_⟩, u5, fun k => (xv k).trans (u1 k) (Nat.le_refl _), u2.trans ve, u3⟩
        cases e; cases e'; exact h2
      · refine ⟨r', rfl, .inr ⟨(hr'.resolve_left q).1, lvlEq_kd hk hk2 (by omega) hr hr2 fun A B e _ => ?_⟩, v, xv, ve, v3⟩
        exact absurd (t1.2.2.2.2.2.2.2 (r3.2 (by rw [e]; exact fun q => nomatch q))) q7
    | none =>
      obtain ⟨k, a1, a2, a3, r, hk13, v⟩ := Den.view hd
      obtain ⟨k', b1, b2, b3, r', hk', v'⟩ := Den.view hd'
      refine wp_ev r.tg (wp_ev r'.tg (wp_ite (fun _ => wp_pure no) fun e => ?_))
      obtain rfl : k = k' := nw_inj (by omega) (by omega) (Classical.not_not.1 e)
      have fin : ∀ {w : W} {s2 : St σ}, LeqSt C x.dec.Q.fs.atoms s.dec.mem s.dec.ffi s2 → (w ≠ 0 → w = 1 ∧ t.lvlEq u = true) → x.LqP t u w s2 := fun {w s2} h1 h2 => by
        obtain ⟨y, y1, y2, y3⟩ := x.dec.leqSt h1
        have xy := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
        refine ⟨?_, y, xy, y2, hM.move LqN.mono (xy 0) y3⟩
        by_cases c : w = 0
        · exact .inl c
        · exact .inr (h2 c)
      cases v with
      | app | lam | pi | letE => simp only [kdE, reduceCtorEq] at hk
      | bvar => exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => wp_pure no) fun q => absurd (by decide) q
      | fvar => exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure no) fun q => absurd (by decide) q) fun q => absurd (by decide) q))
      | lit e1 e2 j1 j2 =>
        have e : (nw k : W).toNat = k := nw_toNat (by omega)
        have ne : ∀ m : W, m.toNat ≠ k → nw k ≠ m := fun m h q => h (by rw [← q, e])
        exact wp_ite (fun q => absurd q (ne _ (by show 2 ≠ k; omega))) fun _ => wp_ite (fun q => absurd q (ne _ (by show 3 ≠ k; omega))) fun _ => wp_ite (fun q => absurd (BitVec.lt_def.1 q) (by rw [e, show (4 : W).toNat = 4 from rfl]; omega)) fun _ =>
          wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure no) fun q => absurd (ne _ (by show 12 ≠ k; omega)) q) fun q => absurd (BitVec.le_def.2 (by rw [e, show (8 : W).toNat = 8 from rfl]; omega)) q))
      | sort e1 e2 e3 =>
        cases v' with
        | sort f1 f2 f3 =>
          subst e1 f1
          refine wp_ite (fun _ => wp_ev r.a (wp_ev r'.a (wp_retS ?_))) fun q => absurd rfl q
          rw [Nf.Fd_lv_eq G.hctx]
          refine wp_call ((Nf.lv_eq_wp G.hctx G.hA.domL (G.hE 11) x.dec.Q.inv.pre.rep.1.lv (x.dec.Q.leqIn.get x.dec.Q.inv.pre.tab) e3 f3 x.dec.Q.inv.drop).imp (fun w s2 ⟨g1, g2⟩ => wp_pure (fin g1 fun q => ?_)) fun _ _ _ q => wp_throw q)
          split at g2 <;> rename_i c
          · exact ⟨g2, by unfold Expr.lvlEq; simp only [Bool.or_eq_true]; exact .inr c⟩
          · exact absurd g2 q
        | lit => omega
      | const e1 e2 e3 e4 e5 =>
        cases v' with
        | const f1 f2 f3 f4 f5 =>
          subst e1 f1 e2 f2
          refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => wp_ev r.a (wp_ev r'.a (wp_ite (fun _ => wp_pure no) fun q => wp_ev r.b (wp_ev r'.b (wp_retS ?_))))) fun q => absurd rfl q
          have q := nw_inj (by omega) (by omega) (Classical.not_not.1 q)
          subst q
          rw [Nf.Fd_lvs_eq G.hctx]
          have hr := x.dec.Q.inv.pre.rep.1
          refine wp_call ((Nf.lvs_eq_wp1 G.hctx G.hA.domL (G.hE 11) (G.hE 1) hr.lv hr.ls (x.dec.Q.leqIn.get x.dec.Q.inv.pre.tab) e5 f5 x.dec.Q.inv.drop).imp (fun w s2 ⟨g1, g2⟩ => wp_pure (fin g1 fun q' => ?_)) fun _ _ _ q => wp_throw q)
          split at g2 <;> rename_i c
          · exact ⟨g2, by unfold Expr.lvlEq; simp only [Bool.or_eq_true, Bool.and_eq_true]; exact .inr ⟨beq_iff_eq.2 rfl, c⟩⟩
          · exact absurd g2 q'
        | lit => omega
      | proj e1 e2 o1 o2 o3 k1 =>
        cases v' with
        | proj f1 f2 g1 g2 g3 k2 =>
          refine big (by decide) (by decide) (by decide) (by decide) (by decide) fun s2 y y1 y2 y3 => wp_ite (fun _ => ?_) fun q => absurd rfl q
          obtain ⟨a1', a2', a3', -, l1, l2, l3, n1, c1, c2, d1, d2⟩ := y.pkid ((y1 0).den hd) rfl
          obtain ⟨b1', b2', b3', -, m1, m2, m3, n2, c3, c4, d3, d4⟩ := y.pkid ((y1 0).den hd') rfl
          refine wp_ev l1 (wp_ev m1 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨0, rfl, .inl rfl, y, y1, y2, y3⟩))
          refine wp_ev l3 (wp_ev m3 (wp_ite (fun q' => ?_) fun _ => wp_pure ⟨0, rfl, .inl rfl, y, y1, y2, y3⟩))
          refine wp_ev l2 (wp_ev m2 (sub y (by omega) d1 d3 y3 fun w s3 z hw z1 z2 z3 => wp_pure ⟨w, rfl, hw.imp id fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, z, fun k => (y1 k).trans (z1 k) (Nat.le_refl _), z2.trans y2, z3⟩))
          have q1 := (y.nm_iff n1 n2).1 q
          have q2 := nw_inj c2 c4 (c1.symm.trans (q'.trans c3))
          rw [q1, q2]; exact lvlEq_proj h2
        | lit => omega

set_option maxRecDepth 8000 in
/-- **`ix_lvleq`**: the answer 1 is `Expr.lvlEq`. -/
theorem Kx.lvleq (x : Kx V G g0 s) {a b : W} {t u : Expr} (hd : x.D a t) (hd' : x.D b u) : wp (Nm.l_ix_lvleq C a b) (fun w s' => LqA t u w ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  dsimp only [Nm.l_ix_lvleq, Nm.s_ix_lvleq]
  refine wp_ite (fun e => wp_pure ⟨.inr ⟨rfl, ?_⟩, x, fun _ => .refl _, rfl⟩) fun _ => ?_
  · subst e
    obtain rfl := Den.uniq (show Den C s.mem x.Q.fs.atoms x.Q.B a t from hd) hd'
    exact lvlEq_refl _
  refine wp_retS (wp_seqS (wp_call ((x.dec.clear2 LqN).imp (fun _ s1 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have xy := fun k => (x.le_dec.trans (y1 k) (Nat.le_refl _)).trans y.le_dec (Nat.le_refl _)
  refine wp_call ((lvleqGo_wp _ y.dec rfl ((xy 0).den hd) ((xy 0).den hd') (y3.move LqN.mono y.le_dec fun _ _ => rfl)).imp (fun w s2 ⟨e, z, z1, z2, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  exact ⟨e, z, fun k => (xy k).trans (z1 k) (Nat.le_refl _), z2.trans y2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.lvleq
#print axioms ConPanqueque.Lift.Front.lvleqGo_wp
