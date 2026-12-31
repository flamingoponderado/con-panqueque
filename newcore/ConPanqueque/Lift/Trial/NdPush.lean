import ConPanqueque.Lift.Trial.NdEnv

/-!
# Trial: one more node

**`NdE.push`**: when the words of the node `B` are written and the others stay, the state of the nodes holds below `B + 1`.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

/-- The words that belong to the node `B` or are written with it. -/
def Ph2 (B : Nat) (q : W) : Prop := q.toNat = 68719476744 ∨ q.toNat = 68719476840 ∨ (16 * B ≤ q.toNat ∧ q.toNat < 16 * B + 16) ∨ q.toNat = 4 * B / 8 * 8 ∨ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528) ∨
  q.toNat = (110595407872 + 4 * B) / 8 * 8 ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (181196029952 ≤ q.toNat ∧ q.toNat < 181732900864)

theorem view_map {A : Atoms} {D D' : W → Expr → Prop} {N a b c : W} {k : Nat} {t : Expr} (h : View A D N a b c k t) (f : ∀ N t, D N t → D' N t) : View A D' N a b c k t := by
  cases h with
  | bvar e h => exact .bvar e h
  | sort e h h1 => exact .sort e h h1
  | const e e' h h1 h2 => exact .const e e' h h1 h2
  | app o1 o2 h1 h2 => exact .app o1 o2 (f _ _ h1) (f _ _ h2)
  | lam o1 o2 h1 h2 => exact .lam o1 o2 (f _ _ h1) (f _ _ h2)
  | pi o1 o2 h1 h2 => exact .pi o1 o2 (f _ _ h1) (f _ _ h2)
  | letE o1 o2 o3 h1 h2 h3 => exact .letE o1 o2 o3 (f _ _ h1) (f _ _ h2) (f _ _ h3)
  | lit e e' h1 h2 h3 h4 => exact .lit e e' h1 h2 h3 h4
  | proj e e' h1 h2 o h => exact .proj e e' h1 h2 o (f _ _ h)
  | fvar e h o h1 => exact .fvar e h o (f _ _ h1)

/-- The third field of an application is free. -/
theorem view_c {A : Atoms} {D : W → Expr → Prop} {N a b c c' : W} {k : Nat} {t : Expr} (h : View A D N a b c k t) (e : k ≠ 4 → c' = c) : View A D N a b c' k t := by
  by_cases hk : k = 4
  · cases h with
    | app o1 o2 h1 h2 => exact .app o1 o2 h1 h2
    | lit e1 e' h1 h2 h3 h4 => omega
    | _ => omega
  · rw [e hk]; exact h

/-- A term below `B` in the memory that has more nodes. -/
theorem den_old {C : Ctx} {m m' : W → W} {A : Atoms} {B B' : Nat} (hr : ∀ {N : W} {k a b c}, Row C m' B' N k a b c → N.toNat < B → Row C m B N k a b c) {N : W} {t : Expr} (h : Den C m' A B' N t) (hN : N.toNat < B) : Den C m A B N t := by
  induction h with
  | bvar r h => exact .bvar (hr r hN) h
  | sort r h h1 => exact .sort (hr r hN) h h1
  | const r h h1 h2 => exact .const (hr r hN) h h1 h2
  | app r o1 o2 _ _ i1 i2 => exact .app (hr r hN) o1 o2 (i1 (by omega)) (i2 (by omega))
  | lam r o1 o2 _ _ i1 i2 => exact .lam (hr r hN) o1 o2 (i1 (by omega)) (i2 (by omega))
  | pi r o1 o2 _ _ i1 i2 => exact .pi (hr r hN) o1 o2 (i1 (by omega)) (i2 (by omega))
  | letE r o1 o2 o3 _ _ _ i1 i2 i3 => exact .letE (hr r hN) o1 o2 o3 (i1 (by omega)) (i2 (by omega)) (i3 (by omega))
  | lit r h1 h2 h3 h4 => exact .lit (hr r hN) h1 h2 h3 h4
  | proj r h1 h2 o _ i => exact .proj (hr r hN) h1 h2 o (i (by omega))
  | fvar r h o _ i => exact .fvar (hr r hN) h o (i (by omega))

/-- The four reads of a row depend on its two words. -/
theorem row_same {C : Ctx} {m m' : W → W} {N : W} (h2 : N.toNat < 2 ^ 32) (e0 : m' (N <<< (4 : Nat)) = m (N <<< (4 : Nat))) (e1 : m' (w1A N) = m (w1A N)) :
    ld8 C m' (N <<< (4 : Nat) + 12) = ld8 C m (N <<< (4 : Nat) + 12) ∧ ld32 C m' (N <<< (4 : Nat) + 8) = ld32 C m (N <<< (4 : Nat) + 8) ∧
      ld32 C m' (N <<< (4 : Nat)) = ld32 C m (N <<< (4 : Nat)) ∧ ld32 C m' (N <<< (4 : Nat) + 4) = ld32 C m (N <<< (4 : Nat) + 4) := by
  obtain ⟨a0, aa⟩ := node_ad h2
  have a4 := aa 4 (by decide); have a8 := aa 8 (by decide)
  rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8
  have q0 : align8 (N <<< (4 : Nat)) = N <<< (4 : Nat) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have q4 : align8 (N <<< (4 : Nat) + 4) = N <<< (4 : Nat) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  exact ⟨ld8_congr (by rw [al_w1 h2 (by decide) (by decide)]; exact e1), ld32_congr (by omega) (by rw [al_w1 h2 (by decide) (by decide)]; exact e1), ld32_congr (by omega) (by rw [q0]; exact e0),
    ld32_congr (by omega) (by rw [q4]; exact e0)⟩

/-- **One more node.** -/
theorem NdE.push {C : Ctx} (hA : DomAll C) {m m' : W → W} {A : Atoms} {env : Env} {B : Nat} {ps : Nat → List W} {n P : Nat} (h : NdE C m A env B ps n P) (hB : B < 3221225472) {k : Nat} {a b c : W} {t : Expr}
    (hr : Row C m' (B + 1) (nw B) k a b c) (hv : View A (Den C m A B) (nw B) a b c k t) (e : ∀ q, ¬ Ph2 B q → m' q = m q) (hcnt : m' 68719476744 = nw (B + 1))
    (hmw : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N' ≠ nw B → MW C m N' M' F' → MW C m' N' M' F') (hpa : ∀ N' : W, N'.toNat < B → ld32 C m' (psA N') = ld32 C m (psA N'))
    (hwm : WmN m') (hxf : ∃ f, T64.Map64 C m' xfD xfP 24 f) (new : NInf C m' A env ps n (nw B) t) : NdE C m' A env (B + 1) ps n P ∧ Den C m' A (B + 1) (nw B) t := by
  have hlo := h.lo
  have hNB : (nw B).toNat = B := nw_toNat (by omega)
  have rows : ∀ N : W, 2 ^ 31 ≤ N.toNat → N.toNat < B → m' (N <<< (4 : Nat)) = m (N <<< (4 : Nat)) ∧ m' (w1A N) = m (w1A N) := fun N n1 n2 => by
    have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
    exact ⟨e _ fun c => by unfold Ph2 at c; omega, e _ fun c => by unfold Ph2 at c; omega⟩
  have up : ∀ {N : W} {t : Expr}, Den C m A B N t → Den C m' A (B + 1) N t := fun hd => hd.keep (.refl _) (Nat.le_succ _) fun N n1 n2 n3 => by
    obtain ⟨r0, r1⟩ := rows N n1 n3; exact row_same n2 r0 r1
  have down : ∀ {N : W} {k a b c}, Row C m' (B + 1) N k a b c → N.toNat < B → Row C m B N k a b c := fun {N k a b c} r hN => by
    obtain ⟨r0, r1⟩ := rows N r.lo hN
    obtain ⟨e1, e2, e3, e4⟩ := row_same (C := C) r.hi r0 r1
    exact ⟨r.lo, r.hi, hN, e1.symm.trans r.tg, e3.symm.trans r.a, e4.symm.trans r.b, e2.symm.trans r.c⟩
  have hd : Den C m' A (B + 1) (nw B) t := .of_view hr (view_map hv fun _ _ => up)
  have ne1 : ∀ q : W, PvOwn q ∨ LvA q ∨ (94489280512 ≤ q.toNat ∧ q.toNat < 103079215104) ∨ (68719477248 ≤ q.toNat ∧ q.toNat < 68719477496) ∨ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → ¬ Ph2 B q := fun q hq c => by
    have hq : Ph1 q ∨ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨
        (94489280512 ≤ q.toNat ∧ q.toNat < 103079215104) ∨ (68719477248 ≤ q.toNat ∧ q.toNat < 68719477496) ∨ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) := by
      rcases hq with h | h | h
      · exact .inl (.inl h)
      · have := h.num; omega
      · omega
    unfold Ph2 at c
    rcases hq with h | h
    · have := h.num; omega
    · omega
  have col : ∀ q : W, q.toNat % 4 = 0 → 124554051584 ≤ q.toNat → q.toNat < 125896228864 → ld32 C m' q = ld32 C m q := fun q q4 q1 q2 => by
    have := align8_toNat q; exact ld32_congr q4 (e _ (ne1 _ (.inl (.inr (by omega)))))
  refine ⟨⟨fun N t' hd' => ?_, ⟨?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, hwm, hcnt, by omega, hxf⟩, hd⟩
  · obtain ⟨_, _, _, _, r, -⟩ := hd'.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd
    by_cases c : N.toNat < B
    · refine (h.all N t' (den_old down hd' c)).keep r2 (Nat.le_refl _) (fun _ _ => rfl) (rows N r1 c).2 (fun M F hM => hmw N M F r1 r2 (fun q => by rw [q, hNB] at c; omega) hM) (hpa N c)
    · obtain rfl : N = nw B := BitVec.eq_of_toNat_eq (by rw [hNB]; omega)
      rw [hd'.uniq hd]; exact new
  · exact h.pv.sets.keep hA fun q hq => e q (ne1 q (.inl (.inl (.inl hq))))
  · exact h.pv.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => e _ (ne1 _ (.inl (.inl (ceA_puown hk).1)))
  · intro l hl v hv; have := LVM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.lv l hl v hv
  · intro l hl v hv; have := LSM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.ls l hl v hv
  · exact Reps_keep hA.domL h.rp fun q hq => e q (ne1 q (.inr (.inl hq)))
  · exact h.kd.congr fun q q1 q2 => e q (ne1 q (.inr (.inr (.inl ⟨q1, q2⟩))))
  · exact LitI_keep h.li fun q q1 q2 q3 => e q (ne1 q (by omega))

/-- **The two words of a row, and what they are read as.** -/
theorem row_new {C : Ctx} (hA : DomAll C) {m : W → W} {N a b c : W} {k r B : Nat} {fl : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h3 : N.toNat < B) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32)
    (hk : k ≤ 13) (hf : fl.toNat < 8) (hr : r ≤ 65535) (e0 : m (N <<< (4 : Nat)) = a ||| b <<< (32 : Nat)) (e1 : m (w1A N) = c ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)) :
    Row C m B N k a b c ∧ ld8 C m (N <<< (4 : Nat) + 13) = some fl ∧ ∃ w, ld32 C m (N <<< (4 : Nat) + 12) = some w ∧ w >>> (16 : Nat) = nw r := by
  have dw := (dom_w1 hA h1 h2).1
  obtain ⟨a0, aa⟩ := node_ad h2
  have a4 := aa 4 (by decide); rw [show (4 : W).toNat = 4 from rfl] at a4
  have q0 : align8 (N <<< (4 : Nat)) = N <<< (4 : Nat) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have q4 : align8 (N <<< (4 : Nat) + 4) = N <<< (4 : Nat) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have d0 : C.dom (N <<< (4 : Nat)) = true := hA _ (by omega) (by omega) (by omega)
  have sh : ∀ (x : W) (j : Nat), x.toNat * 2 ^ j < 2 ^ 64 → (x <<< j).toNat = 2 ^ j * x.toNat := fun x j h => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.mul_comm]
  have n0 : (a ||| b <<< (32 : Nat)).toNat = 2 ^ 32 * b.toNat + a.toNat := by
    rw [BitVec.toNat_or, Nat.or_comm, sh b 32 (by omega), ← Nat.two_pow_add_eq_or_of_lt ha]
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  have hrn : (nw r).toNat = r := nw_toNat (by omega)
  have n1 : (c ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)).toNat = 2 ^ 48 * r + (2 ^ 40 * fl.toNat + (2 ^ 32 * k + c.toNat)) := by
    rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, sh (nw k) 32 (by omega), sh fl 40 (by omega), sh (nw r) 48 (by omega), hkn, hrn, Nat.or_comm c.toNat, ← Nat.two_pow_add_eq_or_of_lt hc,
      Nat.or_comm (2 ^ 32 * k + c.toNat), ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.or_comm (2 ^ 40 * fl.toNat + (2 ^ 32 * k + c.toNat)), ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  obtain ⟨r1, r2, r3, r4, -⟩ := row_rd (C := C) m h2 dw
  rw [e1, n1] at r1 r2 r3 r4
  refine ⟨⟨h1, h2, h3, r1.trans (congrArg some (BitVec.eq_of_toNat_eq ?_)), ?_, ?_, r3.trans (congrArg some (BitVec.eq_of_toNat_eq ?_))⟩, r2.trans (congrArg some (BitVec.eq_of_toNat_eq ?_)), _, r4, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat, hkn]; omega
  · rw [ld32_eq C m (by omega), q0, ite_eq_left d0, ite_eq_left (by omega), e0]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    unfold lo32; rw [BitVec.toNat_ofNat, n0]; omega
  · rw [ld32_eq C m (by omega), q4, ite_eq_left d0, ite_eq_right (by omega), e0]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    unfold hi32; rw [BitVec.toNat_ofNat, n0]; omega
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hrn]; omega
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdE.push
#print axioms ConPanqueque.Lift.Nd.row_new
