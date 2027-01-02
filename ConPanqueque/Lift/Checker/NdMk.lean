import ConPanqueque.Lift.Checker.NdNew

/-!
# a node by its key

**`nd_mk_wp`**: `nd_mk` gives the node of a term — the one that is there, or a new one — and keeps the table of the nodes.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

/-- The key of a row. -/
def mkey (k : Nat) (a b c : W) : W × W := (a ||| b <<< (32 : Nat), if k = 4 then 17179869184 else c ||| nw k <<< (32 : Nat))

theorem pair_nat {a b : W} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) : (a ||| b <<< (32 : Nat)).toNat = 2 ^ 32 * b.toNat + a.toNat := by
  have e : (b <<< (32 : Nat)).toNat = 2 ^ 32 * b.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [BitVec.toNat_or, Nat.or_comm, e, ← Nat.two_pow_add_eq_or_of_lt ha]

theorem mkey_nat {k : Nat} {a b c : W} (hk : k ≤ 13) (hc : c.toNat < 2 ^ 32) : (mkey k a b c).2.toNat = 2 ^ 32 * k + if k = 4 then 0 else c.toNat := by
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  unfold mkey
  by_cases h : k = 4
  · simp only [h, ite_true]; decide
  · simp only [h, ite_false]; rw [pair_nat hc (by omega), hkn]

theorem mkey_tag {k : Nat} {a b c : W} (hk : k ≤ 13) (hc : c.toNat < 2 ^ 32) : ktg (mkey k a b c) = nw k := by
  have h := mkey_nat (a := a) (b := b) hk hc
  refine BitVec.eq_of_toNat_eq ?_
  unfold ktg; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, nw_toNat (by omega)]
  split <;> omega

theorem mkey_keyA {k : Nat} {a b c : W} (hk : k ≤ 13) (hc : c.toNat < 2 ^ 32) : KeyA (nw k) (mkey k a b c).1 (mkey k a b c).2 := by
  have h := mkey_nat (a := a) (b := b) hk hc
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  refine ⟨by omega, by rw [h]; split <;> omega, mkey_tag hk hc, fun e => ?_⟩
  have e := congrArg BitVec.toNat e
  rw [hkn, show (4 : W).toNat = 4 from rfl] at e
  unfold mkey; exact ite_eq_left e

theorem mkey_kch {k : Nat} {a b c : W} (hk : k ≤ 13) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) :
    kch (mkey k a b c) = if 4 ≤ k ∧ k ≤ 7 then (if k = 7 then max (max a.toNat b.toNat) c.toNat else max a.toNat b.toNat) else if k = 12 then b.toNat else 0 := by
  have h := mkey_nat (a := a) (b := b) hk hc
  have h0 : (mkey k a b c).1.toNat = 2 ^ 32 * b.toNat + a.toNat := pair_nat ha hb
  unfold kch
  rw [mkey_tag hk hc, nw_toNat (by omega), h, h0]
  have e1 : (2 ^ 32 * b.toNat + a.toNat) % 2 ^ 32 = a.toNat := by omega
  have e2 : (2 ^ 32 * b.toNat + a.toNat) / 2 ^ 32 = b.toNat := by omega
  rw [e1, e2]
  by_cases h7 : k = 7
  · subst h7
    have e3 : (2 ^ 32 * 7 + if 7 = 4 then 0 else c.toNat) % 2 ^ 32 = c.toNat := by rw [ite_eq_right (by decide)]; omega
    rw [e3]
  · simp only [h7, ite_false]

/-- **The key in memory is the key of the row.** -/
theorem _root_.ConPanqueque.Lift.Front.Row.key {C : Ctx} (hA : DomAll C) {m : W → W} {B n k : Nat} {a b c : W} (hn : n < 2 ^ 27) (hk : k ≤ 13) (r : Row C m B (nid n) k a b c) : keyOf m n = mkey k a b c := by
  have hid := nid_nat hn
  have aa := node_ad (N := nid n) (by omega)
  have a4 := aa 4 (by decide); rw [show (4 : W).toNat = 4 from rfl] at a4
  have q0 : align8 (nid n) = nid n := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have q4 : align8 (nid n + 4) = nid n := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  obtain ⟨dw, d0⟩ := dom_w1 (C := C) hA (N := nid n) (by omega) (by omega) (by omega)
  obtain ⟨r1, -, r3, -, -⟩ := row_rd (C := C) m (N := nid n) (by omega) (by omega) dw
  have ra := r.a; have rb := r.b
  rw [ld32_eq C m (by omega), q0, ite_eq_left d0, ite_eq_left (by omega)] at ra
  rw [ld32_eq C m (by omega), q4, ite_eq_left d0, ite_eq_right (by omega)] at rb
  have ra := congrArg BitVec.toNat (Option.some.inj ra)
  have rb := congrArg BitVec.toNat (Option.some.inj rb)
  have rt := congrArg BitVec.toNat (Option.some.inj (r1.symm.trans r.tg))
  have rc := congrArg BitVec.toNat (Option.some.inj (r3.symm.trans r.c))
  unfold lo32 at ra; unfold hi32 at rb
  rw [BitVec.toNat_ofNat] at ra rb rt rc
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  rw [hkn] at rt
  have lw := (m (nid n)).isLt
  have hc : c.toNat < 2 ^ 32 := by omega
  refine Prod.ext ?_ ?_
  · refine BitVec.eq_of_toNat_eq ?_
    show (m _).toNat = (a ||| b <<< (32 : Nat)).toNat
    rw [pair_nat (by omega) (by omega)]; omega
  · have t := tag40 (m (w1A (nid n)))
    show nrm1 _ = _
    unfold nrm1 mkey
    by_cases h : k = 4
    · rw [ite_eq_left (BitVec.eq_of_toNat_eq (by rw [t, show (4 : W).toNat = 4 from rfl]; omega))]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right fun e => h (by have e := congrArg BitVec.toNat e; rw [t, show (4 : W).toNat = 4 from rfl] at e; omega)]
      refine BitVec.eq_of_toNat_eq ?_
      simp only [h, ite_false]
      rw [and40, pair_nat hc (by omega), hkn]; omega

/-- A key gives back the row. -/
theorem mkey_inj {k k' : Nat} {a b c a' b' c' : W} (hk : k ≤ 13) (hk' : k' ≤ 13) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) (ha' : a'.toNat < 2 ^ 32) (hb' : b'.toNat < 2 ^ 32)
    (hc' : c'.toNat < 2 ^ 32) (h : mkey k a b c = mkey k' a' b' c') : k = k' ∧ a = a' ∧ b = b' ∧ (k ≠ 4 → c = c') := by
  have h1 : (a ||| b <<< (32 : Nat)).toNat = (a' ||| b' <<< (32 : Nat)).toNat := congrArg (fun x : W × W => x.1.toNat) h
  have h2 : (mkey k a b c).2.toNat = (mkey k' a' b' c').2.toNat := by rw [h]
  rw [pair_nat ha hb, pair_nat ha' hb'] at h1
  rw [mkey_nat hk hc, mkey_nat hk' hc'] at h2
  have e : k = k' := by split at h2 <;> split at h2 <;> omega
  subst e
  refine ⟨rfl, BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), fun h4 => BitVec.eq_of_toNat_eq ?_⟩
  rw [ite_eq_right h4, ite_eq_right h4] at h2; omega

/-- The same fields at another place. -/
theorem view_mv {A : Atoms} {D : W → Expr → Prop} {N N' a b c : W} {k : Nat} {t t' : Expr} (h' : View A D N a b c k t') (h : View A D N' a b c k t) : View A D N a b c k t := by
  cases h with
  | bvar e h => exact .bvar e h
  | sort e h h1 => exact .sort e h h1
  | const e e' h h1 h2 => exact .const e e' h h1 h2
  | lit e e' h1 h2 h3 h4 => exact .lit e e' h1 h2 h3 h4
  | app o1 o2 h1 h2 => cases h' with
    | app p1 p2 _ _ => exact .app p1 p2 h1 h2
    | lit e1 _ _ _ _ _ => omega
  | lam o1 o2 h1 h2 => cases h' with
    | lam p1 p2 _ _ => exact .lam p1 p2 h1 h2
    | lit e1 _ _ _ _ _ => omega
  | pi o1 o2 h1 h2 => cases h' with
    | pi p1 p2 _ _ => exact .pi p1 p2 h1 h2
    | lit e1 _ _ _ _ _ => omega
  | letE o1 o2 o3 h1 h2 h3 => cases h' with
    | letE p1 p2 p3 _ _ _ => exact .letE p1 p2 p3 h1 h2 h3
    | lit e1 _ _ _ _ _ => omega
  | proj e e' h1 h2 o h => cases h' with
    | proj _ _ _ _ p _ => exact .proj e e' h1 h2 p h
    | lit e1 _ _ _ _ _ => omega
  | fvar e h o h1 => cases h' with
    | fvar _ _ p _ => exact .fvar e h p h1
    | lit e1 _ _ _ _ _ => omega

/-- The newest child is below the node. -/
theorem view_kch {C : Ctx} {m : W → W} {A : Atoms} {B : Nat} {N a b c : W} {k : Nat} {t : Expr} (h : View A (Den C m A B) N a b c k t) (hk : k ≤ 13) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) :
    kch (mkey k a b c) = 0 ∨ (2 ^ 31 ≤ kch (mkey k a b c) ∧ kch (mkey k a b c) < N.toNat ∧ kch (mkey k a b c) % 16 = 0) := by
  have lo : ∀ {N T}, Den C m A B N T → 2 ^ 31 ≤ N.toNat ∧ N.toNat % 16 = 0 := fun h => by obtain ⟨_, _, _, _, r, -⟩ := h.view; exact ⟨r.lo, r.al⟩
  rw [mkey_kch hk ha hb hc]
  cases h with
  | bvar e h => exact .inl rfl
  | sort e h h1 => exact .inl rfl
  | const e e' h h1 h2 => exact .inl rfl
  | lit e e' h1 h2 h3 h4 => left; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | app o1 o2 h1 h2 => have := lo h1; have := lo h2; right; simp; omega
  | lam o1 o2 h1 h2 => have := lo h1; have := lo h2; right; simp; omega
  | pi o1 o2 h1 h2 => have := lo h1; have := lo h2; right; simp; omega
  | letE o1 o2 o3 h1 h2 h3 => have := lo h1; have := lo h2; have := lo h3; right; simp; omega
  | proj e e' h1 h2 o h => have := lo h; right; simp; omega
  | fvar e h o h1 => exact .inl rfl

/-- **The nodes with their table.** -/
structure NdM (C : Ctx) (m : W → W) (A : Atoms) (env : Env) (cnt : Nat) (ps : Nat → List W) (n P : Nat) (sl : Nat → W) (hn : Nat) : Prop where
  e : NdE C m A env (2 ^ 31 + 16 * cnt) ps n P
  t : NdS C m sl cnt hn
  d : ∀ i, 0 < i → i < cnt → ∃ t, Den C m A (2 ^ 31 + 16 * cnt) (nid i) t

/-- A change in the table only. -/
theorem _root_.ConPanqueque.Lift.Front.Den.frT {C : Ctx} {m m' : W → W} {A : Atoms} {B : Nat} (h : Fr m m') {N : W} {t : Expr} (hd : Den C m A B N t) : Den C m' A B N t :=
  hd.keepA (.refl _) (Nat.le_refl _) fun N n1 n2 n0 n3 => by
    have a1 := w1A_toNat (N := N) (by omega)
    have e1 : (68719478024 : W).toNat = 68719478024 := rfl
    have e2 : (68719478144 : W).toNat = 68719478144 := rfl
    exact row_same n2 n0 (h _ (fun c => by unfold InT at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))) (h _ (fun c => by unfold InT at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))

theorem Fr.symm {m m' : W → W} (h : Fr m m') : Fr m' m := fun a x y z => (h a x y z).symm

theorem NdE.frT {C : Ctx} (hA : DomAll C) {m m' : W → W} {A : Atoms} {env : Env} {B : Nat} {ps : Nat → List W} {n P : Nat} (h : NdE C m A env B ps n P) (hB : B ≤ 4026531840) (hf : Fr m m') : NdE C m' A env B ps n P := by
  have e1 : (68719478024 : W).toNat = 68719478024 := rfl
  have e2 : (68719478144 : W).toNat = 68719478144 := rfl
  have e840 : (68719476840 : W).toNat = 68719476840 := rfl
  have e744 : (68719476744 : W).toNat = 68719476744 := rfl
  have e : ∀ q : W, ¬ (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) → q.toNat ≠ 68719478024 → q.toNat ≠ 68719478144 → m' q = m q := fun q x y z =>
    hf q (fun c => x (by unfold InT at c; omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have ph1 : ∀ q, Ph1 q → m' q = m q := fun q hq => by have := hq.num; exact e q (by omega) (by omega) (by omega)
  have col : ∀ q : W, q.toNat % 4 = 0 → 110595407872 ≤ q.toNat → q.toNat < 125896228864 → ld32 C m' q = ld32 C m q := fun q q4 q1 q2 => by
    have := align8_toNat q; exact ld32_congr q4 (e _ (by omega) (by omega) (by omega))
  have wm := e 68719476840 (by omega) (by omega) (by omega)
  refine ⟨fun N t hd => ?_, ⟨?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, h.lo, ?_⟩
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd; have r4 := r.al
    have a1 := w1A_toNat (N := N) (by omega)
    have aP := psA_nat (N := N) (by omega)
    refine (h.all N t (hd.frT hf.symm)).keep r2 r.al (Nat.le_refl _) (fun _ _ => rfl) (e _ (by omega) (by omega) (by omega)) (fun M F hM => ?_) (col _ (by omega) (by omega) (by omega))
    have a5 := mk_ad r1 r2; have a6 := align8_toNat (N >>> (2 : Nat) + 536870912)
    refine hM.keep r2 r.al h.wm (e _ (by omega) (by omega) (by omega)) (by rw [wm]; exact Nat.le_refl _) fun k' hk' => ?_
    have w := h.wm; unfold WmN at w
    have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k'); exact ⟨e _ (by omega) (by omega) (by omega), e _ (by omega) (by omega) (by omega)⟩
  · exact h.pv.sets.keep hA fun q hq => ph1 q (.inl (.inl (.inl hq)))
  · exact h.pv.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => ph1 _ (.inl (.inl (ceA_puown hk).1))
  · intro l hl v hv; have := LVM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.lv l hl v hv
  · intro l hl v hv; have := LSM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.ls l hl v hv
  · exact Reps_keep hA.domL h.rp fun q hq => by have := hq.num; exact e q (by omega) (by omega) (by omega)
  · exact h.kd.congr fun q q1 q2 => e q (by omega) (by omega) (by omega)
  · exact LitI_keep h.li fun q q1 q2 q3 => e q (by omega) (by omega) (by omega)
  · have w := h.wm; unfold WmN at w ⊢; rw [wm]; exact w
  · rw [e _ (by omega) (by omega) (by omega)]; exact h.cnt
  · obtain ⟨f, hf'⟩ := h.xf
    exact ⟨f, hf'.frame (layXF hA) fun q hq => by have := ownXF hq; exact e q (by omega) (by omega) (by omega)⟩

theorem hsh_eq (x y : W) : ((x * 11400714819323198485) ^^^ (x * 11400714819323198485) >>> (29 : Nat) ^^^ y) * 14029467366897019727 = hsh (x, y) := by unfold hsh; rfl
theorem htg_eq (k : W × W) : hsh k >>> (27 : Nat) &&& 15 = htg k := by unfold htg; rfl

/-- **After `nd_mk`.** -/
structure MkPost (C : Ctx) (A : Atoms) (env : Env) (cnt : Nat) (ps : Nat → List W) (n P : Nat) (k : Nat) (a b c : W) (t : Expr) (s : St σ) (w : W) (s' : St σ) : Prop where
  ffi : SameF s.ffi s'.ffi
  res : (∃ i sl' hn', w = nid i ∧ 0 < i ∧ i < cnt ∧ NdM C s'.mem A env cnt ps n P sl' hn' ∧ Den C s'.mem A (2 ^ 31 + 16 * cnt) w t ∧ Fr s.mem s'.mem) ∨
    ∃ ps' n' P' sl' hn' c', w = nid cnt ∧ n ≤ n' ∧ (∀ j, j < n → ps' j = ps j) ∧ NdM C s'.mem A env (cnt + 1) ps' n' P' sl' hn' ∧ Den C s'.mem A (2 ^ 31 + 16 * (cnt + 1)) w t ∧
      Row C s'.mem (2 ^ 31 + 16 * (cnt + 1)) w k a b c' ∧ Ch C s.mem k a c c' ∧ (∀ i, 0 < i → i < cnt → keyOf s.mem i ≠ mkey k a b c) ∧
      (∀ q, ¬ Ph1 q → ¬ Ph2 (2 ^ 31 + 16 * cnt) q → ¬ InT q → q ≠ 68719478024 → q ≠ 68719478144 → s'.mem q = s.mem q) ∧
      Kp A (s.mem 68719478152) (s'.mem 68719478152) ∧ (k = 9 → a.toNat < (s'.mem 68719478152).toNat)

theorem Fd_ndnew {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [110, 100, 95, 110, 101, 119]) [a0, a1, a2, a3, a4] = Nm.l_nd_new C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_nd_new h]; rfl

theorem Ch.frT {C : Ctx} {m m' : W → W} {k : Nat} {a c c' : W} (hf : Fr m m') (h : Ch C m' k a c c') (ha : k = 4 → 2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 32 ∧ a.toNat % 16 = 0) : Ch C m k a c c' := by
  refine ⟨h.1, fun e => ?_⟩
  obtain ⟨a1, a2, a3⟩ := ha e
  have aw := w1A_toNat (N := a) (by omega)
  have e1 : (68719478024 : W).toNat = 68719478024 := rfl
  have e2 : (68719478144 : W).toNat = 68719478144 := rfl
  obtain ⟨r1, r2, -, -⟩ := row_same (C := C) a2 a3 (hf _ (fun c => by unfold InT at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))) (hf _ (fun c => by unfold InT at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
  have h2 := h.2 e
  rw [r1, r2] at h2; exact h2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **`nd_mk`.** -/
theorem nd_mk_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {A : Atoms} (hK : LitK A) {env : Env} {cnt : Nat} {ps : Nat → List W} {n P : Nat}
    {sl : Nat → W} {hn : Nat} (hf : DropOk s.ffi relName) (h : NdM C s.mem A env cnt ps n P sl hn) {k : Nat} {a b c : W} {t : Expr} (hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) a b c k t)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) (hls : k = 3 → ∀ j, j < 2 ^ 32 → b = nw j → LvL A j) :
    wp (Nm.l_nd_mk C (nw k) a b c) (MkPost C A env cnt ps n P k a b c t s) X s := by
  have hc27 := h.t.tab.cap; have hpos := h.t.pos
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  have enB : cnt < 117440512 → nw (2 ^ 31 + 16 * cnt) = nid cnt := fun x => BitVec.eq_of_toNat_eq (by rw [hNB, nid_nat (by omega)])
  have hk13 : k ≤ 13 := by
    cases hv with
    | lit e1 e2 h1 h2 h3 h4 => omega
    | _ => decide
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  have hKA := mkey_keyA (a := a) (b := b) hk13 hc
  have hkc := view_kch hv hk13 ha hb hc
  rw [hNB] at hkc
  have hkv := mkey_kch (k := k) hk13 ha hb hc
  dsimp only [Nm.l_nd_mk, Nm.s_nd_mk]
  have lm := limF hn
  have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
  refine wp_ev (a := nw (2 ^ 31 + 16 * cnt)) (by rw [← h.t.nd]; exact ld64_dom (hA _ (by decide) (by decide) (by decide))) (wp_ev (a := nw (2 ^ 31 + 16 * limF hn)) (by rw [← h.t.lim]; exact ld64_dom (hA _ (by decide) (by decide) (by decide))) (wp_retS ?_))
  -- room
  refine wp_seqI (fun vs s1 => vs = [nw k, a, b, c] ∧ SameF s.ffi s1.ffi ∧ Fr s.mem s1.mem ∧ ∃ sl' hn', NdS C s1.mem sl' cnt hn' ∧ cnt < limF hn') ?_ ?_
  · refine wp_ite (fun g => ?_) fun g => wp_pure ⟨rfl, .refl _, fun _ _ _ _ => rfl, sl, hn, h.t, ?_⟩ <;> rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g
    · refine wp_call ((nd_room_wp (s := s.dec) hA hX hf h.t (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s1 ⟨f1, f2, sl', hn', f3, f4⟩
      exact wp_pure ⟨rfl, f1, f2, sl', hn', f3, f4⟩
    · omega
  clear lm hlim
  rintro vs s1 ⟨rfl, f1, fr1, sl1, hn1, T1, hroom⟩
  have hlim : limF hn1 ≤ 117440512 := by unfold limF; split <;> omega
  have hlim8 : limF hn1 ≤ hn1 := by unfold limF; split <;> omega
  have E1 := h.e.frT hA (by omega) fr1
  have hv1 := view_map hv fun _ _ hd => hd.frT fr1
  have h28 := T1.hn28
  -- the key
  refine wp_popS (wp_seqI (fun vs s2 => vs = [(mkey k a b c).2, (mkey k a b c).1, nw k, a, b, c] ∧ Still s1 s2) ?_ ?_)
  · nrm
    refine wp_ite (fun g => wp_pure ⟨?_, rfl, rfl⟩) fun g => wp_pure ⟨?_, rfl, rfl⟩
    · have g' : k = 4 := by have g := congrArg BitVec.toNat g; rw [hkn] at g; exact g
      subst g'; rfl
    · have g' : k ≠ 4 := fun e => g (by rw [e]; rfl)
      unfold mkey; simp only [g', ite_false]
  rintro vs s2 ⟨rfl, m2, f2⟩
  nrm
  generalize hky : mkey k a b c = ky at hKA hkc hkv ⊢
  -- a node with the key
  have hit : ∀ i s4, 0 < i → i < cnt → keyOf s1.mem i = ky → Still s1 s4 → MkPost C A env cnt ps n P k a b c t s (nid i) s4 := by
    intro i s4 i0 i1 hi ⟨h14, f4⟩
    refine ⟨by rw [f4]; exact f1, .inl ⟨i, sl1, hn1, rfl, i0, i1, ⟨by rw [h14]; exact E1, by rw [h14]; exact T1, fun j j0 j1 => ?_⟩, ?_, by rw [h14]; exact fr1⟩⟩
    · obtain ⟨t', ht'⟩ := h.d j j0 j1; rw [h14]; exact ⟨t', ht'.frT fr1⟩
    · obtain ⟨t', ht'⟩ := h.d i i0 i1
      obtain ⟨k', a', b', c', r', hk', v'⟩ := (ht'.frT fr1).view
      have rl := (row_rd (C := C) s1.mem r'.hi r'.al (dom_w1 hA r'.lo r'.hi r'.al).1).2.2.1
      have e := (r'.key hA (by omega) hk').symm.trans (hi.trans hky.symm)
      have aN := (node_ad (N := nid i) r'.hi)
      have a4 := aN 4 (by decide); have a8 := aN 8 (by decide)
      rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8
      have h16 := r'.al; obtain ⟨rfl, rfl, rfl, e4⟩ := mkey_inj hk' hk13 (ld32_lt (by omega) r'.a) (ld32_lt (by omega) r'.b) (ld32_lt (by omega) r'.c) ha hb hc e
      rw [h14]
      exact .of_view r' (view_mv v' (view_c hv1 e4))
  -- where the probe starts
  refine wp_popS (wp_seqI (fun vs s3 => vs = endA ky 0 :: hsh ky >>> (32 : Nat) :: htg ky :: slA (path ky hn1 0) :: ky.2 :: ky.1 :: nw k :: [a, b, c] ∧ Still s1 s3 ∧ ∀ n, 0 < n → n < cnt → Adj ky n → keyOf s1.mem n ≠ ky) ?_ ?_)
  · refine wp_popS (wp_seqI (fun vs s3 => ∃ M : W, M.toNat = kch ky ∧ vs = M :: 0 :: hsh ky >>> (32 : Nat) :: htg ky :: hsh ky :: ky.2 :: ky.1 :: nw k :: [a, b, c] ∧ Still s1 s3) ?_ ?_)
    · simp only [hsh_eq, htg_eq]
      have n4 : (4 : W).toNat = 4 := rfl
      have n7 : (7 : W).toNat = 7 := rfl
      have n12 : (12 : W).toNat = 12 := rfl
      refine wp_ite (fun g => ?_) fun g => wp_pure ⟨0, ?_, rfl, m2, f2⟩
      · rw [BitVec.le_def, hkn, n4] at g
        refine wp_ite (fun g' => ?_) fun g' => ?_ <;> rw [BitVec.le_def, hkn, n7] at g'
        · rw [ite_eq_left ⟨g, g'⟩] at hkv
          refine wp_seqI (fun vs s3 => ∃ M : W, M.toNat = max a.toNat b.toNat ∧ vs = M :: 0 :: hsh ky >>> (32 : Nat) :: htg ky :: hsh ky :: ky.2 :: ky.1 :: nw k :: [a, b, c] ∧ Still s1 s3) ?_ ?_
          · refine wp_ite (fun l => wp_pure ⟨b, ?_, rfl, m2, f2⟩) fun l => wp_pure ⟨a, ?_, rfl, m2, f2⟩ <;> rw [BitVec.lt_def] at l <;> omega
          rintro vs s3 ⟨M, hM, rfl, m3, f3⟩
          nrm
          refine wp_ite (fun g7 => ?_) fun g7 => wp_pure ⟨M, ?_, rfl, m3, f3⟩
          · have g7 := congrArg BitVec.toNat g7
            rw [hkn, n7] at g7
            rw [ite_eq_left g7] at hkv
            refine wp_ite (fun l => wp_pure ⟨c, ?_, rfl, m3, f3⟩) fun l => wp_pure ⟨M, ?_, rfl, m3, f3⟩ <;> rw [BitVec.lt_def] at l <;> omega
          · rw [ite_eq_right fun e => g7 (by rw [e]; rfl)] at hkv; omega
        · rw [ite_eq_right (by omega)] at hkv
          refine wp_ite (fun g2 => wp_pure ⟨b, ?_, rfl, m2, f2⟩) fun g2 => wp_pure ⟨0, ?_, rfl, m2, f2⟩
          · have g2 := congrArg BitVec.toNat g2
            rw [hkn, n12] at g2
            rw [ite_eq_left g2] at hkv; exact hkv.symm
          · rw [ite_eq_right fun e => g2 (by rw [e]; rfl)] at hkv; exact hkv.symm
      · rw [BitVec.le_def, hkn, n4] at g
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hkv; exact hkv.symm
    rintro vs s3 ⟨M, hM, rfl, m3, f3⟩
    nrm
    refine wp_ite (fun g => ?_) fun g => ?_
    · have hz : kch ky = 0 := by rw [← hM, g]; rfl
      refine wp_ev (a := nw hn1) (by show ld64 C s3.mem _ = _; rw [m3, ← T1.hnc]; exact ld64_dom (hA _ (by decide) (by decide) (by decide))) (wp_pure ⟨?_, ⟨m3, f3⟩, fun n _ _ q => by have := q.2; omega⟩)
      nrm
      rw [hom_slot ky h28, path_leaf hz]
      unfold endA; rw [ite_eq_left hz, Nat.add_zero]
    · have hz : kch ky ≠ 0 := fun e => g (BitVec.eq_of_toNat_eq (hM.trans e))
      have hr := hkc.resolve_left hz
      have hl : loc ky + 16 < 2 ^ 29 := by unfold loc; omega
      have h27 : kch ky < 4026531840 := by omega
      -- right behind the newer child
      refine wp_seqI (fun vs s4 => vs = [M, 0, hsh ky >>> (32 : Nat), htg ky, hsh ky, ky.2, ky.1, nw k, a, b, c] ∧ Still s1 s4 ∧ ∀ n, 0 < n → n < cnt → Adj ky n → keyOf s1.mem n ≠ ky)
        (adj_wp (k0 := ky.1) (k1 := ky.2) hA (by rw [m3]; exact T1) hKA hM hr.1 hr.2.1 hr.2.2 (fun n n0 n1 e => hit n s3 n0 n1 (by rw [← m3]; exact e) ⟨m3, f3⟩) fun no => ⟨rfl, ⟨m3, f3⟩, fun n n0 n1 q => by rw [← m3]; exact no n n0 n1 q⟩) ?_
      rintro vs s4 ⟨rfl, st, no⟩
      nrm
      refine wp_pure ⟨?_, st, no⟩
      have q1 := loc_slot hM hr.1 h27 hr.2.2
      have q2 := slA_end hl
      have q3 : path ky hn1 0 = loc ky := (path_kid hz (Nat.zero_lt_succ 15)).trans (Nat.add_zero _)
      have q4 : endA ky 0 = slA (loc ky + 16) := by unfold endA; rw [ite_eq_right hz, ite_eq_left (Nat.zero_lt_succ 15)]
      rw [q3, q4, ← q2, ← q1]
      clear q1 q2 q3 q4
      generalize (2147483648 : W) = z1
      generalize (106300440576 : W) = z2
      generalize (32 : W) = z3
      rfl
  rintro vs s3 ⟨rfl, ⟨m3, f3⟩, hna⟩
  -- the probe
  have T3 : NdT C s3.mem sl1 cnt hn1 := by rw [m3]; exact T1.toNdT
  refine wp_seqS (find_wp (tag := nw k) (k0 := ky.1) (k1 := ky.2) (R := [a, b, c]) hA T3 hpos hKA (by rcases hkc with e | e <;> (show kch ky < _; omega)) (by rw [m3]; exact hna) ?_ ?_)
  · intro i s4 i0 i1 hi ⟨m4, f4⟩
    exact hit i s4 i0 i1 (by rw [← m3]; exact hi) ⟨m4.trans m3, f4.trans f3⟩
  · intro i e s4 i1 i2 i3 ⟨m4, f4⟩
    have h14 : s4.mem = s1.mem := m4.trans m3
    have hb3 := T3.tab.bound hpos (k := ky) (by rcases hkc with e | e <;> omega) i1
    have hj : path ky hn1 i < 2 ^ 29 := by omega
    have c27 : cnt < 117440512 := by omega
    show wp _ _ _ _
    nrm
    rw [Fd_ndnew hctx]
    have E4 : NdE C s4.mem A env (2 ^ 31 + 16 * cnt) ps n P := by rw [h14]; exact E1
    have hv4 : View A (Den C s4.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) a b c k t := by rw [h14]; exact hv1
    have f04 : SameF s.ffi s4.ffi := by rw [f4, f3]; exact f1
    refine wp_call ((nd_new_wp (s := s4.dec) hctx hA hX hK (hf.same f04) E4 (by omega) (by omega) hv4 ha hb hc hls).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s5 ⟨rfl, f5, o5, kp5, ps', n', P', c', n1, n2, E5, D5, R5, C5⟩
    have o5 : ∀ q, ¬ Ph1 q → ¬ Ph2 (2 ^ 31 + 16 * cnt) q → s5.mem q = s1.mem q := fun q x y => (o5 q x y).trans (congrFun h14 q)
    have o5' : ∀ q : W, (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt) → s5.mem q = s1.mem q := fun q hq =>
      o5 q (fun c => by have := c.num; omega) (fun c => by unfold Ph2 at c; omega)
    -- the slot
    obtain ⟨m6, u1, u2, u3⟩ := slot_st (C := C) hA (m := s5.mem) (sl := sl1) (fun j hj' => by
      obtain ⟨-, t'⟩ := dom_sl (C := C) hA hj'
      rw [← T1.rd j hj']; exact ld32_congr (sl_mod j hj') (o5' _ (.inl (by unfold InT at t'; omega)))) hj (w := enc cnt ky) (enc_lt (by omega) ky)
    refine wp_upd (m := m6) (by rw [enB c27]; show st32 C s5.mem _ _ = _; rw [enc_eq]; exact u1) (wp_pure ?_)
    have fr6 : Fr s5.mem m6 := fun q x _ _ => u3 q x
    have o6 : ∀ q : W, q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt) → m6 q = s1.mem q := fun q hq =>
      (u3 q fun c => by unfold InT at c; omega).trans (o5' q (.inr hq))
    have e31 : 2 ^ 31 + 16 * (cnt + 1) = 2 ^ 31 + 16 * cnt + 16 := by omega
    have E6 : NdE C m6 A env (2 ^ 31 + 16 * (cnt + 1)) ps' n' P' := by rw [e31]; exact E5.frT hA (by omega) fr6
    have D6 : Den C m6 A (2 ^ 31 + 16 * (cnt + 1)) (nw (2 ^ 31 + 16 * cnt)) t := by rw [e31]; exact D5.frT fr6
    have row6 : Row C m6 (2 ^ 31 + 16 * (cnt + 1)) (nw (2 ^ 31 + 16 * cnt)) k a b c' := by
      have a1 := w1A_toNat (N := nw (2 ^ 31 + 16 * cnt)) (by omega)
      obtain ⟨g1, g2, g3, g4⟩ := row_same (C := C) (m := s5.mem) (m' := m6) (N := nw (2 ^ 31 + 16 * cnt)) (by omega) (by omega) (u3 _ fun c => by unfold InT at c; omega) (u3 _ fun c => by unfold InT at c; omega)
      exact ⟨R5.lo, R5.hi, R5.al, by rw [e31]; exact R5.bd, g1.trans R5.tg, g3.trans R5.a, g4.trans R5.b, g2.trans R5.c⟩
    have hc' : c'.toNat < 2 ^ 32 := by
      have := (node_ad (N := nw (2 ^ 31 + 16 * cnt)) (by omega)) 8 (by decide)
      rw [show (8 : W).toNat = 8 from rfl] at this
      exact ld32_lt (by omega) row6.c
    have key6 : keyOf m6 cnt = ky := by
      have r := row6; rw [enB c27] at r
      rw [r.key hA (by omega) hk13, ← hky]
      unfold mkey
      by_cases h4 : k = 4
      · simp only [h4, ite_true]
      · rw [C5.1 h4]
    have keyo : ∀ i, i < cnt → keyOf m6 i = keyOf s1.mem i := fun i hi => by
      have hid := nid_nat (n := i) (by omega)
      have a1 := w1A_toNat (N := nid i) (by omega)
      unfold keyOf; rw [o6 _ (.inr (.inr (by omega))), o6 _ (.inr (.inr (by omega)))]
    have key3 : ∀ i, 0 < i → i < cnt → keyOf s1.mem i ≠ ky := fun i i0 i1 => by rw [← m3]; exact i3 i i0 i1
    have key0 : ∀ i, i < cnt → keyOf s1.mem i = keyOf s.mem i := fun i hi => by
      have hid := nid_nat (n := i) (by omega)
      have a1 := w1A_toNat (N := nid i) (by omega)
      have e1 : (68719478024 : W).toNat = 68719478024 := rfl
      have e2 : (68719478144 : W).toNat = 68719478144 := rfl
      have fq : ∀ q : W, q.toNat < 2 ^ 36 → s1.mem q = s.mem q := fun q hq => fr1 q (fun c => by unfold InT at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
      unfold keyOf; rw [fq _ (by omega), fq _ (by omega)]
    have e1 : (68719478024 : W).toNat = 68719478024 := rfl
    have e2 : (68719478144 : W).toNat = 68719478144 := rfl
    have S6 : NdS C m6 (fun j => if j = path ky hn1 i then enc cnt ky else sl1 j) (cnt + 1) hn1 := by
      refine ⟨⟨(T1.tab.put hpos (k := ky) (by rcases hkc with e | e <;> omega) i1 i2 c27 (by omega) key3).congr fun i hi => ?_, u2, h28, by rw [o6 _ (.inl e1)]; exact T1.hnc⟩, fun i i0 hi => ?_, by omega, T1.h20,
        by rw [o6 _ (.inr (.inl e2))]; exact T1.lim, by omega, E6.cnt⟩
      · by_cases c : i = cnt
        · subst c; simp only [ite_true]; exact key6
        · simp only [c, ite_false]; exact keyo i (by omega)
      · by_cases c : i = cnt
        · subst c; rw [key6]; exact hkc
        · rw [keyo i (by omega)]; exact T1.ch i i0 (by omega)
    refine ⟨f04.trans f5, .inr ⟨ps', n', P', _, hn1, c', enB c27, n1, n2, ⟨E6, S6, fun i i0 hi => ?_⟩, D6, row6, ?_, fun i i0 hi => ?_, fun q q1 q2 q3 q4 q5 => ?_, ?_⟩⟩
    · by_cases c : i = cnt
      · subst c; exact ⟨t, by rw [← enB c27]; exact D6⟩
      · obtain ⟨t', ht'⟩ := h.d i i0 (by omega)
        refine ⟨t', (ht'.frT fr1).keepA (.refl _) (by omega) fun N x1 x2 x0 x3 => ?_⟩
        have a1 := w1A_toNat (N := N) (by omega)
        exact row_same x2 x0 (o6 _ (.inr (.inr (by omega)))) (o6 _ (.inr (.inr (by omega))))
    · have C5 : Ch C s1.mem k a c c' := by have := C5; rw [show s4.dec.mem = s1.mem from h14] at this; exact this
      refine C5.frT fr1 fun e => ?_
      subst e
      obtain ⟨F, E, hF, -, -⟩ := view_bin hv ⟨by decide, by decide⟩
      obtain ⟨_, _, _, _, r', -⟩ := hF.view
      exact ⟨r'.lo, r'.hi, r'.al⟩
    · rw [← key0 i hi, hky]; exact key3 i i0 hi
    · exact (u3 q q3).trans ((o5 q q1 q2).trans (fr1 q q3 q4 q5))
    · have eK : (68719478152 : W).toNat = 68719478152 := rfl
      have k0 : s4.mem 68719478152 = s.mem 68719478152 := (congrFun h14 _).trans (fr1 _ (fun c => by unfold InT at c; omega) (by decide) (by decide))
      show Kp A _ (m6 68719478152) ∧ (k = 9 → _ < (m6 68719478152).toNat)
      rw [u3 _ (fun c => by unfold InT at c; omega), ← k0]; exact kp5
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.nd_mk_wp
