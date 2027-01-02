import ConPanqueque.Lift.Checker.NodeOk

/-!
# loose bound variables

The range of a node is stored with 16 bits; a saturated one is computed by `fe_xrng`, with a memo.  **`loose_wp`**: if `fe_loose` answers `0`, the term is closed.
(`fe_xrng` also stops at `0xFFFFFFF0`; `Rg` says what is left of the bound then: a node has fewer nodes above it than that.)
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- The descriptor and the area of the table `T_FE_RW`. -/
abbrev rwD : W := 68719483072
abbrev rwP : W := 179048546304

theorem rwL {C : Ctx} (hD : DomAll C) : T64.Lay C rwD rwP 26 :=
  ⟨by decide, by decide, by decide, fun a h1 h2 h3 => hD a h1 (by have : rwP.toNat = 179048546304 := rfl; omega) (by have : rwP.toNat = 179048546304 := rfl; omega),
    by decide, by decide, fun a h1 h2 h3 => hD a h1 (by have : rwD.toNat = 68719483072 := rfl; omega) (by have : rwD.toNat = 68719483072 := rfl; omega), by
      simp only [Apart]; decide⟩

theorem rwOwn_num {a : W} (h : T64.Own rwD rwP 26 a) : (68719483072 ≤ a.toNat ∧ a.toNat < 68719483136) ∨ (179048546304 ≤ a.toNat ∧ a.toNat < 181196029952) := by
  have e1 : rwD.toNat = 68719483072 := rfl
  have e2 : rwP.toNat = 179048546304 := rfl
  unfold T64.Own at h
  omega

/-- **The stored ranges**: saturated, or a bound. -/
def RngC (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) : Prop := ∀ N t, Den C m A B N t → ∀ w, ld32 C m (N + 12) = some w →
  w >>> (16 : Nat) = 65535 ∨ t.bvarBound ≤ (w >>> (16 : Nat)).toNat

/-- What `fe_xrng` answers for the node `N`. -/
def Rg (N : W) (t : Expr) (r : W) : Prop := r.toNat ≤ 4294967280 ∧ (t.bvarBound ≤ r.toNat ∨ 4294967280 + 2 ^ 31 ≤ r.toNat + N.toNat)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat} {env : Env}

theorem Row.low {m m' : W → W} (h : ∀ q : W, q.toNat < 2 ^ 36 → m' q = m q) {N a b c : W} {k : Nat} (r : Row C m B N k a b c) :
    Row C m' B N k a b c := by
  have := r.hi; have h16 := r.al
  have ea := node_ad r.hi
  have a12 := ea 12 (by decide); have a4 := ea 4 (by decide); have a8 := ea 8 (by decide)
  simp only [show (12 : W).toNat = 12 from rfl, show (4 : W).toNat = 4 from rfl, show (8 : W).toNat = 8 from rfl] at a12 a4 a8
  refine ⟨r.lo, r.hi, r.al, r.bd, (ld8_congr (h _ ?_)).trans r.tg, (ld32_congr (by omega) (h _ ?_)).trans r.a, (ld32_congr (by omega) (h _ ?_)).trans r.b,
    (ld32_congr (by omega) (h _ ?_)).trans r.c⟩ <;> rw [align8_toNat] <;> omega

/-- The state of the walk: the memory is `m0` but for the table, whose entries are right. -/
def XrS (C : Ctx) (A : Atoms) (B : Nat) (m0 : W → W) (φ : HolFfiState σ) (s : St σ) : Prop :=
  SameF φ s.ffi ∧ (∀ a, ¬ T64.Own rwD rwP 26 a → s.mem a = m0 a) ∧
    ∃ f, T64.Map64 C s.mem rwD rwP 26 f ∧ ∀ N t, Den C m0 A B N t → f N ≠ 0 → Rg N t (f N - 1)

/-- The recursive call. -/
noncomputable def goXr (C : Ctx) (N : W) : PM σ W := Fd C Nm.prog (nm [102, 101, 95, 120, 114, 110, 103]) [N]

/-- The body of a binder, one variable down. -/
def dn (r : W) : W := if r = 0 then 0 else r - 1

theorem dn_toNat (r : W) : (dn r).toNat = r.toNat - 1 := by
  unfold dn
  split
  · next h => subst h; rfl
  · next h =>
    have : r.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega

/-- What the walk has computed before it stops the range at `0xFFFFFFF0`. -/
def RgU (N : W) (t : Expr) (r : W) : Prop := r.toNat ≤ 4294967296 ∧ (t.bvarBound ≤ r.toNat ∨ 4294967280 + 2 ^ 31 ≤ r.toNat + N.toNat)

theorem Rg.u {N : W} {t : Expr} {r : W} (h : Rg N t r) : RgU N t r := ⟨by have := h.1; omega, h.2⟩

theorem Rg.up {N a r : W} {t : Expr} (h : Rg a t r) (ha : a.toNat < N.toNat) :
    r.toNat ≤ 4294967296 ∧ (t.bvarBound ≤ r.toNat ∨ 4294967280 + 2 ^ 31 ≤ r.toNat + N.toNat) := by
  obtain ⟨h1, h2⟩ := h; exact ⟨by omega, by omega⟩

theorem Rg.upd {N a r : W} {t : Expr} (h : Rg a t r) (ha : a.toNat < N.toNat) (hN : N.toNat < 2 ^ 32) :
    (dn r).toNat ≤ 4294967296 ∧ (t.bvarBound - 1 ≤ (dn r).toNat ∨ 4294967280 + 2 ^ 31 ≤ (dn r).toNat + N.toNat) := by
  obtain ⟨h1, h2⟩ := h; rw [dn_toNat]; exact ⟨by omega, by omega⟩

/-- The larger of two. -/
def mx (a b : W) : W := if a < b then b else a

theorem mx_toNat (a b : W) : (mx a b).toNat = max a.toNat b.toNat := by
  unfold mx
  split
  · next h => rw [BitVec.lt_def] at h; omega
  · next h => rw [BitVec.lt_def] at h; omega

/-- `if a < b then x := b`. -/
theorem wp_mx {s : St σ} {Q : SR → St σ → Prop} {a b : W} {f : W → List W} (h : Q (.norm (f (mx a b))) s) :
    wp (if a < b then PM.pure (SR.norm (f b)) else PM.pure (SR.norm (f a))) Q X s := by
  unfold mx at h
  refine wp_ite (fun q => ?_) fun q => ?_
  · rw [ite_eq_left q] at h; exact wp_pure h
  · rw [ite_eq_right q] at h; exact wp_pure h

/-- `if a = 0 then x := a else x := a - 1`. -/
theorem wp_dn {s : St σ} {Q : SR → St σ → Prop} {a : W} {f : W → List W} (h : Q (.norm (f (dn a))) s) :
    wp (if a = 0 then PM.pure (SR.norm (f a)) else PM.pure (SR.norm (f (a - 1)))) Q X s := by
  unfold dn at h
  refine wp_ite (fun q => ?_) fun q => ?_
  · rw [ite_eq_left q] at h; subst q; exact wp_pure h
  · rw [ite_eq_right q] at h; exact wp_pure h

/-- The end of `fe_xrng`: the range is stopped and stored. -/
theorem xrng_fin (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {m0 : W → W} {φ : HolFfiState σ} (hφ : DropOk φ relName) {N : W} {t : Expr} (hd : Den C m0 A B N t)
    {s : St σ} (hS : XrS C A B m0 φ s) {r x1 x2 x3 : W} (hr : RgU N t r) {g : List W → List W} :
    wp (PM.seqS (if 4294967280 < r then PM.pure (SR.norm [4294967280, x1, x2, x3, N]) else PM.pure (SR.norm [r, x1, x2, x3, N])) fun x =>
      PM.seqS (PM.call (Nm.l_tab_put C 68719483072 (x.getD 4 0) (x.getD 0 0 + 1)) (fun _ => PM.pure (SR.norm x)) PM.throw) fun x => PM.pure (SR.retv (x.getD 0 0)))
      (popQ g (retQ fun r s' => XrS C A B m0 φ s' ∧ Rg N t r)) X s := by
  obtain ⟨_, _, _, _, r', -⟩ := hd.view
  have hlo := r'.lo; have hhi := r'.hi
  have hlt : (4294967280 : W) < r ↔ 4294967280 < r.toNat := by rw [BitVec.lt_def]; rfl
  refine wp_seqI (fun vs s' => s' = s ∧ ∃ r1, vs = [r1, x1, x2, x3, N] ∧ Rg N t r1) ?_ ?_
  · obtain ⟨h1, h2⟩ := hr
    refine wp_ite (fun q => wp_pure ⟨rfl, _, rfl, ?_⟩) fun q => wp_pure ⟨rfl, _, rfl, ?_⟩
    · exact ⟨by decide, .inr (by rw [show (4294967280 : W).toNat = 4294967280 from rfl]; omega)⟩
    · rw [hlt] at q; exact ⟨by omega, h2⟩
  rintro vs s' ⟨rfl, r1, rfl, hr1⟩
  obtain ⟨f0, u0, f, hM, hf⟩ := hS
  refine wp_seqS (wp_call ((T64.tab_put_wp (C := C) hX (s := s'.dec) (rwL hD) hM (k := N) (v := r1 + 1) (fun e => by subst e; exact absurd hlo (by decide)) (hφ.same f0)).imp
    (fun _ s1 ⟨p1, p2, p3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x))
  refine ⟨⟨f0.trans p1, fun a ha => (p3 a ha).trans (u0 a ha), _, p2, fun N' t' hd' h0 => ?_⟩, hr1⟩
  unfold T64.fset at h0 ⊢
  by_cases e : N' = N
  · subst e
    rw [ite_eq_left rfl, hd'.uniq hd]
    have : lo32 (r1 + 1) - 1 = r1 := by
      have := hr1.1
      apply BitVec.eq_of_toNat_eq
      have e1 : (r1 + 1).toNat = r1.toNat + 1 := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
      have e2 : (lo32 (r1 + 1)).toNat = r1.toNat + 1 := by unfold lo32; rw [BitVec.toNat_ofNat, e1]; omega
      rw [BitVec.toNat_sub, e2, show (1 : W).toNat = 1 from rfl]; omega
    show Rg N' t (lo32 (r1 + 1) - 1)
    rw [this]; exact hr1
  · rw [ite_eq_right e] at h0 ⊢
    exact hf N' t' hd' h0

/-- **`fe_xrng`.** -/
theorem xrng_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {m0 : W → W} {φ : HolFfiState σ} (hφ : DropOk φ relName)
    (hR : RngC C m0 A B) : ∀ (n : Nat) {N : W} {t : Expr} {s : St σ}, N.toNat = n → XrS C A B m0 φ s →
    Den C m0 A B N t → wp (goXr C N) (fun r s' => XrS C A B m0 φ s' ∧ Rg N t r) X s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro N t s hn hS hd
  obtain ⟨k, a, b, c, r, hk, v⟩ := hd.view
  unfold goXr Fd
  rw [Nm.F_fe_xrng hctx]
  show wp (Nm.l_fe_xrng C N) _ _ _
  dsimp only [Nm.l_fe_xrng, Nm.s_fe_xrng]
  have hS0 := hS
  obtain ⟨f0, u0, f, hM, hf⟩ := hS
  have lowm : ∀ {s' : St σ}, XrS C A B m0 φ s' → ∀ q : W, q.toNat < 2 ^ 36 → s'.mem q = m0 q := fun h q hq => h.2.1 q fun ho => by have := rwOwn_num ho; omega
  have rs := r.low (lowm hS0)
  obtain ⟨-, -, -, r12, -⟩ := row_rd (C := C) s.mem r.hi r.al (dom_w1 hD r.lo r.hi r.al).1
  have r12' : ld32 C m0 (N + 12) = some (BitVec.ofNat 64 ((s.mem (w1A N)).toNat / 2 ^ 32)) := by
    obtain ⟨-, -, -, h, -⟩ := row_rd (C := C) m0 r.hi r.al (dom_w1 hD r.lo r.hi r.al).1
    rw [h, lowm hS0 _ (by rw [w1A_toNat r.hi]; have := r.hi; omega)]
  refine wp_ev r12 (wp_ite (fun q => wp_pure ⟨hS0, ?_⟩) fun q => wp_retS ?_)
  · rcases hR N t hd _ r12' with h | h
    · exact absurd h q
    · refine ⟨?_, .inl h⟩
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; have := (s.mem (w1A N)).isLt; omega
  generalize BitVec.ofNat 64 ((s.mem (w1A N)).toNat / 2 ^ 32) >>> (16 : Nat) = w0
  refine wp_call ((T64.tab_get_wp (C := C) (s := s.dec) (rwL hD) hM (k := N) (fun e => by have := r.lo; subst e; exact absurd this (by decide))).imp
    (fun w s1 ⟨p1, p2, p3⟩ => ?_) fun _ _ _ x => wp_throw x)
  have hS1 : XrS C A B m0 φ s1 := ⟨by rw [p3]; exact f0, fun a ha => by rw [p2]; exact u0 a ha, f, by rw [p2]; exact hM, hf⟩
  refine wp_ite (fun q0 => ?_) fun q0 => wp_pure ⟨hS1, by rw [p1]; exact hf N t hd (by rw [← p1]; exact q0)⟩
  have r1 := r.low (lowm hS1)
  refine wp_ev r1.tg (wp_popS ?_)
  -- a child in its place
  have kid : ∀ {s2 : St σ} {x : W} {T : Expr} {k : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → XrS C A B m0 φ s2 → Den C m0 A B x T →
      (∀ w s3, XrS C A B m0 φ s3 → Rg x T w → wp (k w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [102, 101, 95, 120, 114, 110, 103]) [x]) k PM.throw) Q X s2 := fun {s2 _ _ _ _} hx h2 hT hQ =>
    wp_call ((ih _ (by omega) rfl (s := s2.dec) h2 hT).imp (fun w s3 ⟨a1, a2⟩ => hQ w s3 a1 a2) fun _ _ _ x => wp_throw x)
  -- a term without bound variables
  have triv : t.bvarBound = 0 → RgU N t 0 := fun h => ⟨by decide, .inl (by omega)⟩
  cases v with
  | @bvar i e h =>
    nrm
    refine wp_seqS (wp_ev r1.a (wp_pure (show wp _ _ _ _ from ?_)))
    nrm; skp; skp
    refine xrng_fin hD hX hφ hd hS1 ?_
    subst e
    have : (nw i + 1).toNat = i + 1 := by rw [BitVec.toNat_add, nw, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
    exact ⟨by omega, .inl (by rw [this]; exact Nat.le_refl _)⟩
  | sort e h h1 => nrm; skp; skp; skp; refine seq_norm ?_; exact xrng_fin hD hX hφ hd hS1 (triv rfl)
  | const e e' h h1 h2 => nrm; skp; skp; skp; refine seq_norm ?_; exact xrng_fin hD hX hφ hd hS1 (triv rfl)
  | @app F1 X1 o1 o2 h1 h2 =>
    nrm; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid o1 hS1 h1 fun w1 s2 hS2 g1 => wp_pure (show wp _ _ _ _ from ?_))))
    nrm
    refine wp_ev (r.low (lowm hS2)).b (kid o2 hS2 h2 fun w2 s3 hS3 g2 => wp_popS ?_)
    skp
    refine wp_mx (f := fun z => [w2, z, nw 4, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine xrng_fin hD hX hφ hd hS3 ?_
    obtain ⟨u1, u2⟩ := g1.up o1; obtain ⟨u3, u4⟩ := g2.up o2
    exact ⟨by rw [mx_toNat]; omega, by rw [mx_toNat]; simp only [Expr.bvarBound]; omega⟩
  | @lam T1 B1 o1 o2 h1 h2 =>
    nrm; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid o1 hS1 h1 fun w1 s2 hS2 g1 => wp_pure (show wp _ _ _ _ from ?_))))
    nrm
    refine wp_ev (r.low (lowm hS2)).b (kid o2 hS2 h2 fun w2 s3 hS3 g2 => wp_popS (wp_seqS ?_))
    refine wp_dn (f := fun z => [z, w1, nw 5, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine wp_mx (f := fun z => [dn w2, z, nw 5, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine xrng_fin hD hX hφ hd hS3 ?_
    obtain ⟨u1, u2⟩ := g1.up o1; obtain ⟨u3, u4⟩ := g2.upd o2 r.hi
    exact ⟨by rw [mx_toNat]; omega, by rw [mx_toNat]; simp only [Expr.bvarBound]; omega⟩
  | @pi T1 B1 o1 o2 h1 h2 =>
    nrm; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid o1 hS1 h1 fun w1 s2 hS2 g1 => wp_pure (show wp _ _ _ _ from ?_))))
    nrm
    refine wp_ev (r.low (lowm hS2)).b (kid o2 hS2 h2 fun w2 s3 hS3 g2 => wp_popS (wp_seqS ?_))
    refine wp_dn (f := fun z => [z, w1, nw 6, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine wp_mx (f := fun z => [dn w2, z, nw 6, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine xrng_fin hD hX hφ hd hS3 ?_
    obtain ⟨u1, u2⟩ := g1.up o1; obtain ⟨u3, u4⟩ := g2.upd o2 r.hi
    exact ⟨by rw [mx_toNat]; omega, by rw [mx_toNat]; simp only [Expr.bvarBound]; omega⟩
  | @letE T1 V1 B1 o1 o2 o3 h1 h2 h3 =>
    nrm; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid o1 hS1 h1 fun w1 s2 hS2 g1 => wp_pure (show wp _ _ _ _ from ?_))))
    nrm
    refine wp_ev (r.low (lowm hS2)).b (kid o2 hS2 h2 fun w2 s3 hS3 g2 => wp_popS (wp_seqS ?_))
    refine wp_ev (r.low (lowm hS3)).c (kid o3 hS3 h3 fun w3 s4 hS4 g3 => wp_popS (wp_seqS ?_))
    refine wp_dn (f := fun z => [z, w2, w1, nw 7, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine wp_mx (f := fun z => [dn w3, w2, z, nw 7, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine wp_mx (f := fun z => [w2, z, nw 7, w, w0, N]) (show wp _ _ _ _ from ?_)
    nrm
    refine xrng_fin hD hX hφ hd hS4 ?_
    obtain ⟨u1, u2⟩ := g1.up o1; obtain ⟨u3, u4⟩ := g2.up o2; obtain ⟨u5, u6⟩ := g3.upd o3 r.hi
    exact ⟨by rw [mx_toNat, mx_toNat]; omega, by rw [mx_toNat, mx_toNat]; simp only [Expr.bvarBound]; omega⟩
  | @lit _ j x e e' h1 h2 h3 h4 =>
    subst e
    have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> nrm <;> skp <;> skp <;> skp <;> refine seq_norm ?_ <;> exact xrng_fin hD hX hφ hd hS1 (triv rfl)
  | @proj i s0 E1 e e' h1 h2 o h =>
    nrm; skp
    refine wp_seqS (wp_ev r1.b (kid o hS1 h fun w1 s2 hS2 g1 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm; skp
    exact xrng_fin hD hX hφ hd hS2 ⟨by have := g1.1; omega, by have := g1.2; simp only [Expr.bvarBound]; omega⟩
  | fvar e h o h1 => nrm; skp; skp; skp; refine seq_norm ?_; exact xrng_fin hD hX hφ hd hS1 (triv rfl)

/-- **What `fe_loose` leaves**: only the memo's table has moved, and it is empty. -/
def LoosePost (C : Ctx) (s s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ a, ¬ T64.Own rwD rwP 26 a → s'.mem a = s.mem a) ∧ T64.Map64 C s'.mem rwD rwP 26 fun _ => 0

/-- **`fe_loose`**: the answer `0` says that the term is closed. -/
theorem loose_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : W} {t : Expr} {s : St σ}
    (hφ : DropOk s.ffi relName) (hR : RngC C s.mem A B) (hM : T64.Map64 C s.mem rwD rwP 26 fun _ => 0) (hd : Den C s.mem A B N t) :
    wp (Nm.l_fe_loose C N) (fun r s' => LoosePost C s s' ∧ (r = 0 → t.bvarBound = 0)) X s := by
  obtain ⟨k, a, b, c, r, -⟩ := hd.view
  obtain ⟨-, -, -, r12, -⟩ := row_rd (C := C) s.mem r.hi r.al (dom_w1 hD r.lo r.hi r.al).1
  have hN := r.hi
  dsimp only [Nm.l_fe_loose, Nm.s_fe_loose]
  refine wp_ev r12 (wp_ite (fun q => wp_pure ⟨⟨.refl _, fun _ _ => rfl, hM⟩, fun h => ?_⟩) fun q => ?_)
  · rcases hR N t hd _ r12 with h' | h'
    · exact absurd h' q
    · rw [h] at h'; exact Nat.le_zero.1 h'
  refine wp_retS (wp_call ((xrng_wp hctx hD hX hφ hR _ rfl (s := s.dec) ⟨.refl _, fun _ _ => rfl, _, hM, fun _ _ _ h => absurd rfl h⟩ hd).imp
    (fun w s1 ⟨⟨f1, u1, f, hf, _⟩, g⟩ => ?_) fun _ _ _ x => wp_throw x))
  refine wp_popS (wp_seqS (wp_call ((T64.tab_clear_wp (C := C) (s := s1.dec) (rwL hD) hf (hφ.same f1)).imp (fun _ s2 ⟨p1, p2, p3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x)))
  show LoosePost C s s2 ∧ (w = 0 → _)
  refine ⟨⟨f1.trans p1, fun a ha => (p3 a ha).trans (u1 a ha), p2⟩, fun h => ?_⟩
  subst h
  have := g.2
  simp only [show (0 : W).toNat = 0 from rfl] at this
  omega

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.loose_wp
