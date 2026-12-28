import ConPanqueque.Lift.Trial.SubstTop

/-!
# Trial: the scratch pairs of the origins

The pending arguments of a walk stand in `LSPB[0 .. G_LSPN)`.  `LspS`: these words are those of a snapshot `c`; `RestSvc.withLsp`: the tables with
this invariant.  A function that is correct with `withLsp c` for every `c` leaves the pairs in use alone.  **`copy64_wp`**: the loop that copies
pairs.  **`EPre.lsp`**: new pairs, and the snapshot changes.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqOwn)
open NM.L2 (AtomOps State VOK VRec)

variable {σ : Type}

def LSPN : W := 68719477848
theorem LSPN_nat : LSPN.toNat = 68719477848 := rfl

/-- A snapshot of the pairs: their number, their words. -/
structure Lsp where
  n : Nat
  mem : W → W

/-- `c'` has more pairs than `c`. -/
def Lsp.Le (c c' : Lsp) : Prop := c.n ≤ c'.n ∧ ∀ q : W, 152471339008 ≤ q.toNat → q.toNat < 152471339008 + 8 * c.n → c'.mem q = c.mem q

theorem Lsp.Le.refl (c : Lsp) : c.Le c := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
theorem Lsp.Le.trans {c c' c'' : Lsp} (h : c.Le c') (h' : c'.Le c'') : c.Le c'' :=
  ⟨Nat.le_trans h.1 h'.1, fun q a b => (h'.2 q a (by have := h.1; omega)).trans (h.2 q a b)⟩

/-- **The pairs in use are those of `c`.** -/
structure LspS (c : Lsp) (m : W → W) : Prop where
  cnt : m LSPN = nw c.n
  lt : c.n ≤ 33554416
  prs : ∀ q : W, 152471339008 ≤ q.toNat → q.toNat < 152471339008 + 8 * c.n → m q = c.mem q

/-- The words of the pairs (the stored pairs behind them are not among them). -/
def LspOwn (q : W) : Prop := (152471339008 ≤ q.toNat ∧ q.toNat < 153008209920) ∨ q = LSPN

theorem LspOwn.num {q : W} (h : LspOwn q) : (152471339008 ≤ q.toNat ∧ q.toNat < 153008209920) ∨ q.toNat = 68719477848 := by
  rcases h with h | h
  · exact .inl h
  · rw [h]; exact .inr rfl

theorem LspOwn.sep {q : W} (h : LspOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ q ≠ GFUEL ∧ ¬ AreaCt q ∧ ¬ LeqOwn q ∧ ¬ TyOwn q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, fun c => by subst c; omega, fun c => by unfold AreaCt at c; omega, fun c => by have := c.num; omega, fun c => by have := c.num; omega⟩
  · rintro (c | c | c | c | c | c | c | rfl | rfl)
    · have := c.cases; omega
    · unfold AreaC at c; omega
    · unfold AreaN at c; omega
    · unfold AreaFC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT SSBn at c; omega
    · omega
    · omega
  · have := c.imp LvA.num Lit.LtA.num; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; omega

theorem LspOwn.out {q : W} (h : LspOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ q ≠ GFUEL := ⟨out_E h.sep.1 h.sep.2.1, h.sep.2.2.1, h.sep.2.2.2.1⟩
theorem LspOwn.sub {q : W} (h : LspOwn q) : ¬ SubOwn q := fun c => by have := c.num; have := h.num; omega

theorem _root_.ConPanqueque.Lift.Stores.MemoA.lsp {q : W} (h : MemoA q) (h' : LspOwn q) : False := by
  have e4 : GFUEL.toNat = 68719477800 := rfl
  have := h'.num
  rcases h with h | h | h
  · omega
  · omega
  · rw [h] at this; omega

theorem LspS.own {c : Lsp} {q : W} (hc : c.n ≤ 33554416) (h1 : 152471339008 ≤ q.toNat) (h2 : q.toNat < 152471339008 + 8 * c.n) : LspOwn q := .inl ⟨h1, by omega⟩

theorem LspS.frame {c : Lsp} {m m' : W → W} (h : LspS c m) (hm : ∀ q, LspOwn q → m' q = m q) : LspS c m' :=
  ⟨(hm _ (.inr rfl)).trans h.cnt, h.lt, fun q a b => (hm q (LspS.own h.lt a b)).trans (h.prs q a b)⟩

/-- Pairs in use stay. -/
theorem LspS.pairs {C : Ctx} {c c' : Lsp} {m m' : W → W} (h : LspS c m) (h' : LspS c' m') (hc : c.Le c') {V V' : Nat → W} {ps : W} {τ : List (Nat × Nat)}
    (hp : PairsAt C m V ps τ) (hi : ps.toNat + 8 * τ.length ≤ 152471339008 + 8 * c.n) (hV : ∀ p ∈ τ, V' p.2 = V p.2) : PairsAt C m' V' ps τ := by
  refine ⟨hp.al, hp.lo, hp.hi, hp.lv, fun i p hx => ?_⟩
  have hil := (List.getElem?_eq_some_iff.mp hx).1
  have a0 := hp.nat (Nat.le_of_lt hil)
  have h1 := hp.al; have h2 := hp.lo; have h3 := hp.hi; have h4 := h.lt
  have a4 : (ps + BitVec.ofNat 64 (8 * i) + 4).toNat = ps.toNat + 8 * i + 4 := by rw [← a0]; exact addK _ 4 (by omega)
  have e : ∀ q : W, 152471339008 ≤ q.toNat → q.toNat < 152471339008 + 8 * c.n → m' q = m q := fun q a b =>
    (h'.prs q a (by have := hc.1; omega)).trans ((hc.2 q a b).trans (h.prs q a b).symm)
  have q0 := align8_toNat (ps + BitVec.ofNat 64 (8 * i))
  have q4 := align8_toNat (ps + BitVec.ofNat 64 (8 * i) + 4)
  obtain ⟨r1, r2⟩ := hp.rd i p hx
  exact ⟨(ld32_congr (by omega) (e _ (by omega) (by omega))).trans r1, by rw [hV p (List.mem_of_getElem? hx)]; exact (ld32_congr (by omega) (e _ (by omega) (by omega))).trans r2⟩

/-! ### The service -/

/-- **The tables `T`, and the pairs in use are those of `c`.** -/
def _root_.ConPanqueque.Lift.Stores.RestSvc.withLsp (T : RestSvc σ AtA) (c : Lsp) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ LspS c m
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.frame fun q hq => have ⟨a, b, c⟩ := hq.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

/-- Tables that do not depend on the pairs. -/
def LspFree (T : RestSvc σ AtA) : Prop :=
  ∀ {g m m' φ φ' I fs}, T.J g m φ I fs → SameF φ φ' → (∀ q, ¬ LspOwn q → m' q = m q) → T.J g m' φ' I fs

theorem SubIn.withLsp {C : Ctx} {T : RestSvc σ AtA} (h : SubIn C T) {c : Lsp} : SubIn C (T.withLsp c) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.frame fun q hq => h3 q hq.sub⟩⟩

theorem TyIn.withLsp {C : Ctx} {T : W → RestSvc σ AtA} (h : TyIn C T) {c : Lsp} : TyIn C fun ch => (T ch).withLsp c :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.frame fun q hq => h2.out q (fun c => c.lsp hq) fun c => hq.sep.2.2.2.2.2.2 c⟩⟩

/-! ### The loop that copies pairs -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The word `j` of a list of words of 64 bits. -/
def s8 (p : W) (j : Nat) : W := p + BitVec.ofNat 64 (8 * j)
theorem s8_nat {p : W} {j : Nat} (h : p.toNat + 8 * j < 2 ^ 64) : (s8 p j).toNat = p.toNat + 8 * j := by
  unfold s8; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem s8_succ (p : W) (j : Nat) : s8 p j + 8 = s8 p (j + 1) := by
  unfold s8; rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add (8 * j) 8).symm

/-- **Words of 64 bits copied upwards.** -/
theorem copy64_wp {s : St σ} {p q e : W} {n : Nat} (he : e = s8 p n) (hpq : p.toNat + 8 * n ≤ q.toNat ∨ q.toNat + 8 * n ≤ p.toNat) (hp : p.toNat + 8 * n < 2 ^ 64) (hq : q.toNat + 8 * n < 2 ^ 64)
    (hdp : ∀ j, j < n → C.dom (s8 p j) = true) (hdq : ∀ j, j < n → C.dom (s8 q j) = true) (loc : W → W → List W)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (hcd : ∀ a b s, cond (loc a b) s = some (if a < e then 1 else 0))
    (hb : ∀ a b, body (loc a b) = PM.ev (fun s => ld64 C s.mem a) fun v => PM.upd (fun m => st64 C m b v) (PM.pure (.norm (loc (a + 8) (b + 8)))))
    {Q : SR → St σ → Prop} (hQ : ∀ s', s'.ffi = s.ffi → s'.clock ≤ s.clock → (∀ j, j < n → s'.mem (s8 q j) = s.mem (s8 p j)) → (∀ a : W, (∀ j, j < n → a ≠ s8 q j) → s'.mem a = s.mem a) →
      Q (.norm (loc e (s8 q n))) s') : wp (PM.while cond body (loc p q)) Q X s := by
  refine wp_while (fun vs s' => ∃ k, k ≤ n ∧ vs = loc (s8 p k) (s8 q k) ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧ (∀ j, j < k → s'.mem (s8 q j) = s.mem (s8 p j)) ∧
      ∀ a : W, (∀ j, j < k → a ≠ s8 q j) → s'.mem a = s.mem a) ?_
    ⟨0, Nat.zero_le _, by rw [show s8 p 0 = p from BitVec.add_zero p, show s8 q 0 = q from BitVec.add_zero q], rfl, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  rintro vs s1 ⟨k, hk, rfl, h1, h2, h3, h4⟩
  have ek := s8_nat (p := p) (j := k) (by omega)
  have clt : (s8 p k < e) ↔ k < n := by rw [he, BitVec.lt_def, ek, s8_nat (by omega)]; omega
  refine ⟨_, hcd _ _ _, fun c => ?_, fun c => ?_⟩
  · have hk' : ¬ k < n := fun d => by rw [ite_eq_left (clt.mpr d)] at c; exact absurd c (by decide)
    obtain rfl : k = n := by omega
    have q := hQ s1 h1 h2 h3 h4
    rw [he] at q; exact q
  have hk' : k < n := Decidable.byContradiction fun d => c (ite_eq_right fun e => d (clt.mp e))
  rw [hb]
  have hr : s1.mem (s8 p k) = s.mem (s8 p k) := h4 _ fun j hj => ne_of_toNat (by rw [ek, s8_nat (by omega)]; omega)
  refine wp_ev (a := s.mem (s8 p k)) (by show ld64 C s1.mem _ = _; rw [ld64, ite_eq_left (hdp k hk'), hr]) (wp_upd (m := upd1 s1.mem (s8 q k) (s.mem (s8 p k)))
    (by show st64 C s1.mem _ _ = _; rw [st64_upd1, ite_eq_left (hdq k hk')]) (wp_pure ⟨k + 1, hk', by rw [s8_succ, s8_succ], h1, Nat.le_trans (Nat.sub_le _ _) h2, fun j hj => ?_, fun a ha => ?_⟩))
  · by_cases e : j = k
    · subst e; exact upd1_self _ _ _
    · refine (upd1_ne _ _ (ne_of_toNat (by rw [s8_nat (by omega), s8_nat (by omega)]; omega))).trans (h3 j (by omega))
  · exact (upd1_ne _ _ (ha k (Nat.lt_succ_self _))).trans (h4 a fun j hj => ha j (Nat.lt_succ_of_lt hj))
end

/-! ### New pairs -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

theorem lspn_dom {C : Ctx} (hD : DomL C) : C.dom LSPN = true := hD.reg.glob _ (by decide) (by decide) (by decide)
theorem lsp_dom {C : Ctx} (hD : DomL C) {q : W} (h8 : q.toNat % 8 = 0) (h1 : 152471339008 ≤ q.toNat) (h2 : q.toNat < 153545080832) : C.dom q = true :=
  hD.reg.misc _ h8 (by omega) (by omega)

/-- **The pairs change**: the snapshot is that of the new memory. -/
theorem EPre.lsp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hF : LspFree T) {c c' : Lsp} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, ¬ LspOwn q → s'.mem q = s.mem q) (hc : LspS c' s'.mem) :
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c') nn ty b s.mem s.ffi I fs ty s' I fs :=
  h.own hV hφ (O := LspOwn) (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.sep.2.2.2.1⟩) hm ⟨hF h.tab.1 hφ hm, hc⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.copy64_wp
#print axioms ConPanqueque.Lift.Stores.EPre.lsp
