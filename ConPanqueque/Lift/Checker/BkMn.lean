import ConPanqueque.Lift.Checker.BkOf
import ConPanqueque.Lift.Checker.Rk3Lit

/-!
# a block that declares `String`

`pk_stores_string` (**`Kx.stores`**), the check before such a block (**`Kx.declBegin`**: the certificates of UTF-8 hold in every model) and the check after it (**`Iv3.declEnd`**: `strGateOk`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms absN QP2)
open NM.Blk
open ConPanqueque.Lift.Txt (wp_for)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- What the gates write. -/
def GtZ (q : W) : Prop := XaW q ∨ GcW q ∨ BuW q ∨ StX q

theorem GtZ.of_pl {q : W} (h : PlW q ∨ CuW q) : GtZ q := by
  rcases h with ((h | h | h) | h | h | h) | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr (by unfold DmW at h; unfold StX; omega)))
  · exact .inr (.inr (.inr (by unfold StaW at h; unfold StX; omega)))
  · exact .inr (.inr (.inr (by unfold GtPW at h; unfold StX; omega)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (by rcases h with rfl | rfl <;> (unfold StX; decide))))

theorem GtZ.num {q : W} (h : GtZ q) : q.toNat = 68719478288 ∨ q.toNat = 68719478296 ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∨ ¬ BvW q := by
  rcases h with h | h | h | h
  · rcases h with rfl | rfl | x
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · have := ownXO x; omega
  · refine .inr (.inr (.inr (.inr fun b => ?_)))
    rcases h with h | rfl
    · exact h.nbv b
    · revert b; unfold BvW; decide
  · refine .inr (.inr (.inr (.inr fun b => ?_))); unfold BuW at h; unfold BvW at b; omega
  · refine .inr (.inr (.inr (.inr fun b => ?_))); unfold StX at h; unfold BvW at b; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **Back from a gate.** -/
theorem Kx.backG (x : Kx V G g0 s) {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} (h : Blt V Z R x.Q P L s') (hZ : ∀ q, Z q → GtZ q) (hR : ∀ g s Q, R g s Q → XoT g s Q) :
    ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ (∀ p ∈ L, y.D p.1 p.2) ∧ (∀ m, y.P m → P m) ∧ y.top = x.top := by
  obtain ⟨g', sg, Q', hq, h1, h2, h3⟩ := h
  have hm : ∀ q, BvW q → ¬ (q.toNat = 68719478288 ∨ q.toNat = 68719478296 ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824)) → s'.mem q = s.mem q :=
    fun q q1 q2 => h1.mem q q1.nqu (fun x => by
      rcases (hZ q x).num with a | a | a | a | a
      · exact q2 (.inl a)
      · exact q2 (.inr (.inl a))
      · exact q2 (.inr (.inr (.inl a)))
      · exact q2 (.inr (.inr (.inr a)))
      · exact a q1) q1.g
  refine ⟨⟨g', _, _, Q', x.top, x.qp.seq hq, fun t ht => ?_, (hm _ (by unfold BvW; decide) (by decide)).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move h1.den fun a ha => hm a ha.bv (by unfold SeA at ha; omega)⟩,
    fun k => ⟨h1.mono fun q hq => ?_, fun _ p => p.1, Nat.le_refl _, fun q q1 _ => hm q (.arn q1) (by unfold Arn at q1; omega), fun q q1 _ => hm q q1.bk (by unfold Pst at q1; omega), fun _ => rfl⟩, h3, fun _ p => p.2, rfl⟩
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact hR _ _ _ h2
    · refine (x.tab t (.tail _ ht)).imp fun _ q => q.frame (mLay G.hA t (.tail _ ht)) fun a ha => ?_
      have : (68719482496 ≤ a.toNat ∧ a.toNat < 68719482560) ∨ (68719482624 ≤ a.toNat ∧ a.toNat < 68719482688) ∨ (226561622016 ≤ a.toNat ∧ a.toNat < 227098492928) ∨ (227232710656 ≤ a.toNat ∧ a.toNat < 227769581568) := by
        have := mOwn (.tail _ ht) ha
        unfold T64.Own at ha
        rcases List.mem_cons.1 ht with rfl | ht
        · have a1 : (68719482496 : W).toNat = 68719482496 := rfl
          have a2 : (226561622016 : W).toNat = 226561622016 := rfl
          dsimp only at ha; omega
        · obtain rfl := List.mem_singleton.1 ht
          have a1 : (68719482624 : W).toNat = 68719482624 := rfl
          have a2 : (227232710656 : W).toNat = 227232710656 := rfl
          dsimp only at ha; omega
      exact hm a (by unfold BvW; omega) (by omega)
  · rcases hZ q hq with a | a | a | a
    · refine .inl ?_
      rcases a with rfl | rfl | a
      · unfold BvW; decide
      · unfold BvW; decide
      · have := ownXO a; unfold BvW; omega
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr a))

theorem gtZ_vol {q : W} (h : GtZ q) : VolA q := by
  rcases h with (rfl | rfl | a) | a | a | a
  · left; unfold BvW; decide
  · left; unfold BvW; decide
  · have := ownXO a; left; unfold BvW; omega
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr a))

theorem paW_gt {q : W} (h : PaW q) : ¬ GtZ q := fun c => pinA_vol (q := q) (by unfold PaW at h; unfold PinB PinA; omega) (gtZ_vol c)

/-- What the gate for `String` reads. -/
abbrev StrR : ∀ (g : State) (s : St σ), Bst G g s → Prop := And2 PaR CelR

theorem strR_kept {Z : W → Prop} (hz : ∀ q, Z q → GtZ q) : Kept Z (StrR (G := G)) := ⟨fun Q Q' l r =>
  ⟨(PaR.kept fun q h1 h2 => paW_gt h2 (hz q h1)).keep Q Q' l r.1, (CelR.keptB fun q h1 h2 => pinA_vol h1 (gtZ_vol (hz q h2))).keep Q Q' l r.2⟩⟩

theorem env_nat {env : Env} (h : strCertEnvGuard env = true) : (env.find? natName).isSome = true := by
  unfold strCertEnvGuard byteLitSupported at h
  simp only [Bool.and_eq_true] at h
  exact natLit_nat (by simp only [h])

set_option maxRecDepth 8000 in
/-- **`pg_string`** in a block: the certificates hold in every model. -/
theorem Kx.string (x : Kx V G g0 s) (Y : Gy G) (hp : PaR x.g s x.Q) (hw : x.Wc) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 115, 116, 114, 105, 110, 103]) []) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ ∀ m, y.P m → StrCertRows m.M G.env) X s := by
  haveI : Kept PlW (StrR (G := G)) := strR_kept fun q h => .of_pl (.inl h)
  haveI : Kept CuW (StrR (G := G)) := strR_kept fun q h => .of_pl (.inr h)
  haveI : Has (StrR (G := G)) PaR := ⟨fun _ h => h.1⟩
  haveI : Has (StrR (G := G)) CelR := ⟨fun _ h => h.2⟩
  have h0 : Blt V (fun q => PlW q ∨ CuW q) (And2 StrR XoT) x.Q (fun _ => True) [] s := .start x.Q ⟨⟨hp, hw⟩, x.tab _ (List.mem_cons_self ..)⟩ fun _ => trivial
  refine (string_wp Y (fun _ q => q) h0).imp (fun _ s' ⟨a1, h⟩ => ?_) fun _ _ _ q => q
  obtain ⟨y, y1, -, y3, y4⟩ := x.backG h (fun _ q => .of_pl q) fun _ _ _ q => q.2
  exact ⟨y, y1, y4, fun m hm => ⟨a1, str_runs (env_nat a1) (y3 m hm).2 _⟩⟩

end

/-- The array of the names of a block's constants. -/
abbrev nmsP : W := 294071042048

/-- **The names' array** holds the numbers of `ns`. -/
def NmE (C : Ctx) (m : W → W) (f : Nat → Name) (nnm : Nat) (ns : List Name) : Prop := ∀ j (h : j < ns.length), ∃ c, c < nnm ∧ ld32 C m (ad4 nmsP j) = some (nw c) ∧ f c = ns[j]

theorem nmsP_nat {j : Nat} (h : j ≤ 2 ^ 20) : (ad4 nmsP j).toNat = 294071042048 + 4 * j := ad4_toNat (by rw [show nmsP.toNat = 294071042048 from rfl]; omega)

theorem NmE.keep {m m' : W → W} {f : Nat → Name} {nnm : Nat} {ns : List Name} (h : NmE C m f nnm ns) (hl : ns.length ≤ 2 ^ 20) (o : ∀ q : W, 294071042048 ≤ q.toNat → q.toNat < 294075236352 → m' q = m q) : NmE C m' f nnm ns := fun j hj => by
  obtain ⟨c, c1, c2, c3⟩ := h j hj
  have e := nmsP_nat (j := j) (by omega)
  have := align8_toNat (ad4 nmsP j)
  exact ⟨c, c1, (Memo.ld32_congr (by omega) (o _ (by omega) (by omega))).trans c2, c3⟩

/-- **`pk_stores_string`**. -/
theorem stores_wp {s : St σ} {f : Nat → Name} {nnm : Nat} {ns : List Name} (hinj : ∀ i j, f i = f j → i = j) (hb : nnm ≤ 2 ^ 27) (hc : ∃ i, i < nnm ∧ ld64 C s.mem 68719477400 = some (nw i) ∧ f i = stringName) (hn : NmE C s.mem f nnm ns) (hl : ns.length ≤ 2 ^ 20) :
    wp (Nm.l_pk_stores_string C nmsP (nw ns.length)) (fun r s' => (r = 0 → stringName ∉ ns) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨i0, c1, c2, c3⟩ := hc
  dsimp only [Nm.l_pk_stores_string, Nm.s_pk_stores_string]
  refine wp_ev c2 (wp_retS (wp_seqS (wp_for (fun i vs s1 => i ≤ ns.length ∧ vs = [ad4 nmsP ns.length, nw i0, ad4 nmsP i, nw ns.length] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∀ j (h : j < ns.length), j < i → ns[j] ≠ stringName) ns.length (by omega) ?_ ?_ ?_ ⟨Nat.zero_le _, ?_, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩)))
  · rintro i vs s1 ⟨hi, rfl, -, -, -⟩
    show some (if ad4 nmsP i < ad4 nmsP ns.length then 1 else 0) = _
    by_cases c : i < ns.length
    · rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 c), ite_eq_left (BitVec.lt_def.2 (by rw [nmsP_nat (by omega), nmsP_nat (by omega)]; omega))]
    · rw [ite_eq_right fun q => c ((nw_ltI (by omega) (by omega)).1 q), ite_eq_right fun q => by have := BitVec.lt_def.1 q; rw [nmsP_nat (by omega), nmsP_nat (by omega)] at this; omega]
  · rintro i vs s1 hi ⟨-, rfl, m1, f1, h1⟩
    obtain ⟨c, d1, d2, d3⟩ := hn i hi
    refine wp_ev (a := nw c) (by show ld32 C s1.mem (ad4 nmsP i) = _; rw [m1]; exact d2) (wp_ite (fun e => ?_) fun e => ?_)
    · refine show wp (PM.pure (SR.retv 1)) _ X _ from wp_pure (X := X) ?_
      exact ⟨fun x => absurd x (by decide), m1, f1⟩
    · refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨hi, ?_, m1, f1, fun j hj hi' => ?_⟩
      · show [_, _, ad4 nmsP i + 4, _] = _
        rw [ad4_succ]
      · by_cases q : j = i
        · subst q
          intro z
          exact e (congrArg nw (hinj _ _ ((d3.trans z).trans c3.symm)))
        · exact h1 j hj (by omega)
  · rintro vs s1 ⟨-, rfl, m1, f1, h1⟩
    refine show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨fun _ hm => ?_, m1, f1⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    exact h1 j hj hj e
  · rw [ad4_zero]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Fd_rk_decl_begin (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [114, 107, 95, 100, 101, 99, 108, 95, 98, 101, 103, 105, 110]) [a, b] = Nm.l_rk_decl_begin C a b := by unfold Fd; rw [Nm.F_rk_decl_begin hctx]; rfl

set_option maxRecDepth 8000 in
/-- **`rk_decl_begin`**: before a block that declares `String` the certificates hold. -/
theorem Kx.declBegin (x : Kx V G g0 s) (Y : Gy G) (hp : PaR x.g s x.Q) (hw : x.Wc) {ns : List Name} (hn : NmE C s.mem x.Q.fs.atoms.name G.nnm ns) (hl : ns.length ≤ 2 ^ 20) :
    wp (Fd C Nm.prog (nm [114, 107, 95, 100, 101, 99, 108, 95, 98, 101, 103, 105, 110]) [nmsP, nw ns.length]) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ ∀ m, y.P m → stringName ∈ ns → StrCertRows m.M G.env) X s := by
  rw [Fd_rk_decl_begin G.hctx]
  dsimp only [Nm.l_rk_decl_begin, Nm.s_rk_decl_begin]
  refine wp_retS (x.callR (Φ := fun r => r = 0 → stringName ∉ ns) (stores_wp (s := s.dec) x.Q.inv.inj.name x.Q.inv.nam.bd (hw _ _ (by simp [pinCells])) hn hl) fun r s1 y yl yt ym hr => wp_popS ?_)
  refine wp_seqI (fun vs s2 => ∃ z : Kx V G g0 s2, (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ ∀ m, z.P m → stringName ∈ ns → StrCertRows m.M G.env) (wp_ite (fun e => ?_) fun _ => ?_) ?_
  · exact wp_pure (X := X) ⟨y, fun k => yl k _, yt, fun _ _ q => absurd q (hr e)⟩
  · have hr2 := (⟨(PaR.kept fun q h1 h2 => pinA_vol (q := q) (by unfold PaW at h2; unfold PinB PinA; omega) h1).keep _ _ (yl 0 NoW).q hp, (yl 0 NoW).wc hw⟩ : StrR y.g s1 y.Q)
    refine wp_call ((y.dec.string Y hr2.1 hr2.2).imp (fun _ s2 ⟨z, z1, z2, z3⟩ => wp_pure (X := X) ⟨z, fun k => (yl k NoW).trans (y.le_dec.trans (z1 k) (Nat.le_refl _)) (Nat.le_refl _), z2.trans yt, fun m hm _ => z3 m hm⟩) fun _ _ _ q => wp_throw q)
  · rintro _ s2 ⟨z, z1, z2, z3⟩
    exact wp_pure (X := X) ⟨z, z1, z2, z3⟩
end

section
universe w
variable {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ}

theorem Iv3.same (h : Iv3 R env g s) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) : Iv3 R env g s' := h.scr (by rw [e2]; exact .refl _) fun q _ => by rw [e1]

theorem Iv3.litS (h : Iv3 R env g s) : s.mem 68719476808 ≠ 0 → strLitStored env = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h6⟩ := h
  exact h6.fr.dep.lits.fS.1

/-- **`fe_lits`** for the literals of strings. -/
theorem Iv3.lits2 (h : Iv3 R env g s) : wp (Nm.l_fe_lits C 2) (fun w s' => Iv3 R env g s' ∧ s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ (w ≠ 0 → strLitStored env = true)) X s := by
  dsimp only [Nm.l_fe_lits, Nm.s_fe_lits]
  refine wp_ev (glb R.hA _ _ (by decide) (by decide) (by decide)) (wp_retS (wp_seqI (fun vs s1 => vs = [2] ∧ Iv3 R env g s1 ∧ s1.ffi = s.ffi ∧ ∀ q, ¬ LitC q → s1.mem q = s.mem q) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, h, rfl, fun _ _ => rfl⟩) ?_))
  · exact wp_call (((h.same (s' := s.dec) rfl rfl).litsUpd (Q := fun _ s1 => Iv3 R env g s1 ∧ s1.ffi = s.ffi ∧ ∀ q, ¬ LitC q → s1.mem q = s.mem q) fun w s1 i1 i2 i3 => ⟨i1, i2, i3⟩).imp (fun _ s1 q => wp_pure ⟨rfl, q⟩) fun _ _ _ q => wp_throw q)
  · rintro _ s1 ⟨rfl, i1, i2, i3⟩
    nrm
    exact wp_ev (glb R.hA _ _ (by decide) (by decide) (by decide)) (wp_pure ⟨i1, i2, i3, i1.litS⟩)

/-- **`pn_str_table`** between two records. -/
theorem Iv3.strTab (V : Type w) [ConLeche.SetTheory V] (h : Iv3 R env g s) : wp (Nm.l_pn_str_table C) (fun r s2 => (r ≠ 0 → strTableOk env = true) ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) X s := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5, io, ix, i6⟩ := h
  let Q : Bst (R.gx env) g s := ⟨slot, B, S, Lp, Rl, nn, ty, b, I, fs, l, c, i6⟩
  haveI : Kept NoW (CelR (G := R.gx env)) := CelR.kept fun _ _ q => q.elim
  haveI : Has (CelR (G := R.gx env)) CelR := ⟨fun _ h => h⟩
  exact str_table_st (V := V) (Z := NoW) (Q0 := Q) (P := fun _ => True) (L := []) (.start (R := CelR) Q i5.cell fun _ => trivial)

/-- **`rk_decl_end`**: after a block that declares `String`, the check of the type and of a literal's constants. -/
theorem Iv3.declEnd (V : Type w) [ConLeche.SetTheory V] (h : Iv3 R env g s) {ns : List Name} (hn : NmE C s.mem R.f R.nnm ns) (hl : ns.length ≤ 2 ^ 20) {Q : W → St σ → Prop}
    (hQ : ∀ s', Iv3 R env g s' → s'.ffi = s.ffi → (∀ q, ¬ LitC q → s'.mem q = s.mem q) → (stringName ∈ ns → strGateOk env = true) → Q 0 s') : wp (Nm.l_rk_decl_end C nmsP (nw ns.length)) Q X s := by
  have hc : ∃ i, i < R.nnm ∧ ld64 C s.mem 68719477400 = some (nw i) ∧ R.f i = stringName := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, i3, -, i5, -⟩ := h
    rw [← i3]; exact i5.cell _ _ (by simp [pinCells])
  have hb : R.nnm ≤ 2 ^ 27 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, i6⟩ := h
    exact i6.nam.bd
  have hj : ∀ i j, R.f i = R.f j → i = j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, ix, -⟩ := h
    exact ix.inj
  dsimp only [Nm.l_rk_decl_end, Nm.s_rk_decl_end]
  refine wp_retS (wp_call ((stores_wp (s := s.dec) hj hb hc hn hl).imp (fun r s1 ⟨hr, m1, f1⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q))
  have h1 : Iv3 R env g s1 := h.same m1 f1
  refine wp_seqI (fun vs s' => Iv3 R env g s' ∧ s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ (stringName ∈ ns → strGateOk env = true)) (wp_ite (fun e => ?_) fun _ => ?_) ?_
  · exact wp_pure (X := X) ⟨h1, f1, fun q _ => congrFun m1 q, fun q => absurd q (hr e)⟩
  · refine wp_call (((h1.same (s' := s1.dec) rfl rfl).strTab V).imp (fun r2 s2 ⟨a2, m2, f2⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
    have h2 : Iv3 R env g s2 := h1.same m2 f2
    have o2 : ∀ q, ¬ LitC q → s2.mem q = s.mem q := fun q _ => (congrFun m2 q).trans (congrFun m1 q)
    refine wp_seqI (fun vs s' => ∃ r3, vs = [r3, r, nmsP, nw ns.length] ∧ Iv3 R env g s' ∧ s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ (r3 ≠ 0 → strGateOk env = true)) (wp_ite (fun e => ?_) fun e => ?_) ?_
    · exact wp_pure (X := X) ⟨r2, rfl, h2, f2.trans f1, o2, fun q => absurd e q⟩
    · refine wp_call (((h2.same (s' := s2.dec) rfl rfl).lits2).imp (fun r3 s3 ⟨b1, b2, b3, b4⟩ => wp_pure (X := X) ⟨r3, rfl, b1, b2.trans (f2.trans f1), fun q hq => (b3 q hq).trans (o2 q hq), fun q => ?_⟩) fun _ _ _ q => wp_throw q)
      unfold strGateOk; rw [a2 e, b4 q]; rfl
    · rintro _ s3 ⟨r3, rfl, b1, b2, b3, b4⟩
      nrm
      exact wp_ite (fun _ => wp_throw (R.hE _ _)) fun q => wp_pure (X := X) ⟨b1, b2, b3, fun _ => b4 q⟩
  · rintro _ s3 ⟨b1, b2, b3, b4⟩
    exact wp_pure (X := X) (hQ s3 b1 b2 b3 b4)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.string
#print axioms ConPanqueque.Lift.Front.Kx.declBegin
#print axioms ConPanqueque.Lift.Front.Iv3.declEnd
