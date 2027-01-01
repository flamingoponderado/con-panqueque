import ConPanqueque.Lift.Checker.ShG12

/-!
# the group: the type of a λ or a Π

`sc_inf1` on a chain of binders of one kind.  The variables stand at `b`, behind them (at `q`) the domains as they are in
the term (λ) or the levels (Π).  What holds after `i` binders is `BnI`: a type of the term at hand gives one of the whole
chain.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## Terms -/

/-- The function type with these domains. -/
def wr (ds : List Expr) (R : Expr) : Expr := ds.foldr .forallE R
/-- The level of such a type. -/
def wl (us : List Level) (l : Level) : Level := us.foldr .imax l

theorem wr_snoc (ds : List Expr) (D R : Expr) : wr (ds ++ [D]) R = wr ds (.forallE D R) := by unfold wr; rw [List.foldr_append]; rfl
theorem wl_snoc (us : List Level) (u l : Level) : wl (us ++ [u]) l = wl us (.imax u l) := by unfold wl; rw [List.foldr_append]; rfl

theorem wr_leaves {R E : Expr} (hR : LeavesSub R E) : ∀ {ds : List Expr}, (∀ D ∈ ds, LeavesSub D E) → LeavesSub (wr ds R) E
  | [], _ => hR
  | D :: ds, h => fun l q => by
    have q : l ∈ (Expr.forallE D (wr ds R)).fvarLeaves := q
    rw [Expr.fvarLeaves, List.mem_append] at q
    exact q.elim (h D (List.mem_cons_self ..) l) (wr_leaves hR (fun D h' => h D (List.mem_cons_of_mem _ h')) l)

/-- The variables in the type of a variable are variables of the term. -/
theorem leaves_trans : ∀ {e : Expr} {l l' : Nat × Expr}, l ∈ e.fvarLeaves → l' ∈ l.2.fvarLeaves → l' ∈ e.fvarLeaves := by
  intro e
  induction e with
  | fvar i t ih =>
    intro l l' h h'
    rw [Expr.fvarLeaves] at h ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_of_mem _ h'
    · exact List.mem_cons_of_mem _ (ih h h')
  | bvar | sort | const | lit => intro l l' h; exact absurd h (by simp [Expr.fvarLeaves])
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 =>
    intro l l' h h'; rw [Expr.fvarLeaves, List.mem_append] at h ⊢; exact h.imp (i1 · h') (i2 · h')
  | letE t x b i1 i2 i3 =>
    intro l l' h h'; rw [Expr.fvarLeaves, List.mem_append, List.mem_append] at h ⊢; exact h.imp (Or.imp (i1 · h') (i2 · h')) (i3 · h')
  | proj s i e i1 => intro l l' h h'; rw [Expr.fvarLeaves] at h ⊢; exact i1 h h'

/-- A variable left after the abstraction stands in the term, or in the type of one that does. -/
theorem leaves_absF' {f : Nat → Option Nat} : ∀ {e : Expr} {k : Nat} {l}, l ∈ (absF f e k).fvarLeaves → ∃ w, w ∈ e.fvarLeaves ∧ f w.1 = none ∧ (l = w ∨ l ∈ w.2.fvarLeaves) := by
  intro e
  induction e with
  | fvar i t =>
    intro k l h; simp only [absF] at h
    split at h
    · simp [Expr.fvarLeaves] at h
    · rename_i q
      rw [Expr.fvarLeaves] at h
      exact ⟨(i, t), by rw [Expr.fvarLeaves]; exact List.mem_cons_self .., q, List.mem_cons.1 h⟩
  | bvar | sort | const | lit => intro k l h; exact absurd h (by simp [absF, Expr.fvarLeaves])
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k l h; rw [absF, Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, w1, w2⟩ := i1 h; exact ⟨w, by rw [Expr.fvarLeaves]; exact List.mem_append_left _ w1, w2⟩
    · obtain ⟨w, w1, w2⟩ := i2 h; exact ⟨w, by rw [Expr.fvarLeaves]; exact List.mem_append_right _ w1, w2⟩
  | letE t x b i1 i2 i3 =>
    intro k l h; rw [absF, Expr.fvarLeaves, List.mem_append, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨w, w1, w2⟩ := i1 h; exact ⟨w, by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ w1), w2⟩
    · obtain ⟨w, w1, w2⟩ := i2 h; exact ⟨w, by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ w1), w2⟩
    · obtain ⟨w, w1, w2⟩ := i3 h; exact ⟨w, by rw [Expr.fvarLeaves]; exact List.mem_append_right _ w1, w2⟩
  | proj s i e i1 => intro k l h; rw [absF, Expr.fvarLeaves] at h; obtain ⟨w, w1, w2⟩ := i1 h; exact ⟨w, by rw [Expr.fvarLeaves]; exact w1, w2⟩

/-- The place of a variable of the last ones. -/
theorem plc_at {op vs : List Nat} {i j : Nat} (h : plc (op ++ vs) vs.length i = some j) : j < vs.length ∧ vs[vs.length - 1 - j]? = some i := by
  obtain ⟨h1, h2, h3, h4⟩ := plc_some h
  rw [List.length_append] at *
  refine ⟨by omega, ?_⟩
  rw [List.getElem?_append_right (by omega)] at h3
  rw [← h3, h4]; exact congrArg (vs[·]?) (by omega)

theorem plc_mem {op vs : List Nat} {i : Nat} (h : i ∈ vs) (h0 : i ∉ op) : plc (op ++ vs) vs.length i ≠ none := by
  have h1 : (op ++ vs).idxOf i = vs.idxOf i + op.length := by rw [List.idxOf_append, if_neg h0]
  have h2 := List.idxOf_lt_length_of_mem h
  unfold plc
  rw [h1, List.length_append, if_pos (by omega)]
  exact fun c => nomatch c

/-! ## The state -/

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op vs : List Nat} {t : Nat} {m0 mc : W → W} {g0 gc : Gs}

/-- **A number is put into the stack.** -/
theorem put_wp (K : Kx p φ X) {s : St σ} {g : Gs} (h0 : 143881404416 ≤ ssp m0) (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {a u : Nat} (a4 : a % 4 = 0) (h1 : ssp m0 ≤ a - a % 8) (h2 : a + 4 ≤ t) (ht : t ≤ 148176371712) (ht8 : t % 8 = 0)
    (hu : u < 2 ^ 32) {x : W} (e : x = nw a) {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst m0 g0 t vs s'.mem g) φ N s' g → rd s'.mem a = u → (∀ j, j % 4 = 0 → 143881404416 ≤ j → j < t → j ≠ a → rd s'.mem j = rd mc j) → wp k Q X s') : wp (PM.upd (fun y => st32 p.C y x (nw u)) k) Q X s := by
  have hC := K.hY.dm
  have r := hA.r
  rw [e]
  have ne : ∀ j, j < 2 ^ 64 → j ≠ a - a % 8 → w32 s.mem a (nw u) (nw j) = s.mem (nw j) := fun j h1 h2 => w32_ne _ (by omega) h1 h2
  refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (hk _ (Nst.wr K.hY.fr hC h0 hA (fun j h1 h2 h3 => ne j h1 (by omega)) ?_ r.le) ?_ fun j j4 j1 j2 j3 => ?_)
  · have h := r.top; unfold ssp at h
    show (w32 s.mem a (nw u) (nw 68719477760)).toNat = t
    rw [ne 68719477760 (by decide) (by omega)]; exact h
  · show rd (w32 s.mem a (nw u)) a = u
    rw [rd_self _ a4, nw64 (by omega), Nat.mod_eq_of_lt hu]
  · show rd (w32 s.mem a (nw u)) j = _
    rw [rd_ne _ (by omega) (by omega) a4 j4 j3]
    exact rd_congr j4 (r.ct _ (by omega) (by omega) (by omega))

/-- A number of the stack is read. -/
theorem Nst.ld32 (hC : Dm p.C) {m : W → W} {g : Gs} (h : Nst m0 g0 t vs mc gc m g) {a : Nat} (a4 : a % 4 = 0) (h1 : 143881404416 ≤ a) (h2 : a < t) (ht : t ≤ 148176371712) : Lift.ld32 p.C m (nw a) = some (nw (rd mc a)) := by
  rw [ld32_rd hC a4 (by omega) (by omega), rd_congr a4 (h.ct _ (by omega) (by omega) (by omega))]

/-- The array of the variables with one more. -/
theorem Arb.push {m m' : W → W} {D D' : Nat → Option Expr} {b n u : Nat} {v : Nat → Expr} {x : Expr} (h : Arb m D b n v) (hD : Le D D') (hb : b + 4 * n + 4 ≤ 148176371712) (e : ∀ j, j < n → rd m' (b + 4 * j) = rd m (b + 4 * j)) (e1 : rd m' (b + 4 * n) = u) (e2 : D' u = some x) :
    Arb m' D' b (n + 1) (NM.Sh.cons x v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, by omega, fun j hj => ?_⟩
  cases j with
  | zero => rw [show n + 1 - 1 - 0 = n by omega, e1]; exact e2
  | succ j => rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, e _ (by omega)]; exact hD _ _ (h4 j (by omega))

theorem bn_tag (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n k : Nat} {T C : Expr} (hk : k = 5 ∨ k = 6) (he : g.D n = some (bn k T C)) : ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw k) := by
  obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := h.dec hC he
  rcases hk with rfl | rfl
  · rw [show bn 5 T C = .lam T C from rfl] at rr; cases rr; exact r1
  · rw [show bn 6 T C = .forallE T C from rfl] at rr; cases rr; exact r1

theorem bn_of (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {x k : Nat} {Xe : Expr} (hk : k = 5 ∨ k = 6) (he : g.D x = some Xe) : ∃ tg, ld8 p.C m (nw x <<< (4 : Nat) + 12) = some (nw tg) ∧
    (nw tg = nw k → ∃ T C c, Xe = bn k T C ∧ ld32 p.C m (nw x <<< (4 : Nat) + 4) = some (nw c) ∧ g.D c = some C ∧ c < x) := by
  obtain ⟨tg, _, c, _, rr, t1, -, -, -, r1, -, r3, -⟩ := h.dec hC he
  refine ⟨tg, r1, fun q => ?_⟩
  obtain rfl := (tgt t1 (by omega)).1 q
  rcases hk with rfl | rfl
  · cases rr with | lam d1 d2 d3 d4 => exact ⟨_, _, _, rfl, r3, d2, d4⟩
  · cases rr with | pi d1 d2 d3 d4 => exact ⟨_, _, _, rfl, r3, d2, d4⟩

/-- After `i` binders. -/
def BnI (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (op : List Nat) (T b q : Nat) (E : Expr) (k : Nat) (f : Bool) (n i x : Nat) (s : St σ) : Prop :=
  ∃ g vs mc gc v Xe, vs.length = i ∧ i ≤ n ∧ At p (Nst m0 g0 T vs mc gc) φ N s g ∧ Arb mc gc.D b i v ∧ (∀ j, j < i → Sb (op ++ vs) (v j)) ∧ g.D x = some Xe ∧ unb k i E = some Xe ∧ Bd op i Xe ∧ LeavesSub Xe E ∧
    (∀ u ∈ vs, u ∉ op) ∧ (∀ j, j < i → ∃ u T, vs[i - 1 - j]? = some u ∧ v j = .fvar u T ∧ gc.D u = some (v j)) ∧ (∀ j, j < i → ∀ l ∈ (v j).fvarLeaves, l ∈ E.fvarLeaves ∨ l.1 ∈ vs) ∧
    (k = 5 → ∃ ds : List Expr, ds.length = i ∧ (∀ j D, ds[j]? = some D → gc.D (rd mc (q + 4 * j)) = some D) ∧ (∀ D ∈ ds, LeavesSub D E) ∧
      ∀ R, Top (fun l _ => l ∉ vs) R → R.looseBVarsBounded i = true → Der p.env (.ty f (ins v i Xe 0) (ins v i R 0)) → Der p.env (.ty f E (wr ds R))) ∧
    (k = 6 → ∃ us : List Level, us.length = i ∧ (∀ j u, us[j]? = some u → rd mc (q + 4 * j) < gc.A.nl ∧ gc.A.lvl (rd mc (q + 4 * j)) = u) ∧
      ∀ l l', Der p.env (.ty f (ins v i Xe 0) (.sort l)) → (∀ ψ, l'.eval ψ = (wl us l).eval ψ) → Der p.env (.ty f E (.sort l')))

theorem step_inf1_bn (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e k : Nat) (D0 C0 : Expr) (f : Bool) (hk : k = 5 ∨ k = 6) (hA : At p R φ N s g) (he : g.D e = some (bn k D0 C0)) (hE : Sb op (bn k D0 C0)) :
    wp (Nm.l_sc_inf1 p.C (nw e) (fw f)) (Fc p R φ N g (bn k D0 C0) (.ty f (bn k D0 C0) ·)) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hc := hG.cl.cla.clo
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he
  have r1 := bn_tag hC hA.inv hk he
  have kn : ∀ j, j < 2 ^ 64 → j ≠ k → ¬ nw k = nw j := fun j h1 h2 c => h2 ((nw_iff (by omega) h1).1 c).symm
  generalize bn k D0 C0 = E at *
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  refine wp_ev r1 (wp_retS ?_)
  sk (kn 4 (by decide) (by omega))
  refine wp_neg (kn 14 (by decide) (by omega)) ?_
  sk (kn 3 (by decide) (by omega))
  sk (kn 2 (by decide) (by omega))
  refine wp_seqS (wp_neg (show ¬ ((if nw k = 5 then 1 else 0) ||| if nw k = 6 then 1 else 0 : W) = 0 by rcases hk with rfl | rfl <;> decide) (wp_ev (ld_top K hG hA.r) (wp_popS ?_)))
  -- the chain
  refine wp_sr (fun vs s' => ∃ n x Xe, vs = [nw x, nw n, nw t, nw k, nw e, fw f] ∧ At p R φ N s' g ∧ g.D x = some Xe ∧ unb k n E = some Xe ∧ x + n ≤ e) _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ n x Xe, vs = [nw x, nw n, nw t, nw k, nw e, fw f] ∧ At p R φ N s' g ∧ g.D x = some Xe ∧ unb k n E = some Xe ∧ x + n ≤ e) ?_ ⟨0, e, E, rfl, hA, he, rfl, Nat.le_refl _⟩) ?_
  · rintro _ s2 ⟨n, x, Xe, rfl, h2, x1, x2, x3⟩
    obtain ⟨tg, r1, r2⟩ := bn_of hC h2.inv hk x1
    refine ⟨if nw tg = nw k then 1 else 0, by show (ld8 _ _ _).bind _ = _; rw [show [nw x, nw n, nw t, nw k, nw e, fw f].getD 0 0 = nw x from rfl, r1]; rfl, fun _ => ⟨n, x, Xe, rfl, h2, x1, x2, x3⟩, fun q => ?_⟩
    obtain ⟨T, C, c, rfl, r3, r4, r5⟩ := r2 (Classical.byContradiction fun c => q (ite_eq_right c))
    refine wp_ev r3 (wp_pure ⟨n + 1, c, C, ?_, h2.dec, r4, unb_succ x2, by omega⟩)
    show [nw c, nw n + 1, _, _, _, _] = _
    rw [show (nw n + 1 : W) = nw (n + 1) from nw_add n 1]
  rintro _ s1 ⟨n, xn, Xn, rfl, h1, x1, x2, x3⟩
  refine wp_ite (fun _ => wp_throw (bad h1)) fun q => ?_
  have q : ¬ (148176367616 : W) < nw t + nw n <<< (3 : Nat) + 64 := q
  rw [nw_shl (by omega), nw_add, show (64 : W) = nw 64 from rfl, nw_add, show (148176367616 : W) = nw 148176367616 from rfl, nw_lt (by omega) (by omega)] at q
  show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t + nw n <<< (2 : Nat) + (nw n + 2) <<< (2 : Nat) &&& 18446744073709551608)) _) _ _ _
  rw [show (nw t + nw n <<< (2 : Nat) : W) = nw (t + 4 * n) by rw [nw_shl (by omega)]; exact nw_add _ _, round8 (by omega) (by omega)]
  generalize hT' : (t + 4 * n + 4 * (n + 2)) / 8 * 8 = T'
  refine ent_wp K hG h1 (by omega) (by omega) fun s2 h2 _ => wp_popS ?_
  have hop := (hG.op _ _ h1.r).1
  have hss := hG.ss _ _ h1.r
  have hG' : ∀ {vs mc gc}, Cg (Nst s1.mem g T' vs mc gc) (op ++ vs) T' := fun {vs mc gc} => by rw [← hop]; exact Nst.cg ⟨by omega, by omega, by omega⟩
  have wt : ∀ {j : Nat}, j ≤ n → (nw t + nw j <<< (2 : Nat) : W) = nw (t + 4 * j) := fun h => by rw [nw_shl (by omega)]; exact nw_add _ _
  have wq : ∀ {j : Nat}, j ≤ n → (nw (t + 4 * n) + nw j <<< (2 : Nat) : W) = nw (t + 4 * n + 4 * j) := fun h => by rw [nw_shl (by omega)]; exact nw_add _ _
  refine wp_sr (fun vs s' => ∃ x, vs = [nw n, nw (t + 4 * n), nw x, nw n, nw t, nw k, nw e, fw f] ∧ BnI p φ N s1.mem g op T' t (t + 4 * n) E k f n n x s') (fun _ _ => False) (by exact fun _ _ h => h.elim)
    (wp_while (fun vs s' => ∃ i x, vs = [nw i, nw (t + 4 * n), nw x, nw n, nw t, nw k, nw e, fw f] ∧ BnI p φ N s1.mem g op T' t (t + 4 * n) E k f n i x s') ?_ ⟨0, e, by rw [← wt (Nat.le_refl n)]; rfl, g, [], s2.mem, g, fun _ => default, E, rfl, Nat.zero_le _, h2, ⟨by omega, by omega, by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _), he, rfl, hE.bd 0, LeavesSub.rfl', fun _ h => nomatch h, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun _ => ⟨[], rfl, fun j D h => by simp at h, fun _ h => nomatch h, fun R _ _ h => by rw [ins_zero, ins_zero] at h; exact h⟩,
      fun _ => ⟨[], rfl, fun j D h => by simp at h, fun l l' h1 h2 => by
        rw [ins_zero] at h1; exact .tyRed h1 (.rdSort h2)⟩⟩) ?_
  · rintro _ s3 ⟨i, x, rfl, HI⟩
    refine ⟨if nw i < nw n then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, i1, -⟩ := id HI
      have : ¬ nw i < nw n := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : i = n := by omega
      exact ⟨x, rfl, HI⟩
    obtain ⟨g3, vs, mc, gc, v, Xe, vk, i1, h3, ar, sv, x4, x5, x6, xl, nop, vat, vlv, hlam, hpi⟩ := HI
    have hi : i < n := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have h3 := h3.dec
    revert h3; generalize s3.dec = s3; intro h3
    obtain ⟨De, Be, x5'⟩ := unb_lt x2 hi
    obtain rfl : Xe = bn k De Be := Option.some.inj (x5.symm.trans x5')
    obtain ⟨bDe, bBe⟩ := bn_bd' (k := k) (T := De) (C := Be) x6
    have up0 : ∀ {n e}, Bd op n e → Bd (op ++ vs) n e := fun h => h.mono fun _ h => List.mem_append_left _ h
    have lfe : (bn k De Be).fvarLeaves = De.fvarLeaves ++ Be.fvarLeaves := by unfold bn; split <;> rw [Expr.fvarLeaves]
    have lDe : LeavesSub De E := fun l q => xl l (by rw [lfe]; exact List.mem_append_left _ q)
    have lBe : LeavesSub Be E := fun l q => xl l (by rw [lfe]; exact List.mem_append_right _ q)
    obtain ⟨de, be, y1, -, y3, -⟩ := h3.inv.rdBn' hC x4
    have de32 := h3.inv.rows.lt32 y3
    refine wp_ev y1 (wp_popS (cA h3 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h3.dec y3 (h3.dec.r.arb ar (by omega) (by omega)) bDe.2.1 bDe.1) fun s4 g4 d h4 u4 e4 => wp_popS ?_))
    have sD : Sb (op ++ vs) (ins v i De 0) := (up0 bDe).ins sv
    refine wp_sr (fun vs' s' => vs' = [nw d, nw de, nw i, nw (t + 4 * n), nw x, nw n, nw t, nw k, nw e, fw f] ∧ ∃ g5 mc5 gc5 z, At p (Nst s1.mem g T' vs mc5 gc5) φ N s' g5 ∧ Up g4 g5 ∧ Up gc gc5 ∧
      (∀ j, j % 4 = 0 → 143881404416 ≤ j → j < T' → j ≠ t + 4 * n + 4 * i → rd mc5 j = rd mc j) ∧ rd mc5 (t + 4 * n + 4 * i) = z ∧
      (k = 5 → gc5.D z = some De ∧ (f = true → ∃ u, Der p.env (.ty true (ins v i De 0) (.sort u)))) ∧ (k = 6 → z < gc5.A.nl ∧ Der p.env (.ty f (ins v i De 0) (.sort (gc5.A.lvl z))))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · rcases hk with rfl | rfl
      · refine wp_pos (show nw 5 = 5 from rfl) (wp_sr (fun vs' s' => vs' = [nw d, nw de, nw i, nw (t + 4 * n), nw x, nw n, nw t, nw 5, nw e, fw f] ∧ ∃ g5, At p (Nst s1.mem g T' vs mc gc) φ N s' g5 ∧ Up g4 g5 ∧ (f = true → ∃ u, Der p.env (.ty true (ins v i De 0) (.sort u)))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_)
        · cases f with
          | false => exact wp_pos rfl (wp_pure ⟨rfl, g4, h4, Up.refl _, fun h => nomatch h⟩)
          | true =>
            refine wp_neg (show ¬ (fw true = 0) by decide) ?_
            exact cSrt h4 (fun hc => (ih _ hc).sort _ _ _ hG' _ _ d _ true h4.dc e4 sD) fun l s5 g5 h5 u5 l1 l2 => wp_pure ⟨rfl, g5, h5, u5, fun _ => ⟨_, l2⟩⟩
        rintro _ s5 ⟨rfl, g5, h5, u5, l2⟩
        exact put_wp K (by rw [hss]; omega) h5 (by omega) (by rw [hss]; omega) (by omega) (by omega) (by omega) de32 (wq i1) fun s6 h6 z1 z2 => wp_pure ⟨rfl, g5, s6.mem, g5, de, h6, u5, h5.r.up, z2, z1, fun _ => ⟨u5.D _ _ (u4.D _ _ y3), l2⟩, fun h => absurd h (by decide)⟩
      · refine wp_neg (show ¬ nw 6 = 5 by decide) ?_
        refine cSrt h4 (fun hc => (ih _ hc).sort _ _ _ hG' _ _ d _ f h4.dc e4 sD) fun l s5 g5 h5 u5 l1 l2 => ?_
        have l3 := (K.hS.ok _ _ h5.inv).2.1
        exact put_wp K (by rw [hss]; omega) h5 (by omega) (by rw [hss]; omega) (by omega) (by omega) (by omega) (by omega) (wq i1) fun s6 h6 z1 z2 => wp_pure ⟨rfl, g5, s6.mem, g5, l, h6, u5, h5.r.up, z2, z1, fun h => absurd h (by decide), fun _ => ⟨l1, l2⟩⟩
    clear h3 h4
    rintro _ s5 ⟨rfl, g5, mc5, gc5, z, h5, u5, uc, z1, z2, zl, zp⟩
    refine open_wp K.hY K.hS K.hφ h5 (u5.D _ _ e4) fun u s6 g6 h6 u6 du uf uw => ?_
    rw [hop] at uf
    have u32 := h6.inv.rows.lt32 du
    refine put_wp K (by rw [hss]; omega) h6 (a := t + 4 * i) (by omega) (by rw [hss]; omega) (by omega) (by omega) (by omega) u32 (wt i1) fun s7 h7 w1 w2 => ?_
    have uc6 : Up gc g6 := uc.trans h6.r.up
    obtain ⟨_, be, -, y2, -, y4⟩ := h7.inv.rdBn' hC (((u4.trans u5).trans u6).D _ _ x4)
    have ar7 : Arb s7.mem g6.D t (i + 1) (NM.Sh.cons (.fvar u (ins v i De 0)) v) := ar.push uc6.D (by omega) (fun j hj => (w2 _ (by omega) (by omega) (by omega) (by omega)).trans (z1 _ (by omega) (by omega) (by omega) (by omega))) w1 du
    have rq : ∀ j, j < i → rd s7.mem (t + 4 * n + 4 * j) = rd mc (t + 4 * n + 4 * j) := fun j hj => (w2 _ (by omega) (by omega) (by omega) (by omega)).trans (z1 _ (by omega) (by omega) (by omega) (by omega))
    have rz : rd s7.mem (t + 4 * n + 4 * i) = z := (w2 _ (by omega) (by omega) (by omega) (by omega)).trans z2
    have eB : ins (NM.Sh.cons (.fvar u (ins v i De 0)) v) (i + 1) Be 0 = (ins v i Be 1).instantiate1 (.fvar u (ins v i De 0)) := (ins_cons (Sb.cl sv) _ _).symm
    have hO : Opens u (ins v i De 0) (ins v i Be 1) := opens_ins uw uf (up0 bBe).2.2 sv
    have uf' : u ∉ op := fun h => uf (List.mem_append_left _ h)
    have uv' : u ∉ vs := fun h => uf (List.mem_append_right _ h)
    refine wp_ev y2 (wp_pure ⟨i + 1, be, ?_, g6, vs ++ [u], s7.mem, g6, NM.Sh.cons (.fvar u (ins v i De 0)) v, Be, by rw [List.length_append, vk]; rfl, hi, h7, ar7, ?_, y4, unb_succ (T := De) x5, bBe, lBe, ?_, ?_, ?_, ?_, ?_⟩)
    · show [nw i + 1, _, _, _, _, _, _, _] = _
      rw [show (nw i + 1 : W) = nw (i + 1) from nw_add i 1]
    · rw [← List.append_assoc]; exact Sb.cons sv sD
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact nop w hw
      · rw [List.mem_singleton.1 hw]; exact uf'
    · intro j hj
      cases j with
      | zero => exact ⟨u, _, by rw [show i + 1 - 1 - 0 = vs.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl, du⟩
      | succ j =>
        obtain ⟨w, T, a1, a2, a3⟩ := vat j (by omega)
        exact ⟨w, T, by rw [show i + 1 - 1 - (j + 1) = i - 1 - j by omega, List.getElem?_append_left (by omega)]; exact a1, a2, uc6.D _ _ a3⟩
    · have old : ∀ j, j < i → ∀ l ∈ (v j).fvarLeaves, l ∈ E.fvarLeaves ∨ l.1 ∈ vs ++ [u] := fun j hj l q => (vlv j hj l q).imp id fun h => List.mem_append_left _ h
      intro j hj l q
      cases j with
      | zero =>
        have q : l ∈ (Expr.fvar u (ins v i De 0)).fvarLeaves := q
        rw [Expr.fvarLeaves] at q
        rcases List.mem_cons.1 q with rfl | q
        · exact .inr (List.mem_append_right _ (List.mem_singleton.2 rfl))
        · exact (leaves_ins De 0 q).elim (fun q => .inl (lDe l q)) fun ⟨j, hj, q⟩ => old j hj l q
      | succ j => exact old j (by omega) l q
    · intro k5
      obtain ⟨ds, a1, a2, a3, a4⟩ := hlam k5
      obtain ⟨zl1, zl2⟩ := zl k5
      refine ⟨ds ++ [De], by rw [List.length_append, a1]; rfl, fun j D hj => ?_, fun D hD => ?_, fun R hT hb hR => ?_⟩
      · by_cases c : j < i
        · rw [List.getElem?_append_left (by omega)] at hj
          rw [rq j c]; exact uc6.D _ _ (a2 j D hj)
        · have := (List.getElem?_eq_some_iff.1 hj).1
          rw [List.length_append, a1] at this
          obtain rfl : j = i := by have : j < i + 1 := this; omega
          rw [List.getElem?_append_right (by omega), a1, Nat.sub_self] at hj
          obtain rfl : De = D := Option.some.inj hj
          rw [rz]; exact h6.r.up.D _ _ zl1
      · rcases List.mem_append.1 hD with h | h
        · exact a3 D h
        · rw [List.mem_singleton.1 h]; exact lDe
      · rw [wr_snoc]
        refine a4 _ ⟨Top.of_leaves fun l q c => nop _ c (bDe.2.2 l q).1, hT.mono fun l _ h c => h (List.mem_append_left _ c)⟩ ?_ ?_
        · show (De.looseBVarsBounded i && R.looseBVarsBounded (i + 1)) = true
          rw [bounded_of_rng' bDe.2.1 bDe.1, hb]; rfl
        · subst k5
          rw [eB] at hR
          have := Der.tyLam hO zl2 hR
          have tv : ∀ j, j < i → Top (fun l _ => l ≠ u) (v j) := fun j hj => Top.of_leaves fun l q c => uf (c ▸ ((sv j hj).2 l q).1)
          unfold Expr.abstract1 at this
          rw [show Expr.abstract1 _ u 0 = _ from abs_ins tv (hT.mono fun l _ h c => h (c ▸ List.mem_append_right _ (List.mem_singleton.2 rfl))) (by rw [Nat.zero_add]; exact hb)] at this
          exact this
    · intro k6
      obtain ⟨us, a1, a2, a4⟩ := hpi k6
      obtain ⟨zl1, zl2⟩ := zp k6
      refine ⟨us ++ [gc5.A.lvl z], by rw [List.length_append, a1]; rfl, fun j D hj => ?_, fun l l' hl he => ?_⟩
      · by_cases c : j < i
        · rw [List.getElem?_append_left (by omega)] at hj
          obtain ⟨b1, b2⟩ := a2 j D hj
          rw [rq j c]; exact ⟨Nat.lt_of_lt_of_le b1 uc6.A.nl, (uc6.A.lvl _ b1).trans b2⟩
        · have := (List.getElem?_eq_some_iff.1 hj).1
          rw [List.length_append, a1] at this
          obtain rfl : j = i := by have : j < i + 1 := this; omega
          rw [List.getElem?_append_right (by omega), a1, Nat.sub_self] at hj
          obtain rfl : gc5.A.lvl z = D := Option.some.inj hj
          rw [rz]; exact ⟨Nat.lt_of_lt_of_le zl1 h6.r.up.A.nl, h6.r.up.A.lvl _ zl1⟩
      · subst k6
        rw [eB] at hl
        exact a4 (.imax (gc5.A.lvl z) l) l' (.tyPi hO zl2 hl fun _ => rfl) (by rw [← wl_snoc]; exact he)
  clear h2
  rintro _ s2 ⟨x, rfl, g2, vs, mc, gc, v, Xe, vk, -, h2, ar, sv, x4, -, x6, xl, nop, vat, vlv, hlam, hpi⟩
  sorry

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_inf1_bn
