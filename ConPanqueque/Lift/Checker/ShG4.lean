import ConPanqueque.Lift.Checker.ShG3

/-!
# the group: under binders

What is common to the functions that open variables: the scratch stack pushed (`ent_wp`), a term put on it (`push_wp`), the variables closed and the stack
popped (`out_wp`).  Then `sc_eqb`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## Terms under open variables -/

/-- No more loose variables than `n`, and the free ones in `op`. -/
def Bd (op : List Nat) (n : Nat) (e : Expr) : Prop := NM.rng e ≤ n ∧ NM.rng e < 65535 ∧ ∀ l ∈ e.fvarLeaves, l.1 ∈ op ∧ NM.rng l.2 = 0

theorem Sb.bd {op : List Nat} {e : Expr} (h : Sb op e) (n : Nat) : Bd op n e := ⟨by rw [h.1]; omega, by rw [h.1]; decide, h.2⟩

theorem Sb.mono {op op' : List Nat} {e : Expr} (h : Sb op e) (ho : ∀ x ∈ op, x ∈ op') : Sb op' e := ⟨h.1, fun l q => ⟨ho _ (h.2 l q).1, (h.2 l q).2⟩⟩
theorem Bd.mono {op op' : List Nat} {n : Nat} {e : Expr} (h : Bd op n e) (ho : ∀ x ∈ op, x ∈ op') : Bd op' n e := ⟨h.1, h.2.1, fun l q => ⟨ho _ (h.2.2 l q).1, (h.2.2 l q).2⟩⟩

theorem Sb.cl {op : List Nat} {v : Nat → Expr} {n : Nat} (h : ∀ j, j < n → Sb op (v j)) : Cl v n := fun j hj => bounded_of_rng (by decide) (Nat.le_of_eq (h j hj).1)

theorem Bd.ins {op : List Nat} {n : Nat} {e : Expr} {v : Nat → Expr} (h : Bd op n e) (hv : ∀ j, j < n → Sb op (v j)) : Sb op (ins v n e 0) :=
  ⟨Nat.le_zero.1 (rng_ins (fun j hj => (hv j hj).1) h.2.1 (by rw [Nat.zero_add]; exact h.1)).2, fun l q => (leaves_ins e 0 q).elim (h.2.2 l) fun ⟨j, hj, q⟩ => (hv j hj).2 l q⟩

theorem Sb.fvar {op : List Nat} {u : Nat} {T : Expr} (h : Sb op T) : Sb (op ++ [u]) (.fvar u T) := ⟨rfl, fun l q => by
  rw [Expr.fvarLeaves] at q
  rcases List.mem_cons.1 q with rfl | q
  · exact ⟨by simp, h.1⟩
  · exact ⟨List.mem_append_left _ (h.2 l q).1, (h.2 l q).2⟩⟩

theorem Sb.cons {op : List Nat} {u n : Nat} {T : Expr} {v : Nat → Expr} (hv : ∀ j, j < n → Sb op (v j)) (h : Sb op T) : ∀ j, j < n + 1 → Sb (op ++ [u]) (NM.Sh.cons (.fvar u T) v j)
  | 0, _ => h.fvar
  | j + 1, hj => (hv j (by omega)).mono fun _ h => List.mem_append_left _ h

theorem opens_ins {op : List Nat} {u n : Nat} {A C : Expr} {v : Nat → Expr} (hw : Expr.WScoped u A) (hu : u ∉ op) (hC : ∀ l ∈ C.fvarLeaves, l.1 ∈ op ∧ NM.rng l.2 = 0) (hv : ∀ j, j < n → Sb op (v j)) : Opens u A (ins v n C 1) :=
  ⟨hw, fun l q c => hu (c ▸ (leaves_ins C 1 q).elim (fun q => (hC l q).1) fun ⟨j, hj, q⟩ => ((hv j hj).2 l q).1)⟩

/-- A λ (5) or a Π (6). -/
def bn (k : Nat) (T C : Expr) : Expr := if k = 5 then .lam T C else .forallE T C
/-- How the two are compared. -/
def bj (k : Nat) (a b : Expr) : J := if k = 5 then .cvu a b else .cv a b

theorem bn_ins {k n j : Nat} {v : Nat → Expr} {T C : Expr} : ins v n (bn k T C) j = bn k (ins v n T j) (ins v n C (j + 1)) := by unfold bn; split <;> rfl
theorem bn_bd' {op : List Nat} {k n : Nat} {T C : Expr} (h : Bd op n (bn k T C)) : Bd op n T ∧ Bd op (n + 1) C := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : NM.rng (bn k T C) = max (NM.rng T) (NM.rng C - 1 + NM.rng C / 65535) := by unfold bn; split <;> rfl
  have e2 : (bn k T C).fvarLeaves = T.fvarLeaves ++ C.fvarLeaves := by unfold bn; split <;> rw [Expr.fvarLeaves]
  have := NM.rng_le C
  rw [e1] at h1 h2; rw [e2] at h3
  exact ⟨⟨by omega, by omega, fun l q => h3 l (List.mem_append_left _ q)⟩, by omega, by omega, fun l q => h3 l (List.mem_append_right _ q)⟩
theorem bn_bd {op : List Nat} {k n : Nat} {T C : Expr} (_ : n < 65000) (h : Bd op n (bn k T C)) : Bd op n T ∧ Bd op (n + 1) C := bn_bd' h
theorem bj_refl {env : Env} {k : Nat} {a : Expr} : Der env (bj k a a) := by unfold bj; split; exact .cvuRefl; exact .cvRefl
theorem bj_cv {env : Env} {k : Nat} {a b : Expr} (h : Der env (bj k a b)) : Der env (.cv a b) := by unfold bj at h; split at h; exact .cvOfU h; exact h
theorem bj_bind {env : Env} {k i : Nat} {T T' C C' : Expr} (h1 : Opens i T C) (h2 : Opens i T C') (h3 : Der env (.cv T T')) (h4 : Der env (bj k (C.instantiate1 (.fvar i T)) (C'.instantiate1 (.fvar i T)))) :
    Der env (bj k (bn k T C) (bn k T' C')) := by
  unfold bj bn at *
  by_cases c : k = 5
  · rw [ite_eq_left c] at h4 ⊢; rw [ite_eq_left c, ite_eq_left c]; exact .cvuLam h1 h2 h3 h4
  · rw [ite_eq_right c] at h4 ⊢; rw [ite_eq_right c, ite_eq_right c]; exact .cvPi h1 h2 h3 h4

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op vs : List Nat} {t : Nat} {m0 mc : W → W} {g0 gc : Gs}

theorem Inv.rdBn (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n k : Nat} {E : Expr} (he : g.D n = some E) (hk : k = 5 ∨ k = 6) (ht : ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw k)) :
    ∃ T C a b, E = bn k T C ∧ ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ g.D a = some T ∧ g.D b = some C := by
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := h.dec hC he
  obtain rfl := (tgt t1 (by omega)).1 (Option.some.inj (r1.symm.trans ht))
  rcases hk with rfl | rfl
  · cases r with | lam h1 h2 => exact ⟨_, _, a, b, rfl, r2, r3, h1, h2⟩
  · cases r with | pi h1 h2 => exact ⟨_, _, a, b, rfl, r2, r3, h1, h2⟩

theorem Inv.rdBn' (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n k : Nat} {T C : Expr} (he : g.D n = some (bn k T C)) :
    ∃ a b, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ g.D a = some T ∧ g.D b = some C := by
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := h.dec hC he
  generalize hE : bn k T C = E at r
  unfold bn at hE
  split at hE <;> subst hE
  · cases r with | lam h1 h2 => exact ⟨a, b, r2, r3, h1, h2⟩
  · cases r with | pi h1 h2 => exact ⟨a, b, r2, r3, h1, h2⟩

/-! ## The stack -/

/-- What holds in between. -/
theorem wp_mid {m : PM σ α} {Q : α → St σ → Prop} {s : St σ} (Q' : α → St σ → Prop) (hQ : ∀ a s', Q' a s' → Q a s') (h : wp m Q' X s) : wp m Q X s := h.imp hQ fun _ _ _ h => h

/-- **The top goes up.** -/
theorem ent_wp (K : Kx p φ X) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) {t' : Nat} (h1 : t ≤ t') (h2 : t' ≤ 148176367616) {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst s.mem g t' [] s'.mem g) φ N s' g → (∀ j, j < 2 ^ 64 → j ≠ 68719477760 → s'.mem (nw j) = s.mem (nw j)) → wp k Q X s') : wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t')) k) Q X s := by
  have hC := K.hY.dm
  have e : ∀ j, j < 2 ^ 64 → j ≠ 68719477760 → upd1 s.mem (nw 68719477760) (nw t') (nw j) = s.mem (nw j) := fun j h1 h2 => upd1_ne _ _ (nw_ne h1 (by decide) h2)
  refine wp_upd (st64_nw hC (k := 68719477760) _ (by decide) (by decide) (by decide)) (hk _ (Nst.ent K.hY.fr hC hG hA (fun j h1 h2 _ => e j h1 h2) ?_ h1) e)
  show (upd1 s.mem (nw 68719477760) (nw t') (nw 68719477760)).toNat = t'
  rw [upd1_self, nw64 (by omega)]

/-- **A term is put down** after `n` others. -/
theorem push_wp (K : Kx p φ X) {s : St σ} {g : Gs} (h0 : 143881404416 ≤ ssp m0) (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {b n u : Nat} {v : Nat → Expr} {x : Expr} (ha : Arb mc gc.D b n v) (b8 : b % 8 = 0) (hb : ssp m0 ≤ b) (hb2 : b + 4 * n + 4 ≤ t) (ht : t ≤ 148176371712) (ht8 : t % 8 = 0)
    (hu : g.D u = some x) {a : W} (e : a = nw (b + 4 * n)) {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst m0 g0 t vs s'.mem g) φ N s' g → Arb s'.mem g.D b (n + 1) (cons x v) → wp k Q X s') : wp (PM.upd (fun x => st32 p.C x a (nw u)) k) Q X s := by
  have hC := K.hY.dm
  have u32 := hA.inv.rows.lt32 hu
  have ha' := hA.r.arb ha (by omega) ht8
  obtain ⟨a1, a2, a3, a4⟩ := ha'
  rw [e]
  have ne : ∀ j, j < 2 ^ 64 → j ≠ b + 4 * n - (b + 4 * n) % 8 → w32 s.mem (b + 4 * n) (nw u) (nw j) = s.mem (nw j) := fun j h1 h2 => w32_ne _ (by omega) h1 h2
  refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (hk _ (Nst.wr K.hY.fr hC h0 hA (fun j h1 h2 h3 => ne j h1 (by omega)) ?_ hA.r.le) ⟨a1, a2, by omega, fun j hj => ?_⟩)
  · have h := hA.r.top; unfold ssp at h
    show (w32 s.mem (b + 4 * n) (nw u) (nw 68719477760)).toNat = t
    rw [ne 68719477760 (by decide) (by omega)]; exact h
  · cases j with
    | zero => rw [show b + 4 * (n + 1 - 1 - 0) = b + 4 * n by omega, rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt u32]; exact hu
    | succ j => rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact a4 j (by omega)

/-- **The top goes back.** -/
theorem out_wp (K : Kx p φ X) (hG : Cg R op t) {s0 s : St σ} {g : Gs} (h0 : At p R φ N s0 g0) {t' : Nat} (hA : At p (Nst s0.mem g0 t' [] mc gc) φ N s g) {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p R φ N s' g → Up g0 g → wp k Q X s') : wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t)) k) Q X s := by
  have hC := K.hY.dm
  have : nw t = s0.mem (nw 68719477760) := by
    have h1 := hG.ss _ _ h0.r
    unfold ssp at h1; rw [← h1]; exact (nw_eq rfl).symm
  rw [this]
  have := Nst.out K.hY.fr hC hG h0 hA
  exact wp_upd (st64_nw hC (k := 68719477760) _ (by decide) (by decide) (by decide)) (hk _ this.1 this.2)

theorem ld_top (K : Kx p φ X) (hG : Cg R op t) {m : W → W} {g : Gs} (h : R m g) : ld64 p.C m 68719477760 = some (nw t) := by
  rw [show (68719477760 : W) = nw 68719477760 from rfl, ld64_nw K.hY.dm (by decide) (by decide) (by decide), ← hG.ss _ _ h]
  exact congrArg some (nw_eq rfl)

end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- What the loop of `sc_eqb` keeps: `n` variables are open. -/
def EqI (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (op : List Nat) (t k : Nat) (A B : Expr) (n a b : Nat) (s : St σ) : Prop :=
  ∃ g vs mc gc v A' B', vs.length = n ∧ At p (Nst m0 g0 (t + 1024) vs mc gc) φ N s g ∧ Arb mc gc.D t n v ∧ (∀ j, j < n → Sb (op ++ vs) (v j)) ∧ g.D a = some A' ∧ g.D b = some B' ∧ Bd op n A' ∧ Bd op n B' ∧
    (Der p.env (bj k (ins v n A' 0) (ins v n B' 0)) → Der p.env (.cv A B))

theorem step_eqb (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b k : Nat) (A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some A) (hb : g.D b = some B) (sa : Sb op A) (sb : Sb op B) (hk : k = 5 ∨ k = 6) :
    wp (Nm.l_sc_eqb p.C (nw a) (nw b) (nw k)) (Bo p R φ N g (Der p.env (.cv A B))) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have tk := hG.ok
  have e0 := hG.ss _ _ hA.r
  have op0 := (hG.op _ _ hA.r).1
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  refine wp_ev (ld_top K hG hA.r) ?_
  generalize hz : (nw t + 65536 : W) = z
  refine wp_ite (fun _ => wp_throw (K.hY.ex _ _ _ hA.inv (K.hφ.same hA.ffi))) fun q => ?_
  have q : t + 65536 ≤ 148176367616 := Nat.not_lt.1 fun c => q (by rw [← hz, show (65536 : W) = nw 65536 from rfl, nw_add]; exact (nw_lt (a := 148176367616) (by decide) (by omega)).2 c)
  rw [show (nw t + 1024 : W) = nw (t + 1024) by rw [← nw_add]; rfl]
  refine ent_wp K hG hA (by omega) (by omega) fun s1 h1 _ => wp_retS (wp_seqS ?_)
  have hG' : ∀ {vs mc gc}, Cg (Nst s.mem g (t + 1024) vs mc gc) (op ++ vs) (t + 1024) := fun {vs mc gc} => by rw [← op0]; exact Nst.cg (by omega)
  -- the variables are closed
  have cls : ∀ {v : List W} {n : Nat} {vs mc gc s' g'}, v.getD 1 0 = nw n → v.getD 2 0 = nw t → n = vs.length → At p (Nst s.mem g (t + 1024) vs mc gc) φ N s' g' → (v.getD 0 0 ≠ 0 → Der p.env (.cv A B)) →
      wp (((Nm.l_sc_close p.C (v.getD 1 0)).call (fun _ => PM.pure (SR.norm v)) PM.throw).seqS fun x => PM.upd (fun x_1 => st64 p.C x_1 68719477760 (x.getD 2 0)) (PM.pure (SR.retv (x.getD 0 0)))) (retQ (Bo p R φ N g (Der p.env (.cv A B)))) X s' :=
    fun {v n vs mc gc s' g'} v1 v2 hn h ok => by
      rw [v1]
      refine wp_seqS (close_wp K.hY K.hS K.hφ h hn fun _ s2 g2 h2 u2 => wp_pure ?_)
      show wp (PM.upd (fun x_1 => st64 p.C x_1 68719477760 (v.getD 2 0)) _) _ _ _
      rw [v2]
      exact out_wp K hG hA h2 fun s3 h3 u3 => wp_pure ⟨_, h3, u3, ok⟩
  -- after the loop
  refine wp_mid (fun r s' => ∃ vs, r = SR.norm vs ∧ ∃ w n a' b', vs = [w, nw n, nw t, nw a', nw b', nw k] ∧ n ≤ 200 ∧ (w = 2 ∧ EqI p φ N s.mem g op t k A B n a' b' s' ∨
      w ≠ 2 ∧ (w ≠ 0 → Der p.env (.cv A B)) ∧ ∃ g' vs mc gc, vs.length = n ∧ At p (Nst s.mem g (t + 1024) vs mc gc) φ N s' g')) ?_ ?_
  · rintro _ s' ⟨_, rfl, w, n, a', b', rfl, n200, hw⟩
    rcases hw with ⟨rfl, g', vs, mc, gc, v, A', B', vn, h2, ar, sv, ea, eb, ba, bb, imp⟩ | ⟨w2, ok, g', vs, mc, gc, vn, h2⟩
    rotate_left
    · exact wp_seqS (wp_neg w2 (wp_pure (cls rfl rfl vn.symm h2 ok)))
    refine wp_seqS (wp_pos rfl ?_)
    have ar' : ∀ m g1, Nst s.mem g (t + 1024) vs mc gc m g1 → Arb m g1.D t n v := fun m g1 h => h.arb ar (by omega) (by omega)
    refine wp_seqS (cA h2 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h2.dec ea (ar' _ _ h2.dec.r) ba.2.1 ba.1) fun s3 g3 r1 h3 u3 d1 => wp_pure ?_)
    refine wp_seqS (cA h3 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h3.dec (u3.D _ _ eb) (ar' _ _ h3.dec.r) bb.2.1 bb.1) fun s4 g4 r2 h4 u4 d2 => wp_pure ?_)
    have mo : ∀ x ∈ op, x ∈ op ++ vs := fun _ h => List.mem_append_left _ h
    have s1' := (ba.mono mo).ins sv; have s2' := (bb.mono mo).ins sv
    have d1' := u4.D _ _ d1
    have f1 := h4.inv.rows.lt32 d1'; have f2 := h4.inv.rows.lt32 d2
    refine wp_seqS (cBo h4 (fun hc => (ih _ hc).eq _ _ _ hG' _ _ r1 r2 _ _ h4.dc d1' d2 s1' s2') fun w s5 g5 h5 u5 ok => wp_pure ?_)
    refine wp_ite (fun q => wp_pure (cls rfl rfl vn.symm h5 fun c => absurd q c)) fun q => ?_
    have ok := ok q
    refine wp_ite (fun q5 => ?_) fun q5 => wp_pure (cls rfl rfl vn.symm h5 fun _ => imp ?_)
    rotate_left
    · rcases hk with rfl | rfl
      · exact absurd rfl q5
      · exact ok
    obtain rfl : k = 5 := by rcases hk with rfl | rfl; rfl; exact absurd q5 (show ¬ (nw 6 : W) = 5 by decide)
    refine wp_ite (fun q6 => ?_) fun q6 => wp_pure (cls rfl rfl vn.symm h5 fun _ => imp ?_)
    rotate_left
    · obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q6)
      rw [Option.some.inj (d1'.symm.trans d2)]; exact bj_refl
    refine cFc h5 (fun hc => (ih _ hc).inf _ _ _ hG' _ _ r1 _ true h5.dc (u5.D _ _ d1') s1') fun s6 g6 r3 C1 h6 u6 c1 c2 c3 c4 => wp_popS ?_
    refine cFc h6 (fun hc => (ih _ hc).inf _ _ _ hG' _ _ r2 _ true h6.dc (u6.D _ _ (u5.D _ _ d2)) s2') fun s7 g7 r4 C2 h7 u7 e1 e2 e3 e4 => wp_popS ?_
    exact cBo h7 (fun hc => (ih _ hc).eq _ _ _ hG' _ _ r3 r4 _ _ h7.dc (u7.D _ _ c1) e1 (s1'.sub c4 c3) (s2'.sub e4 e3)) fun w s8 g8 h8 u8 ok2 => wp_pure (cls rfl rfl vn.symm h8 fun q => imp (.cvuTypes c2 e2 (ok2 q) ok))
  -- the loop
  refine wp_while (fun vs s' => ∃ n a' b', vs = [2, nw n, nw t, nw a', nw b', nw k] ∧ n ≤ 200 ∧ EqI p φ N s.mem g op t k A B n a' b' s') ?_
    ⟨0, a, b, rfl, by decide, g, [], _, _, fun _ => default, A, B, rfl, h1, ⟨by omega, by omega, by omega, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, fun j hj => absurd hj (Nat.not_lt_zero j), ha, hb, sa.bd 0, sb.bd 0, fun h => by rw [ins_zero, ins_zero] at h; exact bj_cv h⟩
  rintro _ s2 ⟨n, a', b', rfl, n200, I⟩
  refine ⟨_, rfl, fun _ => ⟨_, rfl, _, n, a', b', rfl, n200, .inl ⟨rfl, I⟩⟩, fun q => ?_⟩
  have n2 : n < 200 := (nw_lt (a := n) (b := 200) (by omega) (by decide)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
  obtain ⟨g', vs, mc, gc, v, A', B', vn, h2, ar, sv, ea, eb, ba, bb, imp⟩ := I
  have h2 := h2.dec
  have ar' : ∀ m g1, Nst s.mem g (t + 1024) vs mc gc m g1 → Arb m g1.D t n v := fun m g1 h => h.arb ar (by omega) (by omega)
  have I : EqI p φ N s.mem g op t k A B n a' b' s2.dec := ⟨g', vs, mc, gc, v, A', B', vn, h2, ar, sv, ea, eb, ba, bb, imp⟩
  have f1 := h2.inv.rows.lt32 ea; have f2 := h2.inv.rows.lt32 eb
  refine wp_seqS (wp_ite (fun q => wp_pure ⟨_, rfl, _, n, a', b', rfl, n200, .inr ⟨show (1 : W) ≠ 2 by decide, fun _ => imp ?_, g', vs, mc, gc, vn, h2⟩⟩) fun _ => wp_pure ?_)
  · obtain rfl := (nw_iff (by omega) (by omega)).1 q
    rw [Option.some.inj (ea.symm.trans eb)]; exact bj_refl
  obtain ⟨t1, _, -, -, -, -, -, -, -, r1, -⟩ := h2.inv.dec hC ea
  obtain ⟨t2, _, -, -, -, -, -, -, -, r2, -⟩ := h2.inv.dec hC eb
  refine wp_ev r1 (wp_seqS (wp_ite (fun _ => wp_pure ⟨_, rfl, _, n, a', b', rfl, n200, .inl ⟨rfl, I⟩⟩) fun q1 => wp_pure ?_))
  refine wp_ev r2 (wp_seqS (wp_ite (fun _ => wp_pure ⟨_, rfl, _, n, a', b', rfl, n200, .inl ⟨rfl, I⟩⟩) fun q2 => wp_pure ?_))
  rw [Classical.not_not.1 q1] at r1; rw [Classical.not_not.1 q2] at r2
  obtain ⟨T1, C1, x1, x2, rfl, x3, x4, x5, x6⟩ := h2.inv.rdBn hC ea hk r1
  obtain ⟨T2, C2, y1, y2, rfl, y3, y4, y5, y6⟩ := h2.inv.rdBn hC eb hk r2
  obtain ⟨bT1, bC1⟩ := bn_bd (by omega) ba
  obtain ⟨bT2, bC2⟩ := bn_bd (by omega) bb
  have mo : ∀ x ∈ op, x ∈ op ++ vs := fun _ h => List.mem_append_left _ h
  have s1' := (bT1.mono mo).ins sv; have s2' := (bT2.mono mo).ins sv
  refine wp_ev x3 (cA h2 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h2.dec x5 (ar' _ _ h2.dec.r) bT1.2.1 bT1.1) fun s3 g3 w h3 u3 d1 => ?_)
  -- the domains are equal: the variable
  have opn : ∀ {s4 : St σ} {g4 : Gs} {Q : SR → St σ → Prop}, (∀ z l s', (∃ n a' b', l = [2, nw n, nw t, nw a', nw b', nw k] ∧ n ≤ 200 ∧ EqI p φ N s.mem g op t k A B n a' b' s') → Q (.norm (z :: l)) s') → At p (Nst s.mem g (t + 1024) vs mc gc) φ N s4 g4 → Up g' g4 → g4.D w = some (ins v n T1 0) → Der p.env (.cv (ins v n T1 0) (ins v n T2 0)) →
      wp ((Nm.l_sc_open p.C (nw w)).call (fun z => PM.upd (fun x_1 => st32 p.C x_1 (nw t + nw n <<< (2 : Nat)) z) (PM.ev (fun x_1 => ld32 p.C x_1.mem (nw a' <<< (4 : Nat) + 4)) fun v => PM.ev (fun x_1 => ld32 p.C x_1.mem (nw b' <<< (4 : Nat) + 4)) fun v_2 =>
        PM.pure (SR.norm [nw w, 2, nw n + 1, nw t, v, v_2, nw k]))) PM.throw) Q X s4 := fun {s4 g4 Q} hQ h4 u4 dw dc => by
    refine open_wp K.hY K.hS K.hφ h4 dw fun u s5 g5 h5 u5 du uf uw => ?_
    rw [op0] at uf
    have e1 : (nw t + nw n <<< (2 : Nat) : W) = nw (t + 4 * n) := by rw [nw_shl (by omega), nw_add]
    have ar5 : Arb mc gc.D t n v := ar
    refine push_wp K (by omega) h5 ar5 (by omega) (by omega) (by omega) (by omega) (by omega) du e1 fun s6 h6 ar6 => ?_
    have uu := u4.trans u5
    obtain ⟨_, c1, -, z1, -, z2⟩ := h6.inv.rdBn' hC (uu.D _ _ ea)
    obtain ⟨_, c2, -, z3, -, z4⟩ := h6.inv.rdBn' hC (uu.D _ _ eb)
    refine wp_ev z1 (wp_ev z3 (wp_pure (hQ _ _ _ ⟨n + 1, c1, c2, ?_, by omega, g5, vs ++ [u], s6.mem, g5, NM.Sh.cons (.fvar u (ins v n T1 0)) v, C1, C2, by rw [List.length_append, vn]; rfl, h6, ar6, ?_, z2, z4, bC1, bC2, fun h => imp ?_⟩)))
    · show [2, nw n + 1, nw t, nw c1, nw c2, nw k] = _
      rw [← nw_add]; rfl
    · rw [← List.append_assoc]; exact Sb.cons sv s1'
    · rw [bn_ins, bn_ins]
      refine bj_bind (opens_ins uw uf ((bC1.mono mo).2.2) sv) (opens_ins uw uf ((bC2.mono mo).2.2) sv) dc ?_
      rw [ins_cons (Sb.cl sv), ins_cons (Sb.cl sv)]; exact h
  obtain ⟨d, _, z1, -, z2, -⟩ := h3.inv.rdBn' hC (u3.D _ _ ea)
  obtain ⟨d', _, z3, -, z4, -⟩ := h3.inv.rdBn' hC (u3.D _ _ eb)
  have l1 := h3.inv.rows.lt32 z2; have l2 := h3.inv.rows.lt32 z4
  refine wp_ev z1 (wp_ev z3 (wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun q => wp_pure ?_))))
  rotate_left
  · obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
    refine opn ?_ h3 u3 d1 (by rw [Option.some.inj (z2.symm.trans z4)]; exact .cvRefl)
    exact fun _ _ _ h => h
  refine wp_ev z3 (cA h3 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h3.dec z4 (ar' _ _ h3.dec.r) bT2.2.1 bT2.1) fun s4 g4 w1 h4 u4 d2 => wp_popS ?_)
  refine cBo h4 (fun hc => (ih _ hc).eq _ _ _ hG' _ _ w w1 _ _ h4.dc (u4.D _ _ d1) d2 s1' s2') fun z s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ?_) fun q => wp_pure ?_
  rotate_left
  · refine opn ?_ h5 (u3.trans (u4.trans u5)) (u5.D _ _ (u4.D _ _ d1)) (ok q)
    exact fun _ _ _ h => h
  exact ⟨_, rfl, 0, n, a', b', rfl, n200, .inr ⟨by decide, fun c => absurd rfl c, g5, vs, mc, gc, vn, h5⟩⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_eqb
