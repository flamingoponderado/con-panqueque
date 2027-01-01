import ConPanqueque.Lift.Checker.ShTerm

/-!
# a term is read, and made from its parts

What the words of a row are, for each kind of term (`Inv.rdApp` …), and `sc_mk` for each kind (`mkLam_wp` …).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## Reading -/

section
variable {p : Pm} {m : W → W} {g : Gs} {n : Nat}

/-- **The word with the kind, the flags and the range.** -/
theorem Inv.hd (hC : Dm p.C) (h : Inv p m g) {e : Expr} (hn : g.D n = some e) :
    ∃ t fl, ld32 p.C m (nw n <<< (4 : Nat) + 12) = some (nw (t + 256 * fl + 65536 * NM.rng e)) ∧ t < 256 ∧ fl < 256 ∧ ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw t) ∧ (n < N1 → (fl % 2 = 0 ↔ e.hasLevelParam = false)) ∧ (N1 ≤ n → fl = 0) ∧
      (t = 1 ↔ ∃ i, e = .bvar i) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, hg, h1, h2⟩ := h.rows.row n e hn
  have q := (h.rows.Rng hn).ad
  have := w.c; have := w.t; have := w.fl; have := w.rg
  refine ⟨t, fl, ?_, w.t, w.fl, w.rdT hC (h.rows.Rng hn), h1, h2, ?_⟩
  · rw [show (12 : W) = nw 12 from rfl, sh4' q.1, ld32_nw hC (by omega) (by omega) (by omega), ite_eq_right (by omega), show 16 * n + 12 - 4 = 16 * n + 8 by omega]
    exact congrArg some (nw_eq (by rw [hi_nat, w.w2, ← hg]; omega))
  · cases r <;> simp

theorem Inv.rdApp (hC : Dm p.C) (h : Inv p m g) {F X : Expr} (hn : g.D n = some (.app F X)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 4) ∧ ∃ a b c, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 8) = some (nw c) ∧
      g.D a = some F ∧ g.D b = some X ∧ g.D c = some F.getAppFn ∧ a < n ∧ b < n := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | app h1 h2 h3 h4 h5 _ => exact ⟨w.rdT hC q, a, b, c, w.rdA hC q, w.rdB hC q, w.rdC hC q, h1, h2, h3, h4, h5⟩

/-- An application is known by its kind. -/
theorem Inv.tag4 (hC : Dm p.C) (h : Inv p m g) {E : Expr} (hn : g.D n = some E) (ht : ld8 p.C m (nw n <<< (4 : Nat) + 12) = some 4) : ∃ F X, E = .app F X := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have e := (w.rdT hC (h.rows.Rng hn)).symm.trans ht
  obtain rfl : t = 4 := (nw_iff (b := 4) (by have := w.t; omega) (by omega)).1 (Option.some.inj e)
  cases r; exact ⟨_, _, rfl⟩

theorem Inv.rdLam (hC : Dm p.C) (h : Inv p m g) {T B : Expr} (hn : g.D n = some (.lam T B)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 5) ∧ ∃ a b, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ g.D a = some T ∧ g.D b = some B ∧ a < n ∧ b < n := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | lam h1 h2 h3 h4 => exact ⟨w.rdT hC q, a, b, w.rdA hC q, w.rdB hC q, h1, h2, h3, h4⟩

theorem Inv.rdPi (hC : Dm p.C) (h : Inv p m g) {T B : Expr} (hn : g.D n = some (.forallE T B)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 6) ∧ ∃ a b, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ g.D a = some T ∧ g.D b = some B ∧ a < n ∧ b < n := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | pi h1 h2 h3 h4 => exact ⟨w.rdT hC q, a, b, w.rdA hC q, w.rdB hC q, h1, h2, h3, h4⟩

theorem Inv.rdLet (hC : Dm p.C) (h : Inv p m g) {T V B : Expr} (hn : g.D n = some (.letE T V B)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 7) ∧ ∃ a b c, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 8) = some (nw c) ∧
      g.D a = some T ∧ g.D b = some V ∧ g.D c = some B ∧ a < n ∧ b < n ∧ c < n := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | letE h1 h2 h3 h4 h5 h6 => exact ⟨w.rdT hC q, a, b, c, w.rdA hC q, w.rdB hC q, w.rdC hC q, h1, h2, h3, h4, h5, h6⟩

theorem Inv.rdProj (hC : Dm p.C) (h : Inv p m g) {s : Name} {i : Nat} {E : Expr} (hn : g.D n = some (.proj s i E)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 12) ∧ i < 2 ^ 32 ∧ ∃ a b, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw b) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 8) = some (nw i) ∧
      a < 2 ^ 27 ∧ s = g.A.name a ∧ g.D b = some E ∧ b < n := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | proj h1 h2 h3 => exact ⟨w.rdT hC q, w.c, a, b, w.rdA hC q, w.rdB hC q, w.rdC hC q, h1, rfl, h2, h3⟩

theorem Inv.rdBvar (hC : Dm p.C) (h : Inv p m g) {i : Nat} (hn : g.D n = some (.bvar i)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 1) ∧ i < 2 ^ 32 ∧ ld32 p.C m (nw n <<< (4 : Nat)) = some (nw i) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | bvar => exact ⟨w.rdT hC q, w.a, w.rdA hC q⟩

theorem Inv.rdSort (hC : Dm p.C) (h : Inv p m g) {u : Level} (hn : g.D n = some (.sort u)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 2) ∧ ∃ l, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw l) ∧ l < g.A.nl ∧ l < 2 ^ 32 ∧ u = g.A.lvl l := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | sort h1 => exact ⟨w.rdT hC q, a, w.rdA hC q, h1, w.a, rfl⟩

theorem Inv.rdConst (hC : Dm p.C) (h : Inv p m g) {k : Name} {us : List Level} (hn : g.D n = some (.const k us)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 3) ∧ ∃ a ls, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw a) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw ls) ∧ a < 2 ^ 27 ∧ ls < g.A.nls ∧ ls < 2 ^ 32 ∧ k = g.A.name a ∧ us = g.A.lvls ls := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | const h1 h2 => exact ⟨w.rdT hC q, a, b, w.rdA hC q, w.rdB hC q, h1, h2, w.b, rfl, rfl⟩

theorem Inv.rdFvar (hC : Dm p.C) (h : Inv p m g) {i : Nat} {T : Expr} (hn : g.D n = some (.fvar i T)) :
    ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw 14) ∧ i = n ∧ ∃ k d, ld32 p.C m (nw n <<< (4 : Nat)) = some (nw k) ∧ ld32 p.C m (nw n <<< (4 : Nat) + 4) = some (nw d) ∧ k < 2 ^ 32 ∧ g.D d = some T ∧ d < n := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  cases r with
  | fvar h1 h2 => exact ⟨w.rdT hC q, rfl, a, b, w.rdA hC q, w.rdB hC q, w.a, h1, h2⟩
end

/-! ## Making -/

section
variable {σ : Type} {p : Pm} {X : MlS → W → St σ → Prop} {g : Gs} {s : St σ}

theorem mkLam_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {a b : Nat} {T B : Expr} (ha : g.D a = some T) (hb : g.D b = some B) :
    wp (Nm.l_sc_mk p.C (nw 5) (nw a) (nw b) (nw 0)) (Mk p s g (.lam T B)) X s := by
  have ra := h.rows.Rng ha; have rb := h.rows.Rng hb
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) ra.ad.1 rb.ad.1 (by decide) (fun n q => ?_) ⟨fun _ _ => ⟨ra.2, rb.2⟩, fun c => absurd c (by decide), fun c => absurd c (by decide)⟩ fun n e r => ?_
  · have q := q.1 (by decide) (by decide); exact .lam ha hb q.1 q.2
  · cases r with
    | lam h1 h2 _ _ => rw [ha] at h1; rw [hb] at h2; cases h1; cases h2; rfl

theorem mkPi_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {a b : Nat} {T B : Expr} (ha : g.D a = some T) (hb : g.D b = some B) :
    wp (Nm.l_sc_mk p.C (nw 6) (nw a) (nw b) (nw 0)) (Mk p s g (.forallE T B)) X s := by
  have ra := h.rows.Rng ha; have rb := h.rows.Rng hb
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) ra.ad.1 rb.ad.1 (by decide) (fun n q => ?_) ⟨fun _ _ => ⟨ra.2, rb.2⟩, fun c => absurd c (by decide), fun c => absurd c (by decide)⟩ fun n e r => ?_
  · have q := q.1 (by decide) (by decide); exact .pi ha hb q.1 q.2
  · cases r with
    | pi h1 h2 _ _ => rw [ha] at h1; rw [hb] at h2; cases h1; cases h2; rfl

theorem mkLet_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {a b c : Nat} {T V B : Expr} (ha : g.D a = some T) (hb : g.D b = some V) (hc : g.D c = some B) :
    wp (Nm.l_sc_mk p.C (nw 7) (nw a) (nw b) (nw c)) (Mk p s g (.letE T V B)) X s := by
  have ra := h.rows.Rng ha; have rb := h.rows.Rng hb; have rc := h.rows.Rng hc
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) ra.ad.1 rb.ad.1 rc.ad.1 (fun n q => ?_) ⟨fun _ _ => ⟨ra.2, rb.2⟩, fun _ => rc.2, fun c => absurd c (by decide)⟩ fun n e r => ?_
  · have q1 := q.1 (by decide) (by decide); exact .letE ha hb hc q1.1 q1.2 (q.2.1 rfl)
  · cases r with
    | letE h1 h2 h3 _ _ _ => rw [ha] at h1; rw [hb] at h2; rw [hc] at h3; cases h1; cases h2; cases h3; rfl

theorem mkProj_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {a b i : Nat} {E : Expr} (ha : a < 2 ^ 27) (hi : i < 2 ^ 32) (hb : g.D b = some E) :
    wp (Nm.l_sc_mk p.C (nw 12) (nw a) (nw b) (nw i)) (Mk p s g (.proj (g.A.name a) i E)) X s := by
  have rb := h.rows.Rng hb
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) (by omega) rb.ad.1 hi (fun n q => .proj ha hb (q.2.2 (.inl rfl))) ⟨fun _ c => absurd c (by decide), fun c => absurd c (by decide), fun _ => rb.2⟩ fun n e r => ?_
  cases r with
  | proj _ h1 _ => rw [hb] at h1; cases h1; rfl

theorem mkBvar_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {i : Nat} (hi : i < 2 ^ 32) :
    wp (Nm.l_sc_mk p.C (nw 1) (nw i) (nw 0) (nw 0)) (Mk p s g (.bvar i)) X s := by
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) hi (by decide) (by decide) (fun n _ => .bvar) ⟨fun c => absurd c (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide)⟩ fun n e r => ?_
  cases r; rfl

theorem mkSort_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {l : Nat} (hl : l < g.A.nl) (hi : l < 2 ^ 32) :
    wp (Nm.l_sc_mk p.C (nw 2) (nw l) (nw 0) (nw 0)) (Mk p s g (.sort (g.A.lvl l))) X s := by
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) hi (by decide) (by decide) (fun n _ => .sort hl) ⟨fun c => absurd c (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide)⟩ fun n e r => ?_
  cases r; rfl

theorem mkConst_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {k ls : Nat} (hk : k < 2 ^ 27) (hl : ls < g.A.nls) (hi : ls < 2 ^ 32) :
    wp (Nm.l_sc_mk p.C (nw 3) (nw k) (nw ls) (nw 0)) (Mk p s g (.const (g.A.name k) (g.A.lvls ls))) X s := by
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) (by omega) hi (by decide) (fun n _ => .const hk hl) ⟨fun c => absurd c (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide)⟩ fun n e r => ?_
  cases r; rfl

/-- A variable: the number that comes out is its own. -/
theorem mkFv_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {k d : Nat} {A : Expr} (hk : k < 2 ^ 32) (hd : g.D d = some A) :
    wp (Nm.l_sc_mk p.C (nw 14) (nw k) (nw d) (nw 0)) (MkN p s g fun n => .fvar n A) X s := by
  have rd := h.rows.Rng hd
  refine sc_mk_wp hY hS h hf (fun c => absurd rfl c) (.inr rfl) (by decide) hk rd.ad.1 (by decide) (fun n q => .fvar hd (q.2.2 (.inr rfl))) ⟨fun _ c => absurd c (by decide), fun c => absurd c (by decide), fun _ => rd.2⟩ fun n e r => ?_
  cases r with
  | fvar h1 _ => rw [hd] at h1; cases h1; rfl

theorem mkNat_wp (hY : Hyp p X) (hS : Svc σ p) (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {x : Nat} (hx : x < 2 ^ 32) :
    wp (Nm.l_sc_mk p.C (nw 8) (nw x) (nw 0) (nw 0)) (Mk p s g (.lit (.natVal x))) X s := by
  refine sc_mk_wp hY hS h hf (fun _ _ => rfl) (.inl (by decide)) (by decide) hx (by decide) (by decide) (fun n _ => .nat) ⟨fun _ c => absurd c (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide)⟩ fun n e r => ?_
  cases r; rfl
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.Inv.hd
#print axioms ConPanqueque.Lift.Sh.mkNat_wp
