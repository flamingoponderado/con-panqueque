import ConPanqueque.Lift.Checker.ShG17

/-!
# the head machine: binders

`case_bind`: a λ with an argument that waits, or a `let`.  The environment of the term is copied to where the next one is built (`copy_wp`; what is not built yet is
referred to, not copied), the value is written behind it (`bindv_wp`), and the levels behind that (`bind_end`).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- **The state while an environment is built**: it ends where the next value goes. -/
structure Pst (p : Pm) (E : Expr) (t : Nat) (d : Den) (lw : W) (x sp n : Nat) (v : Nat → Expr) (I : NM.Inst) (Y : Expr) (as : List Expr) (g : Gs) : Prop where
  lo : d.lo = t + 16384
  hi : d.hi % 8 = 0 ∧ d.hi ≤ t + 61440
  dx : g.D x = some Y
  fr : Frm d d.hi n v
  lv : (lw = 0 ∧ I = NM.Inst.id) ∨ (x < N1 ∧ ∃ i, i ≠ 0 ∧ i < g.A.nin ∧ lw = nw i ∧ I = g.A.inst i)
  rn : NM.rng Y ≤ n
  sh : sp + 8 * as.length = t + 16384 ∧ t ≤ sp
  ar : ∀ j (h : j < as.length), d.c (sp + 8 * j) = some as[j]
  rd : Der p.env (.rd E (Expr.mkAppN (inl I v n Y 0) as))
  ls : LeavesSub (Expr.mkAppN (inl I v n Y 0) as) E

theorem rng_bv {i : Nat} (h : i + 1 ≤ 65535) : NM.rng (.bvar i) = i + 1 := Nat.min_eq_left h

theorem or01 {P Q : Prop} [Decidable P] [Decidable Q] : ((if P then (1 : W) else 0) ||| if Q then 1 else 0) = 0 ↔ ¬ P ∧ ¬ Q := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

theorem inst1_lf {b a : Expr} {l : Nat × Expr} (h : l ∈ (b.instantiate1 a).fvarLeaves) : l ∈ b.fvarLeaves ∨ l ∈ a.fvarLeaves := by
  have e := ins_cons (v := fun _ => a) (n := 0) (x := a) (fun _ h => absurd h (Nat.not_lt_zero _)) b 0
  rw [ins_zero] at e
  rw [show b.instantiate1 a = b.instantiate1 a 0 from rfl, e] at h
  rcases leaves_ins _ _ h with h | ⟨j, hj, h⟩
  · exact .inl h
  · obtain rfl : j = 0 := by omega
    exact .inr h

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T t : Nat} {d d' : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs}

theorem Mst.grow (h : Mst p E t d lw x top sp n v I Y as m g) (hdk : ∀ c E, d.c c = some E → c < d.hi) (hlo : d'.lo = d.lo) (hhi : d.hi ≤ d'.hi ∧ d'.hi % 8 = 0 ∧ d'.hi ≤ t + 61456) (hc : ∀ k, k < d.hi → d'.c k = d.c k) (hT : ssp m' = ssp m ∨ d.hi ≤ ssp m') (hm : ∀ k, d.lo ≤ k → k < d.hi → d.c k = none → m' (nw k) = m (nw k)) :
    Mst p E t d' lw x top sp n v I Y as m' g := by
  have := h.fr.lo
  exact { h with lo := hlo.trans h.lo, hi := hhi.2, fr := h.fr.tr hlo hdk (fun k _ k2 => hc k k2), tp := by have := h.tp; omega, lv := h.lv.tr hhi.1 (by omega) hT fun k k1 k2 => ⟨hc k k2, hm k k1 k2⟩, ar := fun j hj => by rw [hc _ (hdk _ _ (h.ar j hj))]; exact h.ar j hj }

theorem Ent.stp (tp : ssp m = T) (hT : d.hi ≤ T) (hlo : 143881404416 ≤ d.lo) (r : Rn m0 g0 T d m g m' g') {w : W} {V : Expr} (h : Ent m g.D g.A d w V) : Ent m' g'.D g'.A d w V :=
  h.tr r.up.D r.up.A rfl (Nat.le_refl _) (fun c E h => (r.dk c E h).2.2) (.inl (r.bs.top.trans tp.symm)) fun k k1 k2 => ⟨rfl, fun q => r.cel k (by omega) (by omega) q⟩

variable (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ht tk

/-- One value more. -/
theorem bindv_wp {s : St σ} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hP : Pst p E t d lw x sp n v I Y as g) (hh : d.hi ≤ t + 61432) {w : W} {V : Expr} (hw : Ent s.mem g.D g.A d w V) (h0 : NM.rng V = 0) {sp' : Nat} {B : Expr} {as' : List Expr}
    (rB : NM.rng B ≤ n + 1) (sh : sp' + 8 * as'.length = t + 16384 ∧ t ≤ sp') (ar : ∀ j (h : j < as'.length), d.c (sp' + 8 * j) = some as'[j])
    (hd : Der p.env (.rd (Expr.mkAppN (inl I v n Y 0) as) (Expr.mkAppN ((inl I v n B 1).instantiate1 V) as'))) (hl : LeavesSub (Expr.mkAppN ((inl I v n B 1).instantiate1 V) as') E) {K' : PM σ α} {Q : α → St σ → Prop}
    (hK : ∀ s' d', At p (Rn m0 g0 (t + 65536) d' s'.mem g) φ N s' g → (∀ x', g.D x' = some B → x' < x → Pst p E t d' lw x' sp' (n + 1) (cons V v) I B as' g) → d'.hi = d.hi + 8 → wp K' Q X s') : wp (PM.upd (fun y => st64 p.C y (nw d.hi) w) K') Q X s := by
  have r := hA.r
  have dh := r.dh
  have f1 := hP.fr.lo
  have hi := hP.hi
  have lo := hP.lo
  have hcl : Cl v n := fun j hj => bounded_of_rng (by decide) (Nat.le_of_eq (r.env _ _ (hP.fr.at_ j hj)).2.2.2.1)
  have e : (inl I v n B 1).instantiate1 V = inl I (cons V v) (n + 1) B 0 := ins_cons hcl _ 0
  have cc : ∀ j, j ≠ d.hi → (if j = d.hi then some V else d.c j) = d.c j := fun j hj => ite_eq_right hj
  refine cell_st K (d' := ⟨fun j => if j = d.hi then some V else d.c j, d.lo, d.hi + 8⟩) (by omega) tk.2.2 hA (k := d.hi) hi.1 (by omega) (by omega) rfl ⟨by show d.hi ≤ d.hi + 8; omega, by show d.hi + 8 ≤ _; omega⟩ cc (.inr (.inl (Nat.le_refl _)))
    (fun E' hE' => ?_) rfl fun s3 h3 w1 w2 tr => hK s3 _ h3 (fun x' hB hx => ?_) rfl
  · obtain rfl : V = E' := by rw [show (⟨fun j => if j = d.hi then some V else d.c j, d.lo, d.hi + 8⟩ : Den).c d.hi = some V from ite_eq_left rfl] at hE'; exact Option.some.inj hE'
    exact ⟨by show d.hi < d.hi + 8; omega, h0, hw⟩
  · refine ⟨lo, ⟨by show (d.hi + 8) % 8 = 0; omega, by show d.hi + 8 ≤ _; omega⟩, hB, ⟨by show (d.hi + 8) % 8 = 0; omega, ⟨f1.1, by show d.lo + 8 * (n + 1) ≤ d.hi + 8; omega⟩, ⟨by show d.hi + 8 < _; omega, by omega⟩, fun j hj => ?_⟩, hP.lv.imp id fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, rB, sh, fun j hj => ?_, by rw [← e]; exact .rdTrans hP.rd hd, by rw [← e]; exact hl⟩
    · show (if d.hi + 8 - 8 * (j + 1) = d.hi then some V else d.c (d.hi + 8 - 8 * (j + 1))) = _
      cases j with
      | zero => exact ite_eq_left (by omega)
      | succ j => rw [ite_eq_right (by omega), show d.hi + 8 - 8 * (j + 1 + 1) = d.hi - 8 * (j + 1) by omega]; exact hP.fr.at_ j (by omega)
    · exact (cc _ (by have := (r.dk _ _ (ar j hj)).2.2; omega)).trans (ar j hj)

/-- The levels behind the values, and the next round. -/
theorem bind_end {s : St σ} {a b c ot e dl want : W} {Q : SR → St σ → Prop} (hQ : ∀ vs s', Run p φ N m0 g0 t E e want vs s' → Q (.cont (a :: b :: c :: vs)) s') (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hP : Pst p E t d lw x sp n v I Y as g) :
    wp (run_11 p.C [a, b, c, lw, nw x, nw (t + 61440), nw d.hi, ot, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  have r := hA.r
  have dh := r.dh
  have hi := hP.hi
  have lo := hP.lo
  have f1 := hP.fr.lo
  delta run_11
  refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · delta run_10
    have q : lw = 0 := q
    have hI : I = NM.Inst.id := by
      rcases hP.lv with ⟨-, h⟩ | ⟨-, i, h1, h2, h3, -⟩
      · exact h
      · have := (K.hS.ok _ _ hA.inv).2.2.2
        exact absurd ((nw_iff (b := 0) (by omega) (by decide)).1 (h3.symm.trans q)) h1
    exact wp_pure (hQ _ _ ⟨g, d, lw, x, d.hi, sp, dl, n, v, I, Y, as, rfl, hA, ⟨lo, ⟨hi.1, by omega⟩, hP.dx, hP.fr, Nat.le_refl _, .inl ⟨q, hI⟩, hP.rn, hP.sh, hP.ar, hP.rd, hP.ls⟩⟩)
  · have q : lw ≠ 0 := q
    have no : d.c d.hi = none := by
      cases h : d.c d.hi with
      | none => rfl
      | some E' => exact absurd (r.dk _ _ h).2.2 (Nat.lt_irrefl _)
    refine cell_st K (d' := ⟨d.c, d.lo, d.hi + 8⟩) (by omega) tk.2.2 hA (k := d.hi) hi.1 (by omega) (by omega) rfl ⟨by show d.hi ≤ d.hi + 8; omega, by show d.hi + 8 ≤ _; omega⟩ (fun _ _ => rfl) (.inr (.inl (Nat.le_refl _)))
      (fun E' hE' => by rw [show (⟨d.c, d.lo, d.hi + 8⟩ : Den).c d.hi = none from no] at hE'; exact nomatch hE') rfl fun s3 h3 w1 w2 tr => wp_pure ?_
    delta run_10
    refine wp_pure (hQ _ _ ⟨g, ⟨d.c, d.lo, d.hi + 8⟩, lw, x, d.hi, sp, dl, n, v, I, Y, as, ?_, h3, ⟨lo, ⟨by show (d.hi + 8) % 8 = 0; omega, by show d.hi + 8 ≤ _; omega⟩, hP.dx, hP.fr.tr rfl (fun c E h => (r.dk c E h).2.2) fun _ _ _ => rfl, by show d.hi ≤ d.hi + 8; omega, ?_, hP.rn, hP.sh, hP.ar, hP.rd, hP.ls⟩⟩)
    · show _ :: _ :: _ :: (nw d.hi + 8) :: _ = _
      rw [show (nw d.hi + 8 : W) = nw (d.hi + 8) from nw_add _ 8]; rfl
    · rcases hP.lv with ⟨h, -⟩ | ⟨h0, i, h1, h2, hw3, h4⟩
      · exact absurd h q
      · exact .inr ⟨h0, i, h1, h2, hw3, w1.trans hw3, ⟨no, by show d.hi < d.hi + 8; omega, by rw [h3.r.bs.top]; have : d.hi + 8 ≤ t + 65536 := h3.r.dh.2.2; omega⟩, h4⟩

/-- **The values are copied.** -/
theorem copy_wp {s : St σ} {en tw e dl want : W} {Q : SR → St σ → Prop} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) (hr : d.hi + 8 * NM.rng Y ≤ t + 61432)
    (hV : ∀ T V B, Y = .letE T V B → Ent s.mem g.D g.A d en (inl I v n V 0))
    (hK : ∀ s' g' d' n' ot, At p (Rn m0 g0 (t + 65536) d' s'.mem g') φ N s' g' → Pst p E t d' lw x sp n' v I Y as g' → d'.hi ≤ t + 61432 → (∀ T V B, Y = .letE T V B → Ent s'.mem g'.D g'.A d' en (inl I v n V 0)) → n' ≤ n →
      wp (run_12 p.C [nw (NM.rng Y), en, tw, lw, nw x, nw (t + 61440), nw d'.hi, ot, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s') :
    wp (run_13 p.C [nw (NM.rng Y), en, tw, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  have hC := K.hY.dm
  have r := hA.r
  have dh := r.dh
  have hi := hM.hi
  have lo := hM.lo
  have f1 := hM.fr.lo
  have f2 := hM.fr.hi
  have f3 := hM.fr.al
  have tp := hM.tp
  have rn := hM.rn
  have lv' : ∀ {m : W → W} {g : Gs} {d : Den}, LvS m g.A d top x lw I → (lw = 0 ∧ I = NM.Inst.id) ∨ (x < N1 ∧ ∃ i, i ≠ 0 ∧ i < g.A.nin ∧ lw = nw i ∧ I = g.A.inst i) := fun h => h.imp id fun ⟨h1, i, h2, h3, h4, _, _, h7⟩ => ⟨h1, i, h2, h3, h4, h7⟩
  delta run_13
  refine wp_seqS (wp_ite (fun _ => ?_) fun q => wp_pure ?_)
  · generalize hb : d.hi = b0 at hr dh tp
    generalize hrg : NM.rng Y = rg at hr rn hK ⊢
    refine wp_popS (wp_while (fun vs s' => ∃ g d1 k, k ≤ rg ∧ vs = [nw (top - 8 * (rg - k)), nw rg, en, tw, lw, nw x, nw (t + 61440), nw d1.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d1 s'.mem g) φ N s' g ∧
      Mst p E t d1 lw x top sp n v I Y as s'.mem g ∧ d1.hi = b0 + 8 * k ∧ (∀ j, j < k → d1.c (b0 + 8 * j) = some (v (rg - 1 - j))) ∧ ∀ T V B, Y = .letE T V B → Ent s'.mem g.D g.A d1 en (inl I v n V 0)) ?_
      ⟨g, d, 0, Nat.zero_le _, ?_, hA, hM, hb, fun _ h => absurd h (Nat.not_lt_zero _), hV⟩)
    · clear hA hM hV r
      rintro _ s1 ⟨g1, d1, k, k1, rfl, hA, hM, h1, h2, hV⟩
      refine ⟨if nw (top - 8 * (rg - k)) ≠ nw top then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
      · have q : nw (top - 8 * (rg - k)) = nw top := Classical.byContradiction fun c => absurd q (by rw [ite_eq_left c]; decide)
        rw [nw_iff (by omega) (by omega)] at q
        obtain rfl : k = rg := by omega
        have fr : Frm d1 d1.hi k v := ⟨hM.hi.1, by rw [hM.lo, h1]; omega, by omega, fun j hj => by rw [show d1.hi - 8 * (j + 1) = b0 + 8 * (k - 1 - j) by omega, h2 _ (by omega)]; exact congrArg (fun i => some (v i)) (by omega)⟩
        have ei : inl I v n Y 0 = inl I v k Y 0 := (ins_congr (by omega) (fun _ _ => rfl) (by rw [bd_lf]; exact bounded_of_rng (by omega) (by omega))).symm
        exact hK s1 g1 d1 k _ hA ⟨hM.lo, ⟨hM.hi.1, by omega⟩, hM.dx, fr, lv' hM.lv, Nat.le_of_eq hrg, hM.sh, hM.ar, by rw [← ei]; exact hM.rd, by rw [← ei]; exact hM.ls⟩ (by omega) hV (by omega)
      · have q : nw (top - 8 * (rg - k)) ≠ nw top := Classical.byContradiction fun c => q (ite_eq_right c)
        have k2 : k < rg := Classical.byContradiction fun c => q (congrArg nw (by omega))
        clear q
        have hA := hA.dec.sf
        have hM : Mst p E t d1 lw x top sp n v I Y as s1.dec.mem g1 := hM
        have hV : ∀ T V B, Y = .letE T V B → Ent s1.dec.mem g1.D g1.A d1 en (inl I v n V 0) := hV
        revert hA hM hV; generalize s1.dec = s; intro hA hM hV
        have r := hA.r
        have hj : rg - k - 1 < n := by omega
        obtain ⟨c1, c2, c3, c4, c5⟩ := r.env _ _ (hM.fr.at_ _ hj)
        have eq : top - 8 * (rg - k - 1 + 1) = top - 8 * (rg - k) := by omega
        rw [eq] at c5
        -- the value is there: it is written
        have wr : ∀ {s2 : St σ} {g2 : Gs} {w z : W}, At p (Rn m0 g0 (t + 65536) d1 s2.mem g2) φ N s2 g2 → Mst p E t d1 lw x top sp n v I Y as s2.mem g2 → (∀ T V B, Y = .letE T V B → Ent s2.mem g2.D g2.A d1 en (inl I v n V 0)) → Ent s2.mem g2.D g2.A d1 w (v (rg - k - 1)) →
            wp (run_6 p.C [w, nw (top - 8 * (rg - k)), nw rg, en, tw, lw, nw x, nw (t + 61440), nw d1.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want])
              (popQ List.tail (loopQ (fun vs s' => ∃ g d1 k, k ≤ rg ∧ vs = [nw (top - 8 * (rg - k)), nw rg, en, tw, lw, nw x, nw (t + 61440), nw d1.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d1 s'.mem g) φ N s' g ∧
                Mst p E t d1 lw x top sp n v I Y as s'.mem g ∧ d1.hi = b0 + 8 * k ∧ (∀ j, j < k → d1.c (b0 + 8 * j) = some (v (rg - 1 - j))) ∧ ∀ T V B, Y = .letE T V B → Ent s'.mem g.D g.A d1 en (inl I v n V 0)) (popQ List.tail (seqQ (run_12 p.C) Q X)))) X s2 := by
          intro s2 g2 w z hA hM hV hw
          have r := hA.r
          delta run_6
          have cc : ∀ j, j ≠ d1.hi → (if j = d1.hi then some (v (rg - k - 1)) else d1.c j) = d1.c j := fun j hj => ite_eq_right hj
          refine cell_st K (d' := ⟨fun j => if j = d1.hi then some (v (rg - k - 1)) else d1.c j, d1.lo, d1.hi + 8⟩) (by omega) tk.2.2 hA (k := d1.hi) hM.hi.1 (by omega) (by omega) rfl ⟨by show d1.hi ≤ d1.hi + 8; omega, by show d1.hi + 8 ≤ _; omega⟩ cc (.inr (.inl (Nat.le_refl _)))
            (fun E' hE' => ?_) rfl fun s3 h3 w1 w2 tr => wp_pure ⟨g2, _, k + 1, by omega, ?_, h3, hM.grow (fun c E h => (r.dk c E h).2.2) rfl ⟨by show d1.hi ≤ d1.hi + 8; omega, by show (d1.hi + 8) % 8 = 0; omega, by show d1.hi + 8 ≤ _; omega⟩ (fun k hk => cc k (by omega)) (.inr (by rw [h3.r.bs.top]; have := h3.r.dh.2.2; exact Nat.le_trans (Nat.le_add_right _ 8) this)) fun k k1 k2 _ => w2 k (by omega) (by omega), ?_, fun j hj => ?_, fun T V B hY => tr _ _ (hV T V B hY)⟩
          · obtain rfl : v (rg - k - 1) = E' := by rw [show (⟨fun j => if j = d1.hi then some (v (rg - k - 1)) else d1.c j, d1.lo, d1.hi + 8⟩ : Den).c d1.hi = some (v (rg - k - 1)) from ite_eq_left rfl] at hE'; exact Option.some.inj hE'
            exact ⟨by show d1.hi < d1.hi + 8; omega, c4, hw⟩
          · show (nw (top - 8 * (rg - k)) + 8) :: _ :: _ :: _ :: _ :: _ :: _ :: (nw d1.hi + 8) :: _ = _
            rw [show (nw d1.hi + 8 : W) = nw (d1.hi + 8) from nw_add _ 8, show (nw (top - 8 * (rg - k)) + 8 : W) = nw (top - 8 * (rg - k) + 8) from nw_add _ 8, show top - 8 * (rg - k) + 8 = top - 8 * (rg - (k + 1)) by omega]
          · show d1.hi + 8 = _; omega
          · show (if b0 + 8 * j = d1.hi then some (v (rg - k - 1)) else d1.c (b0 + 8 * j)) = _
            by_cases c : j = k
            · subst c; rw [ite_eq_left h1.symm]; exact congrArg (fun i => some (v i)) (by omega)
            · rw [ite_eq_right (by omega)]; exact h2 j (by omega)
        delta run_7
        refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (wr (z := 0) hA hM hV c5)) fun _ => wp_seqS ?_)))
        have ej : ((nw top - nw (top - 8 * (rg - k))) >>> (3 : Nat) - 1 : W) = nw (rg - k - 1) := by
          rw [nw_sub (by omega) (by omega), nw_shr (by omega), show (1 : W) = nw 1 from rfl, show (top - (top - 8 * (rg - k))) / 2 ^ 3 = rg - k by omega, nw_sub (by omega) (by omega)]
        refine wp_mk (rn_clo K ht tk) hA (e := .bvar (rg - k - 1)) (by show wp (Nm.l_sc_mk p.C 1 ((nw top - nw (top - 8 * (rg - k))) >>> (3 : Nat) - 1) 0 0) _ _ _; rw [ej]; exact mkBvar_wp K.hY K.hS hA.dec.inv (K.hφ.same hA.dec.ffi) (by omega)) ?_
        rintro _ s2 ⟨g2, b, rfl, hb', h2', u2⟩
        have l1 := hM.lo
        have hV2 := fun T V B hY => (hV T V B hY).stp hA.r.bs.top (by omega) (by omega) h2'.r
        obtain ⟨h2', hM2⟩ := nxt K ht tk hM h2'
        refine wp_pure ?_
        delta run_5
        have b32 := h2'.inv.rows.lt32 hb'
        have ew : nw b ||| (nw top - 143881404416) >>> (3 : Nat) <<< (32 : Nat) = clo b top 0 := by
          rw [show (143881404416 : W) = nw 143881404416 from rfl, nw_sub (by omega) (by omega), nw_shr (by omega), pair_or b32 (by omega)]; exact congrArg nw (by omega)
        refine wp_pure ?_
        show wp (run_6 p.C ((nw b ||| (nw top - 143881404416) >>> (3 : Nat) <<< (32 : Nat)) :: _)) _ _ _
        rw [ew]
        refine wr (z := 0) h2' hM2 hV2 (.inr ⟨b, top, 0, n, v, NM.Inst.id, .bvar (rg - k - 1), rfl, hb', hM2.fr, .inl ⟨rfl, rfl⟩, by rw [rng_bv (by omega)]; omega, fun _ => by rw [rng_bv (by omega)]; exact Nat.succ_ne_zero _, ?_⟩)
        rw [inl_id, ins_bvar (Nat.zero_le _) (by omega), Nat.sub_zero]
    · show (nw top - nw rg <<< (3 : Nat) : W) :: _ = _
      rw [nw_shl (by omega), nw_sub (by omega) (by omega), hb]; rfl
  · have q : nw top = nw d.hi := Classical.byContradiction fun c => q c
    rw [nw_iff (by omega) (by omega)] at q
    subst q
    exact hK s g d n _ hA ⟨lo, ⟨hi.1, by omega⟩, hM.dx, hM.fr, lv' hM.lv, rn, hM.sh, hM.ar, hM.rd, hM.ls⟩ (by omega) hV (Nat.le_refl _)

/-- **No room**: the state as a term, and again from there. -/
theorem reset_wp {s : St σ} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s' g' r Z, At p (Rn m0 g0 (t + 65536) ⟨fun _ => none, t + 16384, t + 16384⟩ s'.mem g') φ N s' g' → Mst p E t ⟨fun _ => none, t + 16384, t + 16384⟩ 0 r (t + 16384) (t + 16384) 0 (fun _ => default) NM.Inst.id Z [] s'.mem g' → wp (k (nw r)) Q X s') :
    wp (PM.call (Nm.l_sc_rb p.C (nw x) (nw top) (nw sp) (nw (t + 16384)) lw) k PM.throw) Q X s := by
  obtain ⟨l, L1, L2⟩ := hM.lv.lvc
  have sh := hM.sh
  refine cA hA (by rw [← sh.1]; exact sc_rb_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) hA.dec hM.dx hM.fr L1 hM.rn L2 (by omega) hM.ar) fun s' g' r h1 u1 hr => ?_
  exact hk s' g' r _ ⟨h1.inv, h1.r.fresh ht, h1.ffi, h1.clk⟩ (Mst.fresh tk hr (hM.all hA.r.env) hM.rd hM.ls)

include ih hE
/-- **A binder.** -/
theorem case_bind {s : St σ} {tg : Nat} {e dl want : W} {Q : SR → St σ → Prop} (htg : tg = 5 ∨ tg = 7) (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) (hr : ld8 p.C s.mem (nw x <<< (4 : Nat) + 12) = some (nw tg))
    (hQ : ∀ vs s', Run p φ N m0 g0 t E e want vs s' → Q (.cont (nw tg :: vs)) s') :
    wp (run_16 p.C [nw tg, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  have hC := K.hY.dm
  have tgY : (tg = 7 → ∃ T V B, Y = .letE T V B) ∧ ∀ T V B, Y = .letE T V B → tg = 7 := by
    obtain ⟨t', _, _, _, rr, t1, -, -, -, r1, -⟩ := hA.inv.dec hC hM.dx
    obtain rfl : tg = t' := (nw_iff (by omega) (by omega)).1 (Option.some.inj (hr.symm.trans r1))
    exact ⟨fun q => by subst q; cases rr; exact ⟨_, _, _, rfl⟩, fun T V B q => by subst q; cases rr; rfl⟩
  clear hr
  delta run_16
  refine wp_seqS (cTick K (rn_clo K ht tk) hA fun _ s1 h1 => wp_pure ?_)
  obtain ⟨h1, hM⟩ := nxt K ht tk hM h1
  clear hA
  -- with the value of a `let`
  have rest : ∀ {s2 : St σ} {g2 : Gs} {en : W}, At p (Rn m0 g0 (t + 65536) d s2.mem g2) φ N s2 g2 → Mst p E t d lw x top sp n v I Y as s2.mem g2 → (∀ T V B, Y = .letE T V B → Ent s2.mem g2.D g2.A d en (inl I v n V 0)) →
      wp (run_14 p.C [en, nw tg, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (popQ List.tail Q) X s2 := by
    intro s2 g2 en hA hM hV
    obtain ⟨w, w1, w2⟩ := hA.inv.hw hC hM.dx
    have hr := w2.r
    have hi := hM.hi
    have rn := hM.rn
    have f2 := hM.fr.hi
    have dh := hA.r.dh
    have sh := hM.sh
    have er : (nw d.hi + nw (NM.rng Y) <<< (3 : Nat) : W) = nw (d.hi + 8 * NM.rng Y) := by rw [nw_shl (by omega), nw_add]
    delta run_14
    refine wp_ev w1 ?_
    rw [hr]
    generalize hL : ([en, nw tg, lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] : List W) = L
    refine wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_)) <;> subst hL
    · fds K.ctx
      refine wp_seqS (reset_wp K ht tk hA hM fun s3 g3 r Z h3 hM3 => wp_pure ?_)
      delta run_4
      obtain ⟨w', w1', w2'⟩ := h3.inv.hw hC hM3.dx
      refine wp_ev w1' (wp_ite (fun _ => wp_throw (K.hY.ex _ _ _ h3.inv (K.hφ.same h3.ffi))) fun _ => wp_pure (hQ _ _ ⟨g3, ⟨fun _ => none, t + 16384, t + 16384⟩, 0, r, t + 16384, t + 16384, dl, 0, fun _ => default, NM.Inst.id, Z, [], rfl, h3, hM3⟩))
    · have q : ¬ nw (t + 61440) ≤ nw d.hi + nw (NM.rng Y) <<< (3 : Nat) := q
      rw [er, nw_le (by omega) (by omega)] at q
      refine copy_wp K ht tk hA hM (by omega) hV fun s3 g3 d3 n3 ot h3 hP hb hV3 hn => ?_
      have dh := h3.r.dh
      have f3 := hP.fr.lo
      have hi := hP.hi
      have sh := hP.sh
      delta run_12
      refine wp_seqS (wp_ite (fun q => ?_) fun _ => ?_)
      · obtain ⟨T, V, B, rfl⟩ := tgY.1 ((tgt (by omega) (by decide)).1 q)
        have rY : NM.rng (.letE T V B) = max (max (NM.rng T) (NM.rng V)) (NM.rng B - 1 + NM.rng B / 65535) := rfl
        have rY' := hP.rn
        have lvs := leaves_mkAppN_inv hP.ls
        have ev : inl I v n3 (.letE T V B) 0 = .letE (inl I v n3 T 0) (inl I v n3 V 0) (inl I v n3 B 1) := rfl
        have hv : ∀ j, j < n3 → NM.rng (v j) = 0 := fun j hj => (h3.r.env _ _ (hP.fr.at_ j hj)).2.2.2.1
        have eV : inl I v n V 0 = inl I v n3 V 0 := (ins_congr hn (fun _ _ => rfl) (by rw [bd_lf]; exact bounded_of_rng (by omega) (by omega))).symm
        have hw := hV3 T V B rfl
        rw [eV] at hw
        refine bindv_wp K ht tk (B := B) h3 hP hb hw (Nat.le_zero.1 (rng_ins hv (by rw [rng_lf]; omega) (by rw [rng_lf]; omega)).2) (by omega) hP.sh hP.ar (by rw [ev]; exact rd_mkAppN .zeta as) (leaves_mkAppN (fun l q => ?_) lvs.2) fun s4 d4 h4 hP4 hh => ?_
        · refine lvs.1 l ?_
          rw [ev, Expr.fvarLeaves]
          rcases inst1_lf q with q | q
          · exact List.mem_append.2 (.inr q)
          · exact List.mem_append.2 (.inl (List.mem_append.2 (.inr q)))
        · obtain ⟨-, _, _, b', -, -, r3', -, -, d3', -, -, bx⟩ := h4.inv.rdLet hC hP.dx
          refine wp_ev r3' (wp_pure ?_)
          show wp (run_11 p.C [nw (NM.rng (.letE T V B)), en, nw tg, lw, nw b', nw (t + 61440), nw d3.hi + 8, ot, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) _ _ _
          rw [show (nw d3.hi + 8 : W) = nw d4.hi by rw [hh]; exact nw_add _ 8]
          exact bind_end K ht tk hQ h4 (hP4 b' d3' bx)
      · clear hV3 hV hM hA h1 rn w1 w2 hr er sh hi f3 dh f2
        refine wp_while (fun vs s' => ∃ g d x sp n v Y' as, vs = [nw (NM.rng Y), en, nw tg, lw, nw x, nw (t + 61440), nw d.hi, ot, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d s'.mem g) φ N s' g ∧ Pst p E t d lw x sp n v I Y' as g) ?_ ⟨g3, d3, x, sp, n3, v, Y, as, rfl, h3, hP⟩
        rintro _ s4 ⟨g4, d4, x4, sp4, n4, v4, Y4, as4, rfl, h4, hP⟩
        obtain ⟨t4, _, _, _, rr, t1, -, -, -, r1, -⟩ := h4.inv.dec hC hP.dx
        refine ⟨if nw t4 = 5 then 1 else 0, by show (ld8 _ _ _).bind _ = _; rw [show ([nw (NM.rng Y), en, nw tg, lw, nw x4, nw (t + 61440), nw d4.hi, ot, nw sp4, nw (t + 16384), nw t, nw t, e, dl, want] : List W).getD 4 0 = nw x4 from rfl, r1]; rfl, fun _ => bind_end K ht tk hQ h4 hP, fun q => ?_⟩
        have q : nw t4 = 5 := Classical.byContradiction fun c => q (ite_eq_right c)
        obtain rfl := (tgt t1 (by decide)).1 q
        obtain ⟨T, B, rfl⟩ : ∃ T B, Y4 = .lam T B := by cases rr; exact ⟨_, _, rfl⟩
        clear rr r1 q
        have h4 := h4.dec.sf
        revert h4; generalize s4.dec = s5; intro h4
        have dh := h4.r.dh
        have f3 := hP.fr.lo
        have hi := hP.hi
        have sh := hP.sh
        delta run_9
        refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun _ => wp_pure (bind_end K ht tk hQ h4 hP))
        have q : ((if nw sp4 = nw (t + 16384) then (1 : W) else 0) ||| if nw (t + 61440) ≤ nw d4.hi then 1 else 0) = 0 := q
        obtain ⟨q1, q2⟩ := or01.1 q
        rw [nw_iff (by omega) (by omega)] at q1
        rw [nw_le (by omega) (by omega)] at q2
        obtain ⟨a, as', rfl⟩ : ∃ a as', as4 = a :: as' := by
          cases as4 with
          | nil => exact absurd sh.1 q1
          | cons a as' => exact ⟨a, as', rfl⟩
        obtain ⟨c1, c2, c3, c4, c5⟩ := h4.r.env _ _ (hP.ar 0 (Nat.succ_pos _))
        rw [show sp4 + 8 * 0 = sp4 from rfl] at c1 c2 c3 c5
        have rY : NM.rng (.lam T B) = max (NM.rng T) (NM.rng B - 1 + NM.rng B / 65535) := rfl
        have rY' := hP.rn
        have lvs := leaves_mkAppN_inv hP.ls
        have ev : inl I v4 n4 (.lam T B) 0 = .lam (inl I v4 n4 T 0) (inl I v4 n4 B 1) := rfl
        rw [List.length_cons] at sh
        delta run_8
        refine wp_ev (ld64_nw hC c1 (by omega) (by omega)) (bindv_wp K ht tk (B := B) h4 hP (by omega) c5 c4 (sp' := sp4 + 8) (as' := as') (by omega) (by omega) (fun j hj => ?_) (by rw [ev]; exact rd_mkAppN .beta as') (leaves_mkAppN (fun l q => ?_) fun b hb => lvs.2 b (List.mem_cons_of_mem _ hb)) fun s6 d6 h6 hP6 hh => ?_)
        · rw [show sp4 + 8 + 8 * j = sp4 + 8 * (j + 1) by omega]; exact hP.ar (j + 1) (Nat.succ_lt_succ hj)
        · rcases inst1_lf q with q | q
          · exact lvs.1 l (by rw [ev, Expr.fvarLeaves]; exact List.mem_append.2 (.inr q))
          · exact lvs.2 a List.mem_cons_self l q
        · obtain ⟨-, _, b', -, r2, -, d2, -, bx⟩ := h6.inv.rdLam hC hP.dx
          refine wp_ev r2 (wp_pure ⟨g4, d6, b', sp4 + 8, n4 + 1, _, B, as', ?_, h6, hP6 b' d2 bx⟩)
          show _ :: _ :: _ :: _ :: _ :: _ :: (nw d4.hi + 8) :: _ :: (nw sp4 + 8) :: _ = _
          rw [show (nw d4.hi + 8 : W) = nw d6.hi by rw [hh]; exact nw_add _ 8, show (nw sp4 + 8 : W) = nw (sp4 + 8) from nw_add _ 8]
  delta run_15
  refine wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure (rest h1 hM fun T V B h => absurd (congrArg nw (tgY.2 T V B h)) q)))
  obtain ⟨T, V, B, rfl⟩ := tgY.1 ((tgt (by omega) (by decide)).1 q)
  obtain ⟨-, _, b, _, -, r2, -, -, d2, -, -, bx, -⟩ := h1.inv.rdLet hC hM.dx
  obtain ⟨l, L1, L2⟩ := hM.lv.lvc
  have rY : NM.rng (.letE T V B) = max (max (NM.rng T) (NM.rng V)) (NM.rng B - 1 + NM.rng B / 65535) := rfl
  have rn := hM.rn
  fds K.ctx
  refine wp_ev r2 (wp_callN h1.clk (fun _ => sc_en_wp K.ctx K.hY K.hS ((Rn.clp (by omega) tk.2.2).clu (Rn.tp ⟨by omega, by omega, tk.2.2⟩)) K.hφ (fun _ _ h => h.env) h1.dec d2 hM.fr (by rcases L1 with h | ⟨h1, h2, h3⟩; exact .inl h; exact .inr ⟨h1, by omega, h3⟩) (by omega) L2) ?_)
  rintro en s2 - ⟨g2, h2, u2, e2⟩
  obtain ⟨h2, hM⟩ := nxt K ht tk hM h2
  exact wp_pure (rest h2 hM fun T' V' B' h => by cases h; exact e2)
end

end ConPanqueque.Lift.Sh
