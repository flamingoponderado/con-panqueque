import ConPanqueque.Lift.Trial.BkKv

/-!
# Trial: the standing state of the generator stage

**`Kx.GnB`**: the phase, the classes, the recorded constructors, and the names of the recursors, while the stage writes its own tables, the small map and the query telescope.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- What the stage writes among the cells. -/
def GzZ (q : W) : Prop := RsI q ∨ CsZ q ∨ TlC q

theorem GzZ.num {q : W} (h : GzZ q) : (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∨ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) ∨ (292057776496 ≤ q.toNat ∧ q.toNat < 292057776528) ∨ q.toNat = 292057776552 ∨
    (292057776656 ≤ q.toNat ∧ q.toNat < 292057776696) ∨ (293668388864 ≤ q.toNat ∧ q.toNat < 293936824320) := by
  rcases h with h | h | h
  · have := h.num; omega
  · unfold CsZ QsW at h; rcases h with rfl | rfl | rfl <;> decide
  · unfold TlC at h; rcases h with rfl | rfl <;> decide

theorem GzZ.sep {q : W} (h : GzZ q) : ¬ PhK q ∧ ¬ TbA q ∧ ¬ ClsZ q ∧ q ≠ 292057776472 ∧ q ≠ 68719478616 ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776480) := by
  have n := h.num
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => by omega⟩
  · unfold PhK TbC LpZ ElZ at k
    rcases k with (k | k | k | k | k) | (k | k | k | k) | (k | k | k) | k | k | k <;> (subst k; revert n; decide)
  · unfold TbA at k; omega
  · rcases k with k | k | k | k | k <;> (subst k; revert n; decide)
  · subst k; revert n; decide
  · subst k; revert n; decide

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F F' : Name → Nat → W} {cv tv : List Expr} {p p' : W} {cap cap' : Nat} {es es' : List QE} {s0 : Level}

/-- **The phase**, with the small map and the query telescope as they are now. -/
theorem Kx.Phs.reI {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ PhK q ∧ ¬ TbA q) (him : y.Im F') (h1 : ∀ n, F' n 1 = F n 1) (h8 : ∀ n, F' n 8 = posW ((qC es').pos n))
    (htl : y.Tl p' cap' es') : y.Phs pl B ns F' cv p' cap' es' := by
  have hnt := h.tab.ntl
  have lt : x.Lt k Z (fun _ => False) y := hl.lt fun q z => (hZ q z).2
  have hcv : ∀ i (h : i < cv.length), ∃ w, ld32 C s'.mem (rwT i + 8) = some w ∧ y.D w cv[i] := fun i hi => by
    have hi' : i < B.tys.length := h.cvl ▸ hi
    obtain ⟨w, w1, w2⟩ := h.cv i hi
    have n := row_num (T := 292058824704) (i := i) (o := 8) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
    exact ⟨w, (lt.hw _ (n.2.1 (by decide)) n.2.2 fun q => q.elim).trans w1, hl.den w2⟩
  exact h.moveG lt (fun q z => (hZ q z).1) (fun _ q => q.elim) h.cvl hcv him (fun n => (h1 n).trans (h.f1 n)) h8 htl

/-- **The standing state.** -/
structure Kx.GnB (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (F : Name → Nat → W) (cv : List Expr) (p : W) (cap : Nat) (es : List QE) (tv : List Expr) (s0 : Level) (b : Nat) (sl0 sl : List ClassSlot) (cls : List Nat) (Ms : List TargetMajor) (nb : Bool) (H : Nat → Prop) (st : NestState) (l : List NestKey) (t : Nat) : Prop where
  ph : x.Phs pl B ns F cv p cap es
  rs : x.RcS B.names tv Ms (motPos sl)
  cl : x.ClT G.env B.tys.length b tv sl0 sl cls Ms
  wk : x.Wks H st l t
  so : x.Lv (s.mem 292057776224) s0
  ne : s.mem 292057776352 = 0 ↔ nb = false
  rn : NmRc C s.mem G.nnm B
  ncl : cls.length = B.rcs.length

variable {b : Nat} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} {nb : Bool} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat}

/-- **It stays.** -/
theorem Kx.GnB.mv {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → GzZ q) (him : y.Im F') (h1 : ∀ n, F' n 1 = F n 1) (h8 : ∀ n, F' n 8 = posW ((qC es').pos n))
    (htl : y.Tl p' cap' es') : y.GnB pl B ns F' cv p' cap' es' tv s0 b sl0 sl cls Ms nb H st l t := by
  have hP := h.ph.reI hl (fun q z => ⟨(hZ q z).sep.1, (hZ q z).sep.2.1⟩) him h1 h8 htl
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) fun z => (hZ q z).sep.2.2.2.2.2 hq
  obtain ⟨a1, a2, ⟨pn, a3, a4⟩, a5, ⟨hi, n, a6⟩, a7, a8, a9, a10⟩ := h.rs
  refine ⟨hP, ⟨hP.s0, hP.im.mem hP.f1, ⟨pn, (c _ (by decide)).trans a3, hl.nm0 a4 (Nat.le_refl _)⟩, (c _ (by decide)).trans a5, ⟨hi, n, by rw [c _ (by decide)]; exact hl.msT (Nat.le_refl _) a6⟩, by rw [c _ (by decide)]; exact hl.ts a7 (Nat.le_refl _),
    by rw [c _ (by decide)]; exact ⟨a8.1, a8.2.1, Nat.le_trans a8.2.2 hl.top⟩, (c _ (by decide)).trans a9, a10⟩, h.cl.keep hl (fun q k z => (hZ q z).sep.2.2.1 k) fun z => (hZ _ z).sep.2.2.2.1 rfl, h.wk.move hl (Nat.le_refl _) fun q z => ?_, by rw [c _ (by decide)]; exact hl.lv h.so,
    by rw [c _ (by decide)]; exact h.ne, h.rn.le h.ph.tab hl fun q z => (hZ q z).sep.2.1, h.ncl⟩
  by_cases c1 : q = 292057776688
  · exact .inr (.inl c1)
  by_cases c2 : 293265735680 ≤ q.toNat
  · exact .inr (.inr c2)
  refine .inl fun k => ?_
  have := (hZ q z).num
  rcases k with k | k | k | k | k | k
  · exact c1 k
  · omega
  · subst k; revert this; decide
  · subst k; revert this; decide
  · omega
  · omega

/-- After steps that leave the map and the telescope alone. -/
theorem Kx.GnB.lz {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → GzZ q ∧ ¬ ImW q ∧ ¬ TlC q) : y.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t :=
  h.mv hl (fun q z => (hZ q z).1) (hl.im h.ph.im fun q z => (hZ q z).2.1) (fun _ => rfl) h.ph.f8 (h.ph.tl.move hl h.ph.tl.pl.2.2 fun q z => (hZ q z).2.2)

theorem Kx.GnB.no {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) {y : Kx V G g0 s'} (hl : x.Le x.top NoW y) : y.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t := h.lz hl fun _ q => q.elim

/-- **What the questions need**, at the level parameters of the recursor `r`. -/
theorem Kx.GnB.qb {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) {r : Nat} (hr : r < B.rcs.length) (hc : CLp C s.mem r) : ∃ lpp nlp Lp, NmA x Lp (B.rcD r).lps ∧ QB x (qC es) (qT es) p lpp nlp Lp := by
  have eR : B.rcD r = B.rcs[r] := BlE.rcD_eq hr
  obtain ⟨o, n, d1, d2, d3⟩ := (h.ph.tab.rc r hr).lp
  have hn := h.rn.lp r hr o d1
  rw [eR] at hn ⊢
  obtain ⟨Lp, l1, l2, -, l4⟩ := d3.lpb h.ph.tab.pll hn
  obtain ⟨c1, c2⟩ := hc o n d1 d2
  have sty : ∀ i, i < Lp.length → x.Sty (align8 (ad4 (292326211584 + o <<< (2 : Nat)) i)) := fun i hi => .inr (.inr (l4 i hi))
  exact ⟨_, _, Lp, l1, h.ph.tl.toQB h.ph.im h.ph.f8 h.ph.s0 ⟨c1, c2, l2, fun i hi => (sty i hi).kpa⟩ sty⟩

/-- The number of constructors. -/
theorem numCt (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : ((B.shc ns cv).withSort s0).numCtors = gpo B.gm B.cts.length B.tys.length := by
  have sn : ∀ (l : List MemberShape) (m : MemberShape), numCtorsOf (l ++ [m]) = numCtorsOf l + m.ctors.length := by
    intro l m
    induction l with
    | nil => show m.ctors.length + 0 = 0 + _; omega
    | cons a l ih => show a.ctors.length + numCtorsOf (l ++ [m]) = a.ctors.length + numCtorsOf l + _; omega
  have go : ∀ n, n ≤ B.tys.length → numCtorsOf ((List.range n).map fun i => B.mbr ns i (cvZ cv i)) = gpo B.gm B.cts.length n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have e : ((B.mbr ns n (cvZ cv n)).ctors).length = (gpu B.gm B.cts.length n).length := by rw [← BlE.grp_eq (B := B) (m := n) (by omega)]; exact List.length_map _
      rw [List.range_succ, List.map_append]
      refine (sn _ _).trans ?_
      rw [ih (by omega), e]; rfl
  exact go B.tys.length (Nat.le_refl _)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.GnB.mv
#print axioms ConPanqueque.Lift.Front.numCt
