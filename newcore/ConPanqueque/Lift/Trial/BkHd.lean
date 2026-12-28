import ConPanqueque.Lift.Trial.BkIr

/-!
# Trial: the names of the block are distinct

**`Kx.ctorNames`**, **`Kx.typeNames`**: the two loops at the head of `ind_check_block`.  **`BlE.allCtors`**: the constructors in the
order of the groups.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The groups, one after the other. -/
def allcN (f : Nat → Option Nat) (n m : Nat) : List Nat := (List.range m).flatMap (gpu f n)

theorem allcN_succ {f : Nat → Option Nat} {n m : Nat} : allcN f n (m + 1) = allcN f n m ++ gpu f n m := by
  unfold allcN; rw [List.range_succ, List.flatMap_append]; simp

theorem allcN_len {f : Nat → Option Nat} {n : Nat} : ∀ m, (allcN f n m).length = gpo f n m
  | 0 => rfl
  | m + 1 => by rw [allcN_succ, List.length_append, allcN_len m]; rfl

theorem allcN_at {f : Nat → Option Nat} {n i k : Nat} (hk : k < (gpu f n i).length) : ∀ {m : Nat}, i < m → (allcN f n m)[gpo f n i + k]? = some (gpu f n i)[k]
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    rw [allcN_succ]
    by_cases c : i = m
    · subst c
      rw [List.getElem?_append_right (by rw [allcN_len]; omega), allcN_len, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
    · have h : i < m := by omega
      rw [List.getElem?_append_left (by rw [allcN_len]; exact gpo_lt h hk)]
      exact allcN_at hk h

/-- The constructors' names in the order of the groups. -/
def BlE.cnm (B : BlE) : List Name := (allcN B.gm B.cts.length B.tys.length).map fun j => (B.ctv j).1.name

theorem BlE.allCtors (B : BlE) (ns : List Nat) : (B.shp ns).allCtors.map (·.1.name) = B.cnm := by
  unfold BlockShape.allCtors BlE.shp BlE.cnm allcN
  rw [List.flatMap_def, List.map_flatten, List.map_flatten, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp, List.map_map]
  rw [BlE.grp_eq (List.mem_range.1 hi)]; rfl

theorem BlE.shp_names (B : BlE) (ns : List Nat) : (B.shp ns).memberNames = B.names := by
  unfold BlockShape.memberNames BlE.shp BlE.names
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < B.tys.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  show (B.tys.getD i default).nm = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- **The names `l` are noted under the tag `t`**, and are distinct. -/
structure NdK (F0 F : Name → Nat → W) (t : Nat) (l : List Name) : Prop where
  no : ∀ n t', t' ≠ t → F n t' = F0 n t'
  at0 : ∀ n, F n t = 0 ↔ n ∉ l
  nd : l.Nodup

theorem NdK.nil {F0 : Name → Nat → W} {t : Nat} (h : ∀ n, F0 n t = 0) : NdK F0 F0 t [] := ⟨fun _ _ _ => rfl, fun n => ⟨fun _ q => (nomatch q), fun _ => h n⟩, List.nodup_nil⟩

theorem NdK.add {F0 F : Name → Nat → W} {t : Nat} {l : List Name} (h : NdK F0 F t l) {n : Name} (h0 : F n t = 0) : NdK F0 (imSet F n t 1) t (l ++ [n]) := by
  refine ⟨fun n' t' ht => ?_, fun n' => ?_, ?_⟩
  · unfold imSet; rw [ite_eq_right fun q => ht q.2]; exact h.no n' t' ht
  · unfold imSet
    by_cases c : n' = n
    · subst c; rw [ite_eq_left ⟨rfl, rfl⟩]
      exact ⟨fun q => absurd q (by decide), fun q => absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) q⟩
    · rw [ite_eq_right fun q => c q.1, h.at0]
      simp [c]
  · refine List.nodup_append.2 ⟨h.nd, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    exact fun e => (h.at0 n).1 h0 (e ▸ ha)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE}

/-- **One name**: it is new, and is noted. -/
theorem Kx.nameStep (x : Kx V G g0 s) {F0 F : Name → Nat → W} {t : Nat} {l : List Name} (him : x.Im F) (hF : NdK F0 F t l) (ht : t < 2 ^ 24) (h0 : 0 < t) {v : W} {n : Name} (hn : x.Nm v n) {vs : List W} {Q : SR → St σ → Prop}
    (hk : ∀ s2 (y : Kx V G g0 s2) F', x.Le x.top ImW y → y.Im F' → NdK F0 F' t (l ++ [n]) → Q (.norm (vs.set 0 (vs.getD 0 0 + 1))) s2) :
    wp (PM.popS List.tail ((Nm.l_ind_tget C v (nw t)).call (fun w => if w = 0 then PM.popS List.tail (((Nm.l_ind_tput C v (nw t) 1).call (fun _ => PM.pure (SR.norm (w :: v :: vs))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))
      else PM.throw (nm [69, 114, 114]) 18) PM.throw)) Q X s := by
  refine wp_popS (x.callR (x.dec.tget ((x.le_dec (k := 0) (Z := NoW)).im him noImW) ((x.le_dec (k := 0) (Z := NoW)).nm hn) ht h0) fun w s1 y y1 yt ym hw => wp_ite (fun w0 => ?_) fun _ => wp_throw (G.hE _ _))
  subst w0
  have yi := (y1 0 NoW).im him noImW
  refine wp_popS (wp_seqS (wp_call ((y.dec.tput ((y.le_dec (k := 0) (Z := NoW)).im yi noImW) ((y.le_dec (k := 0) (Z := NoW)).nm ((y1 0 NoW).nm hn)) ht h0 (v := 1) (by decide)).imp (fun _ s2 ⟨z, z1, z2, z3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)))
  exact hk s2 z _ (((y1 x.top ImW).trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans (z1 x.top) (Nat.le_refl _)) z3 (hF.add hw.symm)

set_option maxRecDepth 20000 in
/-- **The constructors' names.** -/
theorem Kx.ctorNames (x : Kx V G g0 s) (hT : x.Tab pl B) (hg : PolG C s.mem B.gm B.tys.length B.cts.length pl B.cts.length) (hbd : pl + B.cts.length ≤ 134217728) {F : Name → Nat → W} (him : x.Im F) (hF : ∀ n, F n 4 = 0) {L : List W} :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (292066164736 + y <<< (6 : Nat) + 0)) fun v =>
        PM.popS List.tail ((Nm.l_ind_tget C v 4).call (fun w => if w = 0 then PM.popS List.tail (((Nm.l_ind_tput C v 4 1).call (fun _ => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))
          else PM.throw (nm [69, 114, 114]) 18) PM.throw))
      (0 :: plP pl :: nw (gpo B.gm B.cts.length B.tys.length) :: L))
      (fun r s' => (∃ a, r = .norm (a :: plP pl :: nw (gpo B.gm B.cts.length B.tys.length) :: L)) ∧ ∃ (y : Kx V G g0 s') (F' : Name → Nat → W), x.Le x.top ImW y ∧ y.Im F' ∧ NdK F F' 4 B.cnm) X s := by
  have hnc := hT.ncl
  have hgn : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  have hln : B.cnm.length = gpo B.gm B.cts.length B.tys.length := by unfold BlE.cnm; rw [List.length_map, allcN_len]
  refine wp_count (a := 0) (b := 2) (n := gpo B.gm B.cts.length B.tys.length) (by omega) (fun a vs s2 => a ≤ gpo B.gm B.cts.length B.tys.length ∧ ∃ (y : Kx V G g0 s2) (F' : Name → Nat → W), vs = nw a :: plP pl :: nw (gpo B.gm B.cts.length B.tys.length) :: L ∧ x.Le x.top ImW y ∧ y.Im F' ∧ NdK F F' 4 (B.cnm.take a))
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, F, rfl, .refl _, him, .nil hF⟩
  · rintro a vs s2 ha ⟨-, y, F', rfl, y1, y2, y3⟩
    obtain ⟨i, hi, k, hk, ea⟩ := gpo_split ha
    have hj : (gpu B.gm B.cts.length i)[k] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hk)).1
    have hr := hg i hi k hk
    have hat : B.cnm[a]? = some (B.ctv (gpu B.gm B.cts.length i)[k]).1.name := by
      unfold BlE.cnm; rw [List.getElem?_map, ea, allcN_at hk hi]; rfl
    generalize (gpu B.gm B.cts.length i)[k] = j at hr hj hat
    have lt : x.Lt x.top ImW (fun _ => False) y := y1.lt fun q h => h.ntb.1
    obtain ⟨w, w1, w2, -⟩ := (lt.tab hT (fun q h => h.ntb.2) fun _ q => q.elim).ct j hj |>.nm
    have ect : (B.ctv j).1.name = B.cts[j].nm := by
      show (B.cts.getD j default).nm = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    show wp (PM.ev (fun s => ld32 C s.mem (plP pl + nw a <<< (2 : Nat))) _) _ _ _
    rw [pl_add (by omega), ea, ← Nat.add_assoc]
    have hpn := pl_at (o := pl + gpo B.gm B.cts.length i + k) (by omega)
    refine wp_ev (((lt.hw _ (by omega) (by unfold TbA; omega) id).trans hr : ld32 C s2.mem _ = _)) (wp_ev w1 ?_)
    refine y.dec.nameStep (t := 4) ((y.le_dec (k := 0) (Z := NoW)).im y2 noImW) y3 (by decide) (by decide) ((y.le_dec (k := 0) (Z := NoW)).nm w2) fun s3 z F'' z1 z2 z3 => ?_
    refine ⟨by omega, z, F'', ?_, y1.trans ((y.le_dec (k := y.top)).trans z1 (Nat.le_refl _)) y1.top, z2, ?_⟩
    · show (nw (gpo B.gm B.cts.length i + k) + 1) :: _ = _; rw [nw_succ]
    · rw [List.take_add_one, ← ea, hat, ect]; exact z3
  · rintro vs s2 ⟨-, y, F', rfl, y1, y2, y3⟩
    refine ⟨⟨_, rfl⟩, y, F', y1, y2, ?_⟩
    rw [List.take_of_length_le (by omega)] at y3; exact y3

set_option maxRecDepth 20000 in
/-- **The members' names.** -/
theorem Kx.typeNames (x : Kx V G g0 s) (hT : x.Tab pl B) {F : Name → Nat → W} (him : x.Im F) (hF : ∀ n, F n 5 = 0) {b c : W} {L : List W} :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (292058824704 + x.getD 0 0 <<< (6 : Nat) + 0)) fun v =>
        PM.popS List.tail ((Nm.l_ind_tget C v 5).call (fun w => if w = 0 then PM.popS List.tail (((Nm.l_ind_tput C v 5 1).call (fun _ => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))
          else PM.throw (nm [69, 114, 114]) 18) PM.throw))
      (0 :: b :: c :: nw B.tys.length :: L))
      (fun r s' => (∃ a, r = .norm (a :: b :: c :: nw B.tys.length :: L)) ∧ ∃ (y : Kx V G g0 s') (F' : Name → Nat → W), x.Le x.top ImW y ∧ y.Im F' ∧ NdK F F' 5 B.names) X s := by
  have hnt := hT.ntl
  have hln : B.names.length = B.tys.length := List.length_map _
  refine wp_count (a := 0) (b := 3) (n := B.tys.length) (by omega) (fun a vs s2 => a ≤ B.tys.length ∧ ∃ (y : Kx V G g0 s2) (F' : Name → Nat → W), vs = nw a :: b :: c :: nw B.tys.length :: L ∧ x.Le x.top ImW y ∧ y.Im F' ∧ NdK F F' 5 (B.names.take a))
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, F, rfl, .refl _, him, .nil hF⟩
  · rintro a vs s2 ha ⟨-, y, F', rfl, y1, y2, y3⟩
    have lt : x.Lt x.top ImW (fun _ => False) y := y1.lt fun q h => h.ntb.1
    obtain ⟨w, w1, w2, -⟩ := (lt.tab hT (fun q h => h.ntb.2) fun _ q => q.elim).ty a ha |>.nm
    refine wp_ev w1 ?_
    refine y.dec.nameStep (t := 5) ((y.le_dec (k := 0) (Z := NoW)).im y2 noImW) y3 (by decide) (by decide) ((y.le_dec (k := 0) (Z := NoW)).nm w2) fun s3 z F'' z1 z2 z3 => ?_
    refine ⟨ha, z, F'', ?_, y1.trans ((y.le_dec (k := y.top)).trans z1 (Nat.le_refl _)) y1.top, z2, ?_⟩
    · show (nw a + 1) :: _ = _; rw [nw_succ]
    · have hat : B.names[a]? = some B.tys[a].nm := by unfold BlE.names; rw [List.getElem?_map, List.getElem?_eq_getElem ha]; rfl
      rw [List.take_add_one, hat]; exact z3
  · rintro vs s2 ⟨-, y, F', rfl, y1, y2, y3⟩
    refine ⟨⟨_, rfl⟩, y, F', y1, y2, ?_⟩
    rw [List.take_of_length_le (by omega)] at y3; exact y3
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ctorNames
#print axioms ConPanqueque.Lift.Front.Kx.typeNames
#print axioms ConPanqueque.Lift.Front.BlE.allCtors
