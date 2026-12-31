import ConPanqueque.Lift.Trial.BkHv

/-!
# Trial: the classes, one by one

**`Kx.keysGd`**: the keys mention the block's parameters only.  **`Kx.clsRun`**: every motive's key becomes a row.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The keys of the first slots. -/
theorem keys_take {sl : List ClassSlot} {i : Nat} (hi : i < sl.length) : ClassRead.classes ⟨sl.take (i + 1), []⟩ = ClassRead.classes ⟨sl.take i, []⟩ ++ (match sl[i] with | .motive k => [k] | _ => []) ∧
    motPos (sl.take (i + 1)) = motPos (sl.take i) ++ if isMot sl[i] then [i] else [] := by
  have e : sl.take (i + 1) = sl.take i ++ [sl[i]] := by rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  rw [e, classes_snoc, motPos_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  exact ⟨rfl, rfl⟩

/-- How many classes stand for member `t`. -/
def mbCnt (Ms : List TargetMajor) (t : Nat) : Nat := (Ms.filter (·.member == some t)).length

theorem mbCnt_snoc (Ms : List TargetMajor) (M : TargetMajor) (t : Nat) : mbCnt (Ms ++ [M]) t = mbCnt Ms t + if M.member = some t then 1 else 0 := by
  unfold mbCnt
  rw [List.filter_append, List.length_append]
  by_cases h : M.member = some t
  · rw [ite_eq_left h, List.filter_cons_of_pos (by simp [h])]; rfl
  · rw [ite_eq_right h, List.filter_cons_of_neg (by simpa using h)]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- A slot's words, read later. -/
theorem Kx.SlT.wd {r : Kx V G g0 s} {lo : Nat} {q : W} {sl : List ClassSlot} (hT : r.SlT lo q sl) {y : Kx V G g0 s'} (ry : r.Le r.top ClcZ y) {i : Nat} (hi : i < sl.length) :
    (∀ o : W, o.toNat < 32 → o.toNat % 4 = 0 → ld32 C s'.mem (soA q i + o) = ld32 C s.mem (soA q i + o)) ∧ (s'.mem (soA q i + 16) = s.mem (soA q i + 16) ∧ ld64 C s'.mem (soA q i + 16) = some (s.mem (soA q i + 16))) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hT
  have ht := r.th
  have e := soA_nat (p := q) (i := i) (by omega) (by omega)
  have eo : ∀ o : W, o.toNat < 32 → (soA q i + o).toNat = q.toNat + 32 * i + o.toNat := fun o ho => by rw [BitVec.toNat_add]; omega
  have e16 : (soA q i + 16).toNat = q.toNat + 32 * i + 16 := eo 16 (by decide)
  have k : s'.mem (soA q i + 16) = s.mem (soA q i + 16) := ry.ar _ (by unfold Arn; omega) (by omega)
  refine ⟨fun o h o4 => ry.hw (Nat.le_refl _) (by have := eo o h; omega) (by have := eo o h; omega) (by have := eo o h; omega), k, ?_⟩
  rw [← k]
  exact ld64_dom (G.hA _ (by omega) (by omega) (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The keys' parameters.** -/
theorem Kx.keysGd {r : Kx V G g0 s} {lo : Nat} {q : W} {sl : List ClassSlot} (hq : s.mem 292057776448 = q) (hT : r.SlT lo q sl) {x : Kx V G g0 s'} (rx : r.Le r.top ClcZ x) {np : Nat} (hnp : np < 2 ^ 32) {a1 a3 a4 a5 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2), x.Le x.top NoW y → (∀ k ∈ ClassRead.classes ⟨sl, []⟩, ∀ a ∈ k.ds, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ np) → Q (.norm [nw sl.length, a1, nw sl.length, a3, a4, a5, nw np]) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun s => ld64 C s.mem 292057776448) fun v => PM.ev (fun s => ld32 C s.mem (v + x.getD 0 0 <<< (5 : Nat) + 0)) fun v => (if v = 0 then PM.ev (fun s => ld64 C s.mem 292057776448) fun y => PM.ev (fun s => ld64 C s.mem (y + x.getD 0 0 <<< (5 : Nat) + 16)) fun v => PM.ev (fun s => ld64 C s.mem 292057776448) fun v_4 => PM.ev (fun s => ld32 C s.mem (v_4 + x.getD 0 0 <<< (5 : Nat) + 24)) fun v_5 => PM.popS (fun vs => vs.tail.tail.tail) (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 98, 118, 98]) [v]).call (fun w => if w = 0 then PM.popS List.tail (((Fd C Nm.prog (nm [120, 111, 95, 102, 118, 103, 101]) [v, x.getD 9 0]).call (fun w => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) else PM.throw (nm [69, 114, 114]) 18) PM.throw)) (0 :: v_5 :: v :: x)) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) [0, a1, nw sl.length, a3, a4, a5, nw np]) Q X s' := by
  have hb := hT.2.1; have hc := hT.2.2.1; have hd := hT.2.2.2.1; have ht := r.th
  have hsl : sl.length < 2 ^ 28 := by omega
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := 2) (n := sl.length) (by omega) (fun i vs s5 => i ≤ sl.length ∧ vs = [nw i, a1, nw sl.length, a3, a4, a5, nw np] ∧ (∃ y : Kx V G g0 s5, x.Le x.top NoW y) ∧ ∀ k ∈ ClassRead.classes ⟨sl.take i, []⟩, ∀ a ∈ k.ds, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ np)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, .refl _⟩, fun _ h => (nomatch h)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, ⟨y, y1⟩, y2⟩
    rw [List.take_length] at y2
    exact hQ _ y y1 y2
  rintro i vs s5 hi ⟨-, rfl, ⟨y, y1⟩, y2⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  have rd := rx.trans xd.no rx.top
  have c448 : ld64 C s5.dec.mem 292057776448 = some q := (ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some ((rd.ps _ (by unfold Pst; decide) fun z => by unfold ClcZ QsW at z; revert z; decide).trans hq))
  obtain ⟨r1, r2, r3⟩ := hT.wd rd hi
  have hs := hT.2.2.2.2 i hi
  obtain ⟨k1, -⟩ := keys_take hi
  refine wp_ev c448 ?_
  generalize sl[i] = o at hs k1
  cases o with
  | minor j K ihs =>
    obtain ⟨h0, -⟩ := hs
    refine wp_ev (a := 1) ((r1 0 (by decide) (by decide)).trans h0) (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    refine wp_pure ⟨hi, by rw [← e1]; rfl, ⟨y.dec, xd⟩, ?_⟩
    rw [k1, List.append_nil]; exact y2
  | motive K =>
    obtain ⟨h0, -, -, -, ⟨d, h16, hd1, hd2⟩, h24, hl⟩ := hs
    refine wp_ev (a := 0) ((r1 0 (by decide) (by decide)).trans h0) (wp_seqS (wp_ite (fun _ => ?_) fun c => absurd rfl c))
    rw [h16] at r3
    refine wp_ev c448 (wp_ev r3 (wp_ev c448 (wp_ev ((r1 24 (by decide) (by decide)).trans h24) (wp_popS ?_))))
    refine y.dec.guardL (l := [nw K.ds.length, d, nw i, a1, nw sl.length, a3, a4, a5, nw np]) 0 1 8 (rd.ts hd1 (Nat.le_refl _)) hl hnp rfl rfl rfl fun s6 z z1 z2 => ?_
    dsimp only [popQ, seqQ, List.tail]
    refine wp_pure ⟨hi, by rw [← e1]; rfl, ⟨z, xd.trans z1 xd.top⟩, ?_⟩
    rw [k1]
    intro k hk
    rcases List.mem_append.1 hk with h | h
    · exact y2 k h
    · obtain rfl := List.mem_singleton.1 h; exact z2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The rows.** -/
theorem Kx.clsRun {r : Kx V G g0 s} (h : r.Pvs pl B ns F cv tv p cap es b s0) (Y : Gy G) {f : Name → Option ConstantInfo} (hf : FndX G.env f) {lo0 : Nat} {q : W} {sl : List ClassSlot} (hq : s.mem 292057776448 = q) (hT : r.SlT lo0 q sl) (hG : ∀ k ∈ ClassRead.classes ⟨sl, []⟩, ∀ a ∈ k.ds, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ B.np)
    {x : Kx V G g0 s'} (rx : r.Le r.top ClcZ x) {ms sn : W} (m8 : ms.toNat % 8 = 0) (hms : r.top ≤ ms.toNat) {n : Nat} (hn : (motPos sl).length ≤ n) (hmn : ms.toNat + 128 * n ≤ sn.toNat) (hs8 : sn.toNat % 8 = 0) {hi : Nat} (hh8 : hi % 8 = 0) (hhi : hi ≤ x.top) (hsn : sn.toNat + 4 * (B.tys.length + 1) ≤ hi)
    {g : Nat → W} (hw : x.Wa sn (B.tys.length + 1) g) (hg : ∀ t, t < B.tys.length → g t = 0) {ncw okw : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2) Ms g', x.Le ms.toNat QsW y → y.MsT ms hi n Ms (motPos sl) → y.Wa sn (B.tys.length + 1) g' → (∀ t, t < B.tys.length → g' t = nw (mbCnt Ms t) ∧ mbCnt Ms t < 2 ^ 32) → Ms.length = (motPos sl).length → (∀ M ∈ Ms, MjOk G.env B.np B.tys.length M) →
      (∀ m, y.P m → x.P m ∧ ∀ c (h : c < (ClassRead.classes ⟨sl, []⟩).length) (h' : c < Ms.length), MjK G.env m.M B ns cv tv es s0 f (ClassRead.classes ⟨sl, []⟩)[c] Ms[c]) → Q (.norm [nw sl.length, sn, ms, nw sl.length, ncw, okw, nw B.tys.length, nw B.np]) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s => ld64 C s.mem 292057776448) fun v => PM.ev (fun s => ld32 C s.mem (v + x.getD 0 0 <<< (5 : Nat) + 0)) fun v => (if v = 0 then PM.ev (fun s => ld64 C s.mem 292057776448) fun y => PM.ev (fun s => ld32 C s.mem (y + x.getD 0 0 <<< (5 : Nat) + 12)) fun v => PM.ev (fun s => ld64 C s.mem 292057776448) fun v_4 => PM.ev (fun s => ld32 C s.mem (v_4 + x.getD 0 0 <<< (5 : Nat) + 4)) fun v_5 => PM.ev (fun s => ld64 C s.mem 292057776448) fun v_6 => PM.ev (fun s => ld32 C s.mem (v_6 + x.getD 0 0 <<< (5 : Nat) + 8)) fun v_7 => PM.ev (fun s => ld64 C s.mem 292057776448) fun v_8 => PM.ev (fun s => ld64 C s.mem (v_8 + x.getD 0 0 <<< (5 : Nat) + 16)) fun v_9 => PM.ev (fun s => ld64 C s.mem 292057776448) fun v_10 => PM.ev (fun s => ld32 C s.mem (v_10 + x.getD 0 0 <<< (5 : Nat) + 24)) fun v_11 => PM.popS (fun vs => vs.tail.tail.tail.tail.tail.tail) ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < 128 then 1 else 0)) (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 5 0 + x.getD 0 0) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 8))))) (0 :: v_11 :: v_9 :: v_7 :: v_5 :: (x.getD 2 0 + v <<< (7 : Nat)) :: v :: x))).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 4 0) (x.getD 3 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 4 0 + 4) (x.getD 2 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 4 0 + 60) (x.getD 6 0)) ((Nm.l_ind_member C (x.getD 3 0)).call (fun w => if w = 0 then PM.ev (fun s => ld64 C s.mem 68719483624) fun v => if x.getD 3 0 = v then PM.throw (nm [69, 114, 114]) 18 else PM.popS List.tail ((Nm.l_nest_container C (x.getD 3 0)).call (fun w_2 => if w_2 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.ev (fun x => ld64 C x.mem 68719478584) fun v_12 => if x.getD 0 0 < v then PM.throw (nm [69, 114, 114]) 18 else PM.popS (fun vs => vs.tail.tail.tail) ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 5 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 98, 118, 98]) [v]).call (fun w => if w = 0 then PM.popS List.tail (((Fd C Nm.prog (nm [120, 111, 95, 102, 118, 103, 101]) [v, x.getD 18 0]).call (fun w => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) else PM.throw (nm [69, 114, 114]) 18) PM.throw)) (0 :: v_12 :: v :: w_2 :: w :: x.set 0 v))).seqS fun x => (PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 1 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 1 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem 292057776272) fun y_1 => (Fd C Nm.prog (nm [120, 111, 95, 110, 101, 115, 116, 95, 111, 99, 99]) [y, y_1, x.getD 18 0, 0, 0]).call (fun w => PM.popS List.tail ((if w = 0 then PM.pure (SR.norm (w :: x)) else PM.pure (SR.norm (w :: x.set 0 1))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw) (0 :: 0 :: x)).seqS fun x => if x.getD 0 0 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm x))).seqS fun x => (Fd C Nm.prog (nm [105, 110, 100, 95, 111, 117, 116, 115, 105, 100, 101, 95, 105, 110, 115, 116]) [x.getD 7 0, x.getD 6 0, x.getD 5 0, x.getD 4 0]).call (fun w => PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.ev (fun s => ld64 C s.mem 292057776224) fun v_13 => PM.popS (fun vs => vs.tail.tail) (((Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [w, v_13]).call (fun w_3 => if w_3 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (v :: w :: x))) PM.throw).seqS fun x => (Nm.l_xalloc C ((x.getD 2 0 + 1) <<< (4 : Nat))).call (fun w => PM.popS List.tail (((Nm.l_nest_ctor_descs C (x.getD 9 0) w).call (fun _x_1 => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => ((Nm.l_nest_descs_lv C (x.getD 0 0) (x.getD 3 0) (x.getD 9 0)).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 8) (x.getD 8 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 16) (x.getD 7 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 20) (x.getD 4 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 24) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 28) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 32) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 40) (x.getD 3 0)) ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 8 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 9 0 + x.getD 0 0 <<< (2 : Nat))) fun v => ((Fd C Nm.prog (nm [105, 120, 101, 95, 99, 104, 101, 99, 107]) [v]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: x))).seqS fun x => (Fd C Nm.prog (nm [105, 110, 100, 95, 102, 97, 109, 105, 108, 121, 95, 107, 101, 121, 95, 99, 104, 101, 99, 107]) [x.getD 10 0, x.getD 9 0, x.getD 8 0, x.getD 7 0]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw))))))))) PM.throw)) PM.throw)) PM.throw) else PM.ev (fun s => ld64 C s.mem 292057776184) fun v => if x.getD 2 0 ≠ v then PM.throw (nm [69, 114, 114]) 18 else if x.getD 0 0 ≠ x.getD 13 0 then PM.throw (nm [69, 114, 114]) 18 else PM.ev (fun x => ld64 C x.mem 292057776280) fun v => PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 16 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun v_12 => if v ≠ v_12 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: v :: w :: x)).seqS fun x => PM.ev (fun s => ld32 C s.mem (292058824704 + (x.getD 2 0 - 1) <<< (6 : Nat) + 56)) fun y => PM.ev (fun x_1 => ld32 C x_1.mem (292058824704 + (x.getD 2 0 - 1) <<< (6 : Nat) + 60)) fun v => PM.popS (fun vs => vs.tail.tail) ((Nm.l_xalloc C ((v + 1) <<< (4 : Nat))).call (fun w => PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 0)) fun v_12 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat)) v_12) (PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 4)) fun v_13 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 4) v_13) (PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 8)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 8) v) (PM.ev (fun x => ld64 C x.mem 292057776176) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 12) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))))) (0 :: w :: v :: (292326211584 + y <<< (2 : Nat)) :: x)).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 8) (x.getD 5 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 16) (x.getD 20 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 20) (x.getD 20 0)) (PM.ev (fun x_1 => ld32 C x_1.mem (292058824704 + (x.getD 6 0 - 1) <<< (6 : Nat) + 12)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 24) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 28) (x.getD 6 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 32) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 40) (x.getD 2 0)) (PM.ev (fun s => ld32 C s.mem (x.getD 14 0 + (x.getD 6 0 - 1) <<< (2 : Nat))) fun y => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 14 0 + (x.getD 6 0 - 1) <<< (2 : Nat)) (y + 1)) (PM.pure (SR.norm x))))))))))) PM.throw))) PM.throw)))) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) [0, sn, ms, nw sl.length, ncw, okw, nw B.tys.length, nw B.np]) Q X s' := by
  have hb := hT.2.1; have hc := hT.2.2.1; have hd := hT.2.2.2.1; have ht := r.th; have hxt := x.th
  have hnt := h.ph.ph.tab.ntl
  have hsl : sl.length < 2 ^ 28 := by omega
  have hmp : ∀ i, (motPos (sl.take i)).length ≤ (motPos sl).length := fun i => by
    rw [← classes_len, ← classes_len]
    unfold ClassRead.classes
    exact ((List.take_sublist i sl).filterMap _).length_le
  have hmn2 : n < 2 ^ 28 := by omega
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := 3) (n := sl.length) (by omega) (fun i vs s5 => i ≤ sl.length ∧ vs = [nw i, sn, ms, nw sl.length, ncw, okw, nw B.tys.length, nw B.np] ∧ ∃ (y : Kx V G g0 s5) (Ms : List TargetMajor) (g' : Nat → W), x.Le ms.toNat QsW y ∧
      y.MsT ms hi n Ms (motPos (sl.take i)) ∧ y.Wa sn (B.tys.length + 1) g' ∧ (∀ t, t < B.tys.length → g' t = nw (mbCnt Ms t)) ∧ (∀ M ∈ Ms, MjOk G.env B.np B.tys.length M) ∧
      ∀ m, y.P m → x.P m ∧ ∀ c (h : c < (ClassRead.classes ⟨sl.take i, []⟩).length) (h' : c < Ms.length), MjK G.env m.M B ns cv tv es s0 f (ClassRead.classes ⟨sl.take i, []⟩)[c] Ms[c])
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, [], g, .refl _, ⟨m8, by omega, ⟨by omega, hhi⟩, Nat.zero_le _, rfl, fun c h => absurd h (Nat.not_lt_zero _)⟩, hw, hg, fun _ h => (nomatch h), fun m hm => ⟨hm, fun c h => absurd h (Nat.not_lt_zero _)⟩⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, Ms, g', y1, y2, y3, y4, yk, y5⟩
    simp only [List.take_length] at y2 y5
    have hl := y2.2.2.2.2.1
    have hc1 : ∀ t, mbCnt Ms t ≤ Ms.length := fun t => List.length_filter_le _ _
    exact hQ _ y Ms g' y1 y2 y3 (fun t ht => ⟨y4 t ht, by have := hc1 t; have := y2.2.2.2.1; omega⟩) hl.symm yk y5
  rintro i vs s5 hi' ⟨-, rfl, y, Ms, g', y0, y2, y3, y4, yk, y5⟩
  have y1 : r.Le r.top ClcZ y := rx.trans (y0.mono (Nat.le_refl _) fun _ q => .inl q) hms
  have yt := y0.top
  have yd := y.le_dec (k := y.top) (Z := NoW)
  have rd := y1.trans yd.no y1.top
  have c448 : ld64 C s5.dec.mem 292057776448 = some q := (ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some ((rd.ps _ (by unfold Pst; decide) fun z => by unfold ClcZ QsW at z; revert z; decide).trans hq))
  obtain ⟨r1, r2, r3⟩ := hT.wd rd hi'
  have hs := hT.2.2.2.2 i hi'
  obtain ⟨k1, k2⟩ := keys_take hi'
  have hkm : ∀ k, sl[i] = .motive k → k ∈ ClassRead.classes ⟨sl, []⟩ := fun k e => List.mem_filterMap.2 ⟨sl[i], List.getElem_mem hi', by rw [e]⟩
  refine wp_ev c448 ?_
  generalize sl[i] = o at hs k1 k2 hkm
  cases o with
  | minor j K ihs =>
    obtain ⟨h0, -⟩ := hs
    refine wp_ev (a := 1) ((r1 0 (by decide) (by decide)).trans h0) (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    refine wp_pure ⟨hi', by rw [← e1]; rfl, y.dec, Ms, g', y0.trans yd.no (by omega), ?_, yd.wa y3 (Nat.le_refl _), y4, yk, ?_⟩
    · rw [k2, show (if isMot (ClassSlot.minor j K ihs) then [i] else []) = [] from rfl, List.append_nil]; exact yd.msT (Nat.le_refl _) y2
    · simp only [k1, List.append_nil]; exact fun m hm => y5 m (yd.p m hm)
  | motive K =>
    obtain ⟨h0, ⟨iw, h4, hN⟩, ⟨uw, h8, hU⟩, h12, ⟨d, h16, hd1, hd2⟩, h24, -⟩ := hs
    refine wp_ev (a := 0) ((r1 0 (by decide) (by decide)).trans h0) (wp_seqS (wp_ite (fun _ => ?_) fun c => absurd rfl c))
    rw [h16] at r3
    refine wp_ev c448 (wp_ev ((r1 12 (by decide) (by decide)).trans h12) (wp_ev c448 (wp_ev ((r1 4 (by decide) (by decide)).trans h4) (wp_ev c448 (wp_ev ((r1 8 (by decide) (by decide)).trans h8) (wp_ev c448 (wp_ev r3 (wp_ev c448 (wp_ev ((r1 24 (by decide) (by decide)).trans h24) (wp_popS (wp_seqS (wp_popS ?_))))))))))))
    have hbd := hd1.bd
    have hdl : K.ds.length < 2 ^ 30 := by
      by_cases h : 0 < K.ds.length
      · have := hbd h; omega
      · omega
    have hgk := hG K (hkm K rfl)
    have hml : Ms.length = (motPos (sl.take i)).length := y2.2.2.2.2.1.symm
    have hmt : (motPos (sl.take (i + 1))).length = Ms.length + 1 := by rw [k2, hml]; exact List.length_append
    have hrn : Ms.length < n := by have := hmp (i + 1); omega
    rw [← hml]
    have ea : (msA ms Ms.length).toNat = ms.toNat + 128 * Ms.length := msA_nat (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = msA ms Ms.length := ⟨_, rfl⟩
    rw [← ha] at ea
    have hytt := y.th
    -- the row is cleared
    refine y.dec.rowZ (l := [nw K.ds.length, d, uw, iw, msA ms Ms.length, nw Ms.length, nw i, sn, ms, nw sl.length, ncw, okw, nw B.tys.length, nw B.np]) 4 (a := a) (by omega) (by omega) (by show _ ≤ y.top; omega) (by rw [ha]; rfl) fun s6 z z1 z2 z3 => ?_
    rw [← ha]
    show wp _ _ _ _
    have z2 : z.top = y.top := z2
    -- its first words
    obtain ⟨m1, p1, m2, p2, m3, p3, fr, w0, w4, w60⟩ := rowA3 (C := C) (a := a) s6.mem (by omega) (fun q q8 q1 q2 => G.hA q q8 (by omega) (by omega)) (by omega) iw uw (nw i)
    refine wp_upd p1 (wp_upd p2 (wp_upd p3 ?_))
    obtain ⟨u, u1, u2, u3⟩ := z.row128 (a := a) (by omega) (by omega) (by omega) fr
    have yu : y.dec.Le a.toNat NoW u := z1.trans u1 (Nat.le_refl _)
    have hF : y.dec.Frd (fun b => a.toNat ≤ b ∧ b < a.toNat + 128) (⟨m3, s6.clock, s6.ffi⟩ : St σ) := fun b b4 b1 b2 b3 => by
      have b2 : b.toNat < y.top := b2
      have := align8_toNat b
      exact (u3 b b4 b1 (by omega) b3).trans (ld32_congr b4 (z3 _ (by omega)))
    have ru : r.Le r.top ClcZ u := rd.trans yu.no (by omega)
    have hut : u.top = y.top := u2.trans z2
    have hWu : u.Wa sn (B.tys.length + 1) g' := hF.wa yu (yd.wa y3 (Nat.le_refl _)) fun b b1 _ b3 => by omega
    have hN' := hN
    obtain ⟨ki, rfl, ki2, -⟩ := ru.nm hN
    have hbd2 := u.Q.inv.nam.bd
    have lk : ∀ {v : W}, v.toNat < 2 ^ 32 → lo32 v = v := fun h => lo32_of h
    have w0' : ld32 C m3 (a + 0) = some (nw ki) := by rw [w0, lk (by rw [nw_toNat (by omega)]; omega)]
    have huw : uw.toNat < 2 ^ 32 := by
      have e := soA_nat (p := q) (i := i) (by omega) (by omega)
      have e8 : (soA q i + 8).toNat = q.toNat + 32 * i + 8 := by rw [BitVec.toNat_add, e]; show (_ + 8) % _ = _; omega
      have hq8 := hT.1
      exact Nd.ld32_lt (by omega) h8
    have w4' : ld32 C m3 (a + 4) = some uw := by rw [w4, lk huw]
    have w60' : ld32 C m3 (a + 60) = some (nw i) := by rw [w60, lk (by rw [nw_toNat (by omega)]; omega)]
    have w0 : ld32 C m3 (a + 0) = some (nw ki) := w0'
    refine u.callR (u.dec.mem ((ru.trans (u.le_dec (k := u.top)).no ru.top).mem (h.ph.ph.im.mem h.ph.ph.f1) fun q z => z.sep.1.2.1) ((ru.trans (u.le_dec (k := u.top)).no ru.top).nm hN')) fun w s7 v v1 vt vm hw => ?_
    have uv : u.Le u.top NoW v := v1 u.top NoW
    have rv : r.Le r.top ClcZ v := ru.trans uv.no ru.top
    have hvt : v.top = y.top := vt.trans hut
    have yv : y.dec.Le a.toNat NoW v := yu.trans uv (by omega)
    have hFv : y.dec.Frd (fun b => a.toNat ≤ b ∧ b < a.toNat + 128) s7 := hF.trans (uv.frd (Nat.le_refl _)) (by show y.top ≤ _; omega)
    have hWv : v.Wa sn (B.tys.length + 1) g' := uv.wa hWu (Nat.le_refl _)
    have hc1 : ∀ t, mbCnt Ms t ≤ Ms.length := fun t => List.length_filter_le _ _
    have hda : Avd (MsH ms.toNat hi) d.toNat K.ds.length := fun b b1 b2 b3 => by
      have := hbd (by omega); unfold MsH at b3; omega
    -- what both branches give
    have fin : ∀ s8 (o : Kx V G g0 s8) (M : TargetMajor) (g2 : Nat → W) (nd : W), v.Le a.toNat QsW o → v.Frd (fun b => a.toNat ≤ b ∧ b < hi) s8 → o.MsO (MsH ms.toNat hi) a M i → o.Wa sn (B.tys.length + 1) g2 → (∀ t, t < B.tys.length → g2 t = nw (mbCnt (Ms ++ [M]) t)) → MjOk G.env B.np B.tys.length M →
        (∀ m, o.P m → v.P m ∧ MjK G.env m.M B ns cv tv es s0 f ⟨K.ind, K.lvls, K.ds⟩ M) →
        i < sl.length ∧ [nw i + 1, sn, ms, nw sl.length, ncw, okw, nw B.tys.length, nw B.np] = [nw (i + 1), sn, ms, nw sl.length, ncw, okw, nw B.tys.length, nw B.np] ∧ ∃ (y : Kx V G g0 s8) (Ms : List TargetMajor) (g' : Nat → W), x.Le ms.toNat QsW y ∧
          y.MsT ms hi n Ms (motPos (sl.take (i + 1))) ∧ y.Wa sn (B.tys.length + 1) g' ∧ (∀ t, t < B.tys.length → g' t = nw (mbCnt Ms t)) ∧ (∀ M ∈ Ms, MjOk G.env B.np B.tys.length M) ∧
          ∀ m, y.P m → x.P m ∧ ∀ c (h : c < (ClassRead.classes ⟨sl.take (i + 1), []⟩).length) (h' : c < Ms.length), MjK G.env m.M B ns cv tv es s0 f (ClassRead.classes ⟨sl.take (i + 1), []⟩)[c] Ms[c] := by
      intro s8 o M g2 nd o1 o2 o3 o4 o5 ok o6
      have ot := o1.top
      have yo : y.dec.Le a.toNat QsW o := yv.no.trans o1 (Nat.le_refl _)
      refine ⟨hi', by rw [e1], o, Ms ++ [M], g2, (y0.trans yd.no (by omega)).trans (yo.mono (k' := ms.toNat) (by omega) fun _ q => q) (Nat.le_refl _), ?_, o4, o5, fun M' h => (List.mem_append.1 h).elim (yk M') fun h => List.mem_singleton.1 h ▸ ok, fun m hm => ?_⟩
      · rw [k2]
        refine (yd.msT (Nat.le_refl _) y2).snoc hrn yo (by rw [← ha]; exact Nat.le_refl _) ?_ (by rw [← ha]; exact o3)
        rw [← ha]
        exact (hFv.mono fun b q => ⟨q.1, by omega⟩).trans o2 (by show y.top ≤ _; omega)
      · obtain ⟨q1, q2⟩ := o6 m hm
        obtain ⟨q3, q4⟩ := y5 m (yd.p m (yv.p m q1))
        refine ⟨q3, fun c hc1 hc2 => ?_⟩
        have hcl : (ClassRead.classes ⟨sl.take i, []⟩).length = Ms.length := by rw [classes_len, hml]
        simp only [k1] at hc1 ⊢
        by_cases q : c < Ms.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left q]; exact q4 c (by omega) q
        · have ec : c = Ms.length := by rw [List.length_append, List.length_singleton] at hc2; omega
          subst ec
          rw [List.getElem_append_right (by omega), List.getElem_append_right (Nat.le_refl _)]
          simp only [hcl, Nat.sub_self]
          exact q2
    have q0 : (a + 0).toNat = a.toNat + 0 := row_off (by omega) 0 (by decide)
    have q4 : (a + 4).toNat = a.toNat + 4 := row_off (by omega) 4 (by decide)
    have q60 : (a + 60).toNat = a.toNat + 60 := row_off (by omega) 60 (by decide)
    have vw0 := (uv.hw (Nat.le_refl _) (a := a + 0) (by omega) (by omega) (by omega)).trans w0
    have vw4 := (uv.hw (Nat.le_refl _) (a := a + 4) (by omega) (by omega) (by omega)).trans w4'
    have vw60 := (uv.hw (Nat.le_refl _) (a := a + 60) (by omega) (by omega) (by omega)).trans w60'
    refine wp_ite (fun c => ?_) fun c => ?_
    · have hm : B.names.findIdx? (· == K.ind) = none := by
        cases e : B.names.findIdx? (· == K.ind) with
        | none => rfl
        | some t =>
          have := find_lt e
          have hNl : B.names.length = B.tys.length := List.length_map ..
          rw [hw, e] at c
          exact absurd (congrArg BitVec.toNat c) (by show (nw (t + 1)).toNat ≠ 0; rw [nw_toNat (by omega)]; omega)
      refine Kx.clsOut h Y hf rv (by omega) (by omega) (by omega) (lo := ms.toNat) (hi := hi) hms (by omega) (by omega) (by omega) hN' hU hd1 hda hdl (fun a ha => (hgk a ha).1) vw0 vw4 vw60 hm fun s8 o M nd o1 o2 o3 o4 ok o6 => ?_
      dsimp only [popQ, seqQ, List.tail]
      refine wp_pure (fin s8 o M g' nd o1 (o2.mono fun b q => ⟨q.1, by omega⟩) o3 ?_ (fun t ht => ?_) ok o6)
      · exact Kx.Frd.wa o2 o1 hWv fun b b1 _ b3 => by omega
      · rw [y4 t ht, mbCnt_snoc, o4]; rfl
    · obtain ⟨t, hm⟩ : ∃ t, B.names.findIdx? (· == K.ind) = some t := by
        cases e : B.names.findIdx? (· == K.ind) with
        | none => exact absurd (by rw [hw, e]; rfl) c
        | some t => exact ⟨t, rfl⟩
      have hti := find_lt hm
      have hNl : B.names.length = B.tys.length := List.length_map ..
      obtain rfl : w = nw (t + 1) := by rw [hw, hm]; rfl
      have hct := hc1 t
      refine Kx.clsMb h (f := f) rv (by omega) (by omega) (lo := ms.toNat) (hi := hi) hms (by omega) (by omega) hh8 hN' hU hd1 hdl vw0 vw4 vw60 hm hWv hs8 (by omega) hsn (y4 t (by omega)) (by omega) fun s8 o M o1 o2 o3 o4 ok o5 o6 => ?_
      dsimp only [popQ, seqQ, List.tail]
      refine wp_pure (fin s8 o M _ 0 o1 o2 o3 o5 (fun t' ht' => ?_) ok o6)
      rw [mbCnt_snoc, o4]
      by_cases q : t' = t
      · subst q; simp
      · rw [ite_eq_right q, y4 t' ht', ite_eq_right (fun z => q (Option.some.inj z).symm)]; rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.keysGd
#print axioms ConPanqueque.Lift.Front.Kx.clsRun
