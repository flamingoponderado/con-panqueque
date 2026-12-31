import ConPanqueque.Lift.Trial.NfCmp

/-!
# Trial: the loops of `lv_nf`

`Bld`: a normal form is being built at the end of the pool.  `cp_wp`: the loops that copy terms.  `mrg_wp`: the merge of the guards is `mg`.
`imt_wp`, `imu_wp`: the two loops of an `imax` are `imL`.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat slot4_shift slot4_inj addK align8_toNat ne_of_toNat lo32_small ld32_congr)
open ConPanqueque.Lift.Stores (snoc_at wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

/-! ### The text -/

noncomputable def cpBody (C : Ctx) (kf : W → W) (i : Nat) : List W → PM σ SR :=
  fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v_1 => PM.popS List.tail ((if v_1 ≠ 4294967295
  then PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun y_1 => (Nm.l_nf_add C (x.getD i 0) y (kf y_1) (x.getD 1 0
  + 12) v).call (fun _x_1 => PM.pure (SR.norm (v :: x))) PM.throw else PM.pure (SR.norm (v :: x))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 12 + x.getD 0 0
  <<< (2 : Nat)))))

noncomputable def mrgBody (C : Ctx) : List W → PM σ SR :=
  fun x => PM.popS (fun vs => vs.tail.tail.tail) ((if x.getD 5 0 < x.getD 4 0 then PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0)) fun v => PM.pure (SR.norm (4294967295
  :: 4294967295 :: v :: x)) else PM.pure (SR.norm (4294967295 :: 4294967295 :: 4294967295 :: x))).seqS fun x => (if x.getD 6 0 < x.getD 5 0 then PM.ev (fun x_1 => ld32
  C x_1.mem (x.getD 6 0)) fun v => PM.pure (SR.norm (x.set 1 v)) else PM.pure (SR.norm x)).seqS fun x => (if x.getD 3 0 = 0 then PM.pure (SR.norm x) else PM.pure
  (SR.norm (x.set 0 (x.getD 3 0)))).seqS fun x => PM.popS List.tail ((if x.getD 1 0 < x.getD 2 0 then PM.pure (SR.norm (x.getD 1 0 :: x)) else PM.pure (SR.norm (x.getD
  2 0 :: x))).seqS fun x => (if x.getD 1 0 < x.getD 0 0 then PM.pure (SR.norm (x.set 0 (x.getD 1 0))) else PM.pure (SR.norm x)).seqS fun x => (if x.getD 0 0 =
  4294967295 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x => (if x.getD 3 0 = x.getD 0 0 then PM.pure (SR.norm (x.set 9 (x.getD 9 0 + 4))) else PM.pure
  (SR.norm x)).seqS fun x => (if x.getD 2 0 = x.getD 0 0 then PM.pure (SR.norm (x.set 7 (x.getD 7 0 + 4))) else PM.pure (SR.norm x)).seqS fun x => (if x.getD 1 0 =
  x.getD 0 0 then PM.pure (SR.norm (x.set 4 0)) else PM.pure (SR.norm x)).seqS fun x => if x.getD 0 0 ≠ x.getD 10 0 then if 149251162112 ≤ x.getD 5 0 then PM.throw (nm
  [69, 114, 114]) 11 else PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0) (x.getD 0 0)) (PM.pure (SR.norm (x.set 5 (x.getD 5 0 + 4)))) else PM.pure (SR.norm x)))

noncomputable def imtBody (C : Ctx) : List W → PM σ SR :=
  fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 8)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v_2 => PM.popS (fun vs => vs.tail.tail) ((if
  v_2 ≠ 4294967295 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun v_3 => PM.popS List.tail ((if v_3 = 0 then PM.pure (SR.norm (v_2 :: v_2 :: v :: x)) else
  PM.pure (SR.norm (0 :: v_2 :: v :: x))).seqS fun x => PM.popS (fun vs => vs.tail.tail.tail.tail.tail.tail) ((PM.while (fun _x1 _x2 => some 1) (mrgBody C) (x.getD 5 0
  :: 149250113536 :: (x.getD 9 0 + 12 + x.getD 7 0 <<< (2 : Nat)) :: (x.getD 9 0 + 12) :: (x.getD 4 0 + 12 + x.getD 2 0 <<< (2 : Nat)) :: (x.getD 4 0 + 12) :: x)).seqS
  fun x => PM.ev (fun s => ld32 C s.mem (x.getD 10 0 + 4)) fun y => (Nm.l_nf_add C (x.getD 16 0) (x.getD 7 0) y 149250113536 ((x.getD 1 0 - 149250113536) >>> (2 :
  Nat))).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw)) else PM.pure (SR.norm (v_2 :: v :: x))).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 12 + x.getD 1 0
  <<< (2 : Nat)))))

noncomputable def imuBody (C : Ctx) : List W → PM σ SR :=
  fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 8)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v_1 => PM.popS (fun vs => vs.tail.tail) ((if
  v_1 ≠ 4294967295 then PM.popS List.tail ((if v_1 = 0 then PM.pure (SR.norm (0 :: v_1 :: v :: x)) else PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun y => if y =
  0 then PM.pure (SR.norm (v_1 :: v_1 :: v :: x)) else PM.pure (SR.norm (0 :: v_1 :: v :: x))).seqS fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0)) fun v =>
  PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (imtBody C) ((x.getD 7 0 + 4 + v) :: (x.getD 7 0 + 4) ::
  x))) else PM.pure (SR.norm (v_1 :: v :: x))).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 12 + x.getD 1 0 <<< (2 : Nat)))))

/-! ### The state of the building -/

scoped notation "LB0" => (149250113536 : Nat)
scoped notation "LB1" => (149251162112 : Nat)

/-- Outside the free end of the pool and the scratch list nothing has changed. -/
def Fr2 (nf : W) (m m' : W → W) : Prop :=
  ∀ a : W, ¬ (nf.toNat ≤ a.toNat ∧ a.toNat < PEND) → ¬ (LB0 ≤ a.toNat ∧ a.toNat < LB1) → m' a = m a

theorem Fr2.refl (nf : W) (m : W → W) : Fr2 nf m m := fun _ _ _ => rfl
theorem Fr2.trans {nf : W} {m m1 m2 : W → W} (h : Fr2 nf m m1) (h' : Fr2 nf m1 m2) : Fr2 nf m m2 := fun a h1 h2 => (h' a h1 h2).trans (h a h1 h2)
theorem Fr.two {nf : W} {m m' : W → W} (h : Fr nf m m') : Fr2 nf m m' := fun a h1 _ => h a (by omega)

/-- A list in the pool below the free end. -/
theorem Fr2.args {C : Ctx} {nf : W} {m m' : W → W} (h : Fr2 nf m m') (hal : nf.toNat % 8 = 0) {p : W} {l : List W} (hp : ArgsAt C m p l)
    (h1 : POOL ≤ p.toNat) (hb : p.toNat + 4 * l.length ≤ nf.toNat) : ArgsAt C m' p l :=
  hp.congr fun a a1 a2 a3 => ld32_congr a1 (h _ (by have := align8_toNat a; omega) (by have := align8_toNat a; omega))

theorem NfAt.keep {C : Ctx} {nf q : W} {m m' : W → W} {l : List Tm} (h : NfAt C m q l) (hf : Fr2 nf m m') (hal : nf.toNat % 8 = 0) (hq : q.toNat % 8 = 0)
    (h1 : POOL ≤ q.toNat) (hb : q.toNat + 4 + 4 * (enc l).length ≤ nf.toNat) : NfAt C m' q l := by
  have fit := h.fit
  have e4 := p4 (nf := q) (by omega)
  refine ⟨(ld32_congr (by omega) (hf _ ?_ ?_)).trans h.len, hf.args hal h.at_ (by omega) (by omega), fit⟩ <;>
    (have := align8_toNat q; omega)

/-- The normal form `acc` is being built at `nf`. -/
structure Bld (C : Ctx) (nf : W) (m0 : W → W) (φ0 : HolFfiState σ) (B : Nat) (s : St σ) (acc : List Tm) : Prop where
  at_ : NfAt C s.mem nf acc
  ok : ∀ t ∈ acc, Ok B t
  fr : Fr2 nf m0 s.mem
  ffi : s.ffi = φ0

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

theorem Bld.add (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {nf g : W} {m0 : W → W} {φ0 : HolFfiState σ} {B : Nat} {acc : List Tm} {n : Tm} (hP : Pl C nf)
    (h : Bld C nf m0 φ0 B s acc) (hB : B < 2 ^ 32) (hn : New B n) (hg : ArgsAt C s.mem g (n.g.map nw)) (hgb : g.toNat + 4 * n.g.length ≤ nf.toNat) :
    wp (Nm.l_nf_add C nf (nw n.a) (nw n.k) g (nw n.g.length)) (fun _ s' => Bld C nf m0 φ0 B s' (add n acc)) X s :=
  (nf_add_wp hX hP h.at_ h.ok hB hn hg hgb).imp (fun _ _ q => ⟨q.2.1, add_ok hn h.ok, h.fr.trans q.2.2.two, q.1.trans h.ffi⟩) fun _ _ _ x => x

/-- **The loops that copy**: every live term `t` of `na` is added as `f t`. -/
theorem cp_wp (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {nf na : W} {m0 : W → W} {φ0 : HolFfiState σ} {B B' : Nat} {acc ts : List Tm} (hP : Pl C nf)
    (hB : B' < 2 ^ 32) (hna : NfAt C m0 na ts) (hal : na.toNat % 8 = 0) (hlo : POOL ≤ na.toNat) (hb : na.toNat + 4 + 4 * (enc ts).length ≤ nf.toNat)
    (hts : ∀ t ∈ ts, Ok B t) (h : Bld C nf m0 φ0 B' s acc) {kf : W → W} {kk : Nat → Nat} (hk : ∀ k, k ≤ B → kf (nw k) = nw (kk k))
    (hf : ∀ t, Ok B t → t.a ≠ D → New B' ⟨t.a, kk t.k, t.g⟩) {R : List W} {i : Nat} (hi : ∀ a b, (a :: b :: R).getD i 0 = nf) {Q : SR → St σ → Prop}
    (hQ : ∀ T s', Bld C nf m0 φ0 B' s' (ts.foldl (fun acc t => if t.a = D then acc else add ⟨t.a, kk t.k, t.g⟩ acc) acc) → Q (.norm (pt na ts :: T :: R)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (cpBody C kf i) (pt na ts :: (na + 4) :: R)) Q X s := by
  have fit := hna.fit
  have e4 := p4 (nf := na) (by omega)
  refine wp_while (fun vs s' => ∃ l1 l2 acc', ts = l1 ++ l2 ∧ vs = pt na ts :: pt na l1 :: R ∧ Bld C nf m0 φ0 B' s' acc' ∧
    l2.foldl (fun acc t => if t.a = D then acc else add ⟨t.a, kk t.k, t.g⟩ acc) acc' = ts.foldl (fun acc t => if t.a = D then acc else add ⟨t.a, kk t.k, t.g⟩ acc) acc) ?_
    ⟨[], ts, acc, rfl, by rw [pt_nil], h, rfl⟩
  rintro vs s1 ⟨l1, l2, acc', rfl, rfl, hS, he⟩
  cases l2 with
  | nil =>
    refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    exact hQ (pt na l1) s1 (by rw [← he]; exact hS)
  | cons t l2 =>
    have ht := hts t (by simp)
    obtain ⟨c0, r1, r2, r3, r4, r5⟩ := (hna.keep hS.fr hP.al hal hlo hb).cur ht.len
    have hS' : Bld C nf m0 φ0 B' s1.dec acc' := ⟨hS.at_, hS.ok, hS.fr, hS.ffi⟩
    refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
    rw [List.foldl_cons] at he
    refine wp_ev (a := nw t.g.length) (by exact r3) (wp_ev (a := nw t.a) (by exact r1) (wp_popS ?_))
    refine wp_seqI (fun vs s2 => vs = nw t.g.length :: pt na (l1 ++ t :: l2) :: pt na l1 :: R ∧
      Bld C nf m0 φ0 B' s2 (if t.a = D then acc' else add ⟨t.a, kk t.k, t.g⟩ acc')) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨rfl, h2⟩
      exact wp_pure ⟨l1 ++ [t], l2, _, by simp, congrArg (fun z => pt na (l1 ++ t :: l2) :: z :: R) r5, h2, he⟩
    refine wp_ite (fun cd => ?_) fun cd => ?_
    case refine_2 =>
      rw [ite_eq_left (ht.aD.mp (Decidable.not_not.mp cd))]
      exact wp_pure ⟨rfl, hS'⟩
    have hD : t.a ≠ D := fun e => cd (ht.aD.mpr e)
    rw [ite_eq_right hD]
    refine wp_ev (a := nw t.a) (by exact r1) (wp_ev (a := nw t.k) (by exact r2) ?_)
    have hg0 := glen (l1 := l1) (l2 := l2) (t := t)
    have ea : (pt na l1 + 12).toNat = na.toNat + 4 + 4 * (enc l1).length + 12 := by
      unfold pt; rw [slot4_12, slot4_add, slot4_toNat (n := (enc l1).length + 3) (by omega) (Nat.le_refl _)]; omega
    refine wp_callC (N := s1.dec.clock) (Nat.le_refl _) (fun _ => ?_) fun _ s3 _ h3 => wp_pure ⟨rfl, h3⟩
    show wp (Nm.l_nf_add C ((pt na (l1 ++ t :: l2) :: pt na l1 :: R).getD i 0) (nw t.a) (kf (nw t.k)) (pt na l1 + 12) (nw t.g.length)) _ _ _
    rw [hi, hk _ ht.k]
    exact Bld.add (s := s1.dec.dec) (n := ⟨t.a, kk t.k, t.g⟩) hX hP ⟨hS.at_, hS.ok, hS.fr, hS.ffi⟩ hB (hf t ht hD) r4 (by rw [ea]; show _ + 4 * t.g.length ≤ _; omega)

/-! ### The merge -/

/-- A guard that is being read. -/
structure Src (C : Ctx) (m : W → W) (p e : W) (l : List Nat) : Prop where
  at_ : ArgsAt C m p (l.map nw)
  en : e = slot4 p l.length
  lo : POOL ≤ p.toNat
  gd : Gd l

theorem hd_D {l : List Nat} (h : Gd l) : hd l ≤ D ∧ (hd l = D ↔ l = []) := by
  cases l with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl, fun _ => rfl⟩
  | cons x l =>
    have := h.lt x List.mem_cons_self
    exact ⟨Nat.le_of_lt this, fun e => absurd (show x = D from e) (by omega), fun e => nomatch e⟩

theorem Src.rd {m : W → W} {p e : W} {l : List Nat} (h : Src C m p e l) : (p < e ↔ l ≠ []) ∧ (l ≠ [] → ld32 C m p = some (nw (hd l))) := by
  have f := h.at_.fits; rw [List.length_map] at f
  constructor
  · rw [h.en, BitVec.lt_def, slot4_toNat f (Nat.le_refl _)]
    cases l with
    | nil => simp
    | cons x l => simp only [List.length_cons]; exact ⟨fun _ q => (nomatch q), fun _ => by omega⟩
  · intro hl
    cases l with
    | nil => exact absurd rfl hl
    | cons x l => have := h.at_.rd 0 (nw x) rfl; rwa [slot4_zero] at this

theorem Src.next {m : W → W} {p e : W} {l : List Nat} (h : Src C m p e l) {k : Nat} (hD : k ≠ D) :
    Src C m (if hd l = k then p + 4 else p) e (adv k l) := by
  unfold adv
  by_cases c : hd l = k
  · rw [ite_eq_left c, ite_eq_left c]
    cases l with
    | nil => exact absurd c.symm hD
    | cons x l =>
      have f := h.at_.fits
      have h1 := h.at_.drop (n := 1) (by simp)
      have a := h.at_.toNat (j := 1) (by simp)
      exact ⟨h1, by rw [h.en, slot4_4, slot4_add]; congr 1; simp only [List.length_cons, List.tail_cons]; omega, by rw [slot4_4, a]; have := h.lo; omega,
        (List.pairwise_cons.mp h.gd.srt).2, fun z hz => h.gd.lt z (List.mem_cons_of_mem _ hz)⟩
  · rw [ite_eq_right c, ite_eq_right c]; exact h

/-- The third guard, a word. -/
def exw (z : List Nat) : W := if z = [] then 0 else nw (hd z)

theorem LB_toNat {j : Nat} (h : j ≤ 2 ^ 18) : (slot4 149250113536 j).toNat = LB0 + 4 * j :=
  slot4_toNat (b := 149250113536) (n := 2 ^ 18) (by decide) h

set_option maxHeartbeats 2000000 in
/-- **The merge of the guards** is `mg`. -/
theorem mrg_wp (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hdb : ∀ a : W, a.toNat % 8 = 0 → LB0 ≤ a.toNat → a.toNat < LB1 → C.dom a = true)
    {pa ea pb eb : W} {x y z : List Nat} {drop n : Nat} (hx : Src C s.mem pa ea x) (hy : Src C s.mem pb eb y) (hz : Gd z) (hz1 : z.length ≤ 1)
    (hz0 : ∀ w ∈ z, 0 < w) (hd32 : drop < 2 ^ 32) (hn : x.length + y.length + z.length ≤ n) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ ex pb' pa' s', s'.ffi = s.ffi → (∀ a : W, ¬ (LB0 ≤ a.toNat ∧ a.toNat < LB1) → s'.mem a = s.mem a) →
      ArgsAt C s'.mem 149250113536 ((mg drop n x y z).map nw) → (mg drop n x y z).length ≤ 2 ^ 18 →
      Q (.norm (ex :: slot4 149250113536 (mg drop n x y z).length :: eb :: pb' :: ea :: pa' :: nw drop :: R)) s') :
    wp (PM.while (fun _ _ => some 1) (mrgBody C) (exw z :: 149250113536 :: eb :: pb :: ea :: pa :: nw drop :: R)) Q X s := by
  refine wp_while (fun vs s' => ∃ n' x' y' z' pa' pb' out, Src C s.mem pa' ea x' ∧ Src C s.mem pb' eb y' ∧ Gd z' ∧ z'.length ≤ 1 ∧ (∀ w ∈ z', 0 < w) ∧
    x'.length + y'.length + z'.length ≤ n' ∧ out ++ mg drop n' x' y' z' = mg drop n x y z ∧ out.length ≤ 2 ^ 18 ∧
    vs = exw z' :: slot4 149250113536 out.length :: eb :: pb' :: ea :: pa' :: nw drop :: R ∧ s'.ffi = s.ffi ∧
    (∀ a : W, ¬ (LB0 ≤ a.toNat ∧ a.toNat < LB1) → s'.mem a = s.mem a) ∧ ArgsAt C s'.mem 149250113536 (out.map nw)) ?_
    ⟨n, x, y, z, pa, pb, [], hx, hy, hz, hz1, hz0, hn, rfl, Nat.zero_le _, by rw [List.length_nil, slot4_zero], rfl, fun _ _ => rfl,
      ⟨by decide, by decide, fun j x hx => by simp at hx⟩⟩
  rintro vs s1 ⟨n', x', y', z', pa', pb', out, ix, iy, iz, iz1, iz0, i1, i2, i3, rfl, i4, i5, i6⟩
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
  have rdS : ∀ {p e : W} {l : List Nat}, Src C s.mem p e l → l ≠ [] → ld32 C s1.mem p = some (nw (hd l)) := fun {p e l} h hl => by
    rw [← h.rd.2 hl]
    exact ld32_congr h.at_.al (i5 _ (by have := align8_toNat p; have := h.lo; omega))
  have dx := hd_D ix.gd; have dy := hd_D iy.gd; have dz := hd_D iz
  generalize hL : exw z' :: slot4 149250113536 out.length :: eb :: pb' :: ea :: pa' :: nw drop :: R = L
  refine wp_popS (wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = 4294967295 :: 4294967295 :: nw (hd x') :: L) ?_ ?_)
  · subst hL
    refine wp_ite (fun c => ?_) fun c => ?_
    · exact wp_ev (a := nw (hd x')) (by exact rdS ix (ix.rd.1.mp c)) (wp_pure ⟨rfl, rfl, rfl⟩)
    · have : x' = [] := Decidable.byContradiction fun q => c (ix.rd.1.mpr q)
      exact wp_pure ⟨rfl, rfl, by rw [this]; rfl⟩
  rintro vs s2 ⟨m2, f2, rfl⟩
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = 4294967295 :: nw (hd y') :: nw (hd x') :: L) ?_ ?_
  · subst hL
    refine wp_ite (fun c => ?_) fun c => ?_
    · exact wp_ev (a := nw (hd y')) (by rw [m2]; exact rdS iy (iy.rd.1.mp c)) (wp_pure ⟨m2, f2, rfl⟩)
    · have : y' = [] := Decidable.byContradiction fun q => c (iy.rd.1.mpr q)
      exact wp_pure ⟨m2, f2, by rw [this]; rfl⟩
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = nw (hd z') :: nw (hd y') :: nw (hd x') :: L) ?_ ?_
  · subst hL
    by_cases c0 : z' = []
    · refine wp_ite (fun c => wp_pure ⟨m2, f2, by rw [c0]; rfl⟩) fun c => absurd (show exw z' = 0 by rw [c0]; rfl) c
    · have e : exw z' = nw (hd z') := ite_eq_right c0
      have p0 : hd z' ≠ 0 := by
        cases z' with
        | nil => exact absurd rfl c0
        | cons w l => have := iz0 w List.mem_cons_self; show w ≠ 0; omega
      refine wp_ite (fun c => absurd ((nw0 (by omega)).mp (e.symm.trans c)) p0) fun c => wp_pure ⟨m2, f2, ?_⟩
      show exw z' :: _ = _
      rw [e]
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  refine wp_popS (wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = nw (min (hd x') (hd y')) :: nw (hd z') :: nw (hd y') :: nw (hd x') :: L) ?_ ?_)
  · refine wp_ite (fun c => wp_pure ⟨m2, f2, ?_⟩) fun c => wp_pure ⟨m2, f2, ?_⟩
    · have := (nw_lt (a := hd y') (b := hd x') (by omega) (by omega)).mp c
      rw [Nat.min_eq_right (by omega)]; rfl
    · have : ¬ hd y' < hd x' := fun q => c ((nw_lt (by omega) (by omega)).mpr q)
      rw [Nat.min_eq_left (by omega)]; rfl
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  have hmin : min (hd x') (hd y') ≤ D := by omega
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = nw (min (min (hd x') (hd y')) (hd z')) :: nw (hd z') :: nw (hd y') :: nw (hd x') :: L) ?_ ?_
  · refine wp_ite (fun c => wp_pure ⟨m2, f2, ?_⟩) fun c => wp_pure ⟨m2, f2, ?_⟩
    · have := (nw_lt (a := hd z') (b := min (hd x') (hd y')) (by omega) (by omega)).mp c
      rw [Nat.min_eq_right (a := min (hd x') (hd y')) (by omega)]; rfl
    · have : ¬ hd z' < min (hd x') (hd y') := fun q => c ((nw_lt (by omega) (by omega)).mpr q)
      rw [Nat.min_eq_left (a := min (hd x') (hd y')) (by omega)]
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  have m1 : min (min (hd x') (hd y')) (hd z') ≤ hd x' := by omega
  have m2' : min (min (hd x') (hd y')) (hd z') ≤ hd y' := by omega
  have m3 : min (min (hd x') (hd y')) (hd z') ≤ hd z' := by omega
  have m4 : min (min (hd x') (hd y')) (hd z') = hd x' ∨ min (min (hd x') (hd y')) (hd z') = hd y' ∨ min (min (hd x') (hd y')) (hd z') = hd z' := by omega
  have mD : min (min (hd x') (hd y')) (hd z') ≤ D := by omega
  have hmg : ∀ k, n' = k + 1 → mg drop n' x' y' z' = (if min (min (hd x') (hd y')) (hd z') = D then [] else if min (min (hd x') (hd y')) (hd z') = drop then
      mg drop k (adv (min (min (hd x') (hd y')) (hd z')) x') (adv (min (min (hd x') (hd y')) (hd z')) y') (adv (min (min (hd x') (hd y')) (hd z')) z')
      else min (min (hd x') (hd y')) (hd z') :: mg drop k (adv (min (min (hd x') (hd y')) (hd z')) x') (adv (min (min (hd x') (hd y')) (hd z')) y')
        (adv (min (min (hd x') (hd y')) (hd z')) z')) := fun k e => by rw [e, mg]
  generalize min (min (hd x') (hd y')) (hd z') = mn at *
  have mW : nw mn = 4294967295 ↔ mn = D := nw_eq (b := D) (by omega) (by decide)
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ mn ≠ D ∧ vs = nw mn :: nw (hd z') :: nw (hd y') :: nw (hd x') :: L) ?_ ?_
  · refine wp_ite (fun c => wp_pure ?_) fun c => wp_pure ⟨m2, f2, fun e => c (mW.mpr e), rfl⟩
    have c := mW.mp c
    have hnil : mg drop n' x' y' z' = [] := by
      cases n' with
      | zero => rfl
      | succ k => rw [hmg k rfl, ite_eq_left c]
    rw [hnil, List.append_nil] at i2
    subst hL
    have := hQ (exw z') pb' pa' s2 (f2.trans i4) (fun a ha => by rw [m2]; exact i5 a ha) (by rw [m2, ← i2]; exact i6) (by rw [← i2]; exact i3)
    rw [← i2] at this
    exact this
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, hD, rfl⟩
  obtain ⟨-, -, -, ax⟩ := adv_spec ix.gd m1 hD
  obtain ⟨-, -, -, ay⟩ := adv_spec iy.gd m2' hD
  obtain ⟨az, az', -, azl⟩ := adv_spec iz m3 hD
  subst hL
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = nw mn :: nw (hd z') :: nw (hd y') :: nw (hd x') :: exw z' :: slot4 149250113536 out.length ::
    eb :: pb' :: ea :: (if hd x' = mn then pa' + 4 else pa') :: nw drop :: R) ?_ ?_
  · refine wp_ite (fun c => wp_pure ⟨m2, f2, ?_⟩) fun c => wp_pure ⟨m2, f2, ?_⟩
    · rw [ite_eq_left ((nw_eq (by omega) (by omega)).mp c)]; rfl
    · rw [ite_eq_right fun q => c ((nw_eq (by omega) (by omega)).mpr q)]
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  have jx := ix.next hD
  generalize (if hd x' = mn then pa' + 4 else pa') = pa2 at jx ⊢
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = nw mn :: nw (hd z') :: nw (hd y') :: nw (hd x') :: exw z' :: slot4 149250113536 out.length ::
    eb :: (if hd y' = mn then pb' + 4 else pb') :: ea :: pa2 :: nw drop :: R) ?_ ?_
  · refine wp_ite (fun c => wp_pure ⟨m2, f2, ?_⟩) fun c => wp_pure ⟨m2, f2, ?_⟩
    · rw [ite_eq_left ((nw_eq (by omega) (by omega)).mp c)]; rfl
    · rw [ite_eq_right fun q => c ((nw_eq (by omega) (by omega)).mpr q)]
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  have jy := iy.next hD
  generalize (if hd y' = mn then pb' + 4 else pb') = pb2 at jy ⊢
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = nw mn :: nw (hd z') :: nw (hd y') :: nw (hd x') :: exw (adv mn z') ::
    slot4 149250113536 out.length :: eb :: pb2 :: ea :: pa2 :: nw drop :: R) ?_ ?_
  · refine wp_ite (fun c => wp_pure ⟨m2, f2, ?_⟩) fun c => wp_pure ⟨m2, f2, ?_⟩
    · have c := (nw_eq (by omega) (by omega)).mp c
      have : adv mn z' = [] := List.length_eq_zero_iff.mp (by rw [ite_eq_left c] at azl; omega)
      rw [this]; rfl
    · have c : ¬ hd z' = mn := fun q => c ((nw_eq (by omega) (by omega)).mpr q)
      rw [show adv mn z' = z' from ite_eq_right c]
  clear m2 f2 s2
  rintro vs s2 ⟨m2, f2, rfl⟩
  have hlt : (adv mn x').length + (adv mn y').length + (adv mn z').length + 1 ≤ x'.length + y'.length + z'.length := by
    rcases m4 with e | e | e
    · rw [ite_eq_left e.symm] at ax; split at ay <;> split at azl <;> omega
    · rw [ite_eq_left e.symm] at ay; split at ax <;> split at azl <;> omega
    · rw [ite_eq_left e.symm] at azl; split at ax <;> split at ay <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
  have hmg := hmg k rfl
  rw [ite_eq_right hD] at hmg
  have zl : (adv mn z').length ≤ 1 := by omega
  have z0 : ∀ w ∈ adv mn z', 0 < w := fun w hw => iz0 w ((az' w).mpr (.inl hw))
  refine wp_ite (fun c => ?_) fun c => wp_pure ?_
  case refine_2 =>
    have c := (nw_eq (by omega) hd32).mp (Decidable.not_not.mp c)
    rw [ite_eq_left c] at hmg
    exact ⟨k, _, _, _, pa2, pb2, out, jx, jy, az, zl, z0, by omega, by rw [← hmg]; exact i2, i3, rfl, f2.trans i4, fun a ha => by rw [m2]; exact i5 a ha, by rw [m2]; exact i6⟩
  have c : mn ≠ drop := fun q => c ((nw_eq (by omega) hd32).mpr q)
  rw [ite_eq_right c] at hmg
  refine wp_ite (fun _ => wp_throw (hX _)) fun cc => ?_
  have aO := LB_toNat i3
  have hlen : out.length < 2 ^ 18 := by
    have cc : ¬ (149251162112 : W) ≤ slot4 149250113536 out.length := cc
    rw [BitVec.le_def, aO, show (149251162112 : W).toNat = LB1 from rfl] at cc; omega
  have q := align8_toNat (slot4 149250113536 out.length)
  have e0 : (149250113536 : W).toNat = LB0 := rfl
  obtain ⟨m', g1, g2, g3⟩ := snoc_at (x := nw mn) i6 (lo32_small (by rw [nw_toNat (by omega)]; omega)) (by rw [List.length_map, e0]; omega)
    (by rw [List.length_map]; exact hdb _ (by omega) (by omega) (by omega))
  rw [List.length_map] at g1 g3
  refine wp_upd (m := m') (by rw [m2]; exact g1) (wp_pure ⟨k, _, _, _, pa2, pb2, out ++ [mn], jx, jy, az, zl, z0, by omega, ?_, ?_, ?_, f2.trans i4, fun a ha => ?_, ?_⟩)
  · rw [← i2, hmg]; simp
  · simp only [List.length_append, List.length_singleton]; omega
  · rw [List.length_append, List.length_singleton, ← slot4_succ]; rfl
  · exact (g3 a (by rw [e0]; omega)).trans (i5 a ha)
  · rw [List.map_append]; exact g2

/-! ### The loops of an `imax` -/

/-- Only the scratch list has changed. -/
theorem Bld.lb {nf : W} {m0 : W → W} {φ0 : HolFfiState σ} {B : Nat} {acc : List Tm} {s' : St σ} (hP : Pl C nf) (h : Bld C nf m0 φ0 B s acc) (hf : s'.ffi = s.ffi)
    (hm : ∀ a : W, ¬ (LB0 ≤ a.toNat ∧ a.toNat < LB1) → s'.mem a = s.mem a) : Bld C nf m0 φ0 B s' acc := by
  have lo := hP.lo; have fit := h.at_.fit; have al := hP.al
  have e4 := p4 (nf := nf) (by omega)
  refine ⟨⟨(ld32_congr (by omega) (hm _ (by have := align8_toNat nf; omega))).trans h.at_.len, h.at_.at_.congr fun a a1 a2 a3 =>
    ld32_congr a1 (hm _ (by have := align8_toNat a; omega)), fit⟩, h.ok, h.fr.trans fun a _ h2 => hm a h2, hf.trans h.ffi⟩

theorem LB_len {n : Nat} (h : n ≤ 2 ^ 18) : (slot4 149250113536 n - 149250113536) >>> (2 : Nat) = nw n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, LB_toNat h, show (149250113536 : W).toNat = LB0 from rfl, Nat.shiftRight_eq_div_pow]
  simp only [nw, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 2000000 in
/-- **The inner loop**: every live term `t` of `na` is added as `gt u t`. -/
theorem imt_wp (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hdb : ∀ a : W, a.toNat % 8 = 0 → LB0 ≤ a.toNat → a.toNat < LB1 → C.dom a = true)
    {nf na U : W} {m0 : W → W} {φ0 : HolFfiState σ} {B : Nat} {acc ts : List Tm} {u : Tm} (hP : Pl C nf)
    (hB : B < 2 ^ 32) (hna : NfAt C m0 na ts) (hal : na.toNat % 8 = 0) (hlo : POOL ≤ na.toNat) (hb : na.toNat + 4 + 4 * (enc ts).length ≤ nf.toNat)
    (hts : ∀ t ∈ ts, Ok B t) (hu : Ok B u) (huD : u.a ≠ D) (hug : ArgsAt C m0 (U + 12) (u.g.map nw)) (hU : POOL ≤ (U + 12).toNat)
    (hUb : (U + 12).toNat + 4 * u.g.length ≤ nf.toNat) (h : Bld C nf m0 φ0 B s acc) {ua Eu : W} {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ T s', Bld C nf m0 φ0 B s' (imi u ts acc) → Q (.norm (pt na ts :: T :: exw (exu u) :: ua :: nw u.g.length :: Eu :: U :: nf :: R)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (imtBody C)
      (pt na ts :: (na + 4) :: exw (exu u) :: ua :: nw u.g.length :: Eu :: U :: nf :: R)) Q X s := by
  have fit := hna.fit
  have e4 := p4 (nf := na) (by omega)
  refine wp_while (fun vs s' => ∃ l1 l2 acc', ts = l1 ++ l2 ∧ vs = pt na ts :: pt na l1 :: exw (exu u) :: ua :: nw u.g.length :: Eu :: U :: nf :: R ∧
    Bld C nf m0 φ0 B s' acc' ∧ imi u l2 acc' = imi u ts acc) ?_ ⟨[], ts, acc, rfl, by rw [pt_nil], h, rfl⟩
  rintro vs s1 ⟨l1, l2, acc', rfl, rfl, hS, he⟩
  cases l2 with
  | nil =>
    refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    exact hQ (pt na l1) s1 (by rw [← he]; exact hS)
  | cons t l2 =>
    have ht := hts t (by simp)
    obtain ⟨c0, r1, r2, r3, r4, r5⟩ := (hna.keep hS.fr hP.al hal hlo hb).cur ht.len
    have hS' : Bld C nf m0 φ0 B s1.dec acc' := ⟨hS.at_, hS.ok, hS.fr, hS.ffi⟩
    refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
    have he : imi u l2 (if t.a = D then acc' else add (gt u t) acc') = imi u (l1 ++ t :: l2) acc := he
    refine wp_ev (a := nw t.g.length) (by exact r3) (wp_ev (a := nw t.a) (by exact r1) (wp_popS ?_))
    refine wp_seqI (fun vs s2 => vs = nw t.a :: nw t.g.length :: pt na (l1 ++ t :: l2) :: pt na l1 :: exw (exu u) :: ua :: nw u.g.length :: Eu :: U :: nf :: R ∧
      Bld C nf m0 φ0 B s2 (if t.a = D then acc' else add (gt u t) acc')) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨rfl, h2⟩
      exact wp_pure ⟨l1 ++ [t], l2, _, by simp, congrArg (fun z => pt na (l1 ++ t :: l2) :: z :: exw (exu u) :: ua :: nw u.g.length :: Eu :: U :: nf :: R) r5, h2, he⟩
    refine wp_ite (fun cd => ?_) fun cd => ?_
    case refine_2 =>
      rw [ite_eq_left (ht.aD.mp (Decidable.not_not.mp cd))]
      exact wp_pure ⟨rfl, hS'⟩
    have hD : t.a ≠ D := fun e => cd (ht.aD.mpr e)
    rw [ite_eq_right hD]
    have tk : t.k < 2 ^ 32 := by have := ht.k; omega
    refine wp_ev (a := nw t.k) (by exact r2) (wp_popS ?_)
    refine wp_seqI (fun vs s2 => s2 = s1.dec ∧ vs = nw (if t.k = 0 then t.a else 0) :: nw t.a :: nw t.g.length :: pt na (l1 ++ t :: l2) :: pt na l1 ::
      exw (exu u) :: ua :: nw u.g.length :: Eu :: U :: nf :: R) ?_ ?_
    · refine wp_ite (fun c => wp_pure ⟨rfl, ?_⟩) fun c => wp_pure ⟨rfl, ?_⟩
      · rw [ite_eq_left ((nw0 tk).mp c)]
      · rw [ite_eq_right fun q => c ((nw0 tk).mpr q)]; rfl
    rintro vs s2 ⟨rfl, rfl⟩
    have hg0 := glen (l1 := l1) (l2 := l2) (t := t)
    have ea : (pt na l1 + 12).toNat = na.toNat + 4 + 4 * (enc l1).length + 12 := by
      unfold pt; rw [slot4_12, slot4_add, slot4_toNat (n := (enc l1).length + 3) (by omega) (Nat.le_refl _)]; omega
    have lo := hP.lo
    obtain ⟨z1, z2, z3⟩ := exu_gd hu huD
    have hsx : Src C s1.dec.mem (pt na l1 + 12) (pt na l1 + 12 + nw t.g.length <<< (2 : Nat)) t.g := ⟨r4, by rw [slot4_shift, nw_toNat ht.len], by omega, ht.gd⟩
    have hsy : Src C s1.dec.mem (U + 12) (U + 12 + nw u.g.length <<< (2 : Nat)) u.g :=
      ⟨hS.fr.args hP.al hug hU (by rw [List.length_map]; exact hUb), by rw [slot4_shift, nw_toNat hu.len], hU, hu.gd⟩
    have hdr : (if t.k = 0 then t.a else 0) < 2 ^ 32 := by have := ht.a32; split <;> omega
    refine wp_popS (wp_seqS (mrg_wp (n := t.g.length + u.g.length + 1) hX hdb hsx hsy z1 z3 (fun w hw => (z2 w hw).1) hdr (by omega) fun ex pb' pa' s3 f3 m3 a3 l3 => ?_))
    have hS3 := hS'.lb hP f3 m3
    have hgn := gt_new hu ht huD hD
    refine wp_ev (a := nw t.k) ((ld32_congr ?_ (m3 _ ?_)).trans r2) ?_
    · have := hna.at_.al
      have e : (pt na l1 + 4).toNat = na.toNat + 4 + 4 * (enc l1).length + 4 := by
        unfold pt; rw [slot4_4, slot4_add, slot4_toNat (n := (enc l1).length + 1) (by omega) (Nat.le_refl _)]; omega
      show (pt na l1 + 4).toNat % 4 = 0
      omega
    · have e : (pt na l1 + 4).toNat = na.toNat + 4 + 4 * (enc l1).length + 4 := by
        unfold pt; rw [slot4_4, slot4_add, slot4_toNat (n := (enc l1).length + 1) (by omega) (Nat.le_refl _)]; omega
      have := align8_toNat (pt na l1 + 4)
      show ¬ (LB0 ≤ (align8 (pt na l1 + 4)).toNat ∧ (align8 (pt na l1 + 4)).toNat < LB1)
      omega
    refine wp_callC (N := s3.clock) (Nat.le_refl _) (fun _ => ?_) fun _ s4 _ h4 => wp_pure ⟨rfl, h4⟩
    show wp (Nm.l_nf_add C nf (nw t.a) (nw t.k) 149250113536 ((slot4 149250113536 (gt u t).g.length - 149250113536) >>> (2 : Nat))) _ _ _
    have l3 : (gt u t).g.length ≤ 2 ^ 18 := l3
    rw [LB_len l3]
    exact Bld.add (s := s3.dec) (n := gt u t) hX hP ⟨hS3.at_, hS3.ok, hS3.fr, hS3.ffi⟩ hB hgn a3 (by
      rw [show (149250113536 : W).toNat = LB0 from rfl]; omega)

set_option maxHeartbeats 2000000 in
/-- **The loops of an `imax`** are `imL`. -/
theorem imu_wp (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hdb : ∀ a : W, a.toNat % 8 = 0 → LB0 ≤ a.toNat → a.toNat < LB1 → C.dom a = true)
    {nf na nb : W} {m0 : W → W} {φ0 : HolFfiState σ} {B : Nat} {acc ts us : List Tm} (hP : Pl C nf)
    (hB : B < 2 ^ 32) (hna : NfAt C m0 na ts) (hal : na.toNat % 8 = 0) (hlo : POOL ≤ na.toNat) (hb : na.toNat + 4 + 4 * (enc ts).length ≤ nf.toNat)
    (hts : ∀ t ∈ ts, Ok B t) (hnb : NfAt C m0 nb us) (hal' : nb.toNat % 8 = 0) (hlo' : POOL ≤ nb.toNat) (hb' : nb.toNat + 4 + 4 * (enc us).length ≤ nf.toNat)
    (hus : ∀ t ∈ us, Ok B t) (h : Bld C nf m0 φ0 B s acc) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ U s', Bld C nf m0 φ0 B s' (imL us ts acc) → Q (.norm (pt nb us :: U :: nf :: nb :: na :: R)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (imuBody C) (pt nb us :: (nb + 4) :: nf :: nb :: na :: R)) Q X s := by
  have fit := hnb.fit
  have e4 := p4 (nf := nb) (by omega)
  refine wp_while (fun vs s' => ∃ l1 l2 acc', us = l1 ++ l2 ∧ vs = pt nb us :: pt nb l1 :: nf :: nb :: na :: R ∧
    Bld C nf m0 φ0 B s' acc' ∧ imL l2 ts acc' = imL us ts acc) ?_ ⟨[], us, acc, rfl, by rw [pt_nil], h, rfl⟩
  rintro vs s1 ⟨l1, l2, acc', rfl, rfl, hS, he⟩
  cases l2 with
  | nil =>
    refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    exact hQ (pt nb l1) s1 (by rw [← he]; exact hS)
  | cons u l2 =>
    have hu := hus u (by simp)
    obtain ⟨c0, r1, r2, r3, r4, r5⟩ := (hnb.keep hS.fr hP.al hal' hlo' hb').cur hu.len
    have r4' := (hnb.cur hu.len).2.2.2.2.1
    have hS' : Bld C nf m0 φ0 B s1.dec acc' := ⟨hS.at_, hS.ok, hS.fr, hS.ffi⟩
    refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
    have he : imL l2 ts (if u.a = D then acc' else imi u ts acc') = imL (l1 ++ u :: l2) ts acc := he
    refine wp_ev (a := nw u.g.length) (by exact r3) (wp_ev (a := nw u.a) (by exact r1) (wp_popS ?_))
    refine wp_seqI (fun vs s2 => vs = nw u.a :: nw u.g.length :: pt nb (l1 ++ u :: l2) :: pt nb l1 :: nf :: nb :: na :: R ∧
      Bld C nf m0 φ0 B s2 (if u.a = D then acc' else imi u ts acc')) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨rfl, h2⟩
      exact wp_pure ⟨l1 ++ [u], l2, _, by simp, congrArg (fun z => pt nb (l1 ++ u :: l2) :: z :: nf :: nb :: na :: R) r5, h2, he⟩
    refine wp_ite (fun cd => ?_) fun cd => ?_
    case refine_2 =>
      rw [ite_eq_left (hu.aD.mp (Decidable.not_not.mp cd))]
      exact wp_pure ⟨rfl, hS'⟩
    have hD : u.a ≠ D := fun e => cd (hu.aD.mpr e)
    rw [ite_eq_right hD]
    have uk : u.k < 2 ^ 32 := by have := hu.k; omega
    refine wp_popS (wp_seqI (fun vs s2 => s2 = s1.dec ∧ vs = exw (exu u) :: nw u.a :: nw u.g.length :: pt nb (l1 ++ u :: l2) :: pt nb l1 :: nf :: nb :: na :: R) ?_ ?_)
    · refine wp_ite (fun c => wp_pure ⟨rfl, ?_⟩) fun c => ?_
      · have : exu u = [] := ite_eq_right fun q => q.1 ((nw0 hu.a32).mp c)
        rw [this]; rfl
      have c : u.a ≠ 0 := fun q => c ((nw0 hu.a32).mpr q)
      refine wp_ev (a := nw u.k) (by exact r2) (wp_ite (fun ck => wp_pure ⟨rfl, ?_⟩) fun ck => wp_pure ⟨rfl, ?_⟩)
      · have : exu u = [u.a] := ite_eq_left ⟨c, (nw0 uk).mp ck⟩
        rw [this]; rfl
      · have : exu u = [] := ite_eq_right fun q => ck ((nw0 uk).mpr q.2)
        rw [this]; rfl
    rintro vs s2 ⟨rfl, rfl⟩
    have hg0 := glen (l1 := l1) (l2 := l2) (t := u)
    have ea : (pt nb l1 + 12).toNat = nb.toNat + 4 + 4 * (enc l1).length + 12 := by
      unfold pt; rw [slot4_12, slot4_add, slot4_toNat (n := (enc l1).length + 3) (by omega) (Nat.le_refl _)]; omega
    refine wp_ev (a := nw (4 * (enc ts).length)) (by exact (hna.keep hS.fr hP.al hal hlo hb).len) (wp_popS ?_)
    exact imt_wp hX hdb hP hB hna hal hlo hb hts hu hD r4' (by omega) (by omega) hS' fun T s3 h3 => ⟨rfl, h3⟩
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.cp_wp
#print axioms ConPanqueque.Lift.Nf.mrg_wp
#print axioms ConPanqueque.Lift.Nf.imu_wp
