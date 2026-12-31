import ConPanqueque.Lift.Checker.BkJe

/-!
# one constructor of a class, its entries and its fields' kinds

**`Kx.ccEntries`** (`ind_cc_entries`: the class's entries of one constructor), **`Kx.ccKinds`** (`ind_cc_kinds` is `classFieldsOf`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### Pure facts -/

theorem filter_take_succ {α : Type} (p : α → Bool) (l : List α) {i : Nat} (h : i < l.length) : (l.take (i + 1)).filter p = (l.take i).filter p ++ if p l[i] = true then [l[i]] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.filter_append, Option.toList_some, List.filter_cons, List.filter_nil]

/-- The entries of the constructor `n`. -/
def enIx (tbl : List NestCtorNf) (n : Name) (ix : List Nat) : List Nat := ix.filter fun i => (tbl.getD i default).ctor == n

/-- The class that the last hypothesis names, plus one. -/
def ihW (l : List (Nat × Nat)) : W := (l.getLast?.map fun p => nw (p.2 + 1)).getD 0

theorem ihW_snoc (l : List (Nat × Nat)) (a : Nat × Nat) : ihW (l ++ [a]) = nw (a.2 + 1) := by unfold ihW; rw [List.getLast?_concat]; rfl

/-- The words of a kind. -/
def kdC : ClassField → Nat
  | .ordinary => 0
  | .recursive t _ => t + 1
def kdT : ClassField → Nat
  | .ordinary => 0
  | .recursive _ n => n

/-- The number of recursive fields. -/
def kdN (ks : List ClassField) : Nat := (ks.filter fun k => kdC k != 0).length

theorem ad8 {p : W} {i : Nat} (hi : 2 * i < 2 ^ 32) : p + nw i <<< (3 : Nat) = ad4 p (2 * i) ∧ p + nw i <<< (3 : Nat) + 4 = ad4 p (2 * i + 1) := by
  have e : ∀ {j : Nat} (h : j < 2 ^ 32) (k : Nat), k ≤ 3 → (nw j <<< k : W).toNat = j * 2 ^ k := fun h k hk => by
    rw [BitVec.toNat_shiftLeft, nw_toNat h, Nat.shiftLeft_eq]
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt h) this) (by decide))
  have a1 : (nw i <<< (3 : Nat) : W) = nw (2 * i) <<< (2 : Nat) := BitVec.eq_of_toNat_eq (by rw [e (by omega) 3 (by decide), e hi 2 (by decide)]; omega)
  have a2 : (nw (2 * i) <<< (2 : Nat) + 4 : W) = nw (2 * i + 1) <<< (2 : Nat) := by
    by_cases h : 2 * i + 1 < 2 ^ 32
    · refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_add, e hi 2 (by decide), e h 2 (by decide), show (4 : W).toNat = 4 from rfl]; omega
    · omega
  refine ⟨by rw [a1]; rfl, ?_⟩
  rw [a1, BitVec.add_assoc, a2]; rfl

/-- The variables of an opening. -/
def fvL (ds : List (Nat × Expr)) : List Expr := ds.map fun d => .fvar d.1 d.2

theorem fvL_len {ds : List (Nat × Expr)} : (fvL ds).length = ds.length := List.length_map _

theorem fvL_get {ds : List (Nat × Expr)} {i : Nat} (h : i < ds.length) : (fvL ds)[i]'(by rw [fvL_len]; exact h) = .fvar ds[i].1 ds[i].2 := List.getElem_map ..

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- A half word below the bound of a step stays. -/
theorem Kx.Le.hwB {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {a : W} (h4 : a.toNat % 4 = 0) (h1 : 283467841536 ≤ a.toNat) (h2 : a.toNat < k) (h3 : a.toNat < x.top) : ld32 C s'.mem a = ld32 C s.mem a := by
  have hx := x.th; have e8 := align8_toNat a
  exact ld32_congr h4 (h.ar _ (by unfold Arn; omega) (by omega))

theorem Kx.Le.waB {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {n : Nat} {f : Nat → W} (hw : x.Wa p n f) (hb : p.toNat + 4 * n ≤ k) : y.Wa p n f := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
  have hx := x.th
  refine ⟨⟨h1, h2, Nat.le_trans h3 h.top⟩, fun j hj => ?_⟩
  have e := ad4_toNat (p := p) (i := j) (by omega)
  exact (h.hwB (by omega) (by omega) (by omega) (by omega)).trans (h4 j hj)

theorem Kx.Le.nm0B {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {names : List Name} (hd : x.Nm0 p names) (hb : names = [] ∨ p.toNat + 4 * names.length ≤ k) : y.Nm0 p names := by
  refine hb.elim .inl fun hb => hd.imp_right fun ⟨⟨h1, h2, h3⟩, h4⟩ => ?_
  have hx := x.th
  refine ⟨⟨h1, h2, Nat.le_trans h3 h.top⟩, fun j hj => ?_⟩
  have e := ad4_toNat (p := p) (i := j) (by omega)
  obtain ⟨w, w1, w2⟩ := h4 j hj
  exact ⟨w, (h.hwB (by omega) (by omega) (by omega) (by omega)).trans w1, h.nm w2⟩

theorem Kx.D.fvT {x : Kx V G g0 s} {N : W} {i : Nat} {T : Expr} (h : x.D N (.fvar i T)) : ∃ b, ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ x.D b T := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  cases v with
  | fvar e1 g1 o1 h1 => exact ⟨b, r.b, h1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_cc_entries`.** -/
theorem Kx.ccEntries (x : Kx V G g0 s) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hK : x.Wks H st l t) {c : Nat} (hc : c < 2 ^ 20) {ix : List Nat} (hI : x.NfI c ix) (hix : ∀ i ∈ ix, i < st.ctorNfs.size) {b : W} {n : Name} (hb : x.Nm b n)
    {p : W} (hp : x.Buf p (ix.length + 1)) (p8 : p.toNat % 8 = 0) (hd : (s.mem (cxN c + 8)).toNat + 4 * ix.length ≤ p.toNat) :
    wp (Nm.l_ind_cc_entries C (nw c) b p) (fun w s' => ∃ y : Kx V G g0 s', x.Le p.toNat NoW y ∧ y.top = x.top ∧ w = nw (enIx st.ctorNfs.toList n ix).length ∧ y.Wa p (enIx st.ctorNfs.toList n ix).length fun j => nw ((enIx st.ctorNfs.toList n ix).getD j 0)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨i1, i2, i3⟩ := hI
  have hN := hK.nl; have hx := x.th; have hp3 := hp.2.2; have hp2 := hp.2.1
  dsimp only [Nm.l_ind_cc_entries, Nm.s_ind_cc_entries]
  have a0 := cxN_nat hc (o := 0) (by decide)
  have a8 := cxN_nat hc (o := 8) (by decide)
  have z8 : (8 : W).toNat = 8 := rfl
  refine wp_ev ((congrArg (ld32 C s.mem) (BitVec.add_zero (cxN c))).trans i1) (wp_ev (ld64_dom (G.hA _ (by show (cxN c + 8).toNat % 8 = 0; omega) (by show 2 ^ 30 ≤ (cxN c + 8).toNat; omega) (by show (cxN c + 8).toNat < _; omega))) (wp_retS (wp_seqS ?_)))
  show wp (PM.while _ _ [0, 0, s.mem (cxN c + 8), nw ix.length, nw c, b, p]) _ _ _
  generalize s.mem (cxN c + 8) = nf at *
  have hle : ∀ i, (enIx st.ctorNfs.toList n (ix.take i)).length ≤ i := fun i => Nat.le_trans (List.filter_sublist).length_le (List.length_take_le ..)
  refine wp_count (a := 1) (b := 3) (n := ix.length) (by omega) (fun i vs s5 => i ≤ ix.length ∧ vs = [nw (enIx st.ctorNfs.toList n (ix.take i)).length, nw i, nf, nw ix.length, nw c, b, p] ∧ ∃ y : Kx V G g0 s5, x.Le p.toNat NoW y ∧ y.top = x.top ∧
      ∀ j, j < (enIx st.ctorNfs.toList n (ix.take i)).length → ld32 C s5.mem (ad4 p j) = some (nw ((enIx st.ctorNfs.toList n (ix.take i)).getD j 0)))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, y1, y2, y3⟩
    have := hle ix.length
    rw [List.take_length] at y3 this ⊢
    exact wp_pure ⟨y, y1, y2, rfl, ⟨hp.1, hp.2.1, by rw [y2]; omega⟩, y3⟩
  rintro i vs s5 hi ⟨-, rfl, y, y1, y2, y3⟩
  have hli := hle i
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) (by omega)
  have hsn := filter_take_succ (fun i => (st.ctorNfs.toList.getD i default).ctor == n) ix hi
  have hxi := hix ix[i] (List.getElem_mem hi)
  have v1 := (xd.waB i3 hd).2 i hi
  rw [show ix.getD i 0 = ix[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl] at v1
  obtain ⟨cw, -, -, -, -, f1, f2, -⟩ := hK.nf ix[i] hxi
  have an := nfA_nat (i := ix[i]) (by omega)
  have f1' : ld32 C s5.dec.mem (nfA ix[i]) = some cw := (xd.half (by omega) (by omega) fun _ q => q.elim).trans f1
  refine wp_ev (by exact v1) (wp_ev (by exact f1') (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => ?_))))
  · have q : cw = b := q
    have hq : ((st.ctorNfs.toList.getD ix[i] default).ctor == n) = true := by
      rw [show st.ctorNfs.toList.getD ix[i] default = st.ctorNfs[ix[i]] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hxi)]; rfl]
      exact beq_iff_eq.2 ((x.nm_iff f2 hb).1 q)
    have hsn : enIx st.ctorNfs.toList n (ix.take (i + 1)) = enIx st.ctorNfs.toList n (ix.take i) ++ [ix[i]] := by unfold enIx; rw [hsn, ite_eq_left hq]
    generalize enIx st.ctorNfs.toList n (ix.take i) = L at *
    obtain ⟨m', k1, k2, k3, z', k4, k5⟩ := y.dec.wst (n := ix.length + 1) ⟨hp.1, hp.2.1, by show _ ≤ y.top; omega⟩ (j := L.length) (by omega) (v := nw ix[i]) (by rw [nw_toNat (by omega)]; omega)
    refine wp_upd (by exact k1) (wp_pure ?_)
    show wp _ _ _ _
    refine wp_pure ⟨hi, by rw [hsn, List.length_append, List.length_singleton, ← e1, ← e1]; rfl, z', (y1.trans (y.le_dec (k := p.toNat) (Z := NoW)) (Nat.le_refl _)).trans (k4 NoW) (by omega), k5.trans y2, ?_⟩
    rw [hsn]
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hje : j = L.length
    · subst hje
      rw [show (L ++ [ix[i]]).getD L.length 0 = ix[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl]
      exact k2
    · have hj' : j < L.length := by omega
      have n1 := ad4_toNat (p := p) (i := j) (by omega)
      have n2 := ad4_toNat (p := p) (i := L.length) (by omega)
      rw [show (L ++ [ix[i]]).getD j 0 = L.getD j 0 by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']]
      exact (k3 _ (by omega) fun e => by have := congrArg BitVec.toNat e; omega).trans (y3 j hj')
  · have hq : ¬ ((st.ctorNfs.toList.getD ix[i] default).ctor == n) = true := by
      rw [show st.ctorNfs.toList.getD ix[i] default = st.ctorNfs[ix[i]] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hxi)]; rfl]
      exact fun h => q ((x.nm_iff f2 hb).2 (beq_iff_eq.1 h))
    have hsn : enIx st.ctorNfs.toList n (ix.take (i + 1)) = enIx st.ctorNfs.toList n (ix.take i) := by unfold enIx; rw [hsn, ite_eq_right hq, List.append_nil]
    refine wp_pure ?_
    show wp _ _ _ _
    exact wp_pure ⟨hi, by rw [hsn, ← e1]; rfl, y.dec, y1.trans y.le_dec (Nat.le_refl _), y2, by rw [hsn]; exact y3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The hypotheses for the field `i`.** -/
theorem Kx.ihLoop (x : Kx V G g0 s) {q : W} {ihs : List (Nat × Nat)} (h : x.IhR q ihs) (hn : ihs.length < 2 ^ 32) {i : Nat} (hi : i < 2 ^ 32) {l : List W} {ty c1 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 : St σ, s2.mem = s.mem → s2.ffi = s.ffi → Q (.norm (nw ihs.length :: ihW (ihs.filter (·.1 == i)) :: nw (ihs.filter (·.1 == i)).length :: ty :: c1 :: nw i :: nw ihs.length :: q :: l)) s2) :
    wp (PM.while (fun x1 x2 => some (if x1.getD 0 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 0 0 <<< (3 : Nat))) fun v => (if v = x.getD 5 0 then PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 0 0 <<< (3 : Nat) + 4)) fun y => PM.pure (SR.norm ((x.set 2 (x.getD 2 0 + 1)).set 1 (y + 1))) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))
      (0 :: 0 :: 0 :: ty :: c1 :: nw i :: nw ihs.length :: q :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨-, -, -, h4⟩ := h
  refine wp_count (a := 0) (b := 6) (n := ihs.length) hn (fun j vs s5 => j ≤ ihs.length ∧ vs = nw j :: ihW ((ihs.take j).filter (·.1 == i)) :: nw ((ihs.take j).filter (·.1 == i)).length :: ty :: c1 :: nw i :: nw ihs.length :: q :: l ∧ s5.mem = s.mem ∧ s5.ffi = s.ffi)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, rfl⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y1, y2⟩
    rw [List.take_length]; exact hQ _ y1 y2
  rintro j vs s5 hj ⟨-, rfl, y1, y2⟩
  obtain ⟨g1, g2, g3, g4⟩ := h4 j hj
  have hsn := filter_take_succ (fun p : Nat × Nat => p.1 == i) ihs hj
  refine wp_ev (a := nw ihs[j].1) (by show ld32 C s5.mem _ = _; rw [y1]; exact g1) (wp_seqS (wp_ite (fun q => ?_) fun q => ?_))
  · have q : ihs[j].1 = i := nw_inj g3 hi q
    rw [ite_eq_left (beq_iff_eq.2 q)] at hsn
    refine wp_ev (a := nw ihs[j].2) (by show ld32 C s5.mem _ = _; rw [y1]; exact g2) (wp_pure ?_)
    show wp _ _ _ _
    refine wp_pure ⟨hj, ?_, y1, y2⟩
    rw [hsn, ihW_snoc, List.length_append, List.length_singleton, ← e1, ← e1, ← e1]; rfl
  · have q : ¬ ihs[j].1 = i := fun e => q (congrArg nw e)
    rw [ite_eq_right fun h => q (beq_iff_eq.1 h), List.append_nil] at hsn
    refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ⟨hj, ?_, y1, y2⟩
    rw [hsn, ← e1]; rfl

/-- **The kinds `ks` lie at `p`.** -/
def Kx.KdA (x : Kx V G g0 s) (p : W) (ks : List ClassField) : Prop := ∃ f, x.Wa p (2 * ks.length) f ∧ ∀ j (h : j < ks.length), f (2 * j) = nw (kdC ks[j]) ∧ f (2 * j + 1) = nw (kdT ks[j]) ∧ kdC ks[j] < 2 ^ 32 ∧ kdT ks[j] < 2 ^ 32

theorem kdN_snoc (ks : List ClassField) (k : ClassField) : kdN (ks ++ [k]) = kdN ks + if kdC k = 0 then 0 else 1 := by
  unfold kdN
  rw [List.filter_append, List.length_append]
  by_cases h : kdC k = 0 <;> simp [h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_cc_kinds`** is `classFieldsOf`. -/
theorem Kx.ccKinds (x : Kx V G g0 s) {names : List Name} {pn : W} (hp : s.mem 292057776272 = pn) (hp2 : x.Nm0 pn names) (hk : s.mem 292057776128 = nw names.length)
    {lo : Nat} {p : W} {sl : List ClassSlot} (hq : s.mem 292057776448 = p) (hT : x.SlT lo p sl) {si : Nat} (hs : si < sl.length) {c : Nat} {K : Name} {ihs : List (Nat × Nat)} (he : sl[si] = .minor c K ihs) (hN : ∀ p ∈ ihs, p.2 < 2 ^ 31)
    {a : W} {ds : List (Nat × Expr)} (ha : x.Ts a (fvL ds)) (hn : ds.length < 2 ^ 31) {d : W} (hd : x.Buf d (2 * ds.length)) (d8 : d.toNat % 8 = 0) (hda : a.toNat + 4 * ds.length ≤ d.toNat) (hdq : (s.mem (soA p si + 16)).toNat + 8 * ihs.length ≤ d.toNat) (hdn : names = [] ∨ pn.toNat + 4 * names.length ≤ d.toNat) :
    wp (Nm.l_ind_cc_kinds C (nw si) a (nw ds.length) d) (fun w s' => ∃ y : Kx V G g0 s', x.Le d.toNat NoW y ∧ y.top = x.top ∧ ∃ ks : List ClassField, ks.length = ds.length ∧ (∀ j (h : j < ds.length) (h' : j < ks.length), fkOf names ihs j (.fvar ds[j].1 ds[j].2) = some ks[j]) ∧ y.KdA d ks ∧ w = nw (kdN ks)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hx := x.th; have hd3 := hd.2.2; have hd2 := hd.2.1
  dsimp only [Nm.l_ind_cc_kinds, Nm.s_ind_cc_kinds]
  have c448 : ld64 C s.mem 292057776448 = some p := (x.dm _ _ (by decide)).trans (congrArg some hq)
  obtain ⟨-, r2, r3⟩ := hT.wd (.refl x) hs
  have hO := hT.2.2.2.2 si hs
  rw [he] at hO
  obtain ⟨-, -, -, ⟨q, h16, hI, -⟩, h24, hln⟩ := hO
  rw [h16] at hdq r3
  refine wp_ev c448 (wp_ev r3 (wp_ev c448 (wp_ev h24 (wp_retS (wp_seqS ?_)))))
  obtain ⟨f0, hf0⟩ := Kx.Wa.none hd
  refine wp_count (a := 1) (b := 6) (n := ds.length) (by omega) (fun i vs s5 => i ≤ ds.length ∧ ∃ (ks : List ClassField) (f : Nat → W) (y : Kx V G g0 s5), vs = [nw (kdN ks), nw i, nw ihs.length, q, nw si, a, nw ds.length, d] ∧ x.Le d.toNat NoW y ∧ y.top = x.top ∧
      ks.length = i ∧ (∀ j (h : j < ds.length) (h' : j < ks.length), fkOf names ihs j (.fvar ds[j].1 ds[j].2) = some ks[j]) ∧ y.Wa d (2 * ds.length) f ∧ ∀ j (h : j < ks.length), f (2 * j) = nw (kdC ks[j]) ∧ f (2 * j + 1) = nw (kdT ks[j]) ∧ kdC ks[j] < 2 ^ 32 ∧ kdT ks[j] < 2 ^ 32)
    (fun i vs s2 ⟨h, _, _, _, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, [], f0, x, rfl, .refl _, rfl, rfl, (fun j _ h => absurd h (Nat.not_lt_zero _)), hf0, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, ks, f, y, rfl, y1, y2, y3, y4, y5, y6⟩
    exact wp_pure ⟨y, y1, y2, ks, y3, y4, ⟨f, by rw [y3]; exact y5, y6⟩, rfl⟩
  rintro i vs s5 hi ⟨-, ks, f, y, rfl, y1, y2, y3, y4, y5, y6⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) (by omega)
  have hi' : i < (fvL ds).length := by rw [fvL_len]; exact hi
  obtain ⟨v, v1, v2⟩ := (xd.tsB ha (by rw [fvL_len]; exact hda)).ld hi'
  rw [fvL_get hi] at v2
  obtain ⟨ty, u1, u2⟩ := v2.fvT
  refine wp_ev (by exact v1) (wp_ev (by exact u1) (wp_popS (wp_seqS ?_)))
  have hI5 : y.dec.IhR q ihs := by
    obtain ⟨g1, g2, g3, g4⟩ := hI
    refine ⟨g1, g2, Nat.le_trans g3 xd.top, fun j hj => ?_⟩
    have e : (q + nw j <<< (3 : Nat)).toNat = q.toNat + 8 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    have e4 : (q + nw j <<< (3 : Nat) + 4).toNat = q.toNat + 8 * j + 4 := by rw [BitVec.toNat_add, e, show (4 : W).toNat = 4 from rfl]; omega
    rw [xd.hwB (by omega) (by omega) (by omega) (by omega), xd.hwB (by omega) (by omega) (by omega) (by omega)]
    exact g4 j hj
  refine y.dec.ihLoop hI5 hln (i := i) (by omega) (l := [nw si, a, nw ds.length, d]) (c1 := nw (kdN ks)) (ty := ty) fun s6 e6 e7 => ?_
  obtain ⟨z, hz, hzt⟩ : ∃ z : Kx V G g0 s6, (∀ k, y.dec.Le k NoW z) ∧ z.top = y.top := ⟨y.dec.still e6 e7, fun _ => y.dec.le_still e6 e7, rfl⟩
  have xz := y1.trans ((y.le_dec (k := d.toNat) (Z := NoW)).trans (hz _) (Nat.le_refl _)) (Nat.le_refl _)
  have cz : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776696 ∧ q.toNat % 8 = 0 → ld64 C s6.mem q = some (s.mem q) := fun q h => (z.dm _ _ ⟨h.1, by omega, h.2.2⟩).trans (congrArg some (xz.ps _ (by unfold Pst; omega) id))
  show wp _ _ _ _
  refine wp_ev ((cz 292057776272 (by decide)).trans (congrArg some hp)) (wp_ev ((cz 292057776128 (by decide)).trans (congrArg some hk)) ?_)
  show wp (PM.call (Fd C Nm.prog _ [ty, pn, nw names.length, 0, 0]) _ _) _ _ _
  rw [Fd_xo_nest_occ G.hctx]
  have hnm : z.dec.Nm0 pn names := (xz.trans (z.le_dec (k := d.toNat) (Z := NoW)) (Nat.le_refl _)).nm0B hp2 hdn
  refine wp_call ((z.dec.nestOccW (names := names) (lo := 0) (hi := 0) (by decide) (Nat.le_refl _) (by decide) ((z.le_dec (k := 0) (Z := NoW)).den ((hz 0).den u2)) hnm).imp (fun w s7 ⟨hw, o, o1, o2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xo := xz.trans ((z.le_dec (k := d.toNat) (Z := NoW)).trans (o1 _) (Nat.le_refl _)) (Nat.le_refl _)
  have oty : o.D ty ds[i].2 := (o1 0).den ((z.le_dec (k := 0) (Z := NoW)).den ((hz 0).den u2))
  have hot : o.top = x.top := by rw [o2]; show z.top = _; rw [hzt, y2]
  have oW : o.Wa d (2 * ds.length) f := by
    have := y1; exact (o1 _).wa ((z.le_dec (k := z.top) (Z := NoW)).wa ((hz _).wa ((y.le_dec (k := y.top) (Z := NoW)).wa y5 (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)
  have hFl : (ihs.filter (·.1 == i)).length ≤ ihs.length := List.length_filter_le ..
  have hFm : ∀ p ∈ ihs.filter (·.1 == i), p.2 < 2 ^ 31 := fun p hp => hN p (List.mem_filter.1 hp).1
  have hkN : kdN ks ≤ i := y3 ▸ List.length_filter_le ..
  refine wp.imp (Q := fun r s8 => ∃ (k : ClassField) (w1 w2 w3 : W) (o' : Kx V G g0 s8), r = SR.norm [nw (kdT k), w1, w2, nw (kdC k), w3, ty, nw (kdN (ks ++ [k])), nw i, nw ihs.length, q, nw si, a, nw ds.length, d] ∧ (∀ k, o.Le k NoW o') ∧ o'.top = o.top ∧
      fkOf names ihs i (.fvar ds[i].1 ds[i].2) = some k ∧ kdC k < 2 ^ 32 ∧ kdT k < 2 ^ 32) ?_ ?_ fun _ _ _ q => q
  · unfold fkOf
    show wp _ _ _ _
    rw [show (Expr.fvar ds[i].1 ds[i].2).fvarTypeD = ds[i].2 from rfl]
    generalize ihs.filter (·.1 == i) = F at *
    refine wp_ite (fun w0 => ?_) fun w0 => ?_
    · refine wp_ite (fun h0 => wp_pure ?_) fun _ => wp_throw (G.hE _ _)
      have h0 : nw F.length = 0 := h0
      obtain rfl : F = [] := List.length_eq_zero_iff.1 (nw_inj (a := F.length) (b := 0) (by omega) (by decide) h0)
      rw [obw0.1 (hw.symm.trans w0)]
      exact ⟨.ordinary, _, _, _, o, by rw [kdN_snoc]; rfl, fun _ => .refl _, rfl, rfl, by decide, by decide⟩
    · refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun h0 => ?_
      have h0 : nw F.length = nw 1 := Classical.not_not.1 h0
      obtain ⟨⟨fi, t⟩, rfl⟩ := List.length_eq_one_iff.1 (nw_inj (a := F.length) (b := 1) (by omega) (by decide) h0)
      have ht := hFm _ (.head _)
      have hpb := o.pis_lo rfl _ oty
      refine wp_seqS (o.callR (o.dec.piCount ((o.le_dec (k := 0) (Z := NoW)).den oty)) fun w4 s8 o' p1 p2 p3 p4 => wp_pure ?_)
      subst p4
      rw [show ds[i].2.nestOcc names 0 0 = true from (Bool.not_eq_false _).mp fun h => w0 (hw.trans (obw0.2 h))]
      refine wp_pure ⟨.recursive t ds[i].2.piBinders.1.length, _, _, _, o', by rw [kdN_snoc, ite_eq_right (show ¬ kdC (ClassField.recursive t ds[i].2.piBinders.1.length) = 0 from Nat.succ_ne_zero _), ← e1]; rfl, fun k => p1 k NoW, p2, rfl, by show t + 1 < _; omega, by show ds[i].2.piBinders.1.length < _; omega⟩
  rintro _ s8 ⟨k, w1, w2, w3, o', rfl, p1, p2, p3, p4, p5⟩
  show wp _ _ _ _
  obtain ⟨a1, a2⟩ := ad8 (p := d) (i := i) (by omega)
  have oW' := (p1 o.top).wa oW (Nat.le_refl _)
  obtain ⟨m', k1, -, z1, k4, k5, k6⟩ := oW'.put (j := 2 * i) (by omega) (v := nw (kdC k)) (by rw [nw_toNat p4]; exact p4)
  obtain ⟨m'', j1, -, z2, j4, j5, j6⟩ := k6.put (j := 2 * i + 1) (by omega) (v := nw (kdT k)) (by rw [nw_toNat p5]; exact p5)
  refine wp_upd (by rw [← a1] at k1; exact k1) (wp_upd (by rw [← a2] at j1; exact j1) (wp_pure ?_))
  have wd : d.toNat / 8 * 8 = d.toNat := by omega
  have k4 := k4 NoW; have j4 := j4 NoW
  rw [wd] at k4 j4
  refine ⟨hi, ks ++ [k], _, z2, by rw [← e1]; rfl, ((xo.trans (p1 _) (Nat.le_refl _)).trans k4 (Nat.le_refl _)).trans j4 (Nat.le_refl _), by rw [j5, k5, p2, hot], by rw [List.length_append, y3]; rfl, ?_, j6, ?_⟩
  · intro j hj hj'
    rw [List.length_append, List.length_singleton] at hj'
    by_cases hje : j < ks.length
    · rw [List.getElem_append_left hje]; exact y4 j hj hje
    · obtain rfl : j = i := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [y3, Nat.sub_self, List.getElem_singleton]; exact p3
  · intro j hj'
    rw [List.length_append, List.length_singleton] at hj'
    by_cases hje : j < ks.length
    · rw [List.getElem_append_left hje]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact y6 j hje
    · obtain rfl : j = i := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [y3, Nat.sub_self, List.getElem_singleton]
      rw [ite_eq_right (by omega), ite_true, ite_true]
      exact ⟨rfl, rfl, p4, p5⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ccEntries
#print axioms ConPanqueque.Lift.Front.Kx.ccKinds
