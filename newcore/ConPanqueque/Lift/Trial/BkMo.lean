import ConPanqueque.Lift.Trial.BkMn
import ConPanqueque.Lift.Trial.BkCc
import ConPanqueque.Lift.Trial.PbPack
import ConPanqueque.Lift.Trial.PqCv

/-!
# Trial: a list of level parameters, in the comparison with a pinned block

The names of a constant's level parameters are copied to a small area (**`Kx.tmpLoop`**), are compared with each other (**`Kx.tmpNodup`**), and become a list of levels (**`Kx.tmpParams`**, `pn_params`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN QP2)
open NM.Blk
open ConPanqueque.Lift.Txt (wp_for)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **Words of the gates' area change**: nothing that the state knows. -/
theorem Kx.scrB (x : Kx V G g0 s) (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, ¬ BuW q → s'.mem q = s.mem q) : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.P = x.P := by
  obtain ⟨Q', q1, -, -⟩ := x.Q.scr (Z := BuW) hφ hm fun q hq => .inl (by unfold BuW at hq; unfold RkW; omega)
  have hv : ∀ q, BvW q → s'.mem q = s.mem q := fun q h => hm q fun c => by unfold BvW at h; unfold BuW at c; omega
  refine ⟨⟨x.g, x.sg, x.P, Q', x.top, x.qp, fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => hv a ?_, (hv _ (by unfold BvW; decide)).trans x.topE, x.t8, x.tl, x.th⟩,
    fun k => ⟨q1.mono fun q hq => .inr (.inr (.inl hq)), fun _ p => p, Nat.le_refl _, fun q h _ => hv q (.arn h), fun q h _ => hv q h.bk⟩, rfl, rfl⟩
  have := mOwn ht ha
  unfold BvW; omega

/-- A half word is written there. -/
theorem Kx.stB (x : Kx V G g0 s) {a : W} (v : W) (h4 : a.toNat % 4 = 0) (h1 : 300647743744 ≤ a.toNat) (h2 : a.toNat < 300647841792) : ∃ m', ConPanqueque.Lift.st32 C s.mem a v = some m' ∧ ld32 C m' a = some (lo32 v) ∧
    (∀ b : W, b.toNat % 4 = 0 → b ≠ a → ld32 C m' b = ld32 C s.mem b) ∧ (∀ q, ¬ BuW q → m' q = s.mem q) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.P = x.P := by
  have a8 := align8_toNat a
  obtain ⟨m', v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s.mem) (a := a) v h4 (G.hA _ (by omega) (by omega) (by omega))
  have o : ∀ q, ¬ BuW q → m' q = s.mem q := fun q hq => v4 q fun c => hq (by rw [c]; unfold BuW; omega)
  exact ⟨m', v1, v2, v3, o, x.scrB (s' := ⟨m', s.clock, s.ffi⟩) (.refl _) o⟩

/-- **`ll_mk` on levels**, from any array. -/
theorem Kx.llvA (x : Kx V G g0 s) {p : W} {ws : List W} {us : List Level} (a1 : ArgsAt C s.mem p ws) (a2 : 283467841536 ≤ p.toNat) (a3 : p.toNat + 4 * ws.length ≤ 335007449088) (hl : ws.length = us.length)
    (hu : ∀ j (h1 : j < ws.length) (h2 : j < us.length), x.Lv ws[j] us[j]) (hn : us.length < 2 ^ 28) : wp (Nm.l_ll_mk C p (nw us.length) 0) (x.Ret NoW fun w _ y => y.Ls w us) X s := by
  have nl := nl_lt x.Q
  let js : List Nat := ws.map (·.toNat)
  have hjl : js.length = ws.length := List.length_map _
  have hjs : ∀ j (h1 : j < ws.length) (h2 : j < us.length), ws[j].toNat < x.Q.fs.atoms.nl ∧ x.Q.fs.atoms.lvl ws[j].toNat = us[j] := fun j h1 h2 => by
    obtain ⟨i, e, i1, i2⟩ := hu j h1 h2
    rw [e, nw_toNat (by omega)]; exact ⟨i1, i2⟩
  have ews : js.map nw = ws := by
    show (ws.map (·.toNat)).map nw = ws
    rw [List.map_map]
    exact (List.map_congr_left fun w _ => (show nw w.toNat = w from (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _))).trans (List.map_id _)
  have elv : js.map x.Q.fs.atoms.lvl = us := List.ext_getElem (by rw [List.length_map, hjl, hl]) fun j h1 h2 => by
    rw [List.getElem_map, List.getElem_map]
    exact (hjs j (by rw [← hjl]; simpa using h1) h2).2
  have hin : ∀ i ∈ js, i < x.Q.fs.atoms.nl := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    rw [List.getElem_map]
    exact (hjs j (by rw [← hjl]; exact hj) (by omega)).1
  have key := x.Q.inv.llmkN (p := p) (xs := js) (by rw [ews]; exact a1) (fun i hi => ⟨hin i hi, Nat.lt_trans (hin i hi) nl⟩) (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
  rw [show js.length = us.length by omega] at key
  refine key.imp (fun w s2 ⟨f6, ls, a6, ty6, e1, l26, l1, l2, n1, l3, x6, o6, i6⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, q2⟩ := x.Q.atoms f6 x6 o6 i6
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ (Z := NoW) (R := And2 (And2 NoR XoT) fun _ _ Q => ls < Q.fs.atoms.nls ∧ Q.fs.atoms.lvls ls = us ∧ LvL Q.fs.atoms ls) (P := fun _ => True) (L := [])
    ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, by show ls < Q'.fs.atoms.nls ∧ Q'.fs.atoms.lvls ls = us ∧ LvL Q'.fs.atoms ls; rw [q2]; exact ⟨l1, by rw [l2, elv], js, fun i hi => by rw [n1]; exact hin i hi, by rw [l2, l3]⟩⟩, fun _ h => nomatch h⟩ (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, ls, e1, h5.2.1, h5.2.2.1, h5.2.2.2⟩

/-! ### The small area -/

/-- The small area for names. -/
abbrev tmpP : W := 300647743808
/-- … and the one for levels. -/
abbrev lpsP : W := 300647744000

theorem tmpP_nat {j : Nat} (h : j ≤ 64) : (ad4 tmpP j).toNat = 300647743808 + 4 * j := ad4_toNat (by rw [show tmpP.toNat = 300647743808 from rfl]; omega)
theorem lpsP_nat {j : Nat} (h : j ≤ 64) : (ad4 lpsP j).toNat = 300647744000 + 4 * j := ad4_toNat (by rw [show lpsP.toNat = 300647744000 from rfl]; omega)

/-- **The first `n` names of `ps` are in the small area.** -/
def Kx.Tmp (x : Kx V G g0 s) (ps : List Name) (n : Nat) : Prop := ∀ j (h : j < ps.length), j < n → ∃ v, ld32 C s.mem (ad4 tmpP j) = some v ∧ x.Nj v ps[j]

theorem Kx.Nj.w32 {x : Kx V G g0 s} {v : W} {n : Name} (h : x.Nj v n) : v.toNat < 2 ^ 32 := by obtain ⟨k, rfl, hk, -⟩ := h; rw [nw_toNat (by omega)]; omega

theorem Kx.Nj.uniq {x : Kx V G g0 s} {v : W} {n n' : Name} (h : x.Nj v n) (h' : x.Nj v n') : n = n' := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨j', h1', h2', h3'⟩ := h'
  obtain rfl : j = j' := nw_inj (by omega) (by omega) (h1.symm.trans h1')
  exact h3.symm.trans h3'

theorem Kx.Nj.same {x : Kx V G g0 s} {v v' : W} {n : Name} (h : x.Nj v n) (h' : x.Nj v' n) : v = v' := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨j', h1', h2', h3'⟩ := h'
  rw [h1, h1', x.Q.inv.inj.name _ _ (h3.trans h3'.symm)]

theorem Kx.Le.nj {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {n : Name} (hd : x.Nj w n) : y.Nj w n := by
  obtain ⟨j, h1, h2, h3⟩ := hd
  exact ⟨j, h1, h2, by rw [h.q.name]; exact h3⟩

/-- The words of the packed blocks. -/
def PbZ (q : W) : Prop := 301721452544 ≤ q.toNat ∧ q.toNat < 303063629824

theorem PbZ.vol {q : W} (h : PbZ q) (h' : q.toNat < 302795194368) : ¬ VolA q := by
  unfold PbZ at h
  rintro (h1 | (h1 | h1) | h1 | h1)
  · unfold BvW at h1; omega
  · rcases h1 with h1 | (h1 | h1) | h1
    · have := h1.num; omega
    · have := rwOwn_num h1; omega
    · have := pnOwn_num h1; omega
    · omega
  · subst h1; revert h; decide
  · unfold BuW at h1; omega
  · unfold StX at h1; omega

theorem Kx.Le.pb {k : Nat} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k NoW y) {q : W} (hq : PbZ q) : s'.mem q = s.mem q := by
  by_cases c : q.toNat < 302795194368
  · refine h.q.mem q (fun q1 => ?_) (hq.vol c) (by unfold PbZ at hq; unfold AreaG; omega)
    unfold QuW at q1; unfold PbZ at hq
    rcases q1 with q1 | q1 | q1 | q1 | q1
    · have q1 := q1.1; unfold NW at q1; omega
    · have := q1.num'; omega
    · omega
    · omega
    · omega
  · exact h.ps q (by unfold PbZ at hq; unfold Pst; omega) fun x => x

theorem Kx.Le.pb32 {k : Nat} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k NoW y) {q : W} (h4 : q.toNat % 4 = 0) (h1 : 301721452544 ≤ q.toNat) (h2 : q.toNat < 303063629824) : ld32 C s'.mem q = ld32 C s.mem q :=
  Memo.ld32_congr h4 (h.pb (by have := align8_toNat q; unfold PbZ; omega))

theorem shl_dist (a b : W) : (a + b) <<< (2 : Nat) = a <<< (2 : Nat) + b <<< (2 : Nat) := BitVec.shiftLeft_add_distrib

/-- **The names are copied.** -/
theorem Kx.tmpLoop (x : Kx V G g0 s) {ps : List Name} {a w : W} {k : Nat} {r : List W} (hr : r.getD k 0 = a) (h4 : (a + 8).toNat % 4 = 0) (h1 : 301721452544 ≤ (a + 8).toNat) (h2 : (a + 8).toNat < 303063629824) (hw' : ld32 C s.mem (a + 8) = some w) (hw : x.Nms w ps) (hl : ps.length ≤ 64) :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD (k + 2) 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (91268055040 + v <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (92341796864 + (v + x.getD 0 0) <<< (2 : Nat))) fun v =>
        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (300647743744 + 64 + x.getD 0 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))
      (0 :: nw ps.length :: r)) (fun q s' => q = .norm (nw ps.length :: nw ps.length :: r) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.P = x.P ∧ y.Tmp ps ps.length) X s := by
  refine wp_for (fun i vs s1 => vs = nw i :: nw ps.length :: r ∧ ∃ y : Kx V G g0 s1, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.P = x.P ∧ y.Tmp ps i) ps.length (by omega) ?_ ?_ ?_ ⟨rfl, x, fun _ => .refl _, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s1 ⟨rfl, -⟩; rfl
  · rintro i vs s1 hi ⟨rfl, y, y1, y2, y3, y4⟩
    have wy : y.Nms w ps := (y1 0).nms hw
    obtain ⟨o, o1, -, -, o4⟩ := y.nmsRow wy
    obtain ⟨v, v1, v2⟩ := o4 i hi
    have en := tmpP_nat (j := i) (by omega)
    have pl : 92341796864 + (o + nw i) <<< (2 : Nat) = ad4 (92341796864 + o <<< (2 : Nat)) i := by
      unfold ad4; rw [shl_dist, BitVec.add_assoc]
    refine wp_ev (a := w) (by show ld32 C s1.mem (r.getD k 0 + 8) = _; rw [hr]; exact ((y1 0).pb32 h4 h1 h2).trans hw') (wp_ev (a := o) o1 (wp_ev (a := v) (by show ld32 C s1.mem (92341796864 + (o + nw i) <<< (2 : Nat)) = _; rw [pl]; exact v1) ?_))
    obtain ⟨m', e1, e2, e3, e4, z, z1, z2, z3⟩ := y.dec.stB (a := ad4 tmpP i) v (by omega) (by omega) (by omega)
    refine wp_upd (m := m') e1 (wp_pure ⟨?_, z, fun k => ((y1 k).trans y.le_dec (Nat.le_refl _)).trans (z1 k) (Nat.le_refl _), z2.trans y2, z3.trans y3, fun j hj hji => ?_⟩)
    · show (nw i + 1) :: nw ps.length :: r = _
      rw [nwPl1]
    · have ej := tmpP_nat (j := j) (by omega)
      by_cases c : j = i
      · subst c
        exact ⟨v, e2.trans (congrArg some (lo32_of v2.w32)), (z1 0).nj (y.le_dec (k := 0) (Z := NoW) |>.nj v2)⟩
      · obtain ⟨v', a1, a2⟩ := y4 j hj (by omega)
        exact ⟨v', (e3 _ (by omega) (ne_of_toNat (by omega))).trans a1, (z1 0).nj (y.le_dec (k := 0) (Z := NoW) |>.nj a2)⟩
  · rintro vs s1 ⟨rfl, h⟩
    exact ⟨rfl, h⟩

/-- **`pn_nodup`** there. -/
theorem Kx.tmpNodup (x : Kx V G g0 s) {ps : List Name} (h : x.Tmp ps ps.length) (hl : ps.length ≤ 64) : wp (Nm.l_pn_nodup C tmpP (nw ps.length)) (x.Rd fun r => r ≠ 0 → Name.nodup ps = true) X s := by
  have h' : ∀ j, j < ps.length → ∃ v, ld32 C s.mem (ad4 tmpP j) = some v ∧ ∀ (hj : j < ps.length), x.Nj v ps[j] := fun j hj => by
    obtain ⟨v, v1, v2⟩ := h j hj hj; exact ⟨v, v1, fun _ => v2⟩
  let f : Nat → W := fun j => if hj : j < ps.length then (h' j hj).choose else 0
  have hf : ∀ j (hj : j < ps.length), ld32 C s.mem (ad4 tmpP j) = some (f j) ∧ x.Nj (f j) ps[j] := fun j hj => by
    have := (h' j hj).choose_spec
    simp only [f, dite_eq_left hj]; exact ⟨this.1, this.2 hj⟩
  have e : ((List.range ps.length).map f).length = ps.length := by rw [List.length_map, List.length_range]
  refine (nodup_wp (L := (List.range ps.length).map f) ⟨by rw [e, show tmpP.toNat = 300647743808 from rfl]; omega, fun i hi => ?_⟩ (by rw [e, nw_toNat (by omega)])).imp (fun r s1 ⟨m1, f1, r1⟩ => ⟨fun q => ?_, m1, f1⟩) fun _ _ _ q => q
  · rw [e] at hi
    rw [List.getElem_map, List.getElem_range]; exact (hf i hi).1
  · have nd := List.pairwise_iff_getElem.1 (r1 q)
    refine nameNodup_of (List.pairwise_iff_getElem.2 fun i j hi hj hij c => ?_)
    have := nd i j (by rw [e]; exact hi) (by rw [e]; exact hj) hij
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at this
    exact this ((hf i hi).2.same (by rw [c]; exact (hf j hj).2))

/-- **`pn_params`** there. -/
theorem Kx.tmpParams (x : Kx V G g0 s) {ps : List Name} (h : x.Tmp ps ps.length) (hl : ps.length ≤ 48) : wp (Nm.l_pn_params C tmpP (nw ps.length)) (x.Ret NoW fun w _ y => y.Ls w (ps.map .param)) X s := by
  dsimp only [Nm.l_pn_params, Nm.s_pn_params]
  refine wp_ite (fun e => absurd e (by rw [BitVec.lt_def, nw_toNat (by omega)]; exact Nat.not_lt.2 (Nat.le_trans hl (by decide)))) fun _ => wp_retS ?_
  refine wp_seqI (fun vs s1 => vs = [nw ps.length, tmpP, nw ps.length] ∧ ∃ (y : Kx V G g0 s1) (ws : List W), (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ ws.length = ps.length ∧
      ∀ j (h1 : j < ws.length) (h2 : j < ps.length), ld32 C s1.mem (ad4 lpsP j) = some ws[j] ∧ y.Lv ws[j] (.param ps[j])) ?_ ?_
  · refine wp_for (fun i vs s1 => vs = [nw i, tmpP, nw ps.length] ∧ ∃ (y : Kx V G g0 s1) (ws : List W), (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Tmp ps ps.length ∧ ws.length = i ∧
      ∀ j (h1 : j < ws.length) (h2 : j < ps.length), ld32 C s1.mem (ad4 lpsP j) = some ws[j] ∧ y.Lv ws[j] (.param ps[j])) ps.length (by omega) ?_ ?_ ?_ ⟨rfl, x, [], fun _ => .refl _, rfl, h, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
    · rintro i vs s1 ⟨rfl, -⟩; rfl
    · rintro i vs s1 hi ⟨rfl, y, ws, y1, y2, y3, hl', y4⟩
      obtain ⟨v, v1, k, rfl, hk, hk'⟩ := y3 i hi hi
      refine wp_ev (a := nw k) v1 ?_
      have hq := Blt.lvparam (Q0 := y.dec.dec.Q) (p := k) hk (y.dec.dec.via (Z := NoW) (L := []) (fun _ h => nomatch h)) (X := X)
      refine wp_call (hq.imp ?_ fun _ _ _ q => wp_throw q)
      intro w s2 q
      have rd : ∀ b : W, b.toNat % 4 = 0 → BuW (align8 b) → ld32 C s2.mem b = ld32 C s1.mem b := fun b h4 hb => by
        obtain ⟨_, _, _, -, h1, -, -⟩ := q
        refine Memo.ld32_congr h4 (h1.mem _ (fun q1 => ?_) (fun q1 => q1) (by unfold BuW at hb; unfold AreaG; omega))
        unfold QuW at q1; unfold BuW at hb
        rcases q1 with q1 | q1 | q1 | q1 | q1
        · have q1 := q1.1; unfold NW at q1; omega
        · have := q1.num'; omega
        · omega
        · omega
        · omega
      obtain ⟨z, z1, -, -, z2, h5⟩ := y.dec.dec.backQ q (fun _ h => h.elim) fun _ _ _ h => h.1.2
      have w32 : w.toNat < 2 ^ 32 := by
        obtain ⟨j, rfl, j1, -⟩ := h5.2; have := nl_lt z.Q; rw [nw_toNat (by omega)]; omega
      have en := lpsP_nat (j := i) (by omega)
      obtain ⟨m', e1, e2, e3, e4, u, u1, u2, u3⟩ := z.stB (a := ad4 lpsP i) w (by omega) (by omega) (by omega)
      have yz : ∀ k, y.Le k NoW z := fun k => (y.le_dec.trans y.dec.le_dec (Nat.le_refl _)).trans (z1 k) (Nat.le_refl _)
      have yu : ∀ k, y.Le k NoW u := fun k => (yz k).trans (u1 k) (Nat.le_refl _)
      refine wp_upd (m := m') e1 (wp_pure ⟨?_, u, ws ++ [w], fun k => (y1 k).trans (yu k) (Nat.le_refl _), u2.trans (z2.trans y2), fun j hj hj' => ?_, by rw [List.length_append, hl']; rfl, fun j h1 h2 => ?_⟩)
      · show [nw i + 1, tmpP, nw ps.length] = _
        rw [nwPl1]
      · obtain ⟨v', a1, a2⟩ := y3 j hj hj'
        have ej := tmpP_nat (j := j) (by omega)
        exact ⟨v', ((e3 _ (by omega) (ne_of_toNat (by omega))).trans (rd _ (by omega) (by have := align8_toNat (ad4 tmpP j); unfold BuW; omega))).trans a1, (yu 0).nj a2⟩
      · have ej := lpsP_nat (j := j) (by omega)
        by_cases c : j < i
        · obtain ⟨g1, g2⟩ := y4 j (by omega) h2
          rw [List.getElem_append_left (by omega)]
          exact ⟨((e3 _ (by omega) (ne_of_toNat (by omega))).trans (rd _ (by omega) (by have := align8_toNat (ad4 lpsP j); unfold BuW; omega))).trans g1, (yu 0).lv g2⟩
        · obtain rfl : j = i := by rw [List.length_append, hl'] at h1; have : j < i + 1 := h1; omega
          rw [List.getElem_append_right (by omega)]
          simp only [hl', Nat.sub_self, List.getElem_cons_zero]
          refine ⟨e2.trans (congrArg some (lo32_of w32)), (u1 0).lv ?_⟩
          have := h5.2
          rw [← hk']; exact this
    · rintro vs s1 ⟨rfl, y, ws, y1, y2, -, y3, y4⟩
      exact ⟨rfl, y, ws, y1, y2, y3, y4⟩
  · rintro _ s1 ⟨rfl, y, ws, y1, y2, hl', y4⟩
    have key := y.dec.llvA (X := X) (p := lpsP) (ws := ws) (us := ps.map .param) ⟨by decide, by rw [show lpsP.toNat = 300647744000 from rfl]; omega, fun j v hj => by
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      rw [show slot4 lpsP j = ad4 lpsP j by unfold slot4 ad4 nw; bv_omega]
      exact (y4 j h1 (by omega)).1⟩ (by decide) (by rw [show lpsP.toNat = 300647744000 from rfl]; omega) (by rw [List.length_map]; exact hl') (fun j h1 h2 => by
        rw [List.getElem_map]; exact (y4 j h1 (by simpa using h2)).2) (by rw [List.length_map]; omega)
    rw [List.length_map] at key
    refine wp_call (key.imp ?_ fun _ _ _ q => wp_throw q)
    rintro w s2 ⟨z, z1, z2⟩
    exact wp_pure ⟨z, (y1 _).trans (y.le_dec.trans z1 (Nat.le_refl _)) (Nat.le_of_eq y2.symm), z2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.llvA
#print axioms ConPanqueque.Lift.Front.Kx.tmpLoop
#print axioms ConPanqueque.Lift.Front.Kx.tmpNodup
#print axioms ConPanqueque.Lift.Front.Kx.tmpParams
