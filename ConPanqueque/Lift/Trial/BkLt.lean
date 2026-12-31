import ConPanqueque.Lift.Trial.BkIm
import ConPanqueque.Lift.Trial.GtSt

/-!
# Trial: steps that keep results in the block's rows

**`Kx.Lt k Z S`**: a later state; of the words that stay, those in `Z` may have changed; of the half words of the tables, those in `S`.  **`Kx.Lt.tab`**: the tables go on; **`Kx.wrow`**: one store in a row; **`Kx.wcel`**: one store in a cell.  **`Kx.lln`**: `ll_mk` on names; **`Kx.nms_iff`**: equal words are equal lists.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem TbA.pst {q : W} (h : TbA q) : Pst q := by unfold TbA at h; unfold Pst; omega
theorem TbA.nc {q : W} (h : TbA q) : ¬ TbC q := fun c => by
  unfold TbA at h
  rcases c with rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s'' : St σ}

/-- **Later, with results in the rows.** -/
structure Kx.Lt (k : Nat) (Z S : W → Prop) (x : Kx V G g0 s) (y : Kx V G g0 s') : Prop where
  le : x.Le k (fun q => Z q ∨ TbA q) y
  hw : ∀ b : W, b.toNat % 4 = 0 → TbA b → ¬ S b → ld32 C s'.mem b = ld32 C s.mem b

variable {k k' : Nat} {Z Z' S S' : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} {z : Kx V G g0 s''} {pl : Nat} {B : BlE}

theorem Kx.Lt.refl (x : Kx V G g0 s) : x.Lt k Z S x := ⟨.refl _, fun _ _ _ _ => rfl⟩

theorem Kx.Lt.trans (h : x.Lt k Z S y) (h' : y.Lt k' Z S z) (hk : k ≤ k') : x.Lt k Z S z :=
  ⟨h.le.trans h'.le hk, fun b b1 b2 b3 => (h'.hw b b1 b2 b3).trans (h.hw b b1 b2 b3)⟩

theorem Kx.Lt.mono (h : x.Lt k Z S y) (hk : k' ≤ k) (hz : ∀ q, Z q → Z' q) (hS : ∀ q, S q → S' q) : x.Lt k' Z' S' y :=
  ⟨h.le.mono hk fun q => .imp (hz q) id, fun b b1 b2 b3 => h.hw b b1 b2 fun q => b3 (hS b q)⟩

/-- A step that leaves the tables alone. -/
theorem Kx.Le.lt (h : x.Le k Z y) (hz : ∀ q, Z q → ¬ TbA q) : x.Lt k Z S y :=
  ⟨h.mono (Nat.le_refl _) fun _ => .inl, fun b b1 b2 _ => ld32_congr b1 (h.ps _ (by unfold TbA at b2; have := align8_toNat b; unfold Pst; omega) fun q => hz _ q (by unfold TbA at *; have := align8_toNat b; omega))⟩

theorem Kx.Le.ltN (h : x.Le k NoW y) : x.Lt k Z S y := (h.no (Z := fun _ => False) |>.lt fun _ q => q.elim).mono (Nat.le_refl _) (fun _ q => q.elim) fun _ q => q

theorem Kx.Lt.den (h : x.Lt k Z S y) {w : W} {t : Expr} (hd : x.D w t) : y.D w t := h.le.den hd
theorem Kx.Lt.nm (h : x.Lt k Z S y) {w : W} {n : Name} (hd : x.Nm w n) : y.Nm w n := h.le.nm hd
theorem Kx.Lt.top (h : x.Lt k Z S y) : x.top ≤ y.top := h.le.top
theorem Kx.Lt.p (h : x.Lt k Z S y) : ∀ m, y.P m → x.P m := h.le.p

/-- A word that stays. -/
theorem Kx.Lt.cel (h : x.Lt k Z S y) {q : W} (h1 : Pst q) (h2 : ¬ TbA q) (h3 : ¬ Z q) : s'.mem q = s.mem q := h.le.ps q h1 fun e => e.elim h3 h2

/-- **The tables go on.** -/
theorem Kx.Lt.tab (h : x.Lt k Z S y) (ht : x.Tab pl B) (hz : ∀ q, Z q → ¬ TbC q) (hS : ∀ b, S b → ¬ StA pl b) : y.Tab pl B :=
  ht.cong (fun d => h.den d) (fun d => h.nm d) (fun a ha => h.hw a ha.num.1 ha.num.2.1 fun q => hS a q ha)
    fun q hq => h.cel (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> (unfold Pst; decide)) (fun t => t.nc hq) fun q3 => hz q q3 hq

/-- **One store in a row**, or in the free part of the pool. -/
theorem Kx.wrow (x : Kx V G g0 s) {a : W} (v : W) (h4 : a.toNat % 4 = 0) (ha : TbA a) : ∃ m', ConPanqueque.Lift.st32 C s.mem a v = some m' ∧ ld32 C m' a = some (lo32 v) ∧
    ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ k Z, x.Lt k Z (fun b => b = a) y) ∧ y.top = x.top := by
  have ha' := ha
  unfold TbA at ha
  have e := align8_toNat a
  obtain ⟨m', e1, e2, e3, e4, y, h3, h5⟩ := x.st32P (k := x.top) v h4 (by omega) (by omega)
  refine ⟨m', e1, e2, y, fun k Z => ⟨?_, fun b b1 _ b3 => e3 b b1 b3⟩, h5⟩
  have h4 : x.Le x.top (fun q => Z q ∨ TbA q) y := h3.mono (Nat.le_refl _) fun q hq => .inr (by subst hq; unfold TbA; omega)
  exact { h4 with ar := fun q q1 q2 => e4 q fun q3 => by subst q3; unfold Arn at q1; omega }

/-- **One store in a cell of the block.** -/
theorem Kx.wcel (x : Kx V G g0 s) {a : W} (v : W) (h8 : a.toNat % 8 = 0) (ha : 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k (fun q => q = a) y) ∧ y.top = x.top := by
  have key := fun k => x.st64 (Z := fun q => q = a) (k := k) (a := a) (v := v) h8 (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun _ => rfl
  obtain ⟨e, y, y1, y2, -⟩ := key x.top
  exact ⟨e, y, fun k => { y1 with ar := fun q q1 _ => upd1_ne _ _ fun q3 => by subst q3; unfold Arn at q1; omega }, y2⟩

/-- A column of a table of rows. -/
def Col (T o n : Nat) (b : W) : Prop := ∃ i, i < n ∧ b.toNat = T + 64 * i + o

theorem Col.mono {T o n n' : Nat} {b : W} (h : Col T o n b) (hn : n ≤ n') : Col T o n' b := h.imp fun _ q => ⟨Nat.lt_of_lt_of_le q.1 hn, q.2⟩

/-- **The half words of a column.** -/
def ColF (C : Ctx) (m : W → W) (T o : W) (n : Nat) (f : Nat → W) : Prop := ∀ i, i < n → ld32 C m (T + nw i <<< (6 : Nat) + o) = some (f i)

/-- Which column a half word is in: tables, and places in a row. -/
theorem row_num {T : W} {i : Nat} {o : W} (hT : T = 292058824704 ∨ T = 292059873280 ∨ T = 292066164736) (hi : i < 65536) (hi2 : T ≠ 292066164736 → i < 16384) (ho : o.toNat < 64) :
    (T + nw i <<< (6 : Nat) + o).toNat = T.toNat + 64 * i + o.toNat ∧ (o.toNat % 4 = 0 → (T + nw i <<< (6 : Nat) + o).toNat % 4 = 0) ∧ TbA (T + nw i <<< (6 : Nat) + o) := by
  have e : (T + nw i <<< (6 : Nat) + o).toNat = T.toNat + 64 * i + o.toNat := rw_at (by rcases hT with rfl | rfl | rfl <;> decide) (by omega) ho
  have : T.toNat % 64 = 0 ∧ 292058824704 ≤ T.toNat ∧ T.toNat + 64 * i + 64 ≤ 292070359040 := by
    rcases hT with rfl | rfl | rfl
    · have := hi2 (by decide); have e : (292058824704 : W).toNat = 292058824704 := rfl; omega
    · have := hi2 (by decide); have e : (292059873280 : W).toNat = 292059873280 := rfl; omega
    · have e : (292066164736 : W).toNat = 292066164736 := rfl; omega
  refine ⟨e, fun h => by omega, ?_⟩
  unfold TbA; omega

theorem ColF.move {T o : W} {n : Nat} {f : Nat → W} (h : ColF C s.mem T o n f) (hl : x.Lt k Z S y) (hT : T = 292058824704 ∨ T = 292059873280 ∨ T = 292066164736) (hn : n ≤ 65536) (hn2 : T ≠ 292066164736 → n ≤ 16384)
    (ho : o.toNat < 64 ∧ o.toNat % 4 = 0) (hS : ∀ i, i < n → ¬ S (T + nw i <<< (6 : Nat) + o)) : ColF C s'.mem T o n f := fun i hi => by
  obtain ⟨-, h2, h3⟩ := row_num (o := o) hT (Nat.lt_of_lt_of_le hi hn) (fun q => Nat.lt_of_lt_of_le hi (hn2 q)) ho.1
  exact (hl.hw _ (h2 ho.2) h3 (hS i hi)).trans (h i hi)

/-! ### Lists of names -/

theorem Bst.atomsN (Q : Bst G x.g s) {a' : Atoms} {S : SPar} (hφ : SameF s.ffi s'.ffi) (hx : Q.fs.atoms.Ext a') (hS : ∀ p ps, Q.S.nm p ps → S.nm p ps) (o : ∀ q, ¬ AtA q → s'.mem q = s.mem q)
    (h : FInv G.hctx G.hA (G.hE 11) Q.slot G.cmp Q.B G.nnm G.env S Q.Lp Q.Rl Q.nn Q.ty Q.b s' Q.I { Q.fs with atoms := a' } x.g Q.l Q.c) : ∃ Q' : Bst G x.g s', Q.Le NoW Q' ∧ Q'.S = S := by
  refine ⟨⟨Q.slot, Q.B, S, Q.Lp, Q.Rl, Q.nn, Q.ty, Q.b, Q.I, _, Q.l, Q.c, h⟩, ⟨hφ, hx.name, hS, fun w t hd => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nl, hx.lvl j hj⟩, fun q hq _ _ => o q fun x => hq (.inr (.inl x)), Nat.le_refl _, fun _ _ => rfl, fun n hn => ?_, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nls, hx.lvls j hj⟩, fun j hj => ⟨Nat.lt_of_lt_of_le hj hx.nin, hx.inst j hj⟩⟩, rfl⟩
  · exact (Nd.den_mem (fun q q1 q2 => o q fun x => by have := x.num'; omega) hd).keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact NM.L2.absN_ext Q.inv.wf.nodes hx (fun _ _ h => h) n _ (Array.getElem?_eq_getElem (by rw [Q.inv.sz]; exact hn))

/-- **`ll_mk` on names.** -/
theorem Kx.lln (x : Kx V G g0 s) {a : W} {ns : List Name} (h : ∀ j (hj : j < ns.length), ∃ w, ld32 C s.mem (ad4 a j) = some w ∧ x.Nm w ns[j]) (h4 : a.toNat % 4 = 0) (hn : ns.length < 2 ^ 28)
    (ha : 94489280512 ≤ a.toNat) (hb : a.toNat + 4 * ns.length ≤ 148176371712 ∨ (171798691840 ≤ a.toNat ∧ a.toNat + 4 * ns.length ≤ 335007449088)) :
    wp (Nm.l_ll_mk C a (nw ns.length) 1) (x.Ret NoW fun w _ y => y.Nms w ns) X s := by
  have ch : ∀ j : Fin ns.length, ∃ i, ld32 C s.mem (ad4 a j) = some (nw i) ∧ i < 2 ^ 27 ∧ x.Q.fs.atoms.name i = ns[j.1] := fun j => by
    obtain ⟨w, w1, i, rfl, i1, i2⟩ := h j.1 j.2
    exact ⟨i, w1, i1, i2⟩
  let xs : List Nat := List.ofFn fun j => Classical.choose (ch j)
  have hxl : xs.length = ns.length := List.length_ofFn
  have hxs : ∀ j (h1 : j < xs.length) (h2 : j < ns.length), ld32 C s.mem (ad4 a j) = some (nw xs[j]) ∧ xs[j] < 2 ^ 27 ∧ x.Q.fs.atoms.name xs[j] = ns[j] := fun j h1 h2 => by
    rw [List.getElem_ofFn]; exact Classical.choose_spec (ch ⟨j, h2⟩)
  have args : ArgsAt C s.mem a (xs.map nw) := ⟨h4, by rw [List.length_map]; omega, fun j y hj => by
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.length_map] at h1
    have e4 : slot4 a j = ad4 a j := by unfold slot4 ad4 nw; bv_omega
    rw [List.getElem_map, e4]; exact (hxs j h1 (by omega)).1⟩
  have enm : xs.map x.Q.fs.atoms.name = ns := List.ext_getElem (by rw [List.length_map, hxl]) fun j h1 h2 => by
    rw [List.getElem_map]; exact (hxs j (by omega) h2).2.2
  have key := x.Q.inv.addN (p := a) (xs := xs) args (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have := (hxs j hj (by omega)).2.1; omega) (by omega) ha (by rw [hxl]; exact hb)
  rw [hxl, enm] at key
  refine key.imp (fun w s2 ⟨f6, o6, j, a', e1, j26, hm, i6⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, q2⟩ := x.Q.atomsN (x := x) (S := x.Q.S.add j ns s2.mem) f6 hm.ext (fun _ _ q => Or.inl q) (fun q hq => o6 q fun z => hq (.inl (.inr (.inl z.ls)))) i6
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ (Z := NoW) (R := And2 (And2 NoR XoT) fun _ _ Q => Q.S.nm j ns) (P := fun _ => True) (L := [])
    ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, by show Q'.S.nm j ns; rw [q2]; exact Or.inr ⟨rfl, rfl⟩⟩, fun _ h => nomatch h⟩ (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, j, e1, h5.2⟩

/-- **Lists of names are equal when their words are.** -/
theorem Kx.nms_iff (x : Kx V G g0 s) {w w' : W} {ps qs : List Name} (h : x.Nms w ps) (h' : x.Nms w' qs) : w = w' ↔ ps = qs := by
  obtain ⟨p, rfl, h1⟩ := h
  obtain ⟨q, rfl, h2⟩ := h'
  have hr : Reps C s.mem x.Q.fs.atoms := x.Q.inv.pre.rep.1
  have v := x.Q.view.2
  have l := nls_lt x.Q
  have b1 := (v _ _ h1).1
  have b2 := (v _ _ h2).1
  rw [names_iff hr x.Q.inv.inj.name (v _ _ h1) (v _ _ h2)]
  exact ⟨fun e => nw_inj (by omega) (by omega) e, fun e => by rw [e]⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Lt.tab
#print axioms ConPanqueque.Lift.Front.Kx.wrow
#print axioms ConPanqueque.Lift.Front.Kx.wcel
#print axioms ConPanqueque.Lift.Front.ColF.move
#print axioms ConPanqueque.Lift.Front.Kx.lln
#print axioms ConPanqueque.Lift.Front.Kx.nms_iff
