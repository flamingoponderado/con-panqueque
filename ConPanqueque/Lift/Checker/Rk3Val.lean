import ConPanqueque.Lift.Checker.Rk3Dc
import ConPanqueque.Lift.Checker.PkAx
import ConPanqueque.Lift.Checker.PkSkip
import ConPanqueque.Lift.Checker.NmInv
import ConPanqueque.Lift.Checker.LnInv
import ConPanqueque.Lift.Checker.RcDef
import ConPanqueque.Lift.Checker.OfI
import ConPanqueque.Lift.Checker.ExTab

/-!
# the third phase, a record with a value

**`Iv3`**: the driver's invariant between two records of the third phase: what the reading fixed (the names, the nodes, the terms: `Tb3`) stays, the environment and the chain's state change.
**`val3_wp`**: a theorem's, definition's or opaque constant's record, at a name that con-leche does not treat specially: the names and the expressions of the text are con-leche's, the model
accepts the record (`Rec2`), and the invariant holds at the environment with the new constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open ConLeche.Model (thmC defnC)
open NM (hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN Bnd hintReg Rec2 Ty2 Snap)

variable {σ : Type}

/-- **What the third phase does not change.** -/
structure Tb3 (σ : Type) (C : Ctx) (X : MlS → W → St σ → Prop) where
  hctx : CtxOK C Nm.prog Nm.exns
  hA : DomAll C
  hE : ∀ v s, X (nm [69, 114, 114]) v s
  hPr : ∀ s, X (nm [69, 114, 114]) 11 s
  cmp : LvlCmp
  hcmp : cmp.OK
  hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l
  nnm : Nat
  /-- the nodes of the text … -/
  nn : Nat
  N : Nat → W
  /-- … their terms, and the names -/
  ab : Nat → Expr
  f : Nat → Name

/-- `nm_check`'s answers on a record and on a type, at some numbering of the levels. -/
def RecS (cmp : LvlCmp) (env : Env) (g g' : State) (cv : ConstantVal) (v : Expr) (b : Bool) (seg : List Snap) : Prop := ∃ slot, Rec2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env g g' cv v b seg
def TyS (cmp : LvlCmp) (env : Env) (g g' : State) (t : Expr) (seg : List Snap) : Prop := ∃ slot, Ty2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env g g' t seg

/-- **The invariant between two records of the third phase.**  The text's nodes stay; the record checkers may have made more. -/
def Iv3 {C : Ctx} {X : MlS → W → St σ → Prop} (R : Tb3 σ C X) (env : Env) (g : State) (s : St σ) : Prop :=
  ∃ slot B Rl nn S Lp ty b I fs l c, R.nn ≤ nn ∧ (∀ n, n < R.nn → I.N n = R.N n) ∧ fs.atoms.name = R.f ∧ (∀ n, n < R.nn → absN fs.atoms fs.nodes n = R.ab n) ∧ PinC C s.mem fs.atoms fs.nodes I nn R.nnm S.nm ∧ Ev3 C env s.mem ∧ Ex3 C env R.f R.nnm s.mem ∧
    FInv R.hctx R.hA (R.hE 11) slot R.cmp B R.nnm env S Lp Rl nn ty b s I fs g l c

/-- The words that the third phase keeps: the names and their table, the saved records, their order and the driver's cells. -/
def Kp3 (q : W) : Prop := q.toNat = 68719478344 ∨ (68719478368 ≤ q.toNat ∧ q.toNat < 68719478480) ∨ (68719479040 ≤ q.toNat ∧ q.toNat < 68719479192) ∨ q.toNat = 68719479200 ∨ q.toNat = 68719479208 ∨ q.toNat = 68719478816 ∨
  q.toNat = 68719483136 ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483152 ∨ q.toNat = 68719483160 ∨ q.toNat = 68719483480 ∨ q.toNat = 68719483568 ∨ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484784) ∨ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) ∨
  (114890375168 ≤ q.toNat ∧ q.toNat < 119185342464) ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 313532612608) ∨ (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904)

/-- The words that a reading writes and the driver's invariant does not see. -/
def Sc3 (q : W) : Prop := RcS q ∨ D3 q ∨ IdW q ∨ (68719479168 ≤ q.toNat ∧ q.toNat < 68719479216) ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483480 ∨ q.toNat = 68719483496 ∨ q.toNat = 68719483560 ∨ q.toNat = 68719477984 ∨ q.toNat = 68719478432 ∨ q.toNat = 68719478440 ∨
  q.toNat = 68719478344 ∨ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484784)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ} {b e : Nat}

/-- The readings do not disturb the invariant. -/
theorem Iv3.scr (h : Iv3 R env g s) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ Sc3 q → s'.mem q = s.mem q) : Iv3 R env g s' := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, h1, h2, h3, h4, h5, ho, hx, h6⟩ := h
  have nu : ∀ q, Sc3 q → (NmU q ∨ q.toNat = 68719483168 ∨ q.toNat = 68719483480) ∧ ¬ (115964116992 ≤ q.toNat ∧ q.toNat < 118111600640) ∧ ¬ PinA q := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · have := hq.num; unfold NmU NmV RkW PinA; omega
    · unfold D3 at hq; unfold NmU NmV RkW PinA; omega
    · unfold IdW at hq; unfold NmU NmV RkW PinA; omega
    · unfold NmU NmV RkW PinA; omega
  -- first the two cells of the reader, then the rest
  obtain ⟨m1, e1⟩ : ∃ m1 : W → W, m1 = fun q => if q = 68719483168 ∨ q = 68719483480 then s'.mem q else s.mem q := ⟨_, rfl⟩
  have a1 : ∀ q, q = 68719483168 ∨ q = 68719483480 → m1 q = s'.mem q := fun q hq => by rw [e1]; exact ite_eq_left hq
  have a2 : ∀ q, ¬ (q = 68719483168 ∨ q = 68719483480) → m1 q = s.mem q := fun q hq => by rw [e1]; exact ite_eq_right hq
  have h7 := h6.prs (s' := { s with mem := m1 }) (.refl _) fun q hq => a2 q (by rintro (rfl | rfl) <;> exact hq (by unfold Prs; decide))
  have o1 : ∀ q, ¬ Sc3 q → s'.mem q = m1 q := fun q hq => by
    by_cases c : q = 68719483168 ∨ q = 68719483480
    · exact (a1 q c).symm
    · exact (o q hq).trans (a2 q c).symm
  exact ⟨slot, B, Rl, nn, { S with fe := s'.mem }, Lp, ty, b, I, fs, l, c, h1, h2, h3, h4, h5.keep (fun q hq => o q fun x => (nu q x).2.2 hq) rfl (fun _ _ => rfl) rfl (fun _ _ x => x),
    ho.keep R.hA ho.of fun q hq => o q fun x => by
      rcases x with x | x | x | x
      · have := x.num; omega
      · unfold D3 at x; omega
      · unfold IdW at x; omega
      · omega,
    hx.keep R.hA fun q hq => o q fun x => by
      unfold ExW at hq
      rcases x with x | x | x | x
      · have := x.num; omega
      · unfold D3 at x; omega
      · unfold IdW at x; omega
      · omega,
    h7.namesU (s' := s') hφ (fun q hq => by
      by_cases c : q = 68719483168 ∨ q = 68719483480
      · exact (a1 q c).symm
      · refine o1 q fun x => ?_
        rcases (nu q x).1 with y | y | y
        · exact hq y
        · exact c (.inl (BitVec.eq_of_toNat_eq y))
        · exact c (.inr (BitVec.eq_of_toNat_eq y))) (h7.nam.move rfl fun q q1 q2 => o1 q fun x => (nu q x).2.1 ⟨q1, q2⟩)⟩

/-- The names of a list. -/
theorem tabl_ids {T : W} {m : W → W} {nmf : Nat → M Name} {f : Nat → Name} {nnm : Nat} : ∀ {us : List Nat} {ws : List W}, TabL C m T us ws →
    (∀ u ∈ us, ∀ w, ld32 C m (T + nw u <<< (2 : Nat)) = some w → w ≠ 0 → ∃ c, c < nnm ∧ w = nw c ∧ nmf u = .ok (f c)) → ∃ xs : List Nat, ws = xs.map nw ∧ (∀ x ∈ xs, x < nnm) ∧ us.mapM nmf = .ok (xs.map f)
  | _, _, .nil, _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | _, _, .cons h1 h2, hN => by
    obtain ⟨c, c1, rfl, c3⟩ := hN _ (List.mem_cons_self ..) _ h1.1 h1.2
    obtain ⟨xs, rfl, x2, x3⟩ := tabl_ids h2 fun u hu => hN u (List.mem_cons_of_mem _ hu)
    exact ⟨c :: xs, rfl, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ c1) (x2 x), by rw [List.mapM_cons, c3, x3]; rfl⟩

/-- con-leche's hint of a definition's record. -/
def hintOf : HintsRec → ReducibilityHint
  | .«abbrev» => .«abbrev»
  | .«opaque» => .«opaque»
  | .regular n => .regular n

theorem hint_ok {hh : HintsRec} {r f : W} (h : RkOf hh r f) : (f.toNat < 256 ∧ f &&& 16 = 0 ∧ f &&& 8 = 0) ∧ r = rkW (hintRank (hintOf hh)) ∧ (∀ x, hintRank (hintOf hh) = some x → x < 18446744073709551615) ∧ (f &&& 1 = 0 ↔ hintReg (hintOf hh) = false) := by
  cases hh with
  | «abbrev» => obtain ⟨rfl, rfl⟩ := h; exact ⟨by decide, rfl, fun x hx => (nomatch hx), by decide⟩
  | «opaque» => obtain ⟨rfl, rfl⟩ := h; exact ⟨by decide, rfl, fun x hx => by cases hx; decide, by decide⟩
  | regular a => obtain ⟨rfl, rfl, ha⟩ := h; exact ⟨by decide, rfl, fun x hx => by cases hx; omega, ⟨fun c => absurd c (by decide), fun c => nomatch c⟩⟩

/-- The three kinds of constants with a value. -/
def KdOf (kd rk fl : W) (mk : ConstantVal → Expr → ConstantInfo) : Prop :=
  (kd = 3 ∧ mk = fun cv _ => thmC cv) ∨ (kd = 7 ∧ mk = fun cv _ => .axiomInfo cv) ∨ ∃ hint, kd = 2 ∧ mk = (fun cv v => defnC cv v hint) ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false)

universe w
set_option maxRecDepth 8000 in
/-- **A record with a value**, at a name without a gate. -/
theorem val3_wp (V : Type w) [ConLeche.SetTheory V] {Q : W → St σ → Prop} (h : Iv3 R env g s) (h0 : P3 s.mem b e) {kd uns rk fl : W} {cv : CVRec} {v : Nat} {nmf : Nat → M Name} {lvf : Nat → M Level} {exf : Nat → M Expr} {mk : ConstantVal → Expr → ConstantInfo}
    (ha : ArgsAt C s.mem 133143986176 (cv.levelParams.map nw)) (hlt : ∀ u ∈ cv.levelParams, u < 1073741824) (hlen : cv.levelParams.length < 16777216) (hn : cv.name < 100000000000000)
    (hN : ∀ u ∈ cv.name :: cv.levelParams, ∀ w, ld32 C s.mem (114890375168 + nw u <<< (2 : Nat)) = some w → ∃ c, c < R.nnm ∧ w = nw c ∧ nmf u = .ok (R.f c))
    (hP : ∀ i ∈ [cv.type, v], ∀ w, XpB s.mem b e i w → ∃ n, n < R.nn ∧ w = R.N n ∧ exf i = .ok (R.ab n))
    (hg : ∀ cvp value, uns = 0 → cvOfF nmf lvf exf cv = .ok cvp → exf v = .ok value → (kd = 2 → natOpName cvp.name = false) ∧ (kd = 7 → cvp.name ∉ reduceOpNames))
    (hS : s.mem 68719484768 ≠ 0 → ∀ cvp value, uns = 0 → cvOfF nmf lvf exf cv = .ok cvp → exf v = .ok value → NM.L2.special cvp.name = false → cvp.name ∉ reduceOpNames → NM.HeaderGuards env cvp ∧ NM.ValueGuards env cvp value)
    (hfl : fl.toNat < 256 ∧ fl &&& 16 = 0 ∧ fl &&& 8 = 0) (hk : KdOf kd rk fl mk)
    (hQ : ∀ s' cvp value g', uns = 0 → cvOfF nmf lvf exf cv = .ok cvp → exf v = .ok value → NM.HeaderGuards env cvp → NM.ValueGuards env cvp value → NM.L2.ValQ V env g g' cvp value (decide (kd = 3)) →
      Iv3 R (env.consC (mk cvp value)) g' s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → cvp.name ∉ reduceOpNames → Q 0 s')
    (hQ2 : ∀ s' cvp value, s.mem 68719484768 ≠ 0 → uns = 0 → cvOfF nmf lvf exf cv = .ok cvp → exf v = .ok value → Iv3 R (env.consC (mk cvp value)) g s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_fe_decl C kd uns (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) rk fl) Q X s := by
  refine fe_decl3_wp R.hctx R.hA R.hE h0 ha hlt hlen hn fun s1 cw ws tyw vlw hu dn ht hv ha1 hf1 o1 => ?_
  obtain ⟨c, c1, rfl, c3⟩ := hN _ (List.mem_cons_self ..) _ dn.nm
  obtain ⟨xs, rfl, x2, x3⟩ := tabl_ids dn.ps fun u hu w e _ => hN u (List.mem_cons_of_mem _ hu) w e
  obtain ⟨tn, t1, rfl, t3⟩ := hP _ (List.mem_cons_self ..) _ ht
  obtain ⟨vn, v1, rfl, v3⟩ := hP _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ hv
  have h1 : Iv3 R env g s1 := h.scr (by rw [hf1]; exact .refl _) fun q hq => o1 q fun x => hq (.inr (.inl x))
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b1, I, fs, l, c0, i1, i2, i3, i4, i5, io, ix, i6⟩ := h1
  have ln : cv.levelParams.length = xs.length := by have := dn.ps.len; rw [List.length_map] at this; exact this.symm
  have nb := i6.nam.bd
  have ab := i4
  have hL : LpA C s1.mem 133143986176 (nw xs.length) (xs.map nw) := by
    refine ⟨⟨by rw [List.length_map, show (133143986176 : W).toNat = 133143986176 from rfl]; omega, fun i hi => ?_⟩, by rw [List.length_map]; exact nw_toNat (by omega), by decide, by decide, by rw [List.length_map, show (133143986176 : W).toNat = 133143986176 from rfl]; omega⟩
    have := ha1.rd i _ (List.getElem?_eq_getElem hi)
    rw [← slot4_shl] at this; exact this
  have e0 : cvOfF nmf lvf exf cv = .ok ⟨R.f c, xs.map R.f, R.ab tn⟩ := by unfold cvOfF; rw [c3, t3, x3]; rfl
  rw [ln, ← i2 tn t1, ← i2 vn v1]
  -- the constant is in the table
  have fin : ∀ {s' : St σ} {g' : State} {S' Lp' ty' b' I' fs' l' c'}, NM.HeaderGuards env ⟨R.f c, xs.map R.f, R.ab tn⟩ → SameF s1.ffi s'.ffi → KStep s1.mem s'.mem → I'.N = I.N → fs'.nodes = fs.nodes → fs'.atoms.name = fs.atoms.name → (∀ p ps, S p ps → S' p ps) →
      (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) → FInv R.hctx R.hA (R.hE 11) slot R.cmp B R.nnm (env.consC (mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn))) S' Lp' Rl nn ty' b' s' I' fs' g' l' c' →
      Iv3 R (env.consC (mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn))) g' s' ∧ SameF s.ffi s'.ffi ∧ ∀ q, Kp3 q → s'.mem q = s.mem q := fun {s' g' S' Lp' ty' b' I' fs' l' c'} hG f' k' j1 j2 j3 j4 j5 j6 => by
    have pin : ∀ q, PinA q → s'.mem q = s1.mem q := fun q hq => k' q hq.g.1 (fun x => by have := x.num; unfold PinA at hq; omega) (by unfold PinA at hq; omega) (by unfold PinA at hq; omega) (by unfold PinA at hq; omega)
    have e : (mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn)).name = R.f c := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨_, -, rfl, -⟩ <;> rfl
    refine ⟨⟨slot, B, Rl, nn, S', Lp', ty', b', I', fs', l', c', i1, fun n hn => by rw [j1]; exact i2 n hn, j3.trans i3, fun n hn => ?_, ?_, ?_, ?_, j6⟩, by rw [← hf1]; exact f', fun q hq => ?_⟩
    · rw [j2]; exact (j5 n (Nat.lt_of_lt_of_le hn i1)).trans (ab n hn)
    · rw [j2]; exact i5.keep pin j3 j5 j1 j4
    · refine io.keep R.hA (io.of.consOp i6.ct.wf (by rw [e]; exact hG.fresh) (by rw [e]; exact hG.notOp)) fun q hq => k' q (by unfold AreaG; omega) (fun x => by have := x.num; omega) (by omega) (by omega) (by omega)
    · refine (ix.cons (by rw [e]; exact hG.fresh) ?_).keep R.hA fun q hq => k' q (by unfold ExW at hq; unfold AreaG; omega) (fun x => by have := x.num; unfold ExW at hq; omega) (by unfold ExW at hq; omega) (by unfold ExW at hq; omega) (by unfold ExW at hq; omega)
      rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨_, -, rfl, -⟩ <;> exact fun _ _ c => nomatch c
    · refine (k' q ?_ (fun x => ?_) ?_ ?_ ?_).trans (o1 q ?_)
      · unfold Kp3 at hq; unfold AreaG; omega
      · have := x.num; unfold Kp3 at hq; omega
      all_goals (unfold Kp3 at hq; (try unfold D3); omega)
  have ho : s1.mem 68719484768 = s.mem 68719484768 := o1 _ (by unfold D3; decide)
  have hci : (kd = 3 ∧ mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn) = thmC ⟨R.f c, xs.map R.f, R.ab tn⟩) ∨ (kd = 7 ∧ mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn) = .axiomInfo ⟨R.f c, xs.map R.f, R.ab tn⟩) ∨
      ∃ hint, kd = 2 ∧ mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn) = defnC ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn) hint ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false) := by
    rcases hk with ⟨k1, rfl⟩ | ⟨k1, rfl⟩ | ⟨hint, k1, rfl, k2⟩
    · exact .inl ⟨k1, rfl⟩
    · exact .inr (.inl ⟨k1, rfl⟩)
    · exact .inr (.inr ⟨hint, k1, rfl, k2⟩)
  obtain ⟨pw, w1, w2⟩ := i6.nam.watch c c1
  by_cases sk : s.mem 68719484768 ≠ 0 ∧ pw >>> (48 : Nat) = 0
  · -- another process checks it
    obtain ⟨u1, u2⟩ := w2 sk.2
    rw [i3] at u1 u2
    obtain ⟨hG, hV⟩ := hS sk.1 _ _ hu e0 v3 u1 fun x => by
      simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false] at x
      exact absurd (by rcases x with x | x <;> rw [x] <;> decide) u2
    refine (pk_skip_wp (hctx := R.hctx) (hA := R.hA) (hX := R.hE 11) R.hE i6 c1 (fun q => dn.ne (by rw [q]; rfl)) (Nat.lt_of_lt_of_le t1 i1) (Nat.lt_of_lt_of_le v1 i1) hL x2 (by omega) (by decide) (by rw [show (133143986176 : W).toNat = 133143986176 from rfl]; omega) (by rw [ho]; exact sk.1) ⟨pw, w1, sk.2⟩
      hfl.1 hfl.2.1 hfl.2.2 (cv := ⟨R.f c, xs.map R.f, R.ab tn⟩) (value := R.ab vn) (ci := mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn)) (by rw [i3, ab tn t1]) (ab vn v1).symm hci (by rw [i3]; exact u1) hG hV).imp (fun _ s' h' => ?_) fun _ _ _ x => x
    obtain ⟨f', k', S', Lp', fs', j2, j3, j4, j5, j6⟩ := h'
    obtain ⟨z1, z2, z3⟩ := fin hG f' k' rfl j2 j3 j4 j5 j6
    exact hQ2 s' _ _ sk.1 hu e0 v3 z1 z2 z3
  refine (pk_value_wp V (hctx := R.hctx) (hA := R.hA) (hX := R.hE 11) R.hE R.hPr R.hcmp R.hz i6 c1 (fun q => dn.ne (by rw [q]; rfl)) (Nat.lt_of_lt_of_le t1 i1) (Nat.lt_of_lt_of_le v1 i1) hL x2 (by decide) (by rw [show (133143986176 : W).toNat = 133143986176 from rfl]; omega) i5 (by rw [i3]; exact hg _ _ hu e0 v3) (by
      rw [ho]
      by_cases x : s.mem 68719484768 = 0
      · exact .inl x
      · exact .inr ⟨pw, w1, fun y => sk ⟨x, y⟩⟩)
    hfl.1 hfl.2.1 hfl.2.2 (cv := ⟨R.f c, xs.map R.f, R.ab tn⟩) (value := R.ab vn) (ci := mk ⟨R.f c, xs.map R.f, R.ab tn⟩ (R.ab vn)) (by rw [i3, ab tn t1]) (ab vn v1).symm
    hci).imp (fun _ s' h' => ?_) fun _ _ _ x => x
  obtain ⟨f', k', ⟨-, nrd⟩, hG, gv, g', vq, S', Lp', ty', b', I', fs', c', j1, j2, j3, j4, j5, j6⟩ := h'
  obtain ⟨z1, z2, z3⟩ := fin hG f' k' j1 j2 j3 j4 j5 j6
  exact hQ s' _ _ g' hu e0 v3 hG gv vq z1 z2 z3 (by rw [i3] at nrd; exact nrd)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Iv3.scr
#print axioms ConPanqueque.Lift.Front.val3_wp
