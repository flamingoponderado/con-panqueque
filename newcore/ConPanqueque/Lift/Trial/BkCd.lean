import ConPanqueque.Lift.Trial.BkPp

/-!
# Trial: the constructors of a container, written out

**`Kx.ctRow`**, **`Kx.indRow`**: what the row of a constructor and that of a family hold, by name.
**`Kx.ctorDescs`**: `nest_ctor_descs` writes the constructors that `nestContainer` finds.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The row of a constructor.** -/
theorem Kx.ctRow (x : Kx V G g0 s) {c : W} {n T : Name} (hc : x.Nm c n) {cv : ConstantVal} {np nf : Nat} (h : G.env.find? n = some (.ctorInfo cv np nf T)) :
    ∃ w i t q : W, ld32 C s.mem (98784247808 + c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some 5 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 44) = some i ∧ x.Nm i T ∧
      (ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 36) = some (nw np) ∧ np < 2 ^ 32) ∧ (ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 40) = some (nw nf) ∧ nf < 2 ^ 32) ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some t ∧ x.D t cv.type ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧ x.Nms q cv.levelParams := by
  obtain ⟨j, rfl, hj, rfl⟩ := hc
  obtain ⟨w, w1, w2, -, w4, -⟩ := x.rowK hj
  obtain ⟨i, t, q, i1, i2, i3, i4, i5, -, i7, i8, i9, i10⟩ := w4 cv np nf T h
  rw [h] at w2
  exact ⟨w, nw i, t, q, w1, w2, i1, ⟨i, rfl, i2, i3⟩, i4, i5, i7, i8, i9, i10⟩

/-- **The row of a family.** -/
theorem Kx.indRow (x : Kx V G g0 s) {c : W} {n : Name} (hc : x.Nm c n) {cv : ConstantVal} {caps : IndCaps} (h : G.env.find? n = some (.indInfo cv caps)) :
    ∃ w t q : W, ld32 C s.mem (98784247808 + c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some 4 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some t ∧ x.D t cv.type ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧ x.Nms q cv.levelParams ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw cv.levelParams.length) ∧ cv.levelParams.length < 2 ^ 32 := by
  obtain ⟨j, rfl, hj, rfl⟩ := hc
  obtain ⟨w, w1, w2, -, -, w5⟩ := x.rowK hj
  obtain ⟨t, q, -, -, -, i4, i5, i6, i7, i8, i9, -⟩ := w5 cv caps h
  rw [h] at w2
  exact ⟨w, t, q, w1, w2, i4, i5, i6, i7, i8, i9⟩

theorem rowA4 (w : W) : (94489280512 + w <<< (7 : Nat) + 12 : W).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (94489280512 : W).toNat = 94489280512 from rfl, show (12 : W).toNat = 12 from rfl]; omega

/-- The descriptors stay where their words do. -/
theorem Kx.Dsc.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {p : W} {l : List (ConstantVal × Nat)} (h : x.Dsc p l) (hp : p.toNat % 4 = 0) (hb : p.toNat + 16 * l.length < 2 ^ 39) (hn : l.length ≤ 2 ^ 28)
    (e : ∀ a : W, a.toNat % 4 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * l.length → ld32 C s'.mem a = ld32 C s.mem a) : y.Dsc p l := by
  intro k c hk
  have hkl := (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨n, t, q, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h k c hk
  have e0 : (p + nw k <<< (4 : Nat) : W).toNat = p.toNat + 16 * k := kyA_nat (b := p) (i := k) (by omega) (by omega)
  have eo : ∀ o : W, o.toNat < 16 → o.toNat % 4 = 0 → ld32 C s'.mem (p + nw k <<< (4 : Nat) + o) = ld32 C s.mem (p + nw k <<< (4 : Nat) + o) := fun o o1 o2 => by
    have : (p + nw k <<< (4 : Nat) + o).toNat = p.toNat + 16 * k + o.toNat := by rw [BitVec.toNat_add, e0]; omega
    exact e _ (by omega) (by omega) (by omega)
  exact ⟨n, t, q, (e _ (by omega) (by omega) (by omega)).trans a1, hl.nm a2, (eo 4 (by decide) (by decide)).trans a3, hl.den a4, (eo 8 (by decide) (by decide)).trans a5, a6, (eo 12 (by decide) (by decide)).trans a7, hl.nms a8⟩

theorem Kx.Le.dsc {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) {p : W} {l : List (ConstantVal × Nat)} (h : x.Dsc p l) (hp : p.toNat % 8 = 0) (h1 : 283467841536 ≤ p.toNat) (hb : p.toNat + 16 * l.length ≤ x.top) : y.Dsc p l := by
  have ht := x.th
  refine Kx.Dsc.keep hl h (by omega) (by omega) (by omega) fun a a4 a1 a2 => ?_
  have := align8_toNat a
  have := x.t8
  exact ld32_congr a4 (hl.ar _ (by unfold Arn; omega) (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`nest_ctor_descs`**: the constructors of a container are written at `p`. -/
theorem Kx.ctorDescs (x : Kx V G g0 s) {ctx : NestCtx} (hf : FndX G.env ctx.find?) {c p : W} {I : Name} (hc : x.Nm c I) {np : Nat} {cs : List (ConstantVal × Nat)} (hC : nestContainer ctx I = some (np, cs)) (hI : ∃ cv caps, G.env.find? I = some (.indInfo cv caps)) (hA : ArOk G.env I)
    (h8 : p.toNat % 8 = 0) (h1 : 283467841536 ≤ p.toNat) (hb : p.toNat + 16 * cs.length ≤ x.top) :
    wp (Nm.l_nest_ctor_descs C c p) (fun w s' => w = nw cs.length ∧ ∃ y : Kx V G g0 s', x.Le p.toNat NoW y ∧ y.top = x.top ∧ y.Dsc p cs) X s := by
  obtain ⟨cv, caps, hI⟩ := hI
  have hN := hc
  obtain ⟨j, rfl, hj, rfl⟩ := hc
  obtain ⟨w, w1, -, -, -, w5⟩ := x.rowK hj
  have wf : EnvWF G.env := x.Q.inv.ct.wf
  obtain ⟨n, q, -, -, -, -, -, -, -, -, -, off, o1, o2, o3, o4⟩ := w5 cv caps hI
  have hC2 := container_some (ctx := ctx) (hf.1 _ _ hI)
  rw [hC] at hC2
  obtain ⟨-, hcs⟩ := Prod.mk.inj (Option.some.inj hC2)
  obtain ⟨Fl, hFl⟩ : ∃ Fl : Nat → List (ConstantVal × Nat × Nat), ∀ k, Fl k = (caps.ctors.take k).filterMap (entC ctx.find? (x.Q.fs.atoms.name j)) := ⟨_, fun _ => rfl⟩
  have hFn : Fl caps.ctors.length = caps.ctors.filterMap (entC ctx.find? (x.Q.fs.atoms.name j)) := by rw [hFl, List.take_length]
  have hlen : ∀ k, (Fl k).length ≤ k := fun k => by
    rw [hFl]; exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_take]; omega)
  have hmon : ∀ k, (Fl k).length ≤ cs.length := fun k => by
    rw [hcs, List.length_map, hFl]
    exact ((List.take_sublist k caps.ctors).filterMap _).length_le
  have hth := x.th
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  generalize hnm : x.Q.fs.atoms.name j = I at hN hI hC hC2 hcs hFl hFn hf hA
  -- the listed names, in any later state
  have o4' : ∀ (k : Nat) n, caps.ctors[k]? = some n → ∃ t, ld32 C s.mem (103079215104 + nw (off + k) <<< (2 : Nat)) = some (nw t) ∧ t < 2 ^ 27 ∧ x.Nm (nw t) n := fun k n h => by
    obtain ⟨t, t1, t2, t3⟩ := o4 k n h
    exact ⟨t, t1, t2, t, rfl, t2, t3⟩
  clear o4
  have hNmE : ∀ {n} cvc np nf T, G.env.find? n = some (.ctorInfo cvc np nf T) → cvc.name = n := fun _ _ _ _ h => Env.find?_name h
  dsimp only [Nm.l_nest_ctor_descs, Nm.s_nest_ctor_descs]
  refine wp_ev w1 (wp_ev o2 (wp_ev w1 (wp_ev o1 (wp_retS (wp_seqS ?_)))))
  refine wp_count (a := 1) (b := 3) (n := caps.ctors.length) (by omega) (fun k vs s2 => k ≤ caps.ctors.length ∧ vs = [nw (Fl k).length, nw k, nw off, nw caps.ctors.length, nw j, p] ∧
      (∀ a : W, a.toNat % 4 = 0 → a.toNat < p.toNat → ld32 C s2.mem a = ld32 C s.mem a) ∧ ∃ z : Kx V G g0 s2, x.Le p.toNat NoW z ∧ z.top = x.top ∧ z.Dsc p ((Fl k).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)))
    (fun i vs s2 ⟨h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, by rw [hFl]; rfl, fun _ _ _ => rfl, x, .refl _, rfl, by rw [hFl]; exact fun k c h => nomatch h⟩
  · rintro k vs s2 hk ⟨-, rfl, hm, z', z1', z2', z3'⟩
    obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Le p.toNat NoW z ∧ z.top = x.top ∧ z.Dsc p ((Fl k).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)) := by
      refine ⟨z'.dec, z1'.trans z'.le_dec (Nat.le_refl _), z2', ?_⟩
      exact z3'
    have hm : ∀ a : W, a.toNat % 4 = 0 → a.toNat < p.toNat → ld32 C s2.dec.mem a = ld32 C s.mem a := hm
    clear z1' z2' z3' z'
    have hkn : caps.ctors[k]? = some caps.ctors[k] := List.getElem?_eq_getElem hk
    generalize caps.ctors[k] = nm at hkn
    have hF : Fl (k + 1) = Fl k ++ (entC ctx.find? I nm).toList := by rw [hFl, hFl]; exact filterMap_take hkn
    have hL := hlen k
    obtain ⟨t, t1, t2, t3⟩ := o4' k nm hkn
    have eP : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (103079215104 : W).toNat = 103079215104 from rfl]; omega
    have ht : ld32 C s2.dec.mem (103079215104 + (nw off + nw k) <<< (2 : Nat)) = some (nw t) := by rw [nwA, hm _ (by omega) (by omega)]; exact t1
    have t4 := z1.nm t3
    obtain ⟨v, v1, v2, -, v4, -⟩ := z.rowK t2
    obtain ⟨t', et, t6, t5⟩ := t4
    obtain rfl : t = t' := nw_inj (by omega) (by omega) et
    have t3' : z.Nm (nw t) nm := ⟨t, rfl, t2, t5⟩
    rw [t5] at v2 v4
    refine wp_ev (a := nw t) ht (wp_ev v1 (wp_ev v2 (wp_popS (wp_seqS ?_))))
    refine wp.imp (Q := fun r s3 => r = .norm [nw t, nw (Fl (k + 1)).length, nw k, nw off, nw caps.ctors.length, nw j, p] ∧
      (∀ a : W, a.toNat % 4 = 0 → a.toNat < p.toNat → ld32 C s3.mem a = ld32 C s.mem a) ∧ ∃ z : Kx V G g0 s3, x.Le p.toNat NoW z ∧ z.top = x.top ∧ z.Dsc p ((Fl (k + 1)).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2))) ?_ (fun r s3 h => ?_) fun _ _ _ q => q
    · have skip : entC ctx.find? I nm = none → SR.norm [nw t, nw (Fl k).length, nw k, nw off, nw caps.ctors.length, nw j, p] = .norm [nw t, nw (Fl (k + 1)).length, nw k, nw off, nw caps.ctors.length, nw j, p] ∧
          (∀ a : W, a.toNat % 4 = 0 → a.toNat < p.toNat → ld32 C s2.dec.mem a = ld32 C s.mem a) ∧ ∃ z : Kx V G g0 s2.dec, x.Le p.toNat NoW z ∧ z.top = x.top ∧ z.Dsc p ((Fl (k + 1)).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)) := fun e => by
        rw [hF, e, Option.toList_none, List.append_nil]; exact ⟨rfl, hm, z, z1, z2, z3⟩
      refine wp_ite (fun k5 => ?_) fun k5 => wp_pure (skip (entC_no hf fun cv np nf T q => k5 (by rw [q]; rfl)))
      obtain ⟨cvc, np', nf, T, hct⟩ := kindOf_ctor k5
      obtain ⟨i, -, -, i1, i2, i3, -, -, ⟨i6, i6'⟩, -⟩ := v4 cvc np' nf T hct
      have hNj := z1.nm hN
      refine wp_ev v1 (wp_ev i1 (wp_ite (fun q => ?_) fun q => wp_pure (skip (entC_oth hf wf hct fun e => q ((z.nm_iff ⟨i, rfl, i2, i3⟩ hNj).2 e)))))
      have hT : T = I := (z.nm_iff ⟨i, rfl, i2, i3⟩ hNj).1 q
      subst hT
      have hE := entC_some hf wf hct (hA _ _ hI nm (List.mem_of_getElem? hkn) _ _ _ hct).symm
      rw [hE] at hF
      have hF : Fl (k + 1) = Fl k ++ [(cvc, np', nf)] := hF
      have hM := hmon (k + 1)
      have hl1 : (Fl (k + 1)).length = (Fl k).length + 1 := by rw [hF]; simp
      obtain ⟨n, hn⟩ : ∃ n, n = (Fl k).length := ⟨_, rfl⟩
      rw [← hn] at hl1
      rw [← hn, hl1, ← e1]
      -- the four words
      have a0 : (p + nw n <<< (4 : Nat) : W).toNat = p.toNat + 16 * n := kyA_nat (b := p) (i := n) (by omega) (by omega)
      have ao : ∀ o : W, o.toNat < 16 → (p + nw n <<< (4 : Nat) + o).toNat = p.toNat + 16 * n + o.toNat := fun o o1 => by rw [BitVec.toNat_add, a0]; omega
      have a4 := ao 4 (by decide); have a8 := ao 8 (by decide); have a12 := ao 12 (by decide)
      rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8; rw [show (12 : W).toNat = 12 from rfl] at a12
      have hzt : p.toNat + 16 * n + 16 ≤ z.top := by omega
      have hzh := z.th
      obtain ⟨m1, k1, l1, f1, y1, u1, g1, -⟩ := z.st32 (Z := NoW) (k := p.toNat) (a := p + nw n <<< (4 : Nat)) (nw t) (by omega) (by omega) (by omega) (by omega)
      refine wp_upd k1 ?_
      obtain ⟨c1, i1, tn, q1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := y1.ctRow (u1.nm t3') hct
      refine wp_ev b1 (wp_ev b7 ?_)
      obtain ⟨m2, k2, l2, f2, y2, u2, g2, -⟩ := y1.st32 (Z := NoW) (k := p.toNat) (a := p + nw n <<< (4 : Nat) + 4) tn (by omega) (by omega) (by omega) (by omega)
      refine wp_upd k2 ?_
      have t3y := (u1.trans u2 (Nat.le_refl _)).nm t3'
      obtain ⟨c2, _, _, _, d1, -, -, -, -, d6, -⟩ := y2.ctRow t3y hct
      refine wp_ev d1 (wp_ev d6.1 ?_)
      obtain ⟨m3, k3, l3, f3, y3, u3, g3, -⟩ := y2.st32 (Z := NoW) (k := p.toNat) (a := p + nw n <<< (4 : Nat) + 8) (nw nf) (by omega) (by omega) (by omega) (by omega)
      refine wp_upd k3 ?_
      obtain ⟨c3, _, _, q3, r1, -, -, -, -, -, -, -, r9, r10⟩ := y3.ctRow (u3.nm t3y) hct
      refine wp_ev r1 (wp_ev r9 ?_)
      obtain ⟨m4, k4, l4, f4, y4, u4, g4, -⟩ := y3.st32 (Z := NoW) (k := p.toNat) (a := p + nw n <<< (4 : Nat) + 12) q3 (by omega) (by omega) (by omega) (by omega)
      refine wp_upd k4 (wp_pure ⟨by show SR.norm [_, nw n + 1, _, _, _, _, _] = _; rfl, fun a h4 ha => ?_, y4, ((((z1.trans u1 (Nat.le_refl _)).trans u2 (Nat.le_refl _)).trans u3 (Nat.le_refl _)).trans u4 (Nat.le_refl _)), by omega, ?_⟩)
      · have ne : ∀ b : W, p.toNat ≤ b.toNat → a ≠ b := fun b hb e => by subst e; omega
        exact (f4 a h4 (ne _ (by omega))).trans ((f3 a h4 (ne _ (by omega))).trans ((f2 a h4 (ne _ (by omega))).trans ((f1 a h4 (ne _ (by omega))).trans (hm a h4 ha))))
      have u14 := (u1.trans u2 (Nat.le_refl _)).trans (u3.trans u4 (Nat.le_refl _)) (Nat.le_refl _)
      have old : y4.Dsc p ((Fl k).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)) := Kx.Dsc.keep u14 z3 (by omega) (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) fun a h4 ha1 ha2 => by
        rw [List.length_map] at ha2
        have ne : ∀ b : W, p.toNat + 16 * n ≤ b.toNat → a ≠ b := fun b hb e => by subst e; omega
        exact (f4 a h4 (ne _ (by omega))).trans ((f3 a h4 (ne _ (by omega))).trans ((f2 a h4 (ne _ (by omega))).trans (f1 a h4 (ne _ (by omega)))))
      have ne : ∀ {a b : W} {m : Nat}, a.toNat = m → b.toNat ≠ m → a ≠ b := fun h h' e => h' (e ▸ h)
      rw [hF, List.map_append]
      intro i c hc
      by_cases hi : i < n
      · exact old i c (by rwa [List.getElem?_append_left (by rw [List.length_map]; omega)] at hc)
      rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, ← hn] at hc
      have hi2 : i = n := by
        have := (List.getElem?_eq_some_iff.1 hc).1
        simp only [List.length_map, List.length_singleton] at this; omega
      subst hi2
      rw [Nat.sub_self] at hc
      obtain rfl := Option.some.inj hc
      refine ⟨nw t, tn, q3, ?_, ?_, ?_, (u2.trans (u3.trans u4 (Nat.le_refl _)) (Nat.le_refl _)).den b8, ?_, b6.2, ?_, u4.nms r10⟩
      · rw [f4 _ (by omega) (ne a0 (by omega)), f3 _ (by omega) (ne a0 (by omega)), f2 _ (by omega) (ne a0 (by omega)), l1, lo32_of (by rw [nw_toNat (by omega)]; omega)]
      · rw [show cvc.name = nm from (hNmE cvc np' nf _ hct)]; exact u14.nm t3'
      · rw [f4 _ (by omega) (ne a4 (by omega)), f3 _ (by omega) (ne a4 (by omega)), l2, lo32_of (y1.args_lt _ b8).2]
      · rw [f4 _ (by omega) (ne a8 (by omega)), l3, lo32_of (by rw [nw_toNat (by omega)]; exact b6.2)]
      · rw [l4, lo32_of (ConPanqueque.Lift.Nd.ld32_lt (rowA4 c3) r9)]
    · obtain ⟨rfl, h2, z, z1, z2, z3⟩ := h
      exact wp_pure ⟨hk, by show [_, nw k + 1, _, _, _, _] = _; rw [e1], h2, z, z1, z2, z3⟩
  rintro vs s2 ⟨-, rfl, -, z, z1, z2, z3⟩
  show wp _ _ _ _
  rw [hFn, ← hcs] at z3
  exact wp_pure ⟨by show nw (Fl caps.ctors.length).length = _; rw [hFn, hcs, List.length_map], z, z1, z2, z3⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ctRow
#print axioms ConPanqueque.Lift.Front.Kx.indRow
#print axioms ConPanqueque.Lift.Front.Kx.Le.dsc
