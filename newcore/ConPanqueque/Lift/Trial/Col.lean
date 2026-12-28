import ConPanqueque.Lift.Trial.Reapply

/-!
# Trial: a write to a memo column

`Mach.putCol`: one memo word of a value row is written; the stores do not read it.  `EPre.tabs`: the step of the engine that changes tables of
weak-head reduction and nothing else.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD)

variable {σ : Type}

/-- A byte is part of the half word around it. -/
theorem ld8_of_half {C : Ctx} {m m' : W → W} {x y : W} (hy : y.toNat % 4 = 0) (h1 : y.toNat ≤ x.toNat) (h2 : x.toNat < y.toNat + 4)
    (h : ld32 C m' y = ld32 C m y) : ld8 C m' x = ld8 C m x := by
  have ea : align8 x = align8 y := BitVec.eq_of_toNat_eq (by rw [align8_toNat, align8_toNat]; omega)
  rw [ld32_eq C _ hy, ld32_eq C _ hy] at h
  rw [ld8_eq, ld8_eq, ea]
  split
  · rename_i hd
    rw [ite_eq_left hd, ite_eq_left hd] at h
    have h := Option.some.inj h
    refine congrArg some (congrArg _ ?_)
    have a1 := (m (align8 y)).isLt; have a2 := (m' (align8 y)).isLt
    generalize (m (align8 y)) = p at *
    generalize (m' (align8 y)) = q at *
    by_cases h0 : y.toNat % 8 = 0
    · rw [ite_eq_left h0, ite_eq_left h0] at h
      have h := congrArg BitVec.toNat h
      simp only [lo32, BitVec.toNat_ofNat] at h
      have : x.toNat % 8 = 0 ∨ x.toNat % 8 = 1 ∨ x.toNat % 8 = 2 ∨ x.toNat % 8 = 3 := by omega
      rcases this with e | e | e | e <;> rw [e] <;> omega
    · rw [ite_eq_right h0, ite_eq_right h0] at h
      have h := congrArg BitVec.toNat h
      simp only [hi32, BitVec.toNat_ofNat] at h
      have : x.toNat % 8 = 4 ∨ x.toNat % 8 = 5 ∨ x.toNat % 8 = 6 ∨ x.toNat % 8 = 7 := by omega
      rcases this with e | e | e | e <;> rw [e] <;> omega
  · rfl

/-- The address of a memo word. -/
def colA : Nat → W → W
  | 0, i => rowV i + 16
  | 1, i => rowV i + 24
  | 2, i => rowV i + 28
  | 3, i => auxV i + 8
  | 4, i => auxV i + 12
  | _, i => tyA i

theorem colA_nat {i : W} (h : i.toNat < 2 ^ 28) : ∀ c, (colA c i).toNat = 32 * i.toNat + 16 ∨ (colA c i).toNat = 32 * i.toNat + 24 ∨
    (colA c i).toNat = 32 * i.toNat + 28 ∨ (colA c i).toNat = 16 * i.toNat + 8 ∨ (colA c i).toNat = 16 * i.toNat + 12 ∨
    (colA c i).toNat = 312995741696 + 4 * i.toNat := by
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := rowW_addr h
  have t := tyA_toNat h
  intro c
  unfold colA
  split <;> omega

theorem rowW_colA {C : Ctx} {m : W → W} {i : W} {c : Nat} (hc : c ≤ 5) : rowW C m i c = ld32 C m (colA c i) := by
  rcases c with _ | _ | _ | _ | _ | _ | c <;> first | rfl | omega

theorem colA_inj {i j : W} (hi : 2 ^ 27 < i.toNat) (hi' : i.toNat < 2 ^ 28) (hj : 2 ^ 27 < j.toNat) (hj' : j.toNat < 2 ^ 28) {c d : Nat} (hc : c ≤ 5) (hd : d ≤ 5)
    (h : (colA c i).toNat = (colA d j).toNat) : c = d ∧ i.toNat = j.toNat := by
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := rowW_addr hi'
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := rowW_addr hj'
  have t := tyA_toNat hi'
  have t' := tyA_toNat hj'
  rcases c with _ | _ | _ | _ | _ | _ | c <;> rcases d with _ | _ | _ | _ | _ | _ | d <;> simp only [colA] at h <;> omega

/-- One word of a column. -/
def Gh.put (g : Gh) (c v : Nat) (w : W) : Gh := { g with col := fun c' v' => if c' = c ∧ v' = v then w else g.col c' v' }

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- **A memo word of a row is written**; what the columns say then is the caller's to show. -/
theorem Mach.putAt {m : W → W} (h : Mach C m I S F cells nn fs ty) {c : Nat} (hc : c ≤ 5) {i : W} (v1 : 2 ^ 27 < i.toNat) (v2 : i.toNat < S.n) {w : W}
    (hw : w.toNat < 2 ^ 32) : ∃ m', st32 C m (colA c i) w = some m' ∧ ld32 C m' (colA c i) = some w ∧
      (∀ a : W, a.toNat % 4 = 0 → a.toNat ≠ (colA c i).toNat → ld32 C m' a = ld32 C m a) ∧ (∀ a, a ≠ align8 (colA c i) → m' a = m a) ∧
      ∀ ty' : Gh, ty'.ty = ty.ty → ty'.sp = ty.sp → ty'.pool = ty.pool → ColOK C m' I fs.vals.size ty' → Mach C m' I S F cells nn fs ty' := by
  have v3 := h.st.val.n1
  have hn := colA_nat (i := i) (by omega) c
  have ha8 := align8_toNat (colA c (i))
  have hDV := h.st.val.dom
  have hd : C.dom (align8 (colA c (i))) = true := by
    by_cases q : (align8 (colA c (i))).toNat < 2 ^ 33
    · exact hDV.lo _ (by omega) (by omega) q
    · exact hDV.ty _ (by omega) (by omega) (by omega)
  obtain ⟨m', e, r1, r2, r3⟩ := st32_frame (C := C) (m := m) w (a := colA c (i)) (by omega) hd
  refine ⟨m', e, by rw [r1, lo32_small hw], fun a a1 a2 => r2 a a1 (ne_of_toNat a2), r3, fun ty' g1 g2 g3 hcol => ?_⟩
  have low : ∀ a : W, a.toNat ≠ (align8 (colA c (i))).toNat → m' a = m a := fun a q => r3 a (ne_of_toNat q)
  have half : ∀ a : W, a.toNat % 4 = 0 → a.toNat ≠ (colA c (i)).toNat → ld32 C m' a = ld32 C m a := fun a a1 a2 => r2 a a1 (ne_of_toNat a2)
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have eVT : VT.toNat = 68719481216 := rfl
  have eVN : VN.toNat = 68719477768 := rfl
  have eSP : SPP.toNat = 68719477776 := rfl
  have hix : ∀ a, IxOwn S a → m' a = m a := fun a q => low a fun q2 => by
    have hs1 := h.st.val.lb.ty; have hs2 := h.st.val.lnb.ty
    have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.st.val.two.le
    unfold IxOwn at q; unfold ConPanqueque.Lift.Memo.Apart at hs1 hs2; omega
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.st.val.two.le
  have hbf := h.st.val.idx.fits; have hba := h.st.val.idx.al
  have sp1 := h.st.val.sp1
  have hval : ValRep C m' S := { h.st.val with
    two := h.st.val.two.frame (fun a a1 a2 _ => hix a (.inl ⟨a1, a2⟩))
      (fun a a1 a2 => hix a (.inr (.inl ⟨by omega, a2⟩))) (fun a a1 a2 => hix a (.inr (.inr ⟨a1, a2⟩)))
    idx := h.st.val.idx.frame (hix _ (.inl (by decide))) (hix _ (.inl (by decide))) (hix _ (.inl (by decide)))
      fun j hj => hix _ (.inr (.inl (by
        have q1 := align8_toNat (slot4 S.b j)
        have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
        omega)))
    nxt := (low VN (by omega)).trans h.st.val.nxt
    spw := (low SPP (by omega)).trans h.st.val.spw
    cnt := (hix _ (.inl (by decide))).trans h.st.val.cnt
    rows := fun u i1 i2 => by
      have hr := h.st.val.rows u i1 i2
      have r0 := rowV_toNat (i := u) (by omega)
      have r8 : (rowV u + 8).toNat = 32 * u.toNat + 8 := by rw [← r0]; exact addK _ 8 (by omega)
      have r20 : (rowV u + 20).toNat = 32 * u.toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
      have w0 : m' (rowV u) = m (rowV u) := low _ (by omega)
      have w8 := half (rowV u + 8) (by omega) (by omega)
      have w20 := half (rowV u + 20) (by omega) (by omega)
      have b20 : ld8 C m' (rowV u + 20) = ld8 C m (rowV u + 20) := ld8_of_half (by omega) (Nat.le_refl _) (by omega) w20
      generalize S.key u = k at hr ⊢
      cases k with
      | row t a b k =>
        obtain ⟨hp, h1, h2, h3⟩ := hr
        exact ⟨hp, by simp only [ld64, w0]; exact h1, b20.trans h2, fun e => w8.trans (h3 e)⟩
      | app hd as =>
        obtain ⟨p, p0, p1, h1, h2, h3, h4, hl, ⟨w, h5, hw⟩, h6, h7⟩ := hr
        have r4 : (rowV u + 4).toNat = 32 * u.toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
        refine ⟨p, p0, p1, (half _ (by omega) (by omega)).trans h1, h2, b20.trans h3, w8.trans h4, hl, ⟨w, w20.trans h5, hw⟩, fun j x hx => ?_, fun x hx => (half _ (by omega) (by omega)).trans (h7 x hx)⟩
        have hj : j < as.length := (List.getElem?_eq_some_iff.mp hx).1
        have e4 : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        have e5 := slot4_toNat (b := p <<< (2 : Nat)) (n := as.length) (by omega) (Nat.le_of_lt hj)
        exact (half _ (by omega) (by omega)).trans (h6 j x hx) }
  have hF : ∀ a, AreaF F a → m' a = m a := fun a q => r3 a fun e => h.st.sep a (by
    rw [e]
    by_cases q : (align8 (colA c (i))).toNat < 2 ^ 33
    · exact .inl ⟨by omega, q⟩
    · exact .inr (.inr (.inr (.inl (by omega))))) q
  refine { h with
    st := { h.st with val := hval, fra := h.st.fra.frame hF }
    memo := g1.symm ▸ h.memo.frame (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun a ha => r3 a fun e => ?_)
      fun f hf o ho => ld32_congr (h.cells.al f hf o ho) (hF _ (h.st.cell_in hf ho).2)
    org := h.org.frame (.refl _ _) rfl (Nat.le_refl _) rfl fun u u0 u1 => ?_
    tyOK := fun f n q => by rw [g1]; exact h.tyOK f n q
    col := hcol
    pool := by
      have q := h.pool.frame h.st.val.sp1 fun a a1 a2 => low a (by omega)
      exact ⟨by rw [g2]; exact q.le, fun a a1 a2 a3 => by rw [g3]; exact q.rd a a1 a2 (by rw [g2] at a3; exact a3)⟩
    dep := h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => by
      rcases ha with ha | ⟨f, hf, rfl⟩ | ha
      · exact low a (by omega)
      · exact hF _ (.inl (by
          obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
          obtain ⟨r0, -, -⟩ := h.st.fw_al hf
          omega))
      · unfold AreaFC at ha; exact low a (by omega) }
  · unfold AreaM at ha; rw [e] at ha; omega
  · obtain ⟨a1, a2, a3, a4⟩ := h.st.aux u0 u1
    exact low _ (by omega)

/-- **A memo word is written.** -/
theorem Mach.putCol {m : W → W} (h : Mach C m I S F cells nn fs ty) {c v : Nat} (hc : c ≤ 5) (h0' : 0 < v) (hv : v < fs.vals.size) {w : W}
    (hw : w.toNat < 2 ^ 32) : ∃ m', st32 C m (colA c (I.V v)) w = some m' ∧ Mach C m' I S F cells nn fs (ty.put c v w) ∧
      ∀ a, a ≠ align8 (colA c (I.V v)) → m' a = m a := by
  obtain ⟨-, v1, v2, v3⟩ := h.st.aux h0' hv
  have hn := colA_nat (i := I.V v) (by omega) c
  obtain ⟨m', e, r1, half, r3, key⟩ := h.putAt hc v1 v2 hw
  refine ⟨m', e, key _ rfl rfl rfl ⟨fun u u0 u1 d => ?_, fun d u hu => ?_, fun n f h0 => ?_⟩, r3⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.st.aux u0 u1
    have old := h.col.rd u u0 u1 d
    show _ = some (if d = c ∧ u = v then w else ty.col d u)
    by_cases hd5 : d ≤ 5
    · rw [rowW_colA hd5] at old ⊢
      by_cases e : d = c ∧ u = v
      · obtain ⟨rfl, rfl⟩ := e
        rw [ite_eq_left ⟨rfl, rfl⟩, r1]
      · rw [ite_eq_right e, ← old]
        have hn' := colA_nat (i := I.V u) (by omega) d
        refine half _ (by omega) fun q => e ?_
        obtain ⟨q1, q2⟩ := colA_inj (by omega) (by omega) v1 (by omega) hd5 hc q
        exact ⟨q1, h.st.vf.ids.V_inj u0 u1 h0' hv (BitVec.eq_of_toNat_eq q2)⟩
    · rw [ite_eq_right (fun q : d = c ∧ u = v => hd5 (q.1 ▸ hc)), ← old]
      obtain ⟨-, -, -, e4, -⟩ := rowW_addr (i := I.V u) (by omega)
      have r0 := rowV_toNat (i := I.V u) (by omega)
      have r20 : (rowV (I.V u) + 20).toNat = 32 * (I.V u).toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
      have : ∀ m : W → W, rowW C m (I.V u) d = ld8 C m (rowV (I.V u) + 21) := fun m => by
        rcases d with _ | _ | _ | _ | _ | _ | d <;> first | rfl | exact absurd (by decide) hd5
      rw [this, this]
      exact ld8_of_half (y := rowV (I.V u) + 20) (by omega) (by omega) (by omega) (half _ (by omega) (by omega))
  · show (if d = c ∧ u = v then w else ty.col d u) = 0
    rw [ite_eq_right (by omega)]; exact h.col.zero d u hu
  · obtain ⟨a2, a3, a4, -⟩ := h.st.taux h0
    have hne := h.st.tne h0 h0' hv
    have q : ∀ d, d ≤ 5 → rowW C m' (I.T n f) d = rowW C m (I.T n f) d := fun d hd5 => by
      rw [rowW_colA hd5, rowW_colA hd5]
      have hn' := colA_nat (i := I.T n f) (by omega) d
      exact half _ (by omega) fun q => hne (colA_inj a2 (by omega) v1 (by omega) hd5 hc q).2
    rw [q 1 (by decide), q 2 (by decide)]; exact h.col.lrd n f h0

/-- The word `VWCC` of a λ-type row in the ghost. -/
def Gh.putL (g : Gh) (n f : Nat) (w : W) : Gh := { g with lcol := fun n' f' => if n' = n ∧ f' = f then w else g.lcol n' f' }

/-- **The word `VWCC` of a λ-type row is written.** -/
theorem Mach.putColT {m : W → W} (h : Mach C m I S F cells nn fs ty) {n f : Nat} (h0 : I.T n f ≠ 0) {w : W}
    (hw : w.toNat < 2 ^ 32) : ∃ m', st32 C m (colA 1 (I.T n f)) w = some m' ∧ Mach C m' I S F cells nn fs (ty.putL n f w) ∧
      ∀ a, a ≠ align8 (colA 1 (I.T n f)) → m' a = m a := by
  obtain ⟨v1, v2, v3, v4⟩ := h.st.taux h0
  obtain ⟨m', e, r1, half, r3, key⟩ := h.putAt (c := 1) (by decide) v1 v2 hw
  have oth : ∀ i : W, 2 ^ 27 < i.toNat → i.toNat < 2 ^ 28 → i.toNat ≠ (I.T n f).toNat → ∀ d, rowW C m' i d = rowW C m i d := fun i i1 i2 hne d => by
    by_cases hd5 : d ≤ 5
    · rw [rowW_colA hd5, rowW_colA hd5]
      have hn' := colA_nat (i := i) i2 d
      exact half _ (by omega) fun q => hne (colA_inj i1 i2 v1 (by omega) hd5 (by decide) q).2
    · obtain ⟨-, -, -, e4, -⟩ := rowW_addr (i := i) i2
      have hn := colA_nat (i := I.T n f) (by omega) 1
      have r0 := rowV_toNat (i := i) i2
      have r20 : (rowV i + 20).toNat = 32 * i.toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
      have : ∀ m : W → W, rowW C m i d = ld8 C m (rowV i + 21) := fun m => by
        rcases d with _ | _ | _ | _ | _ | _ | d <;> first | rfl | exact absurd (by decide) hd5
      rw [this, this]
      exact ld8_of_half (y := rowV i + 20) (by omega) (by omega) (by omega) (half _ (by omega) (by omega))
  refine ⟨m', e, key _ rfl rfl rfl ⟨fun u u0 u1 d => ?_, h.col.zero, fun n' f' q => ?_⟩, r3⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.st.aux u0 u1
    rw [oth _ a2 (by omega) fun q => h.st.tne h0 u0 u1 q.symm]; exact h.col.rd u u0 u1 d
  · show _ = some (if n' = n ∧ f' = f then w else ty.lcol n' f') ∧ _
    by_cases c : n' = n ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := c
      rw [ite_eq_left ⟨rfl, rfl⟩]
      refine ⟨r1, ?_⟩
      obtain ⟨-, x, hx⟩ := h.col.lrd _ _ h0
      refine ⟨x, (half (colA 2 (I.T n' f')) ?_ ?_).trans hx⟩
      · have := colA_nat (i := I.T n' f') (by omega) 2; omega
      · exact fun q => absurd (colA_inj v1 (by omega) v1 (by omega) (by decide) (by decide) q).1 (by decide)
    · rw [ite_eq_right c]
      obtain ⟨a2, a3, a4, -⟩ := h.st.taux q
      have hne : (I.T n' f').toNat ≠ (I.T n f).toNat := fun e => c (by
        have e := congrArg S.key (BitVec.eq_of_toNat_eq e)
        obtain ⟨-, t3, t4⟩ := h.st.vf.tys _ _ q
        obtain ⟨-, s3, s4⟩ := h.st.vf.tys _ _ h0
        rw [t4, s4] at e
        injection e with _ e1 e2
        exact ⟨h.st.vf.ids.N_inj _ _ t3.1 s3.1 e1, h.st.vf.ids.F_inj _ _ t3.2 s3.2 e2⟩)
      rw [oth _ a2 (by omega) hne, oth _ a2 (by omega) hne]; exact h.col.lrd _ _ q

/-- The tables of the engine are not the machine's. -/
theorem Mach.setT {m : W → W} (h : Mach C m I S F cells nn fs ty) (f : NM.L2.Tabs → NM.L2.Tabs) : Mach C m I S F cells nn (NM.L2.setT f fs) ty :=
  ⟨⟨h.st.val, h.st.sv, h.st.fra, h.st.sf, h.st.sep, h.st.vf, h.st.ff⟩, h.memo, h.inV, h.inF, h.evOK, h.tyOK, h.n0, h.v0, ⟨h.org.rd, h.org.lt⟩, ⟨h.col.rd, h.col.zero, h.col.lrd⟩, h.pool, h.dep.frame h.st (.refl _ _) rfl rfl fun _ _ => rfl⟩

end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The words of weak-head reduction's tables. -/
def MemoA (a : W) : Prop :=
  (2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat < 312995741696 + 2 ^ 30) ∨ a = GFUEL

/-- **The engine changes tables of weak-head reduction** and nothing else. -/
theorem EPre.tabs (hV : EnvN L) (h : EPre L T nn ty b s I fs) {m' : W → W} {ty' : Gh} (f : NM.L2.Tabs → NM.L2.Tabs)
    (hM : ∀ S F cells, Mach C s.mem I S F cells nn fs ty → Mach C m' I S F cells nn fs ty') (hm : ∀ a, ¬ MemoA a → m' a = s.mem a)
    (gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool) (gr : GhRest fs ty ty') (hr : restT (f fs.c.t) = restT fs.c.t)
    (h1 : ∀ (k r : Nat), NM.assoc k fs.c.t.wcc = some r → NM.assoc k (f fs.c.t).wcc = some r)
    (h2 : ∀ (k r : Nat), NM.assoc k fs.c.t.w = some r → NM.assoc k (f fs.c.t).w = some r)
    (hc : Cols C ty' m' I (NM.L2.setT f fs))
    (hd : ∀ p ∈ (f fs.c.t).dom, p ∈ fs.c.t.dom ∨ NM.L2.DomRow fs p.1 p.2 := by exact fun _ h => .inl h) : EStep L T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I (NM.L2.setT f fs) := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  obtain ⟨hle, hwf, hcok⟩ := NM.L2.setT_spec hp.wf hp.cok f h1 h2 hd
  have hg : Grow fs (NM.L2.setT f fs) := ⟨fun _ _ q => q, Nat.le_refl _⟩
  have eF : GFUEL.toNat = 68719477800 := rfl
  have e1 := GSS_nat; have e2 := GEP_nat
  have o : ∀ a, (AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → m' a = s.mem a := fun a ha => hm a fun q => by
    have q : (2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat < 312995741696 + 2 ^ 30) ∨ a.toNat = 68719477800 :=
      q.imp_right fun q => q.imp_right fun q => by rw [q]; exact eF
    unfold AreaC AreaN AreaFC AreaL AreaK AreaT SSBn at ha
    rcases ha with p | p | p | p | p | p | p | p <;> first | omega | (rw [p] at q; omega)
  have hS : ∀ a, MemoA a → a = GFUEL ∨ AreaS a := fun a q => by
    rcases q with q | q | q
    · exact .inr (.inl (.inl (by omega)))
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inl q
  have hL : ∀ a, L.A a → m' a = s.mem a := fun a ha => hm a fun q => (hS a q).elim (fun e => hV.fuel (by rw [e] at ha; exact ha)) fun e => L.sep a ha (.inl e)
  have hE : ∀ a, ¬ AreaE L.A a → ¬ FcOwn a → a ≠ GFUEL → m' a = s.mem a := fun a a1 _ a3 => hm a fun q => (hS a q).elim a3 fun e => a1 (.inl e)
  refine ⟨SameF.refl _, IdExt.refl _ _, rfl, hg, hle, gh, ⟨⟨cells, ⟨⟨⟨S, F, (hM S F cells hMa).setT f⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.evm.hint⟩,
    hp.evc, hp.top, hwf, hcok⟩, ?_⟩, hc, T.keep hJ (SameF.refl _) (IdExt.refl _ _) hle rfl hr gr hE⟩, fun a a1 a2 a3 => ?_⟩
  · exact hp.evm.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha])
  · exact hp.evm.frc.frame (IdExt.refl _ _) hg fun a ha => o a (by simp [ha])
  · exact hp.evm.nod.frame (fun n hn => hMa.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha])
  · exact L.frame _ _ _ hL hp.evm.lvl
  · exact (o _ (by simp)).trans hp.evm.ss
  · refine hT.frame hV.reg hp.evm.far (fun _ _ => rfl) fun q hq => hm q fun c => ?_
    have e0 : GFC.toNat = 68719477792 := rfl
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    have c : (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ q.toNat ∧ q.toNat < 312995741696 + 2 ^ 30) ∨ q.toNat = 68719477800 :=
      c.imp_right fun q => q.imp_right fun q => by rw [q]; exact eF
    rcases hq with hq | hq
    · rw [hq] at c; omega
    · unfold T64.Own at hq; omega
  · have := hp.top.hi
    have q := align8_toNat a
    refine ld32_congr a2 (o _ (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold AreaT SSBn SSE at *; omega

/-- The row of a value that `whnf_core` reduces. -/
def RedV (fs : NM.L2.State) (x : Nat) : Prop := VOK fs x ∧ NM.L2.redK (rowD fs x).kind = true

/-- **The table `wcc` gets the entry `r` for the ids of `Q`**; its cells are written already. -/
theorem EPre.toWcc (hV : EnvN L) (h : EPre L T nn ty b s I fs) {m' : W → W} {ty' : Gh} {Q : List Nat} {r : Nat} {l : List (Nat × Nat)}
    (hQ : ∀ x ∈ Q, RedV fs x ∧ VOK fs r ∧ (NM.L2.FixC fs r ∨ r ∈ Q) ∧ (NM.assoc x fs.c.t.wcc = none ∨ NM.assoc x fs.c.t.wcc = some r))
    (hl : ∀ k, NM.assoc k l = if k ∈ Q then some r else NM.assoc k fs.c.t.wcc) (hl2 : ∀ p ∈ l, VOK fs p.1 ∧ VOK fs p.2)
    (hM : ∀ S F cells, Mach C s.mem I S F cells nn fs ty → Mach C m' I S F cells nn fs ty') (hm : ∀ a, ¬ MemoA a → m' a = s.mem a)
    (hf : m' GFUEL = s.mem GFUEL) (gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool) (gt : ty'.ty = ty.ty)
    (gc : ∀ c v, ty'.col c v = if c = 1 ∧ v ∈ Q then I.V r else ty.col c v) (gl : ty'.lcol = ty.lcol := by rfl) :
    EStep L T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I (NM.L2.setT (fun t => { t with wcc := l }) fs) := by
  have hCo := h.cols
  have mono : ∀ (k x : Nat), NM.assoc k fs.c.t.wcc = some x → NM.assoc k l = some x := fun k x q => by
    rw [hl]
    split
    · rename_i hk
      rcases (hQ k hk).2.2.2 with e | e
      · rw [e] at q; exact nomatch q
      · rw [← q, e]
    · exact q
  have fx : ∀ x, NM.L2.FixC fs x → NM.L2.FixC (NM.L2.setT (fun t => { t with wcc := l }) fs) x := fun x q => q.imp id (mono x x)
  refine h.tabs hV (fun t => { t with wcc := l }) hM hm gh ⟨gt, fun c v _ c1 _ _ => ?_, fun v rr h1 h2 _ => ?_, fun v rr _ _ => ?_⟩ rfl mono (fun _ _ q => q)
    { hCo with
      zero := fun c v hv => ?_, wcc := fun v rr v0 h1 h2 => ?_, w := fun v rr v0 h1 h2 => ?_, red := fun v h1 => ?_, unf := fun v h1 => ?_
      dom := fun v n f h1 => by
        have h1 : fs.vals[v]? = _ := h1
        rw [gc, ite_eq_right fun q => by have := (hQ v q.2).1.2; rw [NM.L2.rowD_of h1] at this; exact nomatch this]; exact hCo.dom v n f h1
      ldom := fun n f => by rw [gl]; exact hCo.ldom n f
      rwcc := hl2
      fixC := fun k x hx => ?_
      fixW := fun k x hx => (hCo.fixW k x hx).imp id id
      burn := by
        have q := hCo.burn
        rw [ld64] at q ⊢
        rw [hf]; exact q }
  · rw [gc, ite_eq_right fun q => c1 q.1]
  · rw [gc, ite_eq_right fun q => ?_]
    have := (hQ v q.2).1.2
    rw [NM.L2.rowD_of h1, h2] at this; exact nomatch this
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]
  · rw [gc, ite_eq_right fun q => ?_]
    · exact hCo.zero c v hv
    · exact absurd (hQ v q.2).1.1.2 (Nat.not_lt.mpr hv)
  · show _ = optW I.V (NM.assoc v l)
    rw [gc, hl]
    by_cases q : v ∈ Q
    · rw [ite_eq_left ⟨rfl, q⟩, ite_eq_left q]; rfl
    · rw [ite_eq_right fun c => q c.2, ite_eq_right q]; exact hCo.wcc v rr v0 h1 h2
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.w v rr v0 h1 h2
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.red v h1
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.unf v h1
  · have hx : NM.assoc k l = some x := hx
    rw [hl] at hx
    by_cases q : k ∈ Q
    · rw [ite_eq_left q] at hx
      obtain rfl := Option.some.inj hx
      rcases (hQ k q).2.2.1 with e | e
      · exact fx _ e
      · exact .inr (by show NM.assoc _ l = _; rw [hl, ite_eq_left e])
    · rw [ite_eq_right q] at hx; exact fx _ (hCo.fixC k x hx)

/-- **One memo cell of `whnf_core`**: what is read there, and what the two good cases do. -/
theorem EPre.cellWcc (hV : EnvN L) (h : EPre L T nn ty b s I fs) {x : Nat} (hx : RedV fs x) :
    ∃ o, ld32 C s.mem (I.V x <<< (5 : Nat) + 24) = some o ∧ o = optW I.V (NM.assoc x fs.c.t.wcc) ∧ (o = 0 → NM.assoc x fs.c.t.wcc = none) ∧
      ∀ r, VOK fs r → (NM.L2.FixC fs r ∨ r = x) →
        (o = I.V r → NM.assoc x fs.c.t.wcc = some r ∧
          EStep L T nn ty b s.mem s.ffi I fs ty s I (NM.L2.setT (fun t => { t with wcc := (x, r) :: t.wcc }) fs)) ∧
        (o = 0 → ∃ m', st32 C s.mem (I.V x <<< (5 : Nat) + 24) (I.V r) = some m' ∧
          EStep L T nn ty b s.mem s.ffi I fs (ty.put 1 x (I.V r)) { s with mem := m' } I (NM.L2.setT (fun t => { t with wcc := (x, r) :: t.wcc }) fs)) := by
  obtain ⟨⟨x0, x1⟩, xk⟩ := hx
  have hrow : fs.vals[x]? = some (fs.vals[x]'x1) := Array.getElem?_eq_getElem x1
  rw [NM.L2.rowD_of hrow] at xk
  obtain ⟨cells, hp, hT⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  have hVn : ∀ r, VOK fs r → I.V r ≠ 0 ∧ (I.V r).toNat < 2 ^ 32 := fun r hr => by
    have q := hMa.st.vf.ids.V_lo r hr.1 hr.2
    exact ⟨fun e => by rw [e, show (0 : W).toNat = 0 from rfl] at q; omega, hMa.V_lt hr.1 hr.2⟩
  have ho := h.cols.wcc x _ x0 hrow xk
  have hl : ∀ (r k : Nat), NM.assoc k ((x, r) :: fs.c.t.wcc) = if k ∈ [x] then some r else NM.assoc k fs.c.t.wcc := fun r k => by
    rw [NM.assoc]
    by_cases q : x = k
    · rw [ite_eq_left (by simpa using q), ite_eq_left (by simp [q])]
    · rw [ite_eq_right (by simpa using q), ite_eq_right (by simpa using fun e : k = x => q e.symm)]
  have hl2 : ∀ r, VOK fs r → ∀ p ∈ (x, r) :: fs.c.t.wcc, VOK fs p.1 ∧ VOK fs p.2 := fun r hr p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨x0, x1⟩, hr⟩
    · exact h.cols.rwcc p hp
  refine ⟨ty.col 1 x, hMa.col.rd x x0 x1 1, ho, fun e => ?_, fun r hr hfx => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [ho] at e
    cases q : NM.assoc x fs.c.t.wcc with
    | none => rfl
    | some r => rw [q] at e; exact absurd e (hVn r (h.cols.rwcc _ (assoc_in q)).2).1
  · have ha : NM.assoc x fs.c.t.wcc = some r := by
      rw [ho] at e
      cases q : NM.assoc x fs.c.t.wcc with
      | none => rw [q] at e; exact absurd e.symm (hVn r hr).1
      | some r' =>
        rw [q] at e
        have hr' : VOK fs r' := (h.cols.rwcc _ (assoc_in q)).2
        rw [hMa.st.vf.ids.V_inj hr'.1 hr'.2 hr.1 hr.2 e]
    refine ⟨ha, h.toWcc hV (Q := [x]) (r := r) (fun y hy => ?_) (hl r) (hl2 r hr) (fun _ _ _ q => q) (fun _ _ => rfl) rfl ⟨rfl, rfl⟩ rfl fun c v => ?_⟩
    · obtain rfl := List.mem_singleton.mp hy
      exact ⟨⟨⟨x0, x1⟩, by rw [NM.L2.rowD_of hrow]; exact xk⟩, hr, hfx.imp id fun q => by simp [q], .inr ha⟩
    · split
      · rename_i q
        obtain ⟨rfl, q⟩ := q
        obtain rfl := List.mem_singleton.mp q
        exact e
      · rfl
  · have hn : NM.assoc x fs.c.t.wcc = none := by
      rw [ho] at e
      cases q : NM.assoc x fs.c.t.wcc with
      | none => rfl
      | some r => rw [q] at e; exact absurd e (hVn r (h.cols.rwcc _ (assoc_in q)).2).1
    obtain ⟨m', e1, -, e3⟩ := hMa.putCol (c := 1) (by decide) x0 x1 (hVn r hr).2
    obtain ⟨-, a2, a3, a4⟩ := hMa.st.aux x0 x1
    obtain ⟨-, r2, -⟩ := rowW_addr (i := I.V x) (by omega)
    have r2 : (colA 1 (I.V x)).toNat = _ := r2
    have r3 := align8_toNat (colA 1 (I.V x))
    have hne : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => e3 a fun q => ha (.inl (by rw [q]; omega))
    refine ⟨m', e1, h.toWcc hV (Q := [x]) (r := r) (fun y hy => ?_) (hl r) (hl2 r hr) (fun S F cells q => ?_) hne
      (e3 _ (ne_of_toNat (by have : GFUEL.toNat = 68719477800 := rfl; omega))) ⟨rfl, rfl⟩ rfl fun c v => ?_⟩
    · obtain rfl := List.mem_singleton.mp hy
      exact ⟨⟨⟨x0, x1⟩, by rw [NM.L2.rowD_of hrow]; exact xk⟩, hr, hfx.imp id fun q => by simp [q], .inl hn⟩
    · obtain ⟨m2, f1, f2, -⟩ := q.putCol (c := 1) (by decide) x0 x1 (hVn r hr).2
      obtain rfl := Option.some.inj (f1.symm.trans e1)
      exact f2
    · show (if c = 1 ∧ v = x then _ else _) = _
      simp only [List.mem_singleton]

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.Mach.putCol
#print axioms ConPanqueque.Lift.Stores.EPre.cellWcc
