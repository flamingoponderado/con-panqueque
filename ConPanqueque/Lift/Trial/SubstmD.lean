import ConPanqueque.Lift.Trial.SubstmC

/-!
# Trial: the substitution in a closure

**`clo_wp`**: the branch of `substm_go` for a closure, for any kind of row (`hrd`: its words, `hin`: how the new row is made).
**`sub_clo_wp`**: for the values.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FW FCell FRep FarOK farL internF internV fPack AtomOps State VOK VRec Memo SigOK MemoOK NoTrail vdOf fvdOf)

variable {σ : Type}

noncomputable def cloE (C : Ctx) (w key : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (3 : Nat) + 20)) fun v1 =>
  PM.ev (fun s => ld64 C s.mem 68719477760) fun v2 =>
  if 148176367616 < v2 + v1 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
  PM.popS (fun vs => vs.tail.tail.tail.tail) ((PM.popS List.tail (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 3 0 then 1 else 0))
    (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + x.getD 1 0 <<< (2 : Nat))) fun v =>
      PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))
    ((v <<< (3 : Nat) + 36) :: 0 :: v2 :: v1 :: v :: x.getD 1 0 :: w :: key :: x))).seqS fun x =>
  PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (3 : Nat) + 16)) fun v => PM.popS List.tail ((PM.while (fun _ _ => some 1) (fun x =>
      (if x.getD 0 0 = 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 0 0 <<< (5 : Nat) + 16)) fun v => (if v ≤ x.getD 12 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
      if 148176367616 < x.getD 2 0 + x.getD 1 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11
      else PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 0 0 <<< (5 : Nat))) fun v => PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) v)
        (PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 0 0 <<< (5 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 + 1)).set 0 v)))) (v :: x)).seqS fun x =>
    PM.upd (fun m => st64 C m 68719477760 (x.getD 2 0 + (x.getD 1 0 <<< (2 : Nat) + 7 &&& 4294967288)))
      (((Fd C Nm.prog nmLi [x.getD 2 0, x.getD 1 0, x.getD 10 0, x.getD 11 0, x.getD 12 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (3 : Nat) + 16)) fun v => (PM.popS List.tail (PM.while (fun x _ => some (if x.getD 0 0 < x.getD 2 0 then 1 else 0))
        (fun x => PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 1 0 <<< (5 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1))))
        (x.getD 3 0 :: x.set 0 v))).seqS fun x =>
      (PM.while (fun x _ => some (if x.getD 3 0 < x.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + (x.set 1 (x.getD 1 0 - 1)).getD 1 0 <<< (2 : Nat))) fun y =>
        (Nm.l_far_cons C y (x.getD 0 0)).call (fun w => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 - 1)).set 0 w))) PM.throw) x).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (3 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem (x.getD 4 0 <<< (3 : Nat) + 8)) fun y1 =>
        (Nm.l_fr_intern C y y1 (x.getD 0 0) (x.getD 2 0) (x.getD 3 0)).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 9 0 <<< (5 : Nat))) fun v =>
          PM.popS List.tail (((Nm.l_intern C (x.getD 8 0) v w 0).call (fun w1 => PM.pure (SR.norm (w :: x.set 5 w1))) PM.throw).seqS fun x =>
            PM.upd (fun m => st64 C m 68719477760 (x.getD 3 0)) (PM.pure (SR.norm x)))) PM.throw)))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {g : Nat} {ps : W} {τ : List (Nat × Nat)} {lm : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {mm : Memo} {N : Nat} {w key t : W}

/-- The new frame. -/
structure NewFr (τ : List (Nat × Nat)) (lm : Nat) (mm : Memo) (fs : State) (fr : FRec) (m2 : Memo) (f2 : Nat) (fs3 : State) : Prop where
  ex : ∃ ys fs2, Gos τ lm fr.slots mm fs ys m2 fs2 ∧ internF ⟨fr.inst, ys⟩ fs2 = .ok (f2, fs3) ∧ (∀ y ∈ ys, y < fs2.vals.size)
  le : fs.Le fs3
  ok : ∃ fr2, fs3.frames[f2]? = some fr2 ∧ ∀ x ∈ fr2.slots, x < fs3.vals.size

set_option maxHeartbeats 2000000 in
/-- **The closure branch.** -/
theorem clo_wp (hlm : ∀ p ∈ τ, lm ≤ p.1) (hlm32 : lm < 2 ^ 32) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : SubAt T g ps τ lm nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) (hm : MemoOK fs τ mm) {V0 : W} {n f : Nat} {fr : FRec} (hfr : fs.frames[f]? = some fr)
    (hrf : ld32 C s.mem (V0 <<< (5 : Nat) + 4) = some (I.F f)) {P : Memo → Nat → State → W → State → IdMap → Prop}
    (hrd : ∀ m2 b2 ty3 s5 I3 fs3, EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ m2) nn ty b b2 s.mem s.ffi I fs ty3 s5 I3 fs3 → ld32 C s5.mem (V0 <<< (5 : Nat)) = some (I3.N n))
    (hin : ∀ m2 b2 ty3 s5 I3 fs3 f2, EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ m2) nn ty b b2 s.mem s.ffi I fs ty3 s5 I3 fs3 → NewFr τ lm mm fs fr m2 f2 fs3 →
      wp (Nm.l_intern C t (I3.N n) (I3.F f2) 0) (fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ m2) nn ty3 b2 s5.mem s5.ffi I3 fs3 (fun (_ : Nat) fs4 I4 => P m2 f2 fs3 y fs4 I4) s') X s5) :
    wp (cloE C w key [t, V0, ps, nw τ.length, nw lm]) (fun r' s' => s'.clock ≤ N ∧ ∃ m2 f2 fs3 y fs4 I4 ty4, NewFr τ lm mm fs fr m2 f2 fs3 ∧ P m2 f2 fs3 y fs4 I4 ∧
      EStep (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ m2) nn ty b s.mem s.ffi I fs ty4 s' I4 fs4 ∧ r' = .norm (y :: w :: key :: [t, V0, ps, nw τ.length, nw lm])) X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hb := h.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hwf := h.wf
  have hσ := h.tab.2.sig
  have hsl : ∀ x ∈ fr.slots, x < fs.vals.size := (hwf.frames f fr hfr).2
  obtain ⟨cells, u, hu, hrow, hfar, hO, hdw⟩ := h.frow hfr
  obtain ⟨q1, q2, q3, q4, q5⟩ := hu
  have q3 : u.ents = (fr.slots.take 63).filter (· ≠ 0) := q3
  have q5 : farL cells u.far = fr.slots.drop 63 := q5
  have hFb : (I.F f).toNat < 2415919040 := by
    obtain ⟨cells', hp, -⟩ := h.far
    obtain ⟨S', F, hM⟩ := hp.evm.mach
    obtain ⟨-, -, i2, i3⟩ := hM.st.fr_id (Array.getElem?_eq_some_iff.mp hfr).1; omega
  have r8 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have a16 : (rowF (I.F f) + 16).toNat = 8 * (I.F f).toNat + 16 := by rw [← r8]; exact addK _ 16 (by omega)
  have a36 : (rowF (I.F f) + 36).toNat = 8 * (I.F f).toNat + 36 := by rw [← r8]; exact addK _ 36 (by omega)
  have hel : u.ents.length ≤ 63 := by
    rw [q3]; exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  have l1 : (u.ents.map I.V).length = u.ents.length := List.length_map _
  have hcn : ld32 C s.mem (rowF (I.F f) + 20) = some (nw u.ents.length) := by
    have := hrow.cnt; rw [show (fkey I u).ents.length = u.ents.length from l1] at this; exact this
  have hev : ∀ x ∈ u.ents, x < fs.vals.size := fun x hx => by
    rw [q3] at hx; exact hsl x (List.mem_of_mem_take (List.mem_filter.mp hx).1)
  unfold cloE
  refine wp_ev (a := I.F f) (by exact hrf) (wp_ev (a := nw u.ents.length) (by exact hcn) (wp_ev (a := b) (by exact h.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_)))
  have hcap : ¬ 148176367616 < b + nw u.ents.length <<< (2 : Nat) := hcap
  have ena : (nw u.ents.length).toNat = u.ents.length := nw_toNat (by omega)
  rw [slot4_shift, ena, BitVec.lt_def, show (slot4 b u.ents.length).toNat = b.toNat + 4 * u.ents.length by
    simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap
  obtain ⟨M, hM⟩ : ∃ M, b.toNat + 4 * M = 148176367616 + 4 := ⟨(148176367616 + 4 - b.toNat) / 4, by omega⟩
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine wp_copyK (s := s) (m0 := s.mem) (p := rowF (I.F f) + 36) (d := b) (d' := b) (nW := nw u.ents.length) (out := []) (l := u.ents.map I.V) (N := M)
    (CopiedL.start hba (by omega)) hrow.ents (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h.vlo (hev y hy)) (by rw [l1]; show 0 + _ ≤ _; omega) (by omega)
    (h.sdom hbl (by omega)) (by rw [l1]; omega) (slot4_zero b).symm (by rw [ena, l1])
    (fun q => (rowF (I.F f) + 36) :: q :: b :: nw u.ents.length :: I.F f :: V0 :: w :: key :: [t, V0, ps, nw τ.length, nw lm])
    (fun _ _ => rfl) (fun _ => rfl) ?_
  intro s1 hf1 hk1 hc1
  rw [List.nil_append] at hc1
  refine wp_ev (a := nw u.far) (by exact (hc1.low (rowF (I.F f) + 16) (by omega) (by omega)).trans hrow.far) (wp_popS (wp_seqS ?_))
  have hfw := fun (Q : SR → St σ → Prop) => far_walk_wp (Q := Q) (C := C) (X := X) (s := s1) (m0 := s.mem) (dv := vdOf fs) (lm := lm) (N := M) (c0 := u.far) (b := b) (out := u.ents.map I.V) h.evc.hX hfar hO q4 hdw
    (fun v hv => h.vlo hv) hlm32 hc1 hbl hM (by rw [l1]; omega) (h.sdom hbl (by omega)) (r3 := nw u.ents.length) (r4 := I.F f) (r5 := V0) (r6 := w) (r7 := key) (r8 := t) (r9 := V0)
    (r10 := ps) (r11 := nw τ.length)
  simp only [l1, q5] at hfw
  refine hfw _ fun s2 i c hf2 hk2 hc hi e5 hlow hiM hc2 => ?_
  clear hfw
  have hf2 := hf2.trans hf1
  have hk2 : s2.clock ≤ N := Nat.le_trans hk2 (Nat.le_trans hk1 hN)
  have hxl : (u.ents ++ (fr.slots.drop 63).take i).length = u.ents.length + i := by rw [List.length_append, List.length_take]; omega
  rw [← List.map_append] at hc2
  obtain ⟨n1, n2, n3⟩ := spill7 (b := b) (n := u.ents.length + i) (by omega) (by omega)
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = b + (nw (u.ents.length + i) <<< (2 : Nat) + 7 &&& 4294967288) := ⟨_, rfl⟩
  rw [← hb2] at n1 n2 n3
  obtain ⟨u1, hm2⟩ := (EMid.refl h).fill hV hc2 hf2 hb (by omega) (b2 := b2) ⟨by omega, by omega, n3 hba⟩ (by omega)
  refine wp_upd (m := upd1 s2.mem GSS b2) (by show st64 C s2.mem GSS (b + (nw (u.ents.length + i) <<< (2 : Nat) + 7 &&& 4294967288)) = _; rw [← hb2]; exact u1) (wp_seqS ?_)
  have hat : ArgsAt C (upd1 s2.mem GSS b2) b ((u.ents ++ (fr.slots.drop 63).take i).map I.V) := hc2.at_.congr fun a a1 a2 a3 => by
    have q := align8_toNat a
    have := GSS_nat
    exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by omega)))
  have hxv : ∀ x ∈ u.ents ++ (fr.slots.drop 63).take i, x < fs.vals.size := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hev x hx
    · exact hsl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  refine wp_callC (N := N) hk2 (fun _ => ?_) (Q' := fun _ s' => ∃ zs mm' fs' I' ty', EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm') nn ty b b2 s.mem s.ffi I fs ty' s' I' fs' ∧
      Gos τ lm (u.ents ++ (fr.slots.drop 63).take i) mm fs zs mm' fs' ∧ ArgsAt C s'.mem b (zs.map I'.V)) ?_
  · unfold Fd nmLi; rw [Nm.F_substm_list hctx]
    show wp (Nm.l_substm_list C b (nw (u.ents.length + i)) ps (nw τ.length) (nw lm)) _ _ _
    rw [← hxl]
    exact substm_list_wp hlm hV hG (Nat.le_trans (Nat.sub_le _ _) hk2) hm2.dec hb hm hxv (by omega) hat
  rintro _ s3 k3 ⟨zs, m2, fs2, I2, ty2, c1, c2, c3⟩
  obtain ⟨d1, d2, d3, d4⟩ := c2.facts hlm hwf hσ hxv hm
  have hzl := c2.len
  rw [hxl] at hzl
  rw [q3] at c2
  obtain ⟨ys, y1, y2, y3⟩ := c2.slots fun x hx _ => by
    have hx' : x ∈ farL cells c := by rw [e5]; exact hx
    rw [vdOf_le hwf d2 (hsl x (List.mem_of_mem_drop (List.mem_of_mem_drop hx)))]; exact hlow x hx'
  rw [← q3] at y2 y3
  obtain ⟨-, -, -, y4⟩ := y1.facts hlm hwf hσ hsl hm
  obtain ⟨as, bs, rfl, la, lb⟩ : ∃ as bs, zs = as ++ bs ∧ as.length = u.ents.length ∧ bs.length = i :=
    ⟨zs.take u.ents.length, zs.drop u.ents.length, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
  rw [List.take_left' la] at y2
  rw [List.drop_left' la] at y3
  have hfr2 := d2.frames f fr hfr
  have eF : I.F f = I2.F f := (c1.ext.F f (Array.getElem?_eq_some_iff.mp hfr).1).symm
  refine wp_pure ?_
  rw [eF, ← la, ← lb]
  refine sub_frame_wp hV c1.pre hfr2 (as := as) (bs := bs) (ys := ys) (by omega) (by omega) y2 (by rw [y3, lb]) y1.pat y4 hbl (by omega) c3 k3 (N := N)
    (R := V0 :: w :: key :: [t, V0, ps, nw τ.length, nw lm]) ?_
  rintro w2 c9 s5 k5 ⟨f2, fs3, I3, ty3, ⟨g1, rfl⟩, g3⟩
  have c5 := c1.step g3
  have hnf : NewFr τ lm mm fs fr m2 f2 fs3 := ⟨⟨ys, fs2, y1, g1, y4⟩, d2.trans g3.le, by
    obtain ⟨-, -, g4, -⟩ := NM.L2.internF_spec c1.pre.wf (fr := ⟨fr.inst, ys⟩) (Nat.lt_of_lt_of_le (hwf.frames f fr hfr).1 d2.atoms.nin) y4 (noTrail_pat y1.pat (hwf.fcanon f fr hfr)) g1
    exact ⟨_, g4, fun x hx => g3.le.vlt (y4 x hx)⟩⟩
  refine wp_ev (a := I3.N n) (by exact hrd _ _ _ _ _ _ c5) (wp_popS (wp_seqS ?_))
  refine wp_callC (N := N) k5 (fun _ => hin _ _ _ _ _ _ _ c5.dec hnf) ?_
  rintro y s6 k6 ⟨_, fs4, I4, ty4, p1, p2⟩
  have c6 := c5.dec.step p2
  exact wp_pure (wp_upd (m := upd1 s6.mem GSS b) (by show st64 C s6.mem GSS b = _; rw [st64_upd1, ite_eq_left c6.pre.ss.2]) (wp_pure
    ⟨k6, m2, f2, fs3, y, fs4, I4, ty4, hnf, p1, c6.pop hV hb, rfl⟩))

/-- **A closure among the values.** -/
theorem sub_clo_wp (hlm : ∀ p ∈ τ, lm ≤ p.1) (hlm32 : lm < 2 ^ 32) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : SubAt T g ps τ lm nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) (hm : MemoOK fs τ mm) {v : Nat} (hv : VOK fs v) (hd : ¬ vdOf fs v ≤ lm) (hno : NM.assoc v mm = none)
    {c : Nat → Nat → VRec} (hc : IsClo c) {n f : Nat} (hr : fs.vals[v]? = some (c n f)) (ht : t = tagW (c n f)) :
    wp (cloE C w key [t, I.V v, ps, nw τ.length, nw lm]) (BrRes T g ps τ lm nn ty b s.mem s.ffi I fs v mm N w key [t, I.V v, ps, nw τ.length, nw lm]) X s := by
  have hK : ∀ (J : IdMap) f, toKey J (c n f) = .row t (J.N n) (J.F f) 0 := fun J f => by rw [ht]; rcases hc with rfl | rfl | rfl <;> rfl
  have hne : ∀ f, c n f ≠ .none := fun f => by rcases hc with rfl | rfl | rfl <;> exact fun q => nomatch q
  have hvar : ∀ f l ty, c n f ≠ .var l ty := fun f l ty => by rcases hc with rfl | rfl | rfl <;> exact fun q => nomatch q
  have ht8 : t ≠ 7 ∧ t ≠ 12 ∧ 8 ≤ t := by rw [ht]; rcases hc with rfl | rfl | rfl <;> simp only [tagW] <;> decide
  have hw := h.wf.rows v _ hr
  have hrg := (h.vtag hv.1 hr).2
  have hnn : n < nn := by rcases hc with rfl | rfl | rfl <;> exact hrg.1
  have hrg' : ∀ {nv nf f2}, f2 < nf → Rng nv nf nn (c n f2) := fun q => by rcases hc with rfl | rfl | rfl <;> exact ⟨hnn, q⟩
  have hfO : NM.L2.FrOK fs v f := by rcases hc with rfl | rfl | rfl <;> exact hw.2
  have hw' : ∀ {fs3 : State} {f2}, fs.Le fs3 → NM.L2.FrOK fs3 fs3.vals.size f2 → NM.L2.RowOK fs3 fs3.vals.size (c n f2) := fun q1 q2 => by
    rcases hc with rfl | rfl | rfl
    · obtain ⟨⟨e, a, b, e1, e2⟩, -⟩ := hw; exact ⟨⟨e, a, b, q1.nodes _ _ e1, e2⟩, q2⟩
    · obtain ⟨⟨e, a, b, e1, e2⟩, -⟩ := hw; exact ⟨⟨e, a, b, q1.nodes _ _ e1, e2⟩, q2⟩
    · obtain ⟨⟨e, e1, e2⟩, -⟩ := hw; exact ⟨⟨e, q1.nodes _ _ e1, e2⟩, q2⟩
  obtain ⟨fr, hfr, -⟩ := hfO
  refine (clo_wp hlm hlm32 hV hG hN h hm (V0 := I.V v) (n := n) hfr (h.vrow hv.1 hr (hK I f)).2.1
    (P := fun _ f2 fs3 y fs4 I4 => ∃ r, internV (c n f2) fs3 = .ok (r, fs4) ∧ VOK fs4 r ∧ y = I4.V r) (fun m2 b2 ty3 s5 I3 fs3 h5 => ?_) fun m2 b2 ty3 s5 I3 fs3 f2 h5 hn => ?_).imp ?_ fun _ _ _ q => q
  · have q := (h5.pre.vrow hv.1 (h5.le.vals _ _ hr) (hK I3 f)).1
    rw [h5.ext.V v hv.2] at q; exact q
  · obtain ⟨fr2, o1, o2⟩ := hn.ok
    have hlt := (Array.getElem?_eq_some_iff.mp o1).1
    refine (intern_eng hV h5.pre (hw' h5.le ⟨fr2, o1, o2⟩) (hne f2) (hrg' hlt) (hK I3 f2) ⟨fun q => absurd q ht8.1, fun q => absurd q ht8.2.1, fun _ _ => (h5.pre.fdep hlt).1,
      fun _ q => absurd ht8.2.2 q⟩ fun l ty q => absurd q (hvar f2 l ty)).imp ?_ fun _ _ _ q => q
    rintro y s' ⟨r, fs4, I4, ty4, a1, a2⟩
    exact ⟨0, fs4, I4, ty4, ⟨r, a1⟩, a2⟩
  · rintro r' s' ⟨k, m2, f2, fs3, y, fs4, I4, ty4, ⟨⟨ys, fs2, y1, y2, -⟩, -, -⟩, ⟨r, a1, a2, rfl⟩, a4, rfl⟩
    exact ⟨k, r, m2, fs4, I4, ty4, a4, .clo hd hc hr hfr hno y1 y2 a1, a2, rfl⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.clo_wp
#print axioms ConPanqueque.Lift.Stores.sub_clo_wp
