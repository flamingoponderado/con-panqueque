import ConPanqueque.Lift.Trial.SubstmL

/-!
# Trial: the frame of a substituted closure

**`far_walk_wp`**: the values of the far list, down to the first cell whose list is not deeper than `lm`, go to the scratch stack.
**`far_skip_wp`**, **`far_build_wp`**: the way back to this cell, and the new cells over it.  **`sub_frame_wp`**: the frame with its new slots.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FW FCell FRep FarOK farL internF fPack AtomOps State VOK VRec Memo SigOK MemoOK NoTrail vdOf fvdOf)

variable {σ : Type}

theorem mem_depL {dv : Nat → Nat} : ∀ {l : List Nat} {x : Nat}, x ∈ l → dv x ≤ depL dv l
  | _ :: _, _, h => by
    rw [depL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (mem_depL h) (Nat.le_max_right _ _)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {nv : Nat} {cells : Array FCell}

/-- One cell. -/
theorem farL_step (hO : FarOK cells) {c : Nat} (c0 : c ≠ 0) (hc : c < cells.size) :
    ∃ x, cells[c]? = some x ∧ farL cells c = x.v :: farL cells x.next ∧ x.next < cells.size := by
  obtain ⟨x, hx⟩ := NM.L2.get_of_lt hc
  have h0 := Nat.pos_of_ne_zero c0
  exact ⟨x, hx, NM.L2.farL_cell hO.dec hx h0, Nat.lt_trans (hO.dec c x hx h0) hc⟩

/-- **The deep part of the far list** goes to the scratch stack. -/
theorem far_walk_wp (hX : ∀ w s, X (nm [69, 114, 114]) w s) {s : St σ} {m0 : W → W} {dv : Nat → Nat} {lm N c0 : Nat} {b : W} {out : List W} (hR : FarRep C m0 I nv cells) (hO : FarOK cells)
    (h0 : c0 < cells.size) (hd : ∀ c, 0 < c → c < cells.size → ld32 C m0 (rowC c + 16) = some (nw (depL dv (farL cells c))) ∧ depL dv (farL cells c) < 2 ^ 32)
    (hlo : ∀ v, v < nv → lo32 (I.V v) = I.V v) (hlm : lm < 2 ^ 32) (hc : CopiedL C m0 s.mem b N out) (hb : SSBn ≤ b.toNat) (hN : b.toNat + 4 * N = 148176367616 + 4)
    (hol : out.length ≤ N) (hdom : ∀ j, j < N → C.dom (align8 (slot4 b j)) = true) {r3 r4 r5 r6 r7 r8 r9 r10 r11 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' i c, s'.ffi = s.ffi → s'.clock ≤ s.clock → c < cells.size → i ≤ (farL cells c0).length → farL cells c = (farL cells c0).drop i → (∀ x ∈ farL cells c, dv x ≤ lm) →
      out.length + i ≤ N → CopiedL C m0 s'.mem b N (out ++ ((farL cells c0).take i).map I.V) →
      Q (.norm [nw c, nw (out.length + i), b, r3, r4, r5, r6, r7, r8, r9, r10, r11, nw lm]) s') :
    wp (PM.while (fun _ _ => some 1) (fun x => (if x.getD 0 0 = 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 0 0 <<< (5 : Nat) + 16)) fun v => (if v ≤ x.getD 12 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
      if 148176367616 < x.getD 2 0 + x.getD 1 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11
      else PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 0 0 <<< (5 : Nat))) fun v => PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) v)
        (PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 0 0 <<< (5 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 + 1)).set 0 v))))
      [nw c0, nw out.length, b, r3, r4, r5, r6, r7, r8, r9, r10, r11, nw lm]) Q X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hsz := hR.sz
  refine wp_while (fun vs s' => ∃ i c, vs = [nw c, nw (out.length + i), b, r3, r4, r5, r6, r7, r8, r9, r10, r11, nw lm] ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧ c < cells.size ∧
    i ≤ (farL cells c0).length ∧ farL cells c = (farL cells c0).drop i ∧ out.length + i ≤ N ∧ CopiedL C m0 s'.mem b N (out ++ ((farL cells c0).take i).map I.V)) ?_
    ⟨0, c0, rfl, rfl, Nat.le_refl _, h0, Nat.zero_le _, rfl, hol, by rw [List.take_zero, List.map_nil, List.append_nil]; exact hc⟩
  rintro vs s1 ⟨i, c, rfl, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  have h2 : s1.dec.clock ≤ s.clock := Nat.le_trans (Nat.sub_le _ _) h2
  refine wp_seqS (wp_ite (fun q => ?_) fun q => ?_)
  · have : c = 0 := nw_inj (by omega) (by decide) (show nw c = nw 0 from q)
    subst this
    exact wp_pure (hQ _ i 0 h1 h2 h3 h4 h5 (fun x hx => by rw [NM.L2.farL_zero] at hx; exact absurd hx List.not_mem_nil) h6 h7)
  have cn : c ≠ 0 := fun e => q (by rw [e]; rfl)
  obtain ⟨x, hx, hx1, hx2⟩ := farL_step hO cn h3
  have hr := hR.row c x (Nat.pos_of_ne_zero cn) hx
  obtain ⟨q0, q4, -, -, q16⟩ := rowC_words (c := c) (by omega)
  have low : ∀ a : W, a.toNat % 4 = 0 → a.toNat < SSBn → ld32 C s1.mem a = ld32 C m0 a := fun a a1 a2 => h7.low a a1 (by omega)
  obtain ⟨d1, d2⟩ := hd c (Nat.pos_of_ne_zero cn) h3
  refine wp_pure (wp_ev (a := nw (depL dv (farL cells c))) (by exact (low (rowC c + 16) (by omega) (by omega)).trans d1) (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_)))
  · have q : nw (depL dv (farL cells c)) ≤ nw lm := q
    rw [BitVec.le_def, nw_toNat d2, nw_toNat hlm] at q
    exact wp_pure (hQ _ i c h1 h2 h3 h4 h5 (fun x hx => Nat.le_trans (mem_depL hx) q) h6 h7)
  refine wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_
  have hki : (nw (out.length + i)).toNat = out.length + i := nw_toNat (by omega)
  have ea : b + nw (out.length + i) <<< (2 : Nat) = slot4 b (out.length + i) := by rw [slot4_shift, hki]
  have e4 : (slot4 b (out.length + i)).toNat = b.toNat + 4 * (out.length + i) := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have q : ¬ 148176367616 < b + nw (out.length + i) <<< (2 : Nat) := q
  rw [ea, BitVec.lt_def, e4, show (148176367616 : W).toNat = 148176367616 from rfl] at q
  have hv := hr.lt
  have hl : (out ++ ((farL cells c0).take i).map I.V).length = out.length + i := by rw [List.length_append, List.length_map, List.length_take]; omega
  have hil : i < (farL cells c0).length := Decidable.byContradiction fun d => by
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt d), hx1] at h5; exact nomatch h5
  have hdr : x.v :: farL cells x.next = (farL cells c0)[i] :: (farL cells c0).drop (i + 1) := by rw [← hx1, h5]; exact List.drop_eq_getElem_cons hil
  obtain ⟨hd1, hd2⟩ := List.cons.inj hdr
  have htk : out ++ ((farL cells c0).take (i + 1)).map I.V = out ++ ((farL cells c0).take i).map I.V ++ [I.V x.v] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hil, List.map_append, ← hd1, List.append_assoc]; rfl
  refine wp_ev (a := I.V x.v) (by exact (low (rowC c) (by omega) (by omega)).trans hr.v) ?_
  obtain ⟨m2, g1, g2, g3⟩ := snoc_at h7.at_ (hlo x.v hv) (by omega) (hdom _ (by omega))
  rw [hl] at g1 g3
  have g4 : ∀ a : W, a.toNat % 4 = 0 → a.toNat < b.toNat → ld32 C m2 a = ld32 C s1.mem a := fun a a1 a2 => by
    have al := h7.at_.al
    obtain ⟨m3, e1, -, e2, -⟩ := st32_frame (C := C) (m := s1.mem) (I.V x.v) (a := slot4 b (out.length + i)) (by omega) (hdom _ (by omega))
    obtain rfl : m2 = m3 := Option.some.inj (g1.symm.trans e1)
    exact e2 a a1 (ne_of_toNat (by omega))
  refine wp_upd (m := m2) (by show st32 C s1.mem (b + nw (out.length + i) <<< (2 : Nat)) (I.V x.v) = _; rw [ea]; exact g1)
    (wp_ev (a := nw x.next) (by exact (g4 (rowC c + 4) (by omega) (by omega)).trans ((low (rowC c + 4) (by omega) (by omega)).trans hr.next)) (wp_pure
      ⟨i + 1, x.next, ?_, h1, h2, hx2, hil, hd2, by omega, ?_⟩))
  · have : nw (out.length + i) + 1 = nw (out.length + (i + 1)) := (BitVec.ofNat_add _ _).symm
    rw [← this]; rfl
  · rw [htk]
    exact { at_ := g2, same := fun a ha => (g3 a (by omega)).trans (h7.same a ha), low := fun a a1 a2 => (g4 a a1 a2).trans (h7.low a a1 a2) }

/-- **The first `i` cells** are passed. -/
theorem far_skip_wp {s : St σ} {n i c0 : Nat} (hR : FarRep C s.mem I nv cells) (hO : FarOK cells) (h0 : c0 < cells.size) (hi : i ≤ (farL cells c0).length) (hn : n + i < 2 ^ 32)
    {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' c, s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → c < cells.size → farL cells c = (farL cells c0).drop i → Q (.norm (nw (n + i) :: nw c :: nw (n + i) :: R)) s') :
    wp (PM.while (fun x _ => some (if x.getD 0 0 < x.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 1 0 <<< (5 : Nat) + 4)) fun v =>
      PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1)))) (nw n :: nw c0 :: nw (n + i) :: R)) Q X s := by
  have hsz := hR.sz
  refine wp_while (fun vs s' => ∃ j c, j ≤ i ∧ vs = nw (n + j) :: nw c :: nw (n + i) :: R ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧ c < cells.size ∧
    farL cells c = (farL cells c0).drop j) ?_ ⟨0, c0, Nat.zero_le _, rfl, rfl, rfl, Nat.le_refl _, h0, rfl⟩
  rintro vs s1 ⟨j, c, hj, rfl, h1, h2, h3, h4, h5⟩
  have clt : (nw (n + j) < nw (n + i)) ↔ j < i := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat hn]; omega
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ j < i := fun d => by
      have q : (if nw (n + j) < nw (n + i) then (1 : W) else 0) = 0 := q
      rw [ite_eq_left (clt.mpr d)] at q; exact absurd q (by decide)
    obtain rfl : j = i := by omega
    exact hQ s1 c h1 h2 h3 h4 h5
  have hj' : j < i := Decidable.byContradiction fun d => q (ite_eq_right fun q => d (clt.mp q))
  have c0' : c ≠ 0 := fun e => by
    rw [e, NM.L2.farL_zero] at h5
    have := congrArg List.length h5
    rw [List.length_nil, List.length_drop] at this; omega
  obtain ⟨x, hx, hx1, hx2⟩ := farL_step hO c0' h4
  have hr := hR.row c x (Nat.pos_of_ne_zero c0') hx
  refine wp_ev (a := nw x.next) (by show ld32 C s1.mem (rowC c + 4) = _; rw [h1]; exact hr.next) (wp_pure ⟨j + 1, x.next, hj', ?_, h1, h2, Nat.le_trans (Nat.sub_le _ _) h3, hx2, ?_⟩)
  · have : nw (n + j) + 1 = nw (n + (j + 1)) := (BitVec.ofNat_add _ _).symm
    rw [← this]; rfl
  · rw [← List.drop_drop, ← h5, hx1]; rfl
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : State} {ty : Gh}

theorem fcOwn_stack {a : W} (h1 : SSBn ≤ a.toNat) (h2 : a.toNat < 148176371712) : ¬ FcOwn a := by
  have hs1 : SSBn = 143881404416 := rfl
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  rintro (q | q | q)
  · unfold AreaFC at q; omega
  · rw [q] at h1; omega
  · unfold T64.Own at q; omega

/-- **The new cells**: the values `bs` over the list `base` of the cell `c0`. -/
theorem far_build_wp {s : St σ} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true) (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    (h : Mach C s.mem I S F cells nn fs ty) (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hh : DropOk s.ffi relName) {c0 : Nat} (h0 : c0 < cells.size)
    {N : Nat} (hN : s.clock ≤ N) {b : W} {as bs : List Nat} (hb : SSBn ≤ b.toNat) (hb8 : b.toNat + 4 * (as.length + bs.length) ≤ 148176371712)
    (hbs : ∀ x ∈ bs, x < fs.vals.size) (hat : ArgsAt C s.mem b ((as ++ bs).map I.V)) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' cells' far, s'.clock ≤ N → FarDone C s s' I fs.vals.size cells cells' far (bs ++ farL cells c0) → Q (.norm (nw far :: nw as.length :: b :: nw as.length :: R)) s') :
    wp (PM.while (fun x _ => some (if x.getD 3 0 < x.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + (x.set 1 (x.getD 1 0 - 1)).getD 1 0 <<< (2 : Nat))) fun y =>
      (Nm.l_far_cons C y (x.getD 0 0)).call (fun w => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 - 1)).set 0 w))) PM.throw)
      (nw c0 :: nw (as.length + bs.length) :: b :: nw as.length :: R)) Q X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have same : FarDone C s s I fs.vals.size cells cells c0 (farL cells c0) := ⟨.refl _, hfar, hT, h.st.ff.far, Nat.le_refl _, fun _ _ => rfl, h0, rfl, fun _ _ q => q, fun _ _ => rfl⟩
  refine wp_while (fun vs s' => ∃ i cells' far, i ≤ bs.length ∧ s'.clock ≤ N ∧ vs = nw far :: nw (as.length + i) :: b :: nw as.length :: R ∧
    FarDone C s s' I fs.vals.size cells cells' far (bs.drop i ++ farL cells c0)) ?_ ⟨bs.length, cells, c0, Nat.le_refl _, hN, rfl, by rw [List.drop_length]; exact same⟩
  rintro vs s1 ⟨i, cells', far, hi, hk, rfl, hd⟩
  have hk : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hk
  have clt : (nw as.length < nw (as.length + i)) ↔ 0 < i := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]; omega
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ 0 < i := fun d => by
      have q : (if nw as.length < nw (as.length + i) then (1 : W) else 0) = 0 := q
      rw [ite_eq_left (clt.mpr d)] at q; exact absurd q (by decide)
    obtain rfl : i = 0 := by omega
    exact hQ s1 cells' far (by assumption) hd
  have hi' : 0 < i := Decidable.byContradiction fun d => q (ite_eq_right fun q => d (clt.mp q))
  clear q
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < bs.length := hi
  have hx : bs[j]? = some bs[j] := List.getElem?_eq_getElem hj
  have hdr : bs.drop j = bs[j] :: bs.drop (j + 1) := List.drop_eq_getElem_cons hj
  generalize bs[j] = x at hx hdr
  have hxv := hbs x (List.mem_of_getElem? hx)
  have hM1 : Mach C s1.mem I S F cells' nn fs ty := h.far_grow hd.ok hd.le (by have := hd.rep.sz; omega) hd.old (fun a ha => hd.out a fun q => q.notS ha) hd.dep
  have esb : nw (as.length + (j + 1)) - 1 = nw (as.length + j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  have hlen : ((as ++ bs).map I.V).length = as.length + bs.length := by rw [List.length_map, List.length_append]
  have t := hat.toNat (j := as.length + j) (by omega)
  have al := hat.al
  have q8 := align8_toNat (slot4 b (as.length + j))
  have hrd : ld32 C s1.mem (slot4 b (as.length + j)) = some (I.V x) := by
    refine (ld32_congr (by omega) (hd.out _ (fcOwn_stack (by omega) (by omega)))).trans (hat.rd _ _ ?_)
    rw [List.getElem?_map, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hx]; rfl
  refine wp_ev (a := I.V x) (by
    show ld32 C s1.mem (b + (nw (as.length + (j + 1)) - 1) <<< (2 : Nat)) = _
    rw [esb, slot4_shift, nw_toNat (by omega)]; exact hrd) ?_
  refine wp_callC (N := N) hk (fun _ => far_cons_wp (C := C) (X := X) (s := s1.dec.dec) hG hF hX h.vids hd.rep hd.ok hd.tab (hh.same hd.ffi) hxv hd.lt
    (fun c0 => ⟨_, hM1.vdw c0 hxv⟩)) ?_
  rintro _ s2 hk2 ⟨u1, c1, cells2, rfl, u3, u4, u5, u6, u7, u8, u9, u10, ud, u11⟩
  refine wp_pure ⟨j, cells2, c1, Nat.le_of_lt hj, hk2, by rw [← esb]; rfl, ⟨hd.ffi.trans u1, u9, u10, u8, Nat.le_trans hd.le u6,
    fun i hi => (u7 i (Nat.lt_of_lt_of_le hi hd.le)).trans (hd.old i hi), u4, by rw [u5, hd.den, hdr]; rfl,
    fun dv q1 q2 => ud dv (h.dvok (fun a ha => hd.out a fun q => q.notS ha) q1) (hd.dep dv q1 q2), fun q hq => (u11 q hq).trans (hd.out q hq)⟩⟩

/-- A frame constructor after new cells. -/
theorem FrGot.after {s s1 s' : St σ} {cells' : Array FCell} {far : Nat} {l : List Nat} (hd : FarDone C s s1 I fs.vals.size cells cells' far l)
    {gr : Except NM.L2.Err (Nat × State)} {x : W} (hg : FrGot C s1 I S nn fs ty gr x s') : FrGot C s I S nn fs ty gr x s' := by
  obtain ⟨h1, f', fs', I', F', c', h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hg
  exact ⟨hd.ffi.trans h1, f', fs', I', F', c', h2, h3, h4, h5, h6, h7, h8, h9, fun a a1 a2 a3 => (h10 a a1 a2 a3).trans (hd.out a a3)⟩

variable {ops : AtomOps} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}

/-- **The frame of a substituted closure**: from the entries `as` and the first `bs.length` far values at `b`. -/
theorem sub_frame_wp (hV : EnvN L) {b1 b : W} {s : St σ} (h : EPre L T nn ty b1 s I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) {as bs ys : List Nat}
    (hal : as.length ≤ 63) (hi : bs.length ≤ (fr.slots.drop 63).length) (hy1 : (ys.take 63).filter (· ≠ 0) = as) (hy2 : ys.drop 63 = bs ++ (fr.slots.drop 63).drop bs.length)
    (hp : ys.map (· == 0) = fr.slots.map (· == 0)) (hyv : ∀ y ∈ ys, y < fs.vals.size) (hb : SSBn ≤ b.toNat) (hb8 : b.toNat + 4 * (as.length + bs.length) ≤ 148176371712)
    (hat : ArgsAt C s.mem b ((as ++ bs).map I.V)) {N : Nat} (hN : s.clock ≤ N) {c0 : W} {R : List W} {k : List W → W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ w c1 s', s'.clock ≤ N → ERes L T nn ty b1 s.mem s.ffi I fs (fun f2 fs' I' => internF ⟨fr.inst, ys⟩ fs = .ok (f2, fs') ∧ w = I'.F f2) s' →
      wp (k (c1 :: nw as.length :: b :: nw as.length :: I.F f :: R) w) Q X s') :
    wp (PM.ev (fun s => ld32 C s.mem (I.F f <<< (3 : Nat) + 16)) fun v => (PM.popS List.tail (PM.while (fun x _ => some (if x.getD 0 0 < x.getD 2 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (142807662592 + x.getD 1 0 <<< (5 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1))))
      (nw as.length :: (c0 :: nw (as.length + bs.length) :: b :: nw as.length :: I.F f :: R).set 0 v))).seqS fun x =>
      (PM.while (fun x _ => some (if x.getD 3 0 < x.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + (x.set 1 (x.getD 1 0 - 1)).getD 1 0 <<< (2 : Nat))) fun y =>
        (Nm.l_far_cons C y (x.getD 0 0)).call (fun w => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 - 1)).set 0 w))) PM.throw) x).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (3 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem (x.getD 4 0 <<< (3 : Nat) + 8)) fun y1 =>
        (Nm.l_fr_intern C y y1 (x.getD 0 0) (x.getD 2 0) (x.getD 3 0)).call (fun w => k x w) PM.throw) Q X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hCo := h.cols; have hJ := h.tab; have hwf := h.wf; have hcok := h.cok
  obtain ⟨⟨cells, hq, hT⟩, -, -⟩ := h
  obtain ⟨S, F, hM⟩ := hq.evm.mach
  obtain ⟨w, hw, hrow⟩ := hM.row hf
  have hFO := hM.st.ff.ok f fr hf
  have hsz := hq.evm.far.sz
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have w5 : farL cells w.far = fr.slots.drop 63 := w5
  have hh := hq.evm.hint
  refine wp_ev (a := nw w.far) (by exact hrow.far) (wp_seqS (wp_popS ?_))
  refine far_skip_wp (cells := cells) (n := as.length) (i := bs.length) (c0 := w.far) hq.evm.far hM.st.ff.far w4 (by rw [w5]; exact hi) (by omega)
    (R := b :: nw as.length :: I.F f :: R) (fun s1 c e1 e2 e3 e4 e5 => ?_)
  rw [w5] at e5
  have hM1 : Mach C s1.mem I S F cells nn fs ty := by rw [e1]; exact hM
  refine wp_seqS (far_build_wp (N := N) hV.reg hV.far (hq.evc.hX 11) hM1 (by rw [e1]; exact hq.evm.far) (by rw [e1]; exact hT) (by rw [e2]; exact hh) e4 (Nat.le_trans e3 hN) hb hb8
    (as := as) (bs := bs) (fun x hx => hyv x (List.mem_of_mem_drop (by rw [hy2]; exact List.mem_append_left _ hx))) (by rw [e1]; exact hat) (R := I.F f :: R) fun s2 cells' far k1 hd => ?_)
  have hM2 : Mach C s2.mem I S F cells' nn fs ty := hM1.far_grow hd.ok hd.le (by have := hd.rep.sz; omega) hd.old (fun a ha => hd.out a fun q => q.notS ha) hd.dep
  obtain ⟨w', hw', hrow'⟩ := hM2.row hf
  obtain rfl : w' = w := FRep.det hd.ok hw' ((show FRep cells w fr from ⟨w1, w2, w3, w4, w5⟩).mono hd.le hd.old)
  have hyn : NoTrail ys := noTrail_pat hp hFO.canon
  have hents : (fPack ys).entries = as := hy1
  have hfr : FrOK fs.vals.size ⟨fr.inst, ys⟩ := ⟨hyn, hyv, hFO.inst⟩
  let u : FW := ⟨fr.inst, (fPack ys).word, far, as⟩
  have hu : FRep cells' u ⟨fr.inst, ys⟩ := ⟨rfl, rfl, hents.symm, hd.lt, by show farL cells' far = ys.drop 63; rw [hd.den, e5, hy2]⟩
  have hinst : ld32 C s2.mem (I.F f <<< (3 : Nat)) = some (nw u.inst) := by show _ = some (nw fr.inst); rw [← w1]; exact hrow'.inst
  have hmask : ld64 C s2.mem (I.F f <<< (3 : Nat) + 8) = some (BitVec.ofNat 64 u.mask) := by
    show _ = some (BitVec.ofNat 64 (fPack ys).word); rw [fPack_pat hp, ← w2]; exact hrow'.fm
  have hasv : ∀ x ∈ u.ents, x ≠ 0 ∧ x < fs.vals.size := fun x hx => by
    have hx : x ∈ as := hx
    rw [← hy1] at hx
    obtain ⟨a1, a2⟩ := List.mem_filter.mp hx
    exact ⟨by simpa using a2, hyv x (List.mem_of_mem_take a1)⟩
  have hl : ((as ++ bs).map I.V).length = as.length + bs.length := by rw [List.length_map, List.length_append]
  have hat2 : ArgsAt C s2.mem b (as.map I.V) := by
    have q := argsAt_take hat as.length
    rw [List.map_append, List.take_left' (List.length_map _)] at q
    rw [← e1] at q
    refine q.congr fun a a1 a2 a3 => ?_
    have q8 := align8_toNat a
    rw [List.length_map] at a3
    exact ld32_congr a1 (hd.out _ (fcOwn_stack (by omega) (by omega)))
  have hc2 : FrcOK C s2.mem I fs := hq.evm.frc.frame (IdExt.refl _ _) (Grow.refl _) fun a ha => (hd.out a fun q => by
    rcases q with q | q
    · unfold AreaC at ha; unfold AreaFC at q; omega
    · exact fcTab_out q (.inr (.inl ha))).trans (by rw [e1])
  refine wp_ev (a := nw u.inst) (by exact hinst) (wp_ev (a := BitVec.ofNat 64 u.mask) (by exact hmask) ?_)
  refine wp_callC (N := N) k1 (fun _ => fr_intern_wp (s := s2.dec) hV.reg hq.evc.hX hM2 hd.rep hd.tab hc2 ((e2 ▸ hh : DropOk s1.ffi relName).same hd.ffi) hu hfr (bf := b) hat2 (show 2 ^ 34 + 2 ^ 31 + 8 ≤ b.toNat by omega) hal hasv) ?_
  intro x s3 k3 hg
  have hg : FrGot C s I S nn fs ty (internF ⟨fr.inst, ys⟩ fs) x s3 := by
    have q := FrGot.after hd hg
    unfold FrGot at q ⊢
    rw [e1, e2] at q; exact q
  have hr := hq.evm.internGot hV.sep hq.top (fun r q => ⟨_, q⟩) hg
  refine hk x (nw far) s3 k3 (ResG.eng hV.fuel hCo hJ hq.evc hq.top hr ?_)
  rintro f2 fs' I' ⟨q, -⟩
  obtain ⟨l1, l2, -⟩ := NM.L2.internF_spec hwf (fr := ⟨fr.inst, ys⟩) (hwf.frames f fr hf).1 hyv hyn q
  have n3 := NM.L2.internF_c q
  exact ⟨l1, l2, hcok.mono hwf l1 n3, by rw [n3]⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.far_walk_wp
#print axioms ConPanqueque.Lift.Stores.far_build_wp
#print axioms ConPanqueque.Lift.Stores.sub_frame_wp
