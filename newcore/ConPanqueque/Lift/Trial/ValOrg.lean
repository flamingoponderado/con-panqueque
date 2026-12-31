import ConPanqueque.Lift.Trial.InferFull

/-!
# Trial: the origin of a value (`infer_val_full_x`)

**`ivOrigin_wp`**: the program's test of a value's origin is the model's `orgOf2` (`State.COK.orgE`: the memo has the origin's value).
**`ivOrg_wp`**: the type found at the origin keeps its record, which becomes the record of the value.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_toNat pair_hi pair_lo)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 TKey nodeRow orgOf2 vdOf fvdOf)

variable {σ : Type}

/-- The type of an origin: its record is shared with the value. -/
noncomputable def ivOrg (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld8 C s.mem (x.getD 2 0 <<< (5 : Nat) + 20)) fun y =>
    if y = 10 then
      PM.popS List.tail
        ((Nm.l_fr_for C (x.getD 1 0 >>> (32 : Nat)) (x.getD 1 0 &&& 4294967295)).call
          (fun w =>
            PM.popS List.tail
              ((Nm.l_tab_get C 68719481792
                    (w <<< (32 : Nat) ||| x.getD 1 0 &&& 4294967295)).call
                (fun w_1 =>
                  if w_1 = 0 then
                    PM.pure (SR.norm (w :: (x.getD 1 0 &&& 4294967295) :: x))
                  else
                    PM.ev (fun s => ld32 C s.mem (312995741696 + x.getD 4 0 <<< (2 : Nat)))
                      fun v =>
                      if v = 0 then
                        PM.popS List.tail
                          ((Nm.l_tab_put C 68719481792
                                (x.getD 4 0 <<< (32 : Nat) ||| 4294967295) w_1).call
                            (fun _x_1 =>
                              PM.pure
                                (SR.norm
                                  (w_1 :: w :: (x.getD 1 0 &&& 4294967295) :: x)))
                            PM.throw)
                      else PM.pure (SR.norm (w :: (x.getD 1 0 &&& 4294967295) :: x)))
                PM.throw))
          PM.throw)
    else PM.pure (SR.norm x)

/-! ### Lists with different keys -/

theorem assoc_nodup {κ ν : Type} [DecidableEq κ] {k : κ} {x : ν} : ∀ {l : List (κ × ν)}, (l.map Prod.fst).Nodup → (k, x) ∈ l → NM.assoc k l = some x
  | [], _, h => nomatch h
  | (k', x') :: l, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [NM.assoc]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ite_eq_left rfl
    · refine (ite_eq_right fun e => hn.1 ?_).trans (assoc_nodup hn.2 h)
      subst e; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem assoc_rev {κ ν : Type} [DecidableEq κ] {k : κ} {l : List (κ × ν)} (hn : (l.map Prod.fst).Nodup) : NM.assoc k l.reverse = NM.assoc k l := by
  have hr : (l.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hn
  cases h : NM.assoc k l with
  | some x => exact assoc_nodup hr (List.mem_reverse.mpr (NM.assoc_mem h))
  | none =>
    cases h' : NM.assoc k l.reverse with
    | none => rfl
    | some x => rw [assoc_nodup hn (List.mem_reverse.mp (NM.assoc_mem h'))] at h; cases h

/-- **The record of one subject is the record of another.** -/
theorem OrgRep.share {C : Ctx} {m m' : W → W} {I : IdMap} {fs : State} {l : List Ent} (_hD : DomL C) (hl : ∀ q ∈ l, EntOK I fs q) (inj : ∀ k k', FkOK fs k → FkOK fs k' → fkW I k = fkW I k' → k = k')
    {k k0 : TKey} (hf : FkOK fs k) (hk : NM.assoc k l = Option.none) {p : T2 × Pend2} (hk0 : NM.assoc k0 l = some p) {h : W → W} {cr cq : Nat}
    (h2 : ld64 C m LSRN = some (nw cr)) (h3 : ld64 C m LSQN = some (nw cq)) (h4 : 0 < cr) (h5 : cr ≤ 67108848) (h6 : cq ≤ 67108848)
    (h7 : ∀ x, h x ≠ 0 → ∃ key p, NM.assoc key l = some p ∧ x = fkW I key) (h8 : ∀ key p, NM.assoc key l = some p → RecAt C m I cr cq (h (fkW I key)) p.2)
    (hM : T64.Map64 C m' nTYO.d nTYO.p 26 (T64.fset h (fkW I k) (h (fkW I k0)))) (hm : ∀ q, ¬ T64.Own nTYO.d nTYO.p 26 q → m' q = m q) : OrgRep C m' I ((k, p) :: l) := by
  have tO : ∀ q, T64.Own nTYO.d nTYO.p 26 q → (68719481792 ≤ q.toNat ∧ q.toNat < 68719481856) ∨ (218776993792 ≤ q.toNat ∧ q.toNat < 220924477440) := fun q hq => by
    have t1 : nTYO.d.toNat = 68719481792 := rfl
    have t2 : nTYO.p.toNat = 218776993792 := rfl
    unfold T64.Own at hq; omega
  have eR : LSRN.toNat = 68719477840 := rfl
  have eQ : LSQN.toNat = 68719477920 := rfl
  have mv : ∀ {key : TKey} {p : T2 × Pend2}, NM.assoc key l = some p → RecAt C m' I cr cq (h (fkW I key)) p.2 := fun {key p} a =>
    (h8 key p a).keep (hl _ (NM.assoc_mem a)).pend (IdExt.refl _ _) (Nat.le_refl _) (Nat.le_refl _) h5 h6
      (fun q q1 q2 => hm q fun c => by have := tO q c; omega) fun q q1 q2 => hm q fun c => by have := tO q c; omega
  refine ⟨_, cr, cq, hM, ?_, ?_, h4, h5, h6, fun x hx => ?_, fun key p' a => ?_⟩
  · rw [← h2, ld64, ld64, hm _ fun c => by have := tO _ c; omega]
  · rw [← h3, ld64, ld64, hm _ fun c => by have := tO _ c; omega]
  · by_cases q : x = fkW I k
    · exact ⟨k, _, by rw [assoc_consE, ite_eq_left rfl], q⟩
    · have hx : h x ≠ 0 := by unfold T64.fset at hx; rw [ite_eq_right q] at hx; exact hx
      obtain ⟨key, p, a, b⟩ := h7 x hx
      exact ⟨key, p, by rw [assoc_consE, ite_eq_right fun e => by rw [e, hk] at a; cases a]; exact a, b⟩
  · rw [assoc_consE] at a
    unfold T64.fset
    by_cases q : key = k
    · subst q
      rw [ite_eq_left rfl] at a ⊢
      cases a
      exact mv hk0
    · rw [ite_eq_right q] at a
      rw [ite_eq_right fun e => q (inj key k (hl _ (NM.assoc_mem a)).key hf e)]
      exact mv a

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {N : Nat}

/-- **The origin word of a value**, and what an origin is. -/
theorem EPre.origin {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ld64 C s.mem (I.V v <<< (4 : Nat)) = some (orgE I (NM.assoc v fs.c.org)) ∧ ∀ f n, NM.assoc v fs.c.org = some (f, n) →
      f < fs.frames.size ∧ n < nn ∧ NM.assoc (f, n) fs.c.ev = some v ∧ ∃ a x hd, nodeRow fs n = some (.app a x hd) := by
  obtain ⟨cells, hq, -⟩ := h.far
  obtain ⟨SS, F, hM⟩ := hq.evm.mach
  obtain ⟨a1, a2, a3, a4⟩ := hM.st.aux hv.1 hv.2
  have hd : C.dom (auxV (I.V v)) = true := hM.st.val.dom.lo _ (by omega) (by omega) (by omega)
  refine ⟨by show ld64 C s.mem (auxV (I.V v)) = _; rw [ld64, ite_eq_left hd, hM.org.rd v hv.1 hv.2], fun f n ha => ?_⟩
  have hm := NM.assoc_mem ha
  have hev : NM.assoc (f, n) fs.c.ev = some v := h.cok.orgE.2 _ hm
  obtain ⟨e, a, x, hd, hn, hr, -⟩ := h.cok.evS _ (NM.assoc_mem hev)
  exact ⟨(hM.org.lt _ hm).2, hq.evm.nod.sz ▸ (Array.getElem?_eq_some_iff.mp hn).1, hev, a, x, hd, by unfold nodeRow; rw [hn]; exact congrArg some hr⟩

theorem orgOf2_eq (h : fs.COK) (v : Nat) : orgOf2 fs v = match NM.assoc v fs.c.org with
    | some o => if fvdOf fs o.1 ≤ vdOf fs v then some o else none
    | none => none := by unfold orgOf2; rw [assoc_rev h.orgE.1]; cases NM.assoc v fs.c.org <;> rfl

/-- **The test of the origin.** -/
theorem ivOrigin_wp {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) {tg : W} {g : List W → List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (h1 : ∀ s' f n, s'.clock ≤ N → s'.mem = s.mem → s'.ffi = s.ffi → orgOf2 fs v = some (f, n) → f < fs.frames.size → n < nn → (∃ a x hd, nodeRow fs n = some (.app a x hd)) →
      wp (k [1, pair (I.F f) (I.N n), 0, tg, I.V v]) (popQ g Q) X s')
    (h0 : ∀ s' o, s'.clock ≤ N → s'.mem = s.mem → s'.ffi = s.ffi → orgOf2 fs v = none → wp (k [0, o, 0, tg, I.V v]) (popQ g Q) X s') :
    wp (PM.ev (fun x => ld64 C x.mem (I.V v <<< (4 : Nat))) fun v_1 => PM.popS g ((if v_1 = 0 then PM.pure (SR.norm [0, v_1, 0, tg, I.V v]) else (Nm.l_ev_get C v_1).call
        (fun w => if w = I.V v then PM.pure (SR.norm [1, v_1, 0, tg, I.V v]) else PM.pure (SR.norm [0, v_1, 0, tg, I.V v])) PM.throw).seqS fun x =>
      (if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (5 : Nat) + 12)) fun y =>
        PM.ev (fun s => ld32 C s.mem (x.getD 1 0 >>> (32 : Nat) <<< (3 : Nat) + 4)) fun y_1 => if y < y_1 then PM.pure (SR.norm (x.set 0 0)) else PM.pure (SR.norm x)).seqS k)) Q X s := by
  obtain ⟨g1, g2⟩ := h.origin hv
  have hO := orgOf2_eq h.cok v
  refine wp_ev (a := orgE I (NM.assoc v fs.c.org)) (by exact g1) (wp_popS ?_)
  cases ha : NM.assoc v fs.c.org with
  | none =>
    rw [ha] at hO
    refine wp_seqS (wp_ite (fun _ => wp_pure (wp_seqS (wp_ite (fun _ => wp_pure (h0 s _ hN rfl rfl hO)) fun q => absurd rfl q))) fun q => absurd rfl q)
  | some o =>
    obtain ⟨f, n⟩ := o
    rw [ha] at hO
    dsimp only at hO
    obtain ⟨hf, hn, hev, hrow⟩ := g2 f n ha
    have F32 := h.F32 hf
    have N32 := h.N32 hn
    obtain ⟨cells, hq, -⟩ := id h.far
    obtain ⟨SS, FF, hM⟩ := hq.evm.mach
    have hne : pair (I.F f) (I.N n) ≠ 0 := fun q => by
      have h1 : _ ∧ 2147483648 < (I.F f).toNat ∧ _ := hM.st.fr_id hf
      have q := congrArg BitVec.toNat q
      rw [pair_toNat F32 N32, show (0 : W).toNat = 0 from rfl] at q
      omega
    refine wp_seqS (wp_ite (fun q => absurd q hne) fun _ => ?_)
    refine wp_callC (N := N) hN (Q' := fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = I.V v) (fun _ => ?_) ?_
    · refine (ev_get_mach (s := s.dec) hM hf hn).imp ?_ fun _ _ _ x => x.elim
      rintro w s' ⟨a1, a2, a3⟩
      exact ⟨a1, a2, by rw [a3, hev]; rfl⟩
    rintro _ s1 hc1 ⟨m1, m2, rfl⟩
    refine wp_ite (fun _ => wp_pure (wp_seqS (wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_))) fun q => absurd rfl q
    obtain ⟨d1, d2⟩ := h.vdep hv
    obtain ⟨d3, d4⟩ := h.fdep hf
    have hnv := h.nvals
    refine wp_ev (a := nw (vdOf fs v)) (by show ld32 C s1.mem _ = _; rw [m1]; exact d1) (wp_ev (a := nw (fvdOf fs f)) (by show ld32 C s1.mem (pair (I.F f) (I.N n) >>> (32 : Nat) <<< (3 : Nat) + 4) = _; rw [m1, pair_hi F32 N32]; exact d3) (wp_ite (fun q => ?_) fun q => ?_))
    · rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
      exact wp_pure (h0 s1 _ hc1 m1 m2 (by rw [hO, ite_eq_right (by omega)]))
    · rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
      exact wp_pure (h1 s1 f n hc1 m1 m2 (by rw [hO, ite_eq_left (by omega)]) hf hn hrow)

variable {Tf : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}

set_option maxHeartbeats 2000000 in
/-- **The record of the origin's type is shared.** -/
theorem ivOrg_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C Tf) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (Tf []) nn ty b s I fs) {v f n : Nat} (hv : VOK fs v) {hd : Nat} {as : List Nat} (hr : fs.vals[v]? = some (.app hd as))
    (hf : f < fs.frames.size) (hn : n < nn) (hrow : ∃ a x hd, nodeRow fs n = some (.app a x hd)) {q : T2 × Pend2} (hq : NodO fs n f q) (ht : TyR I fs q.1) {tg : W} :
    wp (ivOrg C [1, pair (I.F f) (I.N n), tyW I q.1, tg, I.V v]) (normQ fun vs s' => ∃ e I' ty', vs = [1, pair (I.F f) (I.N n), tyW I q.1, tg, I.V v] ∧ s'.clock ≤ N ∧ PendE fs (.val v) q e ∧ EntOK I' fs (.val v, q) ∧
      tyW I q.1 = tyW I' q.1 ∧ EStep (lvlSvc hctx hD hX slot S) (Tf e) nn ty b s.mem s.ffi I fs ty' s' I' fs) X s := by
  obtain ⟨a, x, hd', hrow⟩ := hrow
  obtain ⟨f', htr, ha⟩ := hq.ap a x hd' hrow
  have hR0 := hT.get h.tab
  have hcl : ∀ r, fs.vals[v]? = some r → r.isClos = false := fun r e => by rw [hr] at e; cases e; rfl
  have hK : FkOK fs (.val v) := ⟨hv, hcl⟩
  have hK0 := (hR0.kok _ (NM.assoc_mem ha))
  have hent : EntOK I fs (.val v, q) := ⟨hK, ht, by
    have hp := hK0.pend
    obtain ⟨t, p⟩ := q
    cases p with
    | none => trivial
    | some p => obtain ⟨n0, f0, τ⟩ := p; obtain ⟨p1, p2, p3, -⟩ := hp; exact ⟨p1, p2, p3, hd, as, hr⟩⟩
  have F32 := h.F32 hf
  have N32 := h.N32 hn
  have hXe := h.evc.hX
  unfold ivOrg
  obtain ⟨t, p⟩ := q
  cases t with
  | val u =>
    obtain ⟨tt, t1, t2⟩ := h.tagLt ht
    have hp : p = none := by
      cases p with
      | none => rfl
      | some p => obtain ⟨n0, f0, τ⟩ := p; obtain ⟨⟨_, e⟩, -⟩ := hK0.pend; cases e
    subst hp
    exact wp_ev (a := tt) (by exact t1) (wp_ite (fun e => absurd e t2) fun _ => wp_pure ⟨[], I, ty, rfl, hN, PendE.none', hent, rfl, .refl h⟩)
  | lamTy n1 f1 =>
    obtain ⟨h0, dn, bn, hnl⟩ := id ht
    refine wp_ev (a := 10) (by exact (h.lmRd h0 hnl).tag) (wp_ite (fun _ => ?_) fun e => absurd rfl e)
    obtain ⟨fr, hfr⟩ := NM.L2.get_of_lt hf
    refine wp_popS (wp_callC (N := N) hN (Q' := fun w s' => ∃ I1 ty1, w = I1.F f' ∧ EStep (lvlSvc hctx hD hX slot S) (Tf []) nn ty b s.mem s.ffi I fs ty1 s' I1 fs) (fun _ => ?_) ?_)
    · show wp (Nm.l_fr_for C (pair (I.F f) (I.N n) >>> (32 : Nat)) (pair (I.F f) (I.N n) &&& 4294967295)) _ _ _
      rw [pair_hi F32 N32, pair_lo F32 N32]
      refine (fr_for_eng (s := s.dec) hV h.dec hfr hn).imp ?_ fun _ _ _ q => q
      rintro w s1 ⟨g, fs1, I1, ty1, ⟨⟨e1, -⟩, rfl⟩, st1⟩
      rw [htr.frFor h.wf] at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e1)
      exact ⟨I1, ty1, rfl, st1⟩
    rintro _ s1 hc1 ⟨I1, ty1, rfl, st1⟩
    have h1 := st1.pre
    have hR := hT.get h1.tab
    obtain ⟨M, cr, cq, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hR.org
    have hrec := a8 _ _ ha
    have hent1 := hent.up st1.ext st1.le st1.nodes
    have eT : tyW I (.lamTy n1 f1) = tyW I1 (.lamTy n1 f1) := (ht.step st1).2.symm
    have ek : I1.F f' <<< (32 : Nat) ||| pair (I.F f) (I.N n) &&& 4294967295 = fkW I1 (.node n f') := by rw [pair_lo F32 N32, ← st1.ext.N]; rfl
    refine wp_popS (wp_callC (N := N) hc1 (Q' := fun w s' => w = M (fkW I1 (.node n f')) ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi) (fun _ => ?_) ?_)
    · show wp (Nm.l_tab_get C 68719481792 (I1.F f' <<< (32 : Nat) ||| pair (I.F f) (I.N n) &&& 4294967295)) _ _ _
      rw [ek]
      exact T64.tab_get_wp (d := nTYO.d) (p := nTYO.p) (cap := 26) (s := s1.dec) (layTYO hD) a1 (h1.fk_ne hK0.key)
    rintro _ s2 hc2 ⟨rfl, e1, e2⟩
    have st2 := st1.at (s' := s2) e1 e2
    cases p with
    | none =>
      have hz : M (fkW I1 (.node n f')) = 0 := hrec
      exact wp_ite (fun _ => wp_pure ⟨[], I1, ty1, rfl, hc2, PendE.none', hent1, eT, st2⟩) fun e => absurd hz e
    | some p =>
      obtain ⟨n0, f0, τ⟩ := p
      have hz : M (fkW I1 (.node n f')) ≠ 0 ∧ lo32 (M (fkW I1 (.node n f'))) = M (fkW I1 (.node n f')) := by
        obtain ⟨r, off, b1, b2, b3, -⟩ := hrec
        rw [b1]
        exact ⟨fun q => by have q := congrArg BitVec.toNat q; rw [nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at q; omega, lo32_small (by rw [nw_toNat (by omega)]; omega)⟩
      refine wp_ite (fun e => absurd e hz.1) fun _ => ?_
      have hty := hR.plain v _ hv.1 hr rfl
      refine wp_ev (a := ty1.col 5 v) (by show ld32 C s2.mem (312995741696 + I.V v <<< (2 : Nat)) = _; rw [← st1.ext.V v hv.2]; exact st2.pre.vtyf hv) ?_
      cases hav : NM.assoc (TKey.val v) fs.c.t.tyf with
      | some q1 =>
        rw [hav] at hty
        refine wp_ite (fun e => absurd (hty.symm.trans e) (h1.tyw32 (hR.kok _ (NM.assoc_mem hav)).ty).2) fun _ => wp_pure ⟨[], I1, ty1, rfl, hc2, .inr ⟨⟨q1, hav⟩, rfl⟩, hent1, eT, st2⟩
      | none =>
        rw [hav] at hty
        refine wp_ite (fun _ => ?_) fun e => absurd hty e
        have hds : DropOk s2.dec.ffi relName := by obtain ⟨_, hq, -⟩ := st2.pre.far; exact hq.evm.hint
        refine wp_popS (wp_callC (N := N) hc2 (Q' := fun _ s' => T64.PutPost C nTYO.d nTYO.p 26 (T64.fset M (fkW I1 (.val v)) (lo32 (M (fkW I1 (.node n f'))))) s2.dec s') (fun _ => ?_) ?_)
        · show wp (Nm.l_tab_put C 68719481792 (I.V v <<< (32 : Nat) ||| 4294967295) (M (fkW I1 (.node n f')))) _ _ _
          rw [← st1.ext.V v hv.2]
          exact T64.tab_put_wp (d := nTYO.d) (p := nTYO.p) (cap := 26) (s := s2.dec) (fun s => hXe _ s) (layTYO hD) (by show T64.Map64 C s2.mem _ _ _ _; rw [e1]; exact a1) (h1.fk_ne hK) hds
        rintro _ s3 hc3 ⟨p1, p2, p3⟩
        have p1 : SameF s2.ffi s3.ffi := p1
        have p3 : ∀ a, ¬ T64.Own nTYO.d nTYO.p 26 a → s3.mem a = s2.mem a := p3
        rw [hz.2] at p2
        have hO : OrgRep C s3.mem I1 ((.val v, (.lamTy n1 f1, some (n0, f0, τ))) :: fs.c.t.tyf) :=
          OrgRep.share hD hR.kok (EPre.fk_inj hT h1) hK hav ha a2 a3 a4 a5 a6 a7 a8 p2 fun q hq => (p3 q hq).trans (by rw [e1])
        have hR' : FyRep C ty1 s3.mem I1 fs [(.val v, (.lamTy n1 f1, some (n0, f0, τ)))] :=
          { hR with kok := fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hent1) fun hq => hR.kok q hq, org := hO }
        have hm : ∀ q, ¬ FyOwn q → s3.mem q = s2.mem q := fun q hq => p3 q fun c => hq (.inl c)
        have st3 := st2.trans' (st2.pre.own (s' := s3) hV p1 (O := FyOwn) (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.out.2.2⟩) hm
          (hT.put st2.pre.tab p1 ⟨.refl _, ⟨fs.c.t.tyf, rfl⟩, fun _ _ _ => rfl, fun q _ hq => hm q hq, rfl⟩ hR'))
        exact wp_pure ⟨_, I1, ty1, rfl, hc3, .inl ⟨hav, .inl rfl⟩, hent1, eT, st3⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.ivOrigin_wp
#print axioms ConPanqueque.Lift.Stores.ivOrg_wp
