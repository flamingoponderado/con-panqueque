import ConPanqueque.Lift.Trial.InferNode

/-!
# Trial: `infer_val_io`

**`infer_val_io_wp`**: the cheap type of a value is what `ioBody` computes: the memo, and the model's `ioStep2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr ne_of_toNat relName slot4 slot4_toNat slot4_shift lo32_small pair optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (FCell AtomOps InstOps LvlOps LvlCmp Atoms VRec FRec NRec K VOK TKey internV atomM whnf2 whnfCore2 rowD nodeRow setT memo2 getTyio2 putTyio2 ioStep2 walkIO2 ioK neutTag2)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Sx : Nat → NM.L2.Steps} {Io : Nat × Nat → Nat → K Nat} {In : Nat × Nat → Nat → Nat → K Nat} {cmp : LvlCmp}
  {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The memo column of a value: what the model's table has under the value's key. -/
theorem EPre.vty (hTy : TyIn C Tf) (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) {v : Nat} (hv : VOK fs v) {r : VRec} (hr : fs.vals[v]? = some r) :
    ∃ w, ld32 C s.mem (I.V v <<< (4 : Nat) + 8) = some w ∧ ((∃ n f, r = .lam n f ∨ r = .pi n f) → w = 0) ∧ ∀ k, OwnKey v r k → w = optW I.V (NM.assoc k fs.c.t.tyio) ∧
      ∀ t, NM.assoc k fs.c.t.tyio = some t → VOK fs t := by
  have hR := hTy.get h.tab
  refine ⟨ty.col 3 v, h.colRd hv 3, fun ⟨n, f, q⟩ => hR.bind v n f (by rcases q with rfl | rfl; exact .inl hr; exact .inr hr), fun k hk => ⟨?_, fun t ht => (hR.kok _ (NM.assoc_mem ht)).1⟩⟩
  cases hk with
  | plain h1 h2 => subst h2; exact hR.plain v r hv.1 hr h1
  | thunk n f h1 h2 => subst h1 h2; exact hR.thunk v n f hr (fun u hu => h.wf.vnodup _ _ _ hu hr) (thunk_nk h.wf hr)

theorem ownKey {r : VRec} (hz : r ≠ .none) (h1 : ∀ n f, r ≠ .lam n f) (h2 : ∀ n f, r ≠ .pi n f) (v : Nat) : ∃ k, OwnKey v r k := by
  cases r with
  | none => exact absurd rfl hz
  | lam n f => exact absurd rfl (h1 n f)
  | pi n f => exact absurd rfl (h2 n f)
  | thunk n f => exact ⟨_, .thunk n f rfl rfl⟩
  | _ => exact ⟨_, .plain rfl rfl⟩

/-- The tags of heads that are typed. -/
theorem tagW_io {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) : ioK r.kind = true ↔ ¬ (7 < tagW r ∧ tagW r ≠ 12) := by
  cases r with
  | none => exact h.elim
  | lit k x =>
    obtain ⟨h1, h2, -⟩ := h
    obtain rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    all_goals (simp only [tagW, VRec.kind]; decide)
  | _ => simp only [tagW, VRec.kind]; decide

theorem tagW_atom {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) : tagW r ≤ 7 ↔ 1 ≤ r.kind ∧ r.kind ≤ 4 := by
  cases r with
  | none => exact h.elim
  | lit k x =>
    obtain ⟨h1, h2, -⟩ := h
    obtain rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    all_goals (simp only [tagW, VRec.kind]; decide)
  | _ => simp only [tagW, VRec.kind]; decide

set_option maxHeartbeats 8000000 in
/-- **`infer_val_io`**. -/
theorem infer_val_io_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tf) (hch : ch ≠ 0)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hG : CfgIn C (Tf ch)) (hL : LeqIn C (Tf ch)) (hT : CtIn hctx hD hX slot S Lp Rl (Tf ch) nn)
    {N : Nat} (hWn : WnAt (lvlSvc hctx hD hX slot S) (Tf ch) Sx nn N) (hWh : WhAt (lvlSvc hctx hD hX slot S) (Tf ch) Sx nn N)
    (hIo : IoVAt (lvlSvc hctx hD hX slot S) (Tf ch) Io nn N) (hIp : IoPAt (lvlSvc hctx hD hX slot S) (Tf ch) Io nn N)
    (hIn : IoNAt (lvlSvc hctx hD hX slot S) (Tf ch) In nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 105, 111]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (ioBody (lvlOps slot) (lvlInst slot) lvlLo cmp (fun k => whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (fun k v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) Io In v)
        fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hops := lvlOps_ok slot
  have hio := lvlInst_ok slot
  have hX' := h.evc.hX
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  have hrD : rowD fs v = r := NM.L2.rowD_of hr
  obtain ⟨tg, hrng⟩ := h.vtag hv.1 hr
  have hrow := h.wf.rows v r hr
  have hz : r ≠ .none := fun e => by rw [e] at hrng; exact hrng.elim
  obtain ⟨cw, c1, c2, c3⟩ := h.vty hTy hv hr
  unfold Fd; rw [Nm.F_infer_val_io hctx]
  show wp (Nm.l_infer_val_io C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val_io, Nm.s_infer_val_io]
  refine wp_ev (a := cw) (by exact c1) ?_
  by_cases hpi : ∃ n f, r = .pi n f
  · obtain ⟨n, f, rfl⟩ := hpi
    obtain rfl := c2 ⟨n, f, .inr rfl⟩
    obtain ⟨g1, g2, -⟩ := h.vrow hv.1 hr rfl
    obtain ⟨-, fr, hf, -⟩ := hrow
    refine wp_ite (fun _ => wp_ev (a := 9) (by exact tg) (wp_retS (wp_seqS ?_))) fun q => absurd rfl q
    refine wp_ite (fun q => absurd (show (9 : W) ≤ 7 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (9 : W) = 8 from q) (by decide)) fun _ =>
      wp_ite (fun q => absurd (show (9 : W) = 13 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_ev (a := I.N n) (by exact g1) (wp_ev (a := I.F f) (by exact g2) (wp_callC (N := N) hN (fun hc => hIn _ _ _ _ _ n f fr hc h.dec hrng.1 hf) ?_))
    rintro _ s1 _ ⟨t, fs1, I1, ty1, ⟨a1, ht, rfl⟩, st1⟩
    exact wp_pure ⟨t, fs1, I1, ty1, ⟨runs_iv_pi hrD a1, ht, rfl⟩, st1⟩
  by_cases hlam : ∃ n f, r = .lam n f
  · obtain ⟨n, f, rfl⟩ := hlam
    obtain rfl := c2 ⟨n, f, .inl rfl⟩
    exact wp_ite (fun _ => wp_ev (a := 8) (by exact tg) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show (8 : W) ≤ 7 from q) (by decide)) fun _ => wp_ite (fun _ => wp_throw (hX' _ _)) fun q => absurd rfl q)))) fun q => absurd rfl q
  obtain ⟨k, hk⟩ := ownKey hz (fun n f q => hlam ⟨n, f, q⟩) (fun n f q => hpi ⟨n, f, q⟩) v
  obtain ⟨rfl, c4⟩ := c3 k hk
  refine wp_ite (fun q0 => ?_) fun q0 => ?_
  rotate_left
  · cases ha : NM.assoc k fs.c.t.tyio with
    | none => rw [ha] at q0; exact absurd rfl q0
    | some t => exact wp_pure ⟨t, fs, I, ty, ⟨runs_iv hrD hz hk (runs_ty_hit ha), c4 t ha, rfl⟩, EStep.refl h⟩
  have hmiss : NM.assoc k fs.c.t.tyio = none := by
    cases ha : NM.assoc k fs.c.t.tyio with
    | none => rfl
    | some t => rw [ha] at q0; exact absurd q0 (h.V_ne (c4 t ha))
  have q0 : optW I.V (NM.assoc k fs.c.t.tyio) = 0 := q0
  rw [q0]
  refine wp_ev (a := tagW r) (by exact tg) (wp_retS (wp_seqI (fun vs s' => ∃ t fs1 I1 ty1, vs = [I1.V t, tagW r, 0, I.V v] ∧ VOK fs1 t ∧ EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧
    Runs (fun i => ioStep2 (lvlOps slot) (lvlInst slot) lvlLo cmp i.1 (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Io i) v) fs t fs1) ?_ ?_))
  rotate_left
  · rintro _ s1 ⟨t, fs1, I1, ty1, rfl, ht, st1, run⟩
    have hv1 : VOK fs1 v := ⟨hv.1, st1.le.vlt hv.2⟩
    obtain ⟨m', u1, u2⟩ := st1.pre.putVty hV hTy hv1 (st1.le.vals _ _ hr) hk ht
    rw [st1.ext.V v hv.2] at u1
    exact wp_upd (m := m') (by exact u1) (wp_pure ⟨t, _, I1, _, ⟨runs_iv hrD hz hk (runs_ty_miss hmiss run), ht, rfl⟩, st1.trans u2⟩)
  -- an atom
  refine wp_ite (fun q7 => ?_) fun q7 => ?_
  · have hat := (tagW_atom hrng).mp q7
    have e : Fd (σ := σ) C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 116, 111, 109]) [I.V v, tagW r] = Nm.l_infer_atom C (I.V v) (tagW r) := by unfold Fd; rw [Nm.F_infer_atom hctx]; rfl
    rw [e]
    refine wp_callC (N := N) hN (fun _ => infer_atom_wp hio hV hE hT.rd hT.genRd (instAt_lvl hctx hD hX hX1 slot S _) hG h.dec hv hr hat) ?_
    rintro _ s1 _ ⟨t, fs1, I1, ty1, ⟨a1, ht, rfl⟩, st1⟩
    exact wp_pure ⟨t, fs1, I1, ty1, rfl, ht, st1, runs_io_atom hrD hat a1⟩
  have q7 : ¬ tagW r ≤ 7 := q7
  refine wp_ite (fun q8 => ?_) fun _ => ?_
  · exfalso
    have q8 : tagW r = 8 := q8
    cases r with
    | lam n f => exact hlam ⟨n, f, rfl⟩
    | lit k x => exact q7 ((tagW_atom hrng).mpr ⟨by simp [VRec.kind], by simp [VRec.kind]⟩)
    | _ => exact absurd q8 (by simp only [tagW]; decide)
  cases r with
  | none => exact absurd rfl hz
  | lam n f => exact absurd ⟨n, f, rfl⟩ hlam
  | pi n f => exact absurd ⟨n, f, rfl⟩ hpi
  | sort | const | var => exact absurd (by simp only [tagW]; decide) q7
  | lit k x => exact absurd ((tagW_atom hrng).mpr ⟨by simp [VRec.kind], by simp [VRec.kind]⟩) q7
  | thunk n f =>
    obtain ⟨-, fr, hf, -⟩ := hrow
    obtain ⟨hnn, -⟩ := hrng
    obtain ⟨e, he, heD, hrw, -, -⟩ := h.node hnn
    obtain ⟨g1, g2, -⟩ := h.vrow hv.1 hr rfl
    refine wp_ite (fun _ => wp_ev (a := I.N n) (by exact g1) ?_) fun q => absurd rfl q
    -- the head
    have hAL : (∃ a x hd, e.row = .app a x hd) ∨ ∀ a x hd, e.row ≠ .app a x hd := by
      cases e.row <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr fun _ _ _ q => nomatch q
    obtain ⟨tn, htn, htn4⟩ : ∃ tn, ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some tn ∧ ((tn = 4 → ∃ a x hd, e.row = .app a x hd) ∧ (tn = 7 → ∃ a x hd, e.row = .letE a x hd)) := by
      cases hro : e.row with
      | lit k x =>
        rw [hro] at hrw
        refine ⟨_, hrw.1, fun q => ?_, fun q => ?_⟩ <;>
        · have h1 := hrw.2.1; have h2 := hrw.2.2.1
          have q := congrArg BitVec.toNat q
          rw [nw_toNat (by omega)] at q
          first | (have : (4 : W).toNat = 4 := rfl; omega) | (have : (7 : W).toNat = 7 := rfl; omega)
      | _ =>
        rw [hro] at hrw
        exact ⟨_, hrw.1, fun q => by first | exact ⟨_, _, _, rfl⟩ | exact absurd q (by decide), fun q => by first | exact ⟨_, _, _, rfl⟩ | exact absurd q (by decide)⟩
    refine wp_ev (a := tn) (by exact htn) (wp_popS (wp_seqI (fun vs s' => ∃ ht fs1 I1 ty1, vs = [ht, I.N n, 0, 13, 0, I.V v] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧
      ∀ r fs2 t fs3, Runs (fun i => whnfCore2 (lvlOps slot) (Sx i.1) i.2 true v) fs1 r fs2 → r ≠ v → (ht = 13 → neutTag2 fs2 r = true) → Runs (fun i => Io i r) fs2 t fs3 →
        Runs (fun i => ioStep2 (lvlOps slot) (lvlInst slot) lvlLo cmp i.1 (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Io i) v) fs t fs3) (wp_ite (fun q => ?_) fun q => ?_) ?_))
    · obtain ⟨a, x, hd, hro⟩ := htn4.1 q
      rw [hro] at hrw heD
      obtain ⟨-, -, -, u3, -, -, u4⟩ := hrw
      refine wp_ev (a := I.N hd) (by exact u3) (wp_ev (a := I.F f) (by exact g2) ?_)
      rw [Fd_eval hctx]
      refine (wp_callC (N := N) hN (fun _ => eval_eng hops hV hE h.dec u4 hf) ?_)
      rintro _ s1 hc1 ⟨hw, fs1, I1, ty1, ⟨⟨a1, hhw⟩, rfl⟩, st1⟩
      have hhr : fs1.vals[hw]? = some (fs1.vals[hw]'hhw.2) := Array.getElem?_eq_getElem hhw.2
      generalize fs1.vals[hw]'hhw.2 = rh at hhr
      obtain ⟨ht, hhg⟩ := st1.pre.vtag hhw.1 hhr
      obtain ⟨k8, k13, -⟩ := tagW_kind hhg
      have hhD := NM.L2.rowD_of hhr
      refine wp_ev (a := tagW rh) (by exact ht) (wp_ite (fun q8 => wp_ite (fun _ => wp_throw (hX' _ _)) fun q13 => ?_) fun q8 => ?_)
      · have q13 : tagW rh = 13 := Decidable.byContradiction q13
        exact wp_pure ⟨tagW rh, fs1, I1, ty1, rfl, hc1, st1, fun r fs2 t fs3 b1 b2 b3 b4 => runs_io_red hrD heD a1 (.inr (by rw [hhD]; exact k13.mp q13)) b1 b2 (.inr (b3 q13)) b4⟩
      · have q8 : tagW rh = 8 := Decidable.byContradiction q8
        exact wp_pure ⟨tagW rh, fs1, I1, ty1, rfl, hc1, st1, fun r fs2 t fs3 b1 b2 b3 b4 => runs_io_red hrD heD a1 (.inl (by rw [hhD]; exact k8.mp q8)) b1 b2 (.inl (by rw [hhD]; exact k8.mp q8)) b4⟩
    · refine wp_ev (a := tn) (by exact htn) (wp_ite (fun _ => wp_throw (hX' _ _)) fun q7 => ?_)
      obtain ⟨a, x, hd, hro⟩ := htn4.2 (Decidable.byContradiction q7)
      rw [hro] at heD
      exact wp_pure ⟨0, fs, I, ty, rfl, hN, EStep.refl h, fun r fs2 t fs3 b1 b2 _ b4 => runs_io_let hrD heD b1 b2 b4⟩
    rintro _ s1 ⟨ht, fs1, I1, ty1, rfl, hc1, st1, run⟩
    have hv1 : VOK fs1 v := ⟨hv.1, st1.le.vlt hv.2⟩
    have eV : I.V v = I1.V v := (st1.ext.V v hv.2).symm
    rw [Fd_whnf_core hctx]
    refine wp_callC (N := N) hc1 (fun hc => by
      show wp (Nm.l_whnf_core C (I.V v)) _ _ _
      rw [eV]; exact hWh _ _ _ _ _ v hc st1.pre.dec hv1) ?_
    rintro _ s2 hc2 ⟨r, fs2, I2, ty2, ⟨a2, hr2, rfl⟩, st2⟩
    refine wp_ite (fun _ => wp_throw (hX' _ _)) fun hne => ?_
    have hne : r ≠ v := fun q => hne (by show I2.V r = I.V v; rw [q, st2.ext.V v hv1.2, eV])
    have hrr : fs2.vals[r]? = some (fs2.vals[r]'hr2.2) := Array.getElem?_eq_getElem hr2.2
    generalize fs2.vals[r]'hr2.2 = rr at hrr
    obtain ⟨tr, hrg⟩ := st2.pre.vtag hr2.1 hrr
    have hrrD := NM.L2.rowD_of hrr
    refine wp_popS (wp_seqI (fun vs s' => vs = [I2.V r, ht, I.N n, 0, 13, 0, I.V v] ∧ s2 = s' ∧ (ht = 13 → neutTag2 fs2 r = true)) (wp_ite (fun _ => ?_) fun q13 => wp_pure ⟨rfl, rfl, fun q => absurd q q13⟩) ?_)
    · refine wp_ev (a := tagW rr) (by exact tr) (wp_ite (fun q => ?_) fun _ => wp_throw (hX' _ _))
      have n8 : tagW rr ≠ 8 := fun e => by rw [e] at q; exact absurd q (by decide)
      have n13 : tagW rr ≠ 13 := fun e => by rw [e] at q; exact absurd q (by decide)
      have hrow2 := st2.pre.wf.rows r rr hrr
      cases rr with
      | app hd2 as2 =>
        obtain ⟨⟨⟨hd0, hdl⟩, -⟩, -, -⟩ := hrow2
        have hhd : VOK fs2 hd2 := ⟨hd0, Nat.lt_trans hdl hr2.2⟩
        have hhr : fs2.vals[hd2]? = some (fs2.vals[hd2]'hhd.2) := Array.getElem?_eq_getElem hhd.2
        generalize fs2.vals[hd2]'hhd.2 = rh at hhr
        obtain ⟨hth, hhg⟩ := st2.pre.vtag hhd.1 hhr
        have nt : ioK rh.kind = true → neutTag2 fs2 r = true := fun q => by unfold neutTag2; rw [hrrD]; dsimp only; rw [NM.L2.rowD_of hhr]; exact q
        refine wp_ite (fun _ => ?_) fun q => absurd rfl q
        refine wp_ev (a := I2.V hd2) (by exact st2.pre.vhead hr2.1 hrr) (wp_ev (a := tagW rh) (by exact hth) ?_)
        exact wp_ite (fun q1 => wp_ite (fun _ => wp_throw (hX' _ _)) fun q2 => wp_pure ⟨rfl, rfl, fun _ => nt ((tagW_io hhg).mpr fun q => q2 q.2)⟩) fun q1 => wp_pure ⟨rfl, rfl, fun _ => nt ((tagW_io hhg).mpr fun q => q1 q.1)⟩
      | lam => exact absurd rfl n8
      | thunk => exact absurd rfl n13
      | lit k x =>
        refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl, fun _ => by unfold neutTag2; rw [hrrD]⟩
        exfalso
        have h2 := hrg.2.1
        have q := congrArg BitVec.toNat (show nw k = 11 from q)
        rw [nw_toNat (by omega), show (11 : W).toNat = 11 from rfl] at q; omega
      | _ => exact wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_pure ⟨rfl, rfl, fun _ => by unfold neutTag2; rw [hrrD]⟩
    rintro _ _ ⟨rfl, rfl, hnt⟩
    refine wp_callC (N := N) hc2 (fun hc => hIo _ _ _ _ _ r hc st2.pre.dec hr2) ?_
    rintro _ s3 _ ⟨t, fs3, I3, ty3, ⟨a3, ht3, rfl⟩, st3⟩
    exact wp_pure ⟨t, fs3, I3, ty3, rfl, ht3, (st1.trans st2).trans st3, run r fs2 t fs3 a2 hne hnt a3⟩
  | app hd as =>
    obtain ⟨⟨⟨hd0, hdl⟩, has⟩, -, -⟩ := hrow
    have hhd : VOK fs hd := ⟨hd0, Nat.lt_trans hdl hv.2⟩
    have hhr : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
    generalize fs.vals[hd]'hhd.2 = rh at hhr
    obtain ⟨ht, hhg⟩ := h.vtag hhd.1 hhr
    refine wp_ite (fun q => absurd (show (11 : W) = 13 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (11 : W) = 9 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (11 : W) = 10 from q) (by decide)) fun _ =>
      wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_ev (a := tagW rh) (by exact ht) (wp_seqI (fun vs s' => vs = [0, 11, 0, I.V v] ∧ s = s' ∧ ioK rh.kind = true)
      (wp_ite (fun q1 => wp_ite (fun _ => wp_throw (hX' _ _)) fun q2 => wp_pure ⟨rfl, rfl, (tagW_io hhg).mpr fun q => q2 q.2⟩) fun q1 => wp_pure ⟨rfl, rfl, (tagW_io hhg).mpr fun q => q1 q.1⟩) ?_))
    rintro _ _ ⟨rfl, rfl, hik⟩
    refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_callC (N := N) hN (fun _ => infer_val_wp hTy hch hIo (by exact Nat.le_trans (Nat.sub_le _ _) hN) h.dec hhd) ?_)
    rintro _ s1 hc1 ⟨t1, fs1, I1, ty1, ⟨a1, ht1, rfl⟩, st1⟩
    have hr1 := st1.le.vals _ _ hr
    have eV : I.V v = I1.V v := (st1.ext.V v hv.2).symm
    obtain ⟨sp, p, p1, p2, p3, p4⟩ := st1.pre.pin
    obtain ⟨w, w', w1, w2, w3, w4⟩ := p4 v hd as hv.1 hr1
    rw [← eV] at w1 w2
    refine wp_ev (a := w) (by exact w1) (wp_ev (a := w') (by exact w2) (wp_popS ?_))
    have e : Fd (σ := σ) C Nm.prog (nm [116, 101, 108, 95, 97, 112, 112, 108, 121]) [I1.V t1, w <<< (2 : Nat), w' >>> (16 : Nat)] = Nm.l_tel_apply C (I1.V t1) (w <<< (2 : Nat)) (nw as.length) := by
      unfold Fd; rw [Nm.F_tel_apply hctx, w3]; rfl
    show wp ((Fd C Nm.prog (nm [116, 101, 108, 95, 97, 112, 112, 108, 121]) [I1.V t1, w <<< (2 : Nat), w' >>> (16 : Nat)]).call _ _) _ _ _
    rw [e]
    refine wp_callC (N := N) hc1 (fun _ => tel_apply_wp hctx hops hV hE hWn (Wh := fun k v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (fun _ _ => rfl) (by exact Nat.le_trans (Nat.sub_le _ _) hc1) p1.dec ht1 w4
      fun x hx => ⟨(has x hx).1, Nat.lt_of_lt_of_le (Nat.lt_trans (has x hx).2 hv.2) st1.grow.vals⟩) ?_
    intro x s2 _ q2
    obtain ⟨t, fs2, I2, ty2, ⟨a2, ht2, rfl⟩, st2⟩ := q2.unpin p2 p3
    exact wp_pure ⟨t, fs2, I2, ty2, rfl, ht2, st1.trans st2, runs_io_app hrD (by rw [NM.L2.rowD_of hhr]; exact hik) a1 a2⟩
  | proj sn i subj =>
    obtain ⟨hs0, hsl⟩ := hrow
    have hsb : VOK fs subj := ⟨hs0, Nat.lt_trans hsl hv.2⟩
    obtain ⟨g1, g2, g3⟩ := h.vrow hv.1 hr rfl
    refine wp_ite (fun q => absurd (show (12 : W) = 13 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (12 : W) = 9 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (12 : W) = 10 from q) (by decide)) fun _ =>
      wp_ite (fun q => absurd (show (12 : W) = 11 from q) (by decide)) fun _ => ?_
    refine wp_ev (a := I.V subj) (by exact g2) (wp_callC (N := N) hN (fun _ => infer_val_wp hTy hch hIo (by exact Nat.le_trans (Nat.sub_le _ _) hN) h.dec hsb) ?_)
    rintro _ s1 hc1 ⟨tp, fs1, I1, ty1, ⟨a1, htp, rfl⟩, st1⟩
    obtain ⟨g1, g2, g3⟩ := st1.pre.vrow hv.1 (st1.le.vals _ _ hr) rfl
    rw [st1.ext.V v hv.2] at g1 g2 g3
    refine wp_ev (a := nw sn) (by exact g1) (wp_ev (a := nw i) (by exact g3 rfl) (wp_ev (a := I1.V subj) (by exact g2) (wp_popS (wp_callC (N := N) hc1 (fun _ =>
      infer_proj_wp hcmp hX1 hV hTy hE hL hT hWn hIp (by exact Nat.le_trans (Nat.sub_le _ _) hc1) st1.pre.dec hrng.1 hrng.2.1 htp ⟨hsb.1, st1.le.vlt hsb.2⟩) ?_))))
    rintro _ s2 _ ⟨t, fs2, I2, ty2, ⟨a2, k6, ht, rfl⟩, st2⟩
    exact wp_pure ⟨t, fs2, I2, ty2, rfl, ht, st1.trans st2, runs_io_proj hrD a1 k6 a2⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer_val_io_wp
