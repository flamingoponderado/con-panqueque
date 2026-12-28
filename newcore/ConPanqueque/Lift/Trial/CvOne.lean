import ConPanqueque.Lift.Trial.CvNat
import ConPanqueque.Lift.Trial.ProjLitWp

/-!
# Trial: `one_sided`

**`one_sided_wp`**: at a string literal, the literal's constructor form when the other side is `String.ofList` of one argument; at a projection head, full weak-head reduction without δ.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat optW)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (FCell Sub Atoms LitOps LitCfg VRec VOK K rowD litShape litHead headArgs2 str2 strOf strBuild strLit2 oneSided2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The word at +20 says whether a value is a spine of one argument. -/
theorem one_arg_test (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ∃ w, ld32 C s.mem (I.V v <<< (5 : Nat) + 20) = some w ∧ (w &&& 4294902015 = 11 ||| 65536 ↔ ∃ hd a, fs.vals[v]? = some (.app hd [a])) := by
  obtain ⟨r, t, hr, ht, -, -, k11, -⟩ := h.tag hv
  have hi : (I.V v).toNat < 2 ^ 28 := by
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S, F, hM⟩ := hp.evm.mach
    have := hM.st.vf.lt v hv.1 hv.2; have := hM.st.val.n1; omega
  obtain ⟨w, w1, w2, w3⟩ := tagw hi ht
  have hm := mask_iff w2 (n := 1) (by decide)
  rw [show (1 : W) <<< (16 : Nat) = 65536 from by decide] at hm
  refine ⟨w, w1, hm.trans ⟨fun ⟨q1, q2⟩ => ?_, fun ⟨hd, a, e⟩ => ?_⟩⟩
  · have e7 := k11.mp (w3.symm.trans q1)
    obtain ⟨hd, as, rfl⟩ : ∃ hd as, r = .app hd as := by
      cases r with
      | app hd as => exact ⟨hd, as, rfl⟩
      | _ => exact absurd e7 (by simp [VRec.kind])
    obtain ⟨wa, w', -, a2, a3, -, -, a6⟩ := h.args hv.1 hr
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans a2)
    rw [a3] at q2
    have hl : as.length = 1 := nw_inj (b := 1) (by omega) (by decide) q2
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨hd, a, hr⟩
  · obtain rfl := Option.some.inj (hr.symm.trans e)
    obtain ⟨wa, w', -, a2, a3, -⟩ := h.args hv.1 hr
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans a2)
    exact ⟨w3.trans (k11.mpr rfl), a3⟩

theorem runs_str_none {s0 u : Nat} (h : ¬ ∃ a, litShape fs u = some (stringOfListName, [a]) ∧ fs.cfg.ofList = true) : Runs (fun _ => str2 litOps s0 u) fs none fs := by
  unfold str2
  refine runs_rd (g := fun st => (litShape st u, st.cfg, strOf st s0)) (G := fun _ q => match q.1 with
    | some (N, [_]) => if N = stringOfListName ∧ q.2.1.ofList = true then K.lift (strBuild litOps q.2.1 q.2.2) >>= fun v => pure (some v) else pure none
    | _ => pure none) ?_
  dsimp only
  split
  · rename_i N a e
    rw [ite_eq_right fun q : N = stringOfListName ∧ fs.cfg.ofList = true => h ⟨a, by rw [e, q.1], q.2⟩]; exact .pure _ _
  · exact .pure _ _

theorem runs_str_some {s0 u a r : Nat} {fs' : NM.L2.State} (h : litShape fs u = some (stringOfListName, [a])) (ho : fs.cfg.ofList = true) (hb : strBuild litOps fs.cfg (strOf fs s0) fs = .ok (r, fs')) :
    Runs (fun _ => str2 litOps s0 u) fs (some r) fs' := by
  unfold str2
  refine runs_rd (g := fun st => (litShape st u, st.cfg, strOf st s0)) (G := fun _ q => match q.1 with
    | some (N, [_]) => if N = stringOfListName ∧ q.2.1.ofList = true then K.lift (strBuild litOps q.2.1 q.2.2) >>= fun v => pure (some v) else pure none
    | _ => pure none) ?_
  dsimp only
  rw [h]; dsimp only
  rw [ite_eq_left ⟨rfl, ho⟩]
  exact runs_lf hb (.pure _ _)

theorem runs_one_str {str : Nat → Nat → Nat × Nat → K (Option Nat)} {wcf : Nat → Nat × Nat → K Nat} {s0 u : Nat} {o : Option Nat} {fs' : NM.L2.State} (h : strLit2 fs s0 = true) (hr : Runs (str s0 u) fs o fs') :
    Runs (fun k => oneSided2 (fun a b => str a b k) (fun a => wcf a k) s0 u) fs o fs' := by
  unfold oneSided2
  refine runs_rd (g := fun st => (strLit2 st s0, (rowD st (headArgs2 st s0).1).kind)) (G := fun k q => if q.1 = true then str s0 u k
    else if q.2 = 8 then wcf s0 k >>= fun s₂ => pure (if s₂ = s0 then none else some s₂) else pure none) ?_
  dsimp only
  simp only [h, ite_true]; exact hr

theorem runs_one_proj {str : Nat → Nat → Nat × Nat → K (Option Nat)} {wcf : Nat → Nat × Nat → K Nat} {s0 u r : Nat} {fs' : NM.L2.State} (h : strLit2 fs s0 = false) (h8 : (rowD fs (headArgs2 fs s0).1).kind = 8)
    (hr : Runs (wcf s0) fs r fs') : Runs (fun k => oneSided2 (fun a b => str a b k) (fun a => wcf a k) s0 u) fs (if r = s0 then none else some r) fs' := by
  unfold oneSided2
  refine runs_rd (g := fun st => (strLit2 st s0, (rowD st (headArgs2 st s0).1).kind)) (G := fun k q => if q.1 = true then str s0 u k
    else if q.2 = 8 then wcf s0 k >>= fun s₂ => pure (if s₂ = s0 then none else some s₂) else pure none) ?_
  dsimp only
  simp only [h, h8, ite_true, Bool.false_eq_true, ite_false]
  exact hr.bind (g := fun _ s₂ => pure (if s₂ = s0 then none else some s₂)) (.pure _ _)

theorem runs_one_no {str : Nat → Nat → Nat × Nat → K (Option Nat)} {wcf : Nat → Nat × Nat → K Nat} {s0 u : Nat} (h : strLit2 fs s0 = false) (h8 : (rowD fs (headArgs2 fs s0).1).kind ≠ 8) :
    Runs (fun k => oneSided2 (fun a b => str a b k) (fun a => wcf a k) s0 u) fs none fs := by
  unfold oneSided2
  refine runs_rd (g := fun st => (strLit2 st s0, (rowD st (headArgs2 st s0).1).kind)) (G := fun k q => if q.1 = true then str s0 u k
    else if q.2 = 8 then wcf s0 k >>= fun s₂ => pure (if s₂ = s0 then none else some s₂) else pure none) ?_
  dsimp only
  simp only [h, h8, Bool.false_eq_true, ite_false]
  exact .pure _ _

/-- What `one_sided` finds: a value to compare instead of the first one. -/
def OneAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (One : Nat → Nat → Nat × Nat → K (Option Nat)) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v u : Nat), s.clock ≤ N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v → VOK fs u →
    wp (Nm.l_one_sided C (I.V v) (I.V u)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun (o : Option Nat) fs' I' => Runs (One v u) fs o fs' ∧ (∀ p, o = some p → VOK fs' p) ∧ x = optW I'.V o) s') X s

set_option maxHeartbeats 2000000 in
/-- **`one_sided`** is `oneSided2`. -/
theorem one_sided_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn)
    {Wf : Nat → Nat × Nat → K Nat} {N : Nat}
    (hW : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v →
      wp (Nm.l_whnf_core_full C (I.V v)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' I' => Runs (Wf v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s) :
    OneAt hctx hD hX slot S T (fun v u k => oneSided2 (str2 litOps) (fun a => Wf a k) v u) nn N := by
  intro ty b s I fs v u hN h hv hu
  obtain ⟨N0, off0, L0, nb, P, F, B, e, c1, c2, c3⟩ := h.rep.2.2
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  have hw := h.wf.rows v r hr
  have hGt := hG h.tab
  dsimp only [Nm.l_one_sided, Nm.s_one_sided]
  refine wp_ev (a := tagW r) (by exact g1) (wp_retS (wp_seqI (fun vs s' => s' = s ∧ vs = [I.V v, I.V u] ∧ tagW r ≠ 4) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, q⟩) ?_))
  · obtain ⟨x, rfl⟩ : ∃ x, r = .lit 4 x := by
      cases r with
      | lit k x =>
        have h2 := g2.2.1
        exact ⟨x, by rw [nw_inj (a := k) (b := 4) (by omega) (by omega) q]⟩
      | none => exact g2.elim
      | _ => exact absurd q (by simp only [tagW]; decide)
    obtain ⟨a1, a2⟩ := (c3.str x).mp hw
    obtain ⟨t, t1, -⟩ := c3.strV x a1.1 a1.2 a2
    have hs : strLit2 fs v = true := by unfold strLit2; rw [NM.L2.rowD_of hr]; dsimp only; rw [t1]
    have hso : strOf fs v = t.toList.map Char.toNat := by unfold strOf; rw [NM.L2.rowD_of hr]; dsimp only; rw [t1]
    obtain ⟨w, w1, w2⟩ := one_arg_test h hu
    have miss : ∀ s', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs → (¬ ∃ a, litShape fs u = some (stringOfListName, [a]) ∧ fs.cfg.ofList = true) →
        ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun (o : Option Nat) fs' I' => Runs (fun k => oneSided2 (str2 litOps) (fun a => Wf a k) v u) fs o fs' ∧ (∀ p, o = some p → VOK fs' p) ∧ (0 : W) = optW I'.V o) s' :=
      fun s' st q => ⟨none, fs, I, ty, ⟨runs_one_str (str := fun a b _ => str2 litOps a b) hs (runs_str_none q), fun _ e => (nomatch e), rfl⟩, st⟩
    refine wp_ev (a := w) (by exact w1) (wp_popS (wp_seqM (fun vs s1 => ∃ ok : W, vs = [ok, I.V v, I.V u] ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s1 I fs ∧
      (ok = 0 ↔ ¬ ((∃ hd a, fs.vals[u]? = some (.app hd [a])) ∧ fs.cfg.ofList = true))) ?_ ?_))
    · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨0, rfl, .refl h, fun _ z => q (w2.mpr z.1), fun _ => rfl⟩
      obtain ⟨f, t', ⟨fw, f1, f2⟩, t1', t2'⟩ := hGt.strT
      refine wp_ev (a := fw) (by exact f1) (wp_ite (fun q => wp_pure ⟨0, rfl, .refl h, fun _ z => ?_, fun _ => rfl⟩) fun q3 => ?_)
      · rw [hGt.ofl, t2', f2.mp q] at z; exact nomatch z.2
      have f3 : f = true := by
        cases f with
        | true => rfl
        | false => exact absurd (f2.mpr rfl) q3
      obtain ⟨o1, o2⟩ := hGt.strO
      obtain ⟨p1, p2⟩ := hGt.chrO
      obtain ⟨q1, q2⟩ := hGt.chr
      obtain ⟨j1, k1, l1, m1, -⟩ := hK.row ty b s I fs _ h o2
      obtain ⟨j2, k2, l2, m2, -⟩ := hK.row ty b s I fs _ h p2
      obtain ⟨j3, k3, l3, m3, -⟩ := hK.row ty b s I fs _ h q2
      rw [str_tblB]
      refine wp_seqS (wp_call ((tblB_wp (s := s.dec) (n := 2) (by exact hGt.str.1) t1' (hK.row ty b s I fs _ h hGt.str.1.2) (by decide)).imp ?_ fun _ _ _ x => wp_throw x))
      rintro w s1 ⟨rfl, hw⟩
      have st : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s.dec I fs := (EStep.refl h).at rfl rfl
      refine wp_pure (wp_ev (a := nw fs.cfg.strOfList) (by exact o1) (wp_ev (a := j1) (by exact k1) (wp_ev (a := nw (fs.ct fs.cfg.strOfList).kind) (by exact l1) (wp_seqS ?_))))
      refine wp.imp (Q := fun r s2 => s2 = s.dec ∧ r = .norm [if (fs.ct fs.cfg.strOfList).kind = 2 then w else 0, I.V v, I.V u]) (wp_ite (fun q => ?_) fun q => ?_) ?_ fun _ _ _ x => x
      · exact wp_pure ⟨rfl, by rw [ite_eq_right fun e : (fs.ct fs.cfg.strOfList).kind = 2 => q (by rw [e]; rfl)]; rfl⟩
      · exact wp_pure ⟨rfl, by rw [ite_eq_left ((kW m1 (by decide)).mp (Decidable.byContradiction q))]⟩
      rintro _ s2 ⟨rfl, rfl⟩
      refine wp_ev (a := nw fs.cfg.charOfNat) (by exact p1) (wp_ev (a := j2) (by exact k2) (wp_ev (a := nw (fs.ct fs.cfg.charOfNat).kind) (by exact l2) (wp_seqS ?_)))
      refine wp.imp (Q := fun r s2 => s2 = s.dec ∧ r = .norm [if (fs.ct fs.cfg.charOfNat).kind = 2 then (if (fs.ct fs.cfg.strOfList).kind = 2 then w else 0) else 0, I.V v, I.V u]) (wp_ite (fun q => ?_) fun q => ?_) ?_ fun _ _ _ x => x
      · exact wp_pure ⟨rfl, by rw [ite_eq_right fun e : (fs.ct fs.cfg.charOfNat).kind = 2 => q (by rw [e]; rfl)]; rfl⟩
      · exact wp_pure ⟨rfl, by rw [ite_eq_left ((kW m2 (by decide)).mp (Decidable.byContradiction q))]⟩
      rintro _ s2 ⟨rfl, rfl⟩
      refine wp_ev (a := nw fs.cfg.charC) (by exact q1) (wp_ev (a := j3) (by exact k3) (wp_ev (a := nw (fs.ct fs.cfg.charC).kind) (by exact l3) ?_))
      have hofl : fs.cfg.ofList = (tblIs (fs.ct fs.cfg.strTy) t' 2 && (decide ((fs.ct fs.cfg.strOfList).kind = 2) && (decide ((fs.ct fs.cfg.charOfNat).kind = 2) && !decide ((fs.ct fs.cfg.charC).kind = 0)))) := by
        rw [hGt.ofl, t2', f3, Bool.true_and]
      have hone := w2.mp q
      refine wp_ite (fun q => wp_pure ⟨0, rfl, st, fun _ z => ?_, fun _ => rfl⟩) fun q => wp_pure ⟨_, rfl, st, ?_⟩
      · have z := z.2
        rw [hofl, decide_eq_true ((kW m3 (by decide)).mp q)] at z
        simp at z
      · have k0 : ¬ (fs.ct fs.cfg.charC).kind = 0 := fun e => q (by rw [e]; rfl)
        rw [hofl]
        by_cases e1 : (fs.ct fs.cfg.strOfList).kind = 2 <;> by_cases e2 : (fs.ct fs.cfg.charOfNat).kind = 2 <;> first | (simp [e1, e2, k0, hone]; done) | (simp only [e1, e2, k0, hone, ite_true, decide_true, decide_false, Bool.true_and, Bool.not_false, Bool.and_true, true_and, Bool.not_eq_true]; exact hw)
    · rintro _ s1 ⟨ok, rfl, st, hok⟩
      refine wp_seqS (wp.imp (Q := fun r s2 => (∃ vs, r = .norm vs ∧ s2 = s1 ∧ ¬ ∃ a, litShape fs u = some (stringOfListName, [a]) ∧ fs.cfg.ofList = true) ∨ ∃ y, r = .retv y ∧
          ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun (o : Option Nat) fs' I' => Runs (fun k => oneSided2 (str2 litOps) (fun a => Wf a k) v u) fs o fs' ∧ (∀ p, o = some p → VOK fs' p) ∧ y = optW I'.V o) s2) ?_ ?_ fun _ _ _ x => x)
      rotate_left
      · rintro _ s2 (⟨vs, rfl, rfl, q⟩ | ⟨y, rfl, q⟩)
        · exact wp_pure (miss _ st q)
        · exact q
      refine wp_ite (fun q => wp_pure (.inl ⟨_, rfl, rfl, ?_⟩)) fun q => ?_
      · rintro ⟨a, z1, z2⟩
        refine hok.mp q ⟨?_, z2⟩
        obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
        unfold litShape at z1
        rw [NM.L2.rowD_of hru] at z1
        cases ru with
        | app hd as =>
          obtain ⟨M', -, e⟩ := Option.map_eq_some_iff.mp z1
          obtain ⟨-, rfl⟩ := Prod.mk.inj e
          exact ⟨hd, a, hru⟩
        | _ => exact nomatch z1
      obtain ⟨⟨hd, a, hru⟩, hof⟩ : (∃ hd a, fs.vals[u]? = some (.app hd [a])) ∧ fs.cfg.ofList = true := Classical.byContradiction fun z => q (hok.mpr z)
      have h1 := st.pre
      obtain ⟨⟨hhd, -⟩, -⟩ := h.wf.rows _ _ hru
      have hhv : VOK fs hd := ⟨hhd.1, by have := hhd.2; have := hu.2; omega⟩
      obtain ⟨rh, hrh⟩ := NM.L2.get_of_lt hhv.2
      obtain ⟨y1, y2⟩ := h1.vtag hhv.1 hrh
      have hsh : litShape fs u = (litHead fs rh).map (·, [a]) := by unfold litShape; rw [NM.L2.rowD_of hru]; dsimp only; rw [NM.L2.rowD_of hrh]
      obtain ⟨o1, o2⟩ := (hG h1.tab).strO
      have o3 := hGt.strN
      refine wp_ev (a := I.V hd) (by exact h1.vhead hu.1 hru) (wp_ev (a := tagW rh) (by exact y1) (wp_ite (fun q => ?_) fun q => wp_pure (.inl ⟨_, rfl, rfl, ?_⟩)))
      case refine_2 =>
        rintro ⟨a', z1, -⟩
        rw [hsh] at z1
        cases rh with
        | const c ls => exact q rfl
        | _ => exact nomatch z1
      obtain ⟨c, ls, rfl⟩ := tagW_const y2 q
      obtain ⟨g3, g4, -⟩ := h1.vrow hhv.1 hrh rfl
      refine wp_ev (a := nw c) (by exact g3) (wp_ev (a := nw fs.cfg.strOfList) (by exact o1) (wp_ite (fun q => ?_) fun q => wp_pure (.inl ⟨_, rfl, rfl, ?_⟩)))
      case refine_2 =>
        rintro ⟨a', z1, -⟩
        rw [hsh] at z1
        obtain ⟨M', e1, e2⟩ := Option.map_eq_some_iff.mp z1
        obtain ⟨rfl, -⟩ := Prod.mk.inj e2
        unfold litHead at e1
        by_cases e0 : ls = 0
        · rw [ite_eq_left e0] at e1
          exact q (by rw [hMj.name _ _ _ _ _ h _ _ ((Option.some.inj e1).trans o3.symm)])
        · rw [ite_eq_right e0] at e1; exact nomatch e1
      obtain rfl := nw_inj (by have := y2.1; omega) (by omega) q
      refine wp_ev (a := nw ls) (by exact g4) (wp_ite (fun q => ?_) fun q => wp_pure (.inl ⟨_, rfl, rfl, ?_⟩))
      case refine_2 =>
        rintro ⟨a', z1, -⟩
        rw [hsh] at z1
        unfold litHead at z1
        rw [ite_eq_right fun e0 : ls = 0 => q (by rw [e0]; rfl)] at z1; exact nomatch z1
      obtain rfl : ls = 0 := nw_inj (by have := y2.2; omega) (by decide) q
      have hsh : litShape fs u = some (stringOfListName, [a]) := by rw [hsh]; unfold litHead; rw [ite_eq_left rfl, o3]; rfl
      refine wp_ev (a := nw x) (by exact (h1.vrow hv.1 hr rfl).1) (wp_popS (wp_call ((str_lit_of_list_eng (s := s1.dec) hV hG hB hBl hS h1.dec hw (.inl ⟨rfl, t, t1, rfl⟩)).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro y s2 ⟨m, fs1, I1, ty1, ⟨r1, r2, rfl⟩, hst⟩
      exact wp_pure (.inr ⟨_, rfl, some m, fs1, I1, ty1, ⟨runs_one_str (str := fun a b _ => str2 litOps a b) hs (runs_str_some hsh hof (by rw [hso]; exact r1)), fun _ e => by obtain rfl := Option.some.inj e; exact r2, rfl⟩, st.trans hst⟩)
  rintro _ s ⟨rfl, rfl, q4⟩
  have hs : strLit2 fs v = false := by
    unfold strLit2; rw [NM.L2.rowD_of hr]
    cases r with
    | lit k x =>
      dsimp only
      rcases c3.oth k x hw with rfl | rfl | rfl | rfl
      · rw [c3.natV x ((c3.nat x).mp hw)]
      · obtain ⟨x0, x1⟩ := (c3.big x).mp hw; rw [c3.bigV x x0 x1]
      · exact absurd rfl q4
      · obtain ⟨a1, a2⟩ := (c3.byt x).mp hw
        obtain ⟨t, t1, -⟩ := c3.bytV x a1.1 a1.2 a2
        rw [t1]
    | _ => rfl
  refine wp_call ((head_of_wp (s := s.dec) h.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨rh, h1, h2, h3, h4, -⟩ := h.headRow hv
  have hkd := (tagW_kind h4).2.2.2.1
  have hrk : (rowD fs (headArgs2 fs v).1).kind = rh.kind := by rw [NM.L2.rowD_of h1]
  refine wp_ev (a := tagW rh) (by exact h3) (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure (wp_pure ⟨none, fs, I, ty, ⟨runs_one_no (str := fun a b _ => str2 litOps a b) hs fun e => q (hkd.mpr (hrk ▸ e)),
    fun _ e => (nomatch e), rfl⟩, (EStep.refl h).at rfl rfl⟩))))
  rw [Fd_whnf_core_full hctx]
  refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hl => hW ty b s.dec.dec I fs v hl h.dec.dec hv) ?_
  rintro y s2 - ⟨m, fs1, I1, ty1, ⟨r1, r2, rfl⟩, hst⟩
  have hst : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s2 I1 fs1 := hst
  have run := runs_one_proj (str := fun a b _ => str2 litOps a b) (u := u) hs (hrk.trans (hkd.mp q)) r1
  have hv' : VOK fs1 v := vokUp hst.le hv
  have eV : I.V v = I1.V v := (hst.ext.V v hv.2).symm
  by_cases e : m = v
  · refine wp_ite (fun q => absurd (show I1.V m = I.V v by rw [e, eV]) q) fun _ => wp_pure (wp_pure ⟨none, fs1, I1, ty1, ⟨by rw [ite_eq_left e] at run; exact run, fun _ e => (nomatch e), rfl⟩, hst⟩)
  · refine wp_ite (fun _ => wp_pure ⟨some m, fs1, I1, ty1, ⟨by rw [ite_eq_right e] at run; exact run, fun _ e => by obtain rfl := Option.some.inj e; exact r2, rfl⟩, hst⟩) fun q => ?_
    have q : I1.V m = I.V v := Decidable.byContradiction q
    exact absurd (hst.pre.V_inj r2 hv' (q.trans eV)) e
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.one_sided_wp
