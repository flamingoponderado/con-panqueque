import ConPanqueque.Lift.Checker.McWhnf
import ConPanqueque.Lift.Checker.McSrun

/-!
# Lift/Checker/McStep: `m_step`, the step of conversion

**`stAt_of`**: at a value whose head is a definition, `m_step` unfolds it, lets the machine run up to the next place where a comparison may help, and gives the value there; the model's `stepM2` follows it.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt K)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

cut_def stRest := Nm.s_m_step at k a k k m k
-- the head and the arguments; the body's instance; the run
cut_def stHd := stRest at k k k k k m m
cut_def stRun := stRest at k k k k k m k
cut_def stInst := stRun at k k k k m m
cut_def stGo := stRun at k k k k m k

theorem Fd_msrun {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 115, 114, 117, 110]) [a, b, c] = Nm.l_m_srun C a b c := by unfold Fd; rw [Nm.F_m_srun h]; rfl

/-! ### The model's side -/

section
variable {ops : AtomOps} {Sx : Nat → NM.L2.Steps} {fs fs1 fs2 fs3 : State} {v r q : Nat}

theorem runs_machU_some {Y : Val} (h : MR ops Sx v fs fs1) (hd : NM.L2.DoneU v r Y fs1) : Runs (fun i => NM.L2.machU2 (NM.L2.whnf2 ops (Sx i.1) i.2) v) fs (some r) fs1 := by
  obtain ⟨cs, h⟩ := h
  have h0 : Runs (fun _ => K.hint) fs (some (cs, r, Y)) fs := ⟨0, [.mach (NM.L2.Hint.ev (some (cs, r, Y)))], [some (cs, r, Y)], rfl, fun _ _ _ _ => rfl⟩
  exact h0.bind (g := fun i h => match h with
    | none => (Pure.pure none : K (Option Nat))
    | some (cs, r, Y) => NM.L2.machRun2 (NM.L2.whnf2 ops (Sx i.1) i.2) v cs >>= fun _ => NM.L2.guard2K (NM.L2.DoneU v r Y) >>= fun _ => Pure.pure (some r))
    (h.bind (g := fun _ _ => NM.L2.guard2K (NM.L2.DoneU v r Y) >>= fun _ => (Pure.pure (some r) : K (Option Nat)))
      ((runs_guard hd).bind (g := fun _ _ => (Pure.pure (some r) : K (Option Nat))) (Runs.pure _ _)))

theorem runs_step_yes (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true)
    (hr : Runs (fun i => NM.L2.memo2 (NM.L2.getRed2 v) (NM.L2.putRed2 v)
        (NM.L2.machU2 (NM.L2.whnf2 ops (Sx i.1) i.2) v >>= fun o => match o with
          | none => ((Sx i.1).delta v >>= fun p => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2) >>= fun r => NM.L2.whnfCore2 ops (Sx i.1) i.2 true r
          | some r => NM.L2.whnfCore2 ops (Sx i.1) i.2 true r)) fs r fs1) : Runs (fun i => NM.L2.stepM2 ops (Sx i.1) i.2 v) fs r fs1 := by
  refine hr.eq fun i => ?_
  unfold NM.L2.stepM2
  rw [hSu]; unfold NM.L2.unf2
  rw [read_bind, h]; rfl

theorem runs_step_hit (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true)
    (ha : NM.assoc v fs.c.t.red = some r) : Runs (fun i => NM.L2.stepM2 ops (Sx i.1) i.2 v) fs r fs := by
  refine runs_step_yes hSu h (Runs.mk0 (0) [] (fun i _ _ _ => ?_))
  show NM.L2.memo2 _ _ _ fs _ = _
  unfold NM.L2.memo2 NM.L2.getRed2
  rw [read_bind, ha]; rfl

theorem runs_step_new (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true)
    (ha : NM.assoc v fs.c.t.red = none) (h2 : Runs (fun i => NM.L2.machU2 (NM.L2.whnf2 ops (Sx i.1) i.2) v) fs (some r) fs2)
    (h3 : Runs (fun i => NM.L2.whnfCore2 ops (Sx i.1) i.2 true r) fs2 q fs3) :
    Runs (fun i => NM.L2.stepM2 ops (Sx i.1) i.2 v) fs q (NM.L2.setT (fun t => { t with red := (v, q) :: t.red }) fs3) := by
  have p : Runs (fun _ => NM.L2.putRed2 v q >>= fun _ => (Pure.pure q : K Nat)) fs3 q (NM.L2.setT (fun t => { t with red := (v, q) :: t.red }) fs3) :=
    Runs.bind (a := ()) (g := fun _ _ => (Pure.pure q : K Nat)) (Runs.mk0 (0) [NM.L2.absOrg fs3] (fun _ _ _ _ => rfl)) (Runs.pure _ _)
  refine runs_step_yes hSu h (Runs.eq ((h2.bind (g := fun i o => match o with
          | none => ((Sx i.1).delta v >>= fun p => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2) >>= fun r => NM.L2.whnfCore2 ops (Sx i.1) i.2 true r
          | some r => NM.L2.whnfCore2 ops (Sx i.1) i.2 true r) h3).bind (g := fun _ r => NM.L2.putRed2 v r >>= fun _ => (Pure.pure r : K Nat)) p) fun i => ?_)
  unfold NM.L2.memo2 NM.L2.getRed2
  rw [read_bind, ha]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

local notation "LS" => lvlSvc hctx hD hX slot S

set_option maxHeartbeats 1000000 in
/-- **The head and the arguments**: the arguments of an application go on the stack. -/
theorem stHd_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre LS T nn ty b s I fs) (hN : s.clock ≤ N) {v c ls : Nat} {r0 : VRec} (hv : VOK fs v) (hr0 : fs.vals[v]? = some r0)
    (hh : rowD fs (NM.L2.headArgs2 fs v).1 = .const c ls) {mo md z : W} :
    wp (stHd C [md, b, z, I.V v] mo (tagW r0)) (fun r s' => ∃ hd ws Ds t, r = .norm [nw ws.length, I.V hd, mo, md, b, z, I.V v] ∧ s'.clock ≤ N ∧ MStep LS T Sx nn v0 b ty s.mem s.ffi I fs ty t s' I fs ∧
      VOK fs hd ∧ fs.vals[hd]? = some (.const c ls) ∧ Stk C s'.mem t ws ∧ t.toNat = b.toNat + 4 * ws.length ∧ RefsM ty.pool.ms.at_ I fs ws Ds ∧
      FEqv fs (absV fs v) (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds)) X s := by
  have hP := h.pre
  have hwf := hP.wf
  have ht := hP.top
  have hhi := ht.hi
  have hlo := ht.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  obtain ⟨-, hrng⟩ := hP.vtag hv.1 hr0
  have hS0 : Stk C s.mem b [] := .nil hlo
  have hh2 : NM.L2.headArgs2 fs v = NM.L2.headArgs2 fs v := rfl
  unfold NM.L2.headArgs2 at hh
  rw [NM.L2.rowD_of hr0] at hh
  dsimp only [stHd]
  by_cases ha : ∃ hd as, r0 = .app hd as
  rotate_left
  · have e1 : rowD fs v = .const c ls := by
      cases r0 with
      | app hd as => exact absurd ⟨_, _, rfl⟩ ha
      | _ => exact hh
    rw [NM.L2.rowD_of hr0] at e1
    subst e1
    refine wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_pure ⟨v, [], [], b, rfl, hN, h.refl b, hv, hr0, hS0, rfl, ⟨rfl, fun j w V q => by simp at q⟩, fun env _ => ?_⟩
    rw [hwf.absV_eq hr0]; exact NM.eqv_nil_app _
  obtain ⟨hd, as, rfl⟩ := ha
  have hhd : VOK fs hd := hrng.1
  have hr2 : fs.vals[hd]? = some (.const c ls) := by
    have q : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
    have e : rowD fs hd = .const c ls := hh
    rw [NM.L2.rowD_of q] at e; rw [q, e]
  have ea : argsD fs v = as := by unfold argsD; rw [hr0]
  obtain ⟨w, w', w0, w1, w2, z4, z5, z6⟩ := hP.args hv.1 hr0
  have wa : ∃ y, ld32 C s.mem (I.V v <<< (5 : Nat)) = some y ∧ ∀ m' : W → W, (∀ c, ¬ AreaT c → c ≠ GSS → m' c = s.mem c) → ∀ (j : Nat) (w : W), (as.map I.V)[j]? = some w → ld32 C m' (y <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w := by
    by_cases hn : as = []
    · subst hn
      exact ⟨w, w0, fun _ _ j w q => by simp at q⟩
    · obtain ⟨y, y1, y2, y3, -⟩ := val_src hP hv (by rw [ea]; exact hn)
      rw [ea] at y2 y3
      exact ⟨y, y1, y3.keep (by rw [List.length_map]; exact y2)⟩
  obtain ⟨y2, y1, hsrc⟩ := wa
  have hlen : as.length < 2 ^ 31 := by omega
  have ecnt : w' >>> (16 : Nat) = nw as.length := w2
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  refine wp_ev (a := I.V hd) (by exact hP.vhead hv.1 hr0) (wp_ev (a := w') (by exact w1) (wp_ev (a := y2) (by exact y1) ?_))
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [ecnt, slot4_nw]
  have hsn := slot4_toNat (b := b) (j := as.length) (n := as.length) (by omega) (Nat.le_refl _)
  refine wp_ite (fun _ => wp_throw (hX _)) fun hg => wp_popS ?_
  have hg' : b.toNat + 4 * as.length ≤ SSE := by
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hg; omega
  have hvs : ∀ w ∈ as.map I.V, w.toNat < 2 ^ 32 := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    have := (hP.v28 (hrng.2 a ha)).2; omega
  generalize hvsd : as.map I.V = vs at hvs hsrc
  have hvl : vs.length = as.length := by rw [← hvsd, List.length_map]
  generalize hrest : (I.V hd :: mo :: [md, b, z, I.V v]) = R
  refine wp_seqI (fun ys s2 => ∃ (t : W), ys = nw 0 :: t :: (y2 <<< (2 : Nat)) :: nw as.length :: R ∧ t.toNat = b.toNat + 4 * as.length ∧ s2.clock ≤ s.clock ∧ Stk C s2.mem t vs ∧
      MStep LS T Sx nn v0 b ty s.mem s.ffi I fs ty b s2 I fs)
    (wp_while (fun ys s2 => ∃ (k : Nat) (t : W), k ≤ vs.length ∧ ys = nw k :: t :: (y2 <<< (2 : Nat)) :: nw as.length :: R ∧ t.toNat = b.toNat + 4 * (vs.length - k) ∧ s2.clock ≤ s.clock ∧ Stk C s2.mem t (vs.drop k) ∧
      (∀ c, ¬ AreaT c → s2.mem c = s.mem c) ∧ s2.ffi = s.ffi ∧ MStep LS T Sx nn v0 b ty s.mem s.ffi I fs ty b s2 I fs) ?_
      ⟨vs.length, b, Nat.le_refl _, by rw [hvl], by omega, Nat.le_refl _, by rw [List.drop_length]; exact hS0, fun _ _ => rfl, rfl, h.refl _⟩) ?_
  · rintro ys s2 ⟨k, t, hk, rfl, htn, hc, hS2, hu, hf2, hm⟩
    refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
    · have k0 : k = 0 := by have := congrArg BitVec.toNat q; rw [nw_toNat (by omega)] at this; exact this
      subst k0
      exact ⟨t, rfl, by omega, hc, hS2, hm⟩
    · have k0 : k ≠ 0 := fun c => q (by rw [c]; rfl)
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have ek : (nw (k + 1) - 1 : W) = nw k := by
        have : nw (k + 1) = nw k + 1 := BitVec.ofNat_add _ _
        rw [this, BitVec.add_sub_cancel]
      have hj1 : vs[k]? = some vs[k] := List.getElem?_eq_getElem (by omega)
      refine wp_ev (a := vs[k]) (by
        show ld32 C s2.mem (y2 <<< (2 : Nat) + (nw (k + 1) - 1) <<< (2 : Nat)) = _
        rw [ek]; exact hsrc _ (fun c c1 _ => hu c c1) k _ hj1) ?_
      have hv32 : (vs[k]).toNat < 2 ^ 32 := hvs _ (List.getElem_mem _)
      obtain ⟨m', g1, g2, g3, g4, g5⟩ := hm.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := t) H.env (by have := ht.al; omega) (by omega) (by omega) (by omega) vs[k]
      rw [lo32_small hv32] at g2
      have e5 : (t + 4).toNat = t.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
      refine wp_upd (by exact g1) (wp_pure ⟨k, t + 4, by omega, ?_, by rw [e5]; omega, Nat.le_trans (Nat.sub_le _ _) hc, ?_, fun c c1 => (g4 c c1).trans (hu c c1), hf2, hm.trans (g5 { s2.dec with mem := m' } rfl rfl) (Nat.le_refl _)⟩)
      · show (nw (k + 1) - 1) :: (t + 4) :: _ = _; rw [ek]
      · rw [show vs.drop k = vs[k] :: vs.drop (k + 1) by rw [List.drop_eq_getElem_cons (by omega)]]
        exact hS2.push (by have := ht.al; omega) (fun c c1 c2 c3 => g3 c c2 (ne_of_toNat (by omega))) g2 e5
  rintro ys s2 ⟨t, rfl, htn, hc, hS2, hm⟩
  subst hrest
  have ht' : TopOK t := ⟨by omega, by omega, by have := ht.al; omega⟩
  refine wp_st64 hm.pre.pre.ss.2 ?_
  obtain ⟨hs, k3⟩ := hm.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := ⟨upd1 s2.mem GSS t, s2.clock, s2.ffi⟩) H.env ht' rfl rfl
  have hS3 : Stk C (upd1 s2.mem GSS t) t vs := ⟨hS2.len, fun j w q => by
    have hj := (List.getElem?_eq_some_iff.mp q).1
    have hl := hS2.len
    have e := stA_toNat (sp := t) (j := j) (by omega)
    exact (k3 _ (by have := ht'.al; omega) (by omega)).trans (hS2.rd j w q)⟩
  have hR3 : RefsM ty.pool.ms.at_ I fs vs (as.map (absV fs)) := by
    subst hvsd
    refine ⟨by rw [List.length_map, List.length_map], fun j w V q q' => ?_⟩
    rw [List.getElem?_map] at q q'
    cases ha : as[j]? with
    | none => rw [ha] at q; exact nomatch q
    | some a =>
      rw [ha] at q q'
      obtain rfl := Option.some.inj q
      obtain rfl := Option.some.inj q'
      exact .val (hrng.2 a (List.mem_of_getElem? ha)) rfl
  refine wp_pure ⟨hd, vs, as.map (absV fs), t, by rw [hvl]; rfl, Nat.le_trans hc hN, hm.trans hs (Nat.le_refl _), hhd, hr2, hS3, by rw [hvl]; exact htn, hR3, ?_⟩
  rw [hwf.absV_eq hr0]
  show FEqv fs (.app (absV fs hd) (as.map (absV fs))) _
  rw [hwf.absV_eq hr2]; exact .refl _ _

set_option maxHeartbeats 1000000 in
/-- **The body under the instance.** -/
theorem stInst_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre LS T nn ty b s I fs) (hN : s.clock ≤ N) {c ls : Nat} (hc : c < 2 ^ 27) (hkc : (fs.ct c).kind = 2) (hls : ls < fs.atoms.nls) (hls' : ls < 2 ^ 32)
    (hlen : (fs.ct c).nlps = (fs.atoms.lvls ls).length) {c0 : W} {tl : List W} (Ds : List Val) :
    wp (stInst C tl c0 (nw ls) (nw (Lp c))) (fun r s' => ∃ x e ty' fs', r = .norm (x :: e :: c0 :: tl) ∧ s'.clock ≤ N ∧ MStep LS T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs' ∧
      ∃ Hd, HeadM ty'.pool.ms.at_ I fs' 0 (I.N (fs'.ct c).val) e Hd ∧ Fact fs' (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds) (.app Hd Ds)) X s := by
  have hP := h.pre
  have hwf := hP.wf
  obtain ⟨w, w1, q⟩ := H.ct ty _ _ _ _ hP.tab c hc
  have hval := q.val hkc
  rw [← hP.nsz.1] at hval
  have hdef : ∀ env, EnvAt env fs → MRed env (rowsA fs) (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds) (.app (clo (absN fs.atoms fs.nodes (fs.ct c).val) (NM.Inst.mk' (fs.ct c).lps (fs.atoms.lvls ls)) []) Ds) := fun env henv => by
    obtain ⟨cv, value, hint, d1, d2, d3, d4⟩ := defn_at henv hkc hval.2 hwf
    rw [d2, d4]
    exact NM.step_delta d1 (by rw [← d3]; exact hlen.symm) _
  dsimp only [stInst]
  refine wp_ite (fun q2 => wp_pure ?_) fun q2 => ?_
  · obtain rfl : ls = 0 := nw_inj (by omega) (by decide) q2
    refine ⟨_, _, ty, fs, rfl, hN, h.refl b, _, .node ⟨_, 0, [], hval.2, rfl, .nil rfl, rfl⟩, fun env henv => ?_⟩
    have := hdef env henv
    have e0 : (fs.ct c).lps = [] := by
      obtain ⟨cv, value, hint, d1, d2, d3, d4⟩ := defn_at henv hkc hval.2 hwf
      rw [d2]; refine List.eq_nil_of_length_eq_zero ?_
      rw [← d3, hlen, hwf.atoms.lvls0]; rfl
    rw [e0] at this
    rw [hwf.atoms.inst0]; exact this
  have hIP : InstP C s.mem fs.atoms (Lp c) (fs.ct c).lps ls := ⟨hP.rep.2.1 _ _ q.lps.2, hls⟩
  refine wp_seqS (wp_callC hN (fun _ => inst_fr H.env hP.dec hls hIP) ?_)
  rintro x s4 hc4 ⟨i, fs4, ty4, ⟨g1, rfl, hi32, hin, g2, g3, -⟩⟩
  have hm4 : MStep LS T Sx nn v0 b ty s.mem s.ffi I fs ty4 b s4 I fs4 := .eng h g1 (.move g3)
  have hdef4 : Fact fs4 (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds) (.app (clo (absN fs4.atoms fs4.nodes (fs.ct c).val) (fs4.atoms.inst i) []) Ds) := by
    rw [g2, hm4.later.absN hwf hval.2]; exact hm4.fact hwf hdef
  have hP4 := hm4.pre.pre
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hm4.pre.open H.ma
  refine wp_pure (wp_seqS (wp_callC hc4 (fun _ => m_new_wp (s := s4.dec) hP4.evc.hX hmp hW.hi (a := 16) (by decide)) ?_))
  rintro cc s5 hc5 ⟨z, hz, rfl, hz2, hm1, hf1⟩
  obtain rfl : z = 2 := hz
  have hj : mp < 2 ^ 29 := by omega
  refine wp_pure ?_
  show wp (PM.upd _ _) _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [madr hj, MA4 hj, MA8 hj]
  obtain ⟨m1, b1, b2, b3, b4⟩ := st32_obj (m := s5.mem) H.dom hj (show 0 < 2 * 2 by decide) (by omega) (nw i)
  obtain ⟨m2, c1, c2, c3, c4⟩ := st32_obj (m := m1) H.dom hj (show 1 < 2 * 2 by decide) (by omega) 0
  obtain ⟨m3, d1, d2, d3, d4⟩ := st32_obj (m := m2) H.dom hj (show 2 < 2 * 2 by decide) (by omega) 0
  rw [lo32_small (by rw [nw_toNat hi32]; exact hi32)] at b2
  have hst := hm4.pre.alloc2 (Sx := Sx) (v0 := v0) (s6 := s5) (m4 := m3) (k := s5.clock) (e := ⟨.chunk i [], 2⟩) H hle hW hz2 hm1 hf1 (fun q hq => by rw [d4 q hq, c4 q hq, b4 q hq]) rfl
    ⟨[], 0, 0, [], [], (d3 0 (by decide) (by decide)).trans ((c3 0 (by decide) (by decide)).trans b2), (d3 1 (by decide) (by decide)).trans c2, d2, fun j w q => by simp at q, hin, hi32, by decide, ⟨rfl, fun j w V q => by simp at q⟩, .nil rfl, rfl, .inl rfl⟩
  refine wp_upd (by exact b1) (wp_upd (by exact c1) (wp_upd (by exact d1) (wp_pure ?_)))
  refine ⟨_, _, _, fs4, rfl, hc5, hm4.trans hst (Nat.le_refl _), _, .node ⟨(fs.ct c).val, i, [], by rw [hm4.nodes]; exact hval.2, by rw [hm4.le.ct], .chunk hj rfl hin (MSt.set_self _ _ _), rfl⟩, hdef4⟩

set_option maxHeartbeats 2000000 in
/-- **`m_step`**, given the engine. -/
theorem stAt_of (H : McE C X hctx hD hX slot S Lp Rl T nn) (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (wh : WhAt LS T Sx nn N) (wf : WfAt (X := X) LS T Sx nn N) (wg : WgAt (X := X) LS T Sx nn N) :
    StAt LS T Sx nn N := by
  intro ty b s I fs v hl hp hv hu
  have hN : s.clock ≤ N := Nat.le_of_lt hl
  have M := mk_all H N wf wg
  have hwf := hp.wf
  have hyes := unfRow_of_head hu
  have gD : MDc.toNat = 68719479312 := rfl
  have gO : (68719479400 : W).toNat = 68719479400 := rfl
  have dD : C.dom MDc = true := H.dom _ (by omega) (by omega) (by omega)
  have dO : C.dom 68719479400 = true := H.dom _ (by omega) (by omega) (by omega)
  have own : MaOwn MDc := .inr (.inl (by omega))
  have ownO : MaOwn (68719479400 : W) := .inr (.inr (by omega))
  unfold Nm.l_m_step
  show wp (Nm.s_m_step C _).1 _ _ _
  dsimp only [Nm.s_m_step]
  refine wp_ev (a := optW I.V (NM.assoc v fs.c.t.red)) (by rw [← hp.cols.red v hv]; exact hp.colRd hv 4) ?_
  cases hred : NM.assoc v fs.c.t.red with
  | some r =>
    have hrv := (hp.cols.rred _ (assoc_in hred)).2
    exact wp_ite (fun q => absurd q (hp.V_ne hrv)) fun _ => wp_pure ⟨r, fs, I, ty, ⟨runs_step_hit hSu hyes hred, hrv, rfl⟩, EStep.refl hp⟩
  | none =>
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  refine wp_ev (a := b) (by exact hp.ss.1) (wp_ev (a := s.mem MDc) (by show ld64 C s.mem MDc = _; unfold ld64; exact ite_eq_left dD) (wp_retS (wp_seqS
    ((startT_wp (vs := [s.mem MDc, b, optW I.V none, I.V v]) H hp hN).imp ?_ fun _ _ _ q => q))))
  rintro _ s1 ⟨rfl, a1, a2, a3, a4, a5, a6, σm0, a7, a8⟩
  refine wp_upd (m := upd1 s1.mem MDc 1) (by unfold st64; exact ite_eq_left dD) ?_
  show wp _ _ X (virt s1)
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := a8.open H.ma
  have hP := a8.pre
  -- the depth of the value
  obtain ⟨n1, n2⟩ := hP.v28 hv
  obtain ⟨o, o1⟩ : ∃ o, ld32 C (virt s1).mem (I.V v <<< (5 : Nat) + 12) = some o := by
    have eo : (I.V v <<< (5 : Nat) + 12).toNat = (I.V v).toNat * 32 + 12 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (12 : W).toNat = 12 from rfl]; omega
    have g8 := Memo.align8_toNat (I.V v <<< (5 : Nat) + 12)
    rw [ld32_eq C _ (by omega), ite_eq_left (H.dom _ (by omega) (by omega) (by omega))]; exact ⟨_, rfl⟩
  -- a word that only the machine reads
  have putO : ∀ {ty1 : Gh} {b1 : W} {t : St σ} {I1 : IdMap} {fs1 : State} (o : W), MPre LS T nn ty1 b1 t I1 fs1 → ∃ ty2, MStep LS T Sx nn v b1 ty1 t.mem t.ffi I1 fs1 ty2 b1 ⟨upd1 t.mem 68719479400 o, t.clock, t.ffi⟩ I1 fs1 := fun {ty1 b1 t I1 fs1} o h => by
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
    have hW1 : MW C σm mp ep sh (upd1 t.mem 68719479400 o) I1 fs1 := hW.frame h.pre.wf fun q hq => upd1_ne _ _ fun c => by
      have hhi := hW.hi
      unfold MUse at hq
      rw [c, gO] at hq
      rcases hq with q | q | q | q | q | q | q
      · omega
      · omega
      · omega
      all_goals exact absurd q (by decide)
    exact ⟨_, h.own (Sx := Sx) (v0 := v) (s' := ⟨upd1 t.mem 68719479400 o, t.clock, t.ffi⟩) H.env H.ma (.refl _) (fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; exact ownO)) hW1
      (by rw [← hmp]; unfold ld64; dsimp only; rw [upd1_ne _ _ (ne_of_toNat (by rw [gO]; decide))]) hle⟩
  refine wp_ev (a := (virt s1).mem 68719479400) (by unfold ld64; exact ite_eq_left dO) (wp_ev (a := o) (by exact o1) (wp_upd (m := upd1 (virt s1).mem 68719479400 o) (by unfold st64; exact ite_eq_left dO) ?_))
  obtain ⟨ty1, hm1⟩ := putO o a8
  generalize hs2 : (⟨upd1 (virt s1).mem 68719479400 o, (virt s1).clock, (virt s1).ffi⟩ : St σ) = s2 at hm1
  have hc2 : s2.clock ≤ N := by rw [← hs2]; exact a2
  obtain ⟨r0, hr0⟩ : ∃ r0, fs.vals[v]? = some r0 := ⟨_, Array.getElem?_eq_getElem hv.2⟩
  obtain ⟨t1, -⟩ := hm1.pre.pre.vtag hv.1 hr0
  obtain ⟨c, ls, hh, hkc, hlen⟩ : ∃ c ls, rowD fs (NM.L2.headArgs2 fs v).1 = .const c ls ∧ (fs.ct c).kind = 2 ∧ (fs.ct c).nlps = (fs.atoms.lvls ls).length := by
    unfold NM.L2.unfHead2 at hu
    cases hr : rowD fs (NM.L2.headArgs2 fs v).1 with
    | const c ls =>
      rw [hr] at hu
      by_cases q : (fs.ct c).kind = 2 ∧ (fs.ct c).nlps = (fs.atoms.lvls ls).length
      · exact ⟨c, ls, rfl, q⟩
      · exact absurd (ite_eq_right q) hu
    | _ => rw [hr] at hu; exact absurd rfl hu
  refine wp_ev (a := tagW r0) (by exact t1) (wp_popS (wp_seqS ((stHd_wp (N := N) (Sx := Sx) (v0 := v) H hm1.pre hc2 hv hr0 hh).imp ?_ fun _ _ _ q => q)))
  rintro _ s3 ⟨hd, ws, Ds, t, rfl, hc3, hm3, hhd, hr2, hS3, htb, hR3, hF3⟩
  have hP3 := hm3.pre.pre
  obtain ⟨u1, u2⟩ := hP3.vtag hhd.1 hr2
  have hls : ls < fs.atoms.nls := hwf.rows hd _ hr2
  obtain ⟨r1, r2, -⟩ := hP3.vrow hhd.1 hr2 rfl
  obtain ⟨w, w1, q⟩ := H.ct ty1 _ _ _ _ hP3.tab c u2.1
  refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw ls) (by exact r2) (wp_ev (a := w) (by exact w1) (wp_ev (by exact q.lps.1) (wp_popS (wp_seqS
    ((stInst_wp (N := N) (Sx := Sx) (v0 := v) H hm3.pre hc3 u2.1 hkc hls u2.2 hlen Ds).imp ?_ fun _ _ _ q => q))))))
  rintro _ s4 ⟨x, e, ty4, fs4, rfl, hc4, hm4, Hd, hH, hF4⟩
  obtain ⟨w', w1', q'⟩ := H.ct ty4 _ _ _ _ hm4.pre.pre.tab c u2.1
  have ect : fs4.ct = fs.ct := hm4.le.ct
  refine wp_ev (a := w') (by exact w1') (wp_ev (by exact (q'.val (by rw [ect]; exact hkc)).1) ?_)
  have hal := hp.top.al
  have hS4 : Stk C s4.mem t ws := hS3.keep hm3.pre.pre.top.al hm4.keep (Nat.le_refl _)
  have hl31 : ws.length < 2 ^ 31 := by
    have := hm3.pre.pre.top.hi; have e : SSE = 148176367616 := rfl; have := hS3.len; have e2 : SSBn = 143881404416 := rfl; omega
  have hF : Fact fs4 (absV fs v) (.app Hd Ds) := (hF3.fact.later hm4.later hwf).trans hF4
  have hrea : Rea v fs4 (.app Hd Ds) := ((Rea.start v fs).later hv hm4.later hwf).fact hF
  refine wp_callC hc4 (fun hc => by
    rw [Fd_msrun hctx]
    exact srun_wp (N := N) (Sx := Sx) (v0 := v) (s := s4.dec) (hk := 0) (w := nw ws.length <<< (4 : Nat)) (base := b) H wg M (Nat.le_of_lt hc) hm4.pre.dec (hm4.vok hv) (by
      have := hkn_nat (h := 0) (k := ws.length) (by decide) hl31
      have z : nw 0 ||| nw ws.length <<< (4 : Nat) = nw ws.length <<< (4 : Nat) := BitVec.zero_or
      rw [z] at this; exact this) hH hS4 htb hp.top (hm4.refs hwf hR3) hrea) ?_
  rintro k s5 hc5 ⟨ty5, I5, fs5, hm5, R, hR5, hF5⟩
  have hb4 : b.toNat ≤ t.toNat := by omega
  have hm05 := ((hm1.trans hm3 (Nat.le_refl _)).trans hm4 hb4).trans hm5 (Nat.le_refl _)
  refine wp_upd (m := upd1 s5.mem 68719479400 ((virt s1).mem 68719479400)) (by unfold st64; exact ite_eq_left dO) ?_
  obtain ⟨ty6, hm6⟩ := putO ((virt s1).mem 68719479400) hm5.pre
  generalize hs6 : (⟨upd1 s5.mem 68719479400 ((virt s1).mem 68719479400), s5.clock, s5.ffi⟩ : St σ) = s6 at hm6
  have hc6 : s6.clock ≤ N := by rw [← hs6]; exact hc5
  have hm06 := hm05.trans hm6 (Nat.le_refl _)
  have hF06 : Fact fs5 (absV fs v) R := (hF.later hm5.later hm4.pre.pre.wf).trans hF5
  have hrea6 : Rea v fs5 R := ((Rea.start v fs).later hv hm06.later hwf).fact hF06
  refine wp_popS (wp_seqS (wp_callC hc6 (fun hc => by
    rw [Fd_mrb hctx]
    exact M.rb v ty6 b s6.dec I5 fs5 k R ⟨hc, hm6.pre.dec, hm06.vok hv⟩ (hm6.ref hm5.pre.pre.wf hR5) hrea6) ?_))
  rintro x7 s7 hc7 ⟨ty7, I7, fs7, hm7, u, hu7, rfl, hu2⟩
  have m7 := hm7.pre.mem1 H
  refine wp_pure (wp_upd (m := upd1 s7.mem MDc (s.mem MDc)) (by unfold st64; exact ite_eq_left dD) ?_)
  show wp _ _ X (⟨upd1 s7.mem MDc (s.mem MDc), s7.clock, s7.ffi⟩ : St σ)
  generalize hs8 : (⟨upd1 s7.mem MDc (s.mem MDc), s7.clock, s7.ffi⟩ : St σ) = s8
  have e1 : (virt s8).mem = s7.mem := by
    rw [← hs8]; unfold virt; funext q
    by_cases e : q = MDc
    · subst e; dsimp only; rw [upd1_self, m7]
    · dsimp only; rw [upd1_ne _ _ e, upd1_ne _ _ e]
  have e2 : s8.ffi = s7.ffi := by rw [← hs8]
  have e3 : s8.clock ≤ N := by rw [← hs8]; exact hc7
  have e4 : s8.mem MDc = s.mem MDc := by rw [← hs8]; exact (upd1_self s7.mem MDc (s.mem MDc))
  have e5 : ∀ q, ¬ MaOwn q → s8.mem q = s7.mem q := fun q hq => by rw [← hs8]; exact upd1_ne _ _ fun c => hq (by rw [c]; exact own)
  have h8 := (hm7.pre.same (Sx := Sx) (v0 := v) (s' := virt s8) b e1 e2).pre
  have hm := hm06.trans hm7 (Nat.le_refl _)
  have hA : EPre LS T nn (ty7.mpin ty.pool.ms) b s8 I7 fs7 := h8.act H (a7.trans hm.pm) (e4.trans a5) a6
  have hbb : b.toNat ≤ 148176371712 := by have := hp.top.hi; have e : SSE = 148176367616 := rfl; omega
  have est : EStep LS T nn ty b s.mem s.ffi I fs (ty7.mpin ty.pool.ms) s8 I7 fs7 :=
    ⟨by rw [e2, ← a3]; exact hm.sf, hm.ext, hm.nodes, hm.grow, hm.le, ⟨hm.sp, by show (⟨ty7.pool.w, ty.pool.ms⟩ : Pinned) = ty.pool; rw [hm.pw]; rfl⟩, hA,
      ((Keep.own hbb (fun q hq => (upd1_ne _ _ fun c => hq (by rw [c]; exact own)).trans (a4 q hq))).trans hm.keep (Nat.le_refl _)).trans (Keep.own hbb e5) (Nat.le_refl _)⟩
  have hF7 : Fact fs7 (absV fs7 v) (absV fs7 u) := by
    rw [hm.later.absV hwf hv.2]; exact (hm7.fact hm6.pre.pre.wf hF06).trans hu2.fact
  have hdone : NM.L2.DoneU v u (absV fs7 u) fs7 := ⟨⟨hu7, rfl⟩, fun env hc hi => (hF7 env (.of hi.wf hc)).mono fun _ _ => rowsA_rows2⟩
  refine wp_seqS (wp_callC (N := N) (s := s8) e3 (fun hc => by
    rw [Fd_whnf_core hctx]
    exact wh _ b s8.dec I7 fs7 u hc hA.dec hu7) ?_)
  rintro x9 s9 hc9 ⟨r, fs9, I9, ty9, ⟨g1, g2, rfl⟩, g3⟩
  have g3 : EStep LS T nn (ty7.mpin ty.pool.ms) b s8.mem s8.ffi I7 fs7 ty9 s9 I9 fs9 := g3
  have est9 := est.trans g3
  have hv9 : VOK fs9 v := ⟨hv.1, Nat.lt_of_lt_of_le hv.2 est9.grow.vals⟩
  obtain ⟨m', p1, p2⟩ := g3.pre.putRed H.env hv9 g2
  rw [est9.ext.V v hv.2] at p1
  exact wp_pure (wp_upd (m := m') (by exact p1) (wp_pure ⟨r, _, I9, _, ⟨runs_step_new hSu hyes hred (runs_machU_some hm.mr hdone) g1, g2, rfl⟩, est9.trans p2⟩))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.stAt_of
