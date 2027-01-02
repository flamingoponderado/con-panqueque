import ConPanqueque.Lift.Checker.McStart

/-!
# Lift/Checker/McWref: the weak head normal form of a value, as a reference

**`wrRun_wp`**: the value's head and arguments are given to the machine.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

cut_def wrRest := Nm.s_m_wref at k k m k
cut_def wrRun := wrRest at k a k k b k k k k k m m
cut_def wrTail := wrRest at k a k k b k k k k k m k
cut_def wrMark := wrTail at k k k k k m

/-- The start of `m_wref` and of `m_step`; `vs` are the variables. -/
noncomputable def startT (C : Ctx) (vs : List W) (md : W) : PM σ SR :=
  if md = 0 then
    PM.ev (fun s => ld64 C s.mem 68719479296) fun y => PM.ev (fun s => ld64 C s.mem 68719479304) fun z =>
      if ((if 67108864 < y then (1 : W) else 0) ||| if z = 0 then (1 : W) else 0) = 0 then PM.pure (.norm vs) else (Nm.l_m_start C).call (fun _ => PM.pure (.norm vs)) PM.throw
  else PM.pure (.norm vs)

theorem Fd_mwhp {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 119, 104, 112]) [a, b] = Nm.l_m_whp C a b := by unfold Fd; rw [Nm.F_m_whp h]; rfl

/-! ### The machine switched off -/

/-- The state with the machine switched on. -/
def virt (s : St σ) : St σ := ⟨upd1 s.mem MDc 1, s.clock, s.ffi⟩

theorem virt_self {s : St σ} (h : s.mem MDc = 1) : virt s = s := by
  have : upd1 s.mem MDc 1 = s.mem := funext fun q => by
    by_cases e : q = MDc
    · rw [e, upd1_self, h]
    · exact upd1_ne _ _ e
  unfold virt; rw [this]

section
variable {C : Ctx} {m m' : W → W} {I : IdMap} {s : State} {σm : MSt} {mp : Nat} {ep : W}

/-- The word that says whether the machine runs is not one of the tables'. -/
theorem swapMD (hwf : s.WF) (hm : ∀ q, q ≠ MDc → m' q = m q) (hhi : mp ≤ 520093760) (h1 : MFix C m I s) (h2 : MOld C m ep) (h3 : MObjs C m I s σm mp) (h4 : MDyn C m I s σm ep) :
    MFix C m' I s ∧ MOld C m' ep ∧ MObjs C m' I s σm mp ∧ MDyn C m' I s σm ep := by
  have gD : MDc.toNat = 68719479312 := rfl
  have gT : MTNc.toNat = 68719479416 := rfl
  have r : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q fun e => by rw [e] at a; omega
  refine ⟨h1.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega)) (by unfold ld64; rw [hm _ (ne_of_toNat (by omega))])
      (fun j hj => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨fun k hk => by rw [show ld64 C m' (nbA k) = _ from mr64 r (by omega) (by omega) (by omega)]; exact h2.nb k hk,
      fun k hk => by rw [show ld64 C m' (mtA k) = _ from mr64 r (by omega) (by omega) (by omega)]; exact h2.mt k hk,
      fun k hk => by rw [show ld64 C m' (vcA (2 * k)) = _ from mr64 r (by omega) (by omega) (by omega)]; exact h2.vc k hk⟩,
    h3.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega),
    h4.mono (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf (fun j hj => mr64 r (by omega) (by omega) (by omega)) (fun j hj => mr64 r (by omega) (by omega) (by omega)) fun j hj => mr64 r (by omega) (by omega) (by omega)⟩

/-- **The invariant with the machine switched off**, from the one of the running machine. -/
theorem MW.act {sh : W} (h : MW C σm mp ep sh (upd1 m MDc 1) I s) (hwf : s.WF) (hp : ld64 C (upd1 m MDc 1) MPc = some (nw mp)) {ms : MStore} (hle : ms.at_.Le σm)
    (e : m MDc = if ms.md then 1 else 0) (hn : ms.md = false → ∀ i, ms.at_ i = none) : MInv C ms m I s := by
  have gP : MPc.toNat = 68719479296 := rfl
  have gE : MEPc.toNat = 68719479304 := rfl
  have gD : MDc.toNat = 68719479312 := rfl
  have gS : MSHc.toNat = 68719479408 := rfl
  have hm : ∀ q, q ≠ MDc → m q = upd1 m MDc 1 q := fun q hq => (upd1_ne _ _ hq).symm
  obtain ⟨a1, a2, a3, a4⟩ := swapMD hwf hm h.hi h.fix h.old h.obj h.dyn
  have c : ∀ {q x : W}, q ≠ MDc → ld64 C (upd1 m MDc 1) q = some x → ld64 C m q = some x := fun {q x} hq h => by rw [← h]; unfold ld64; rw [hm q hq]
  have hd : ld64 C m MDc = some (m MDc) := by
    have := h.mdc
    unfold ld64 at this ⊢
    by_cases d : C.dom MDc = true
    · rw [ite_eq_left d]
    · rw [ite_eq_right d] at this; exact absurd this.symm (Option.some_ne_none _)
  have en : (nw mp).toNat = mp := nw_toNat (by have := h.hi; omega)
  exact ⟨a1, σm, nw mp, ep, sh, _, hle, c (ne_of_toNat (by omega)) hp, c (ne_of_toNat (by omega)) h.epc, c (ne_of_toNat (by omega)) h.shc, hd, e, hn, h.ep1, h.ep2, fun _ => h.shv, a2,
    fun _ => ⟨h.ep0, by rw [en]; exact h.hi⟩, .inl (by rw [en]; exact h.hi), fun _ _ => by rw [en]; exact ⟨h.lo, a3, a4⟩⟩
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat}
  {ty : Gh} {b base : W} {s : St σ} {I : IdMap} {fs : State}

/-- A λ or a thunk as a head. -/
theorem node_entry (hP : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {v n f : Nat} (hv : VOK fs v) (hr : fs.vals[v]? = some (.lam n f) ∨ fs.vals[v]? = some (.thunk n f)) :
    ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N n) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f) ∧ ∃ V, HeadM σm I fs 0 (I.N n) (I.F f) V ∧ FEqv fs (absV fs v) V := by
  rcases hr with hr | hr
  · obtain ⟨r1, r2, -⟩ := hP.vrow hv.1 hr rfl
    obtain ⟨⟨e', tt, bb, q1, q2⟩, fr, q3, -⟩ := hP.wf.rows v _ hr
    have hN : absN fs.atoms fs.nodes n = .lam (absN fs.atoms fs.nodes tt) (absN fs.atoms fs.nodes bb) := by
      rw [NM.L2.absN_eq (hP.wf.nodes.kids n e' q1) q1, q2]; rfl
    refine ⟨r1, r2, _, .node ⟨n, _, _, (Array.getElem?_eq_some_iff.mp q1).1, rfl, .frame q3 rfl, rfl⟩, fun env _ => ?_⟩
    have : absV fs v = .lam (absN fs.atoms fs.nodes tt) (absN fs.atoms fs.nodes bb) (fs.atoms.inst fr.inst) (absF fs f).slots := by
      rw [hP.wf.absV_eq hr]; simp only [NM.L2.absRow, hN, NM.L2.absEnv_of q3, NM.L2.absF_of q3]
    rw [this, hN]; exact lam_clo _ _ _ _
  · obtain ⟨r1, r2, -⟩ := hP.vrow hv.1 hr rfl
    obtain ⟨-, hrng⟩ := hP.vtag hv.1 hr
    have hfl : f < fs.frames.size := hrng.2
    have q3 : fs.frames[f]? = some (fs.frames[f]'hfl) := Array.getElem?_eq_getElem hfl
    generalize fs.frames[f]'hfl = fr at q3
    refine ⟨r1, r2, _, .node ⟨n, _, _, hP.nsz.1.symm ▸ hrng.1, rfl, .frame q3 rfl, rfl⟩, fun env _ => ?_⟩
    have : absV fs v = .thunk (absN fs.atoms fs.nodes n) (fs.atoms.inst fr.inst) (absF fs f).slots := by
      rw [hP.wf.absV_eq hr]; simp only [NM.L2.absRow, NM.L2.absEnv_of q3, NM.L2.absF_of q3]
    rw [this]; exact NM.thunk_clo _ _ _

/-- The row's head forms by the tag. -/
theorem tag_form {fs : State} {nv nf : Nat} {r : VRec} (hr : Rng nv nf nn r) {j : W} (hj : 5 < j.toNat) (h : tagW r = j) : ∀ k x, r ≠ .lit k x := fun k x c => by
  subst c
  have h1 := hr.2.1
  have e := congrArg BitVec.toNat h
  rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega)] at e; omega

set_option maxHeartbeats 1000000 in
/-- **The value's head and arguments are given to the machine.** -/
theorem wrRun_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    (hv0 : VOK fs v0) (hN : s.clock ≤ N) {v : Nat} {r : VRec} (hv : VOK fs v) (hr : fs.vals[v]? = some r) (hf : FitsV fs r) (hrea : Rea v0 fs (absV fs v)) {md y mo : W} {Q : SR → St σ → Prop}
    (hQ : ∀ k s', s'.clock ≤ N → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR (absV fs v)) k s' →
      Q (.norm (k :: tagW r :: mo :: (271925116928 + (I.V v * 11400714819323198485) >>> BitVec.toNat y <<< (4 : Nat)) :: [md, b, I.V v])) s') :
    wp (wrRun C [md, b, I.V v] y mo (tagW r)) Q X s := by
  have hP := h.pre
  have hwf := hP.wf
  have ht := hP.top
  have hhi := ht.hi
  have hlo := ht.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  obtain ⟨-, hrng⟩ := hP.vtag hv.1 hr
  have hS0 : Stk C s.mem b [] := .nil hlo
  have hR0 : RefsM ty.pool.ms.at_ I fs [] [] := ⟨rfl, fun j w V q => by simp at q⟩
  have rea0 : ∀ {V : Val}, FEqv fs (absV fs v) V → Rea v0 fs (.app V []) ∧ Fact fs (absV fs v) (.app V []) := fun {V} hE => by
    have q : Fact fs (absV fs v) (.app V []) := hE.fact.trans fun env _ => (NM.eqv_nil_app _).red
    exact ⟨hrea.fact q, q⟩
  have out : ∀ {V : Val} {k : W} {s' : St σ}, Fact fs (absV fs v) V → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR V) k s' → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR (absV fs v)) k s' := fun {V k s'} hF hw =>
    hw.imp fun ty2 I2 fs2 hm ⟨R, q1, q2⟩ => ⟨R, q1, (hm.fact hwf hF).trans q2⟩
  have ini : ∀ {ty1 : Gh} {b1 : W} {s1 : St σ}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b1 s1 I fs → s1.dec.clock < N → MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty1 b1 s1.dec I fs := fun hm hc => ⟨hc, hm.pre.dec, hv0⟩
  dsimp only [wrRun]
  cases r with
  | none => exact hf.elim
  | sort _ => exact hf.elim
  | lit _ _ => exact hf.elim
  | var _ _ => exact hf.elim
  | lam _ _ => exact hf.elim
  | pi _ _ => exact hf.elim
  | thunk n f =>
    obtain ⟨r1, r2, V, g1, g2⟩ := node_entry hP (σm := ty.pool.ms.at_) hv (.inr hr)
    refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_ev (a := I.N n) (by exact r1) (wp_ev (a := I.F f) (by exact r2) (wp_callC hN (fun hc => by
      rw [Fd_mrun hctx]
      exact M.run v0 ty b b s.dec I fs 0 0 (I.N n) (I.F f) [] V [] (ini (h.refl b) hc) rfl g1 hS0 rfl ht hR0 (rea0 g2).1) ?_))
    exact fun k s2 hc2 hw => wp_pure (hQ k s2 hc2 (out (rea0 g2).2 hw))
  | const c ls =>
    obtain ⟨r1, r2, -⟩ := hP.vrow hv.1 hr rfl
    have hls : ls < fs.atoms.nls := hwf.rows v _ hr
    have ev : FEqv fs (absV fs v) (.const (fs.atoms.name c) (fs.atoms.lvls ls)) := by rw [hwf.absV_eq hr]; exact .refl _ _
    refine wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw ls) (by exact r2) (wp_callC hN (fun hc => by
      rw [Fd_mrun hctx]
      exact M.run v0 ty b b s.dec I fs 2 2 (nw c) (nw ls) [] _ [] (ini (h.refl b) hc) rfl (.const (.inl rfl) hrng.1 hls hrng.2) hS0 rfl ht hR0 (rea0 ev).1) ?_))
    exact fun k s2 hc2 hw => wp_pure (hQ k s2 hc2 (out (rea0 ev).2 hw))
  | proj sn j c =>
    refine wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_callC hN (fun hc => by
      rw [Fd_mwhp hctx]
      exact whp_wp H wg M (ini (h.refl b) hc) hr hv hS0 rfl ht hR0 (rea0 (.refl _ _)).1) ?_
    exact fun k s2 hc2 hw => wp_pure (hQ k s2 hc2 (out (rea0 (.refl _ _)).2 hw))
  | app hd as =>
    have hhd : VOK fs hd := hrng.1
    have ea : argsD fs v = as := by unfold argsD; rw [hr]
    obtain ⟨w, w', w0, w1, w2, z4, z5, z6⟩ := hP.args hv.1 hr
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
    refine wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => wp_ite (fun q => absurd q (by simp only [tagW]; decide)) fun _ => ?_
    refine wp_ev (a := I.V hd) (by exact hP.vhead hv.1 hr) (wp_ev (a := w') (by exact w1) (wp_ev (a := y2) (by exact y1) ?_))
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
    generalize hrest : (I.V hd :: 0 :: tagW (.app hd as) :: mo :: (271925116928 + (I.V v * 11400714819323198485) >>> BitVec.toNat y <<< (4 : Nat)) :: [md, b, I.V v]) = R
    refine wp_seqI (fun ys s2 => ∃ (t : W), ys = nw 0 :: t :: (y2 <<< (2 : Nat)) :: nw as.length :: R ∧ t.toNat = b.toNat + 4 * as.length ∧ s2.clock ≤ s.clock ∧ Stk C s2.mem t vs ∧
        MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty b s2 I fs)
      (wp_while (fun ys s2 => ∃ (k : Nat) (t : W), k ≤ vs.length ∧ ys = nw k :: t :: (y2 <<< (2 : Nat)) :: nw as.length :: R ∧ t.toNat = b.toNat + 4 * (vs.length - k) ∧ s2.clock ≤ s.clock ∧ Stk C s2.mem t (vs.drop k) ∧
        (∀ c, ¬ AreaT c → s2.mem c = s.mem c) ∧ s2.ffi = s.ffi ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty b s2 I fs) ?_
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
    have hm3 := hm.trans hs (Nat.le_refl _)
    have hc3 : s2.clock ≤ N := Nat.le_trans hc hN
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
    show wp _ _ X (⟨upd1 s2.mem GSS t, s2.clock, s2.ffi⟩ : St σ)
    generalize hs3 : (⟨upd1 s2.mem GSS t, s2.clock, s2.ffi⟩ : St σ) = s3 at hm3 ⊢
    have hS3 : Stk C s3.mem t vs := by rw [← hs3]; exact hS3
    have hc3 : s3.clock ≤ N := by rw [← hs3]; exact hc3
    have hP3 := hm3.pre.pre
    have ev : absV fs v = .app (absV fs hd) (as.map (absV fs)) := hwf.absV_eq hr
    have hbn : t.toNat = b.toNat + 4 * vs.length := by omega
    have fin : ∀ (k : W) (s' : St σ), s'.clock ≤ N → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s3 I fs b (RedR (.app (absV fs hd) (as.map (absV fs)))) k s' → MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR (absV fs v)) k s' := fun k s' _ hw => by
      rw [ev]; exact hw.after hm3 (Nat.le_refl _)
    rw [ev] at hrea
    have hr2 : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
    have eD2 := NM.L2.rowD_of hr2
    generalize fs.vals[hd]'hhd.2 = r2 at hr2 eD2
    unfold FitsV at hf
    dsimp only at hf
    rw [eD2] at hf
    obtain ⟨u1, u2⟩ := hP3.vtag hhd.1 hr2
    have hw4 : vs.length < 2 ^ 31 := by omega
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    generalize hG : wp _ _ _ _ = Goal
    -- a λ or a thunk
    have node : ∀ n f, (fs.vals[hd]? = some (.lam n f) ∨ fs.vals[hd]? = some (.thunk n f)) → tagW r2 ≠ 6 → tagW r2 ≠ 12 → Goal := fun n f hnf t6 t12 => by
      subst hG
      obtain ⟨r1, r2', V, g1, g2⟩ := node_entry hP3 (σm := ty.pool.ms.at_) hhd hnf
      refine wp_ev (a := tagW r2) (by exact u1) (wp_ite (fun q => absurd q t6) fun _ => wp_ev (a := tagW r2) (by exact u1) (wp_ite (fun q => absurd q t12) fun _ => ?_))
      have hF : Fact fs (.app (absV fs hd) (as.map (absV fs))) (.app V (as.map (absV fs))) := fun env henv => .head _ (g2.fact env henv)
      refine wp_ev (a := I.N n) (by exact r1) (wp_ev (a := I.F f) (by exact r2') (wp_callC hc3 (fun hc => by
        rw [Fd_mrun hctx]
        exact M.run v0 _ t b s3.dec I fs 0 (nw as.length <<< (4 : Nat)) (I.N n) (I.F f) vs V (as.map (absV fs)) (ini hm3 hc) (by
          have := hkn_nat (h := 0) (k := as.length) (by decide) hlen
          have z : nw 0 ||| nw as.length <<< (4 : Nat) = nw as.length <<< (4 : Nat) := BitVec.zero_or
          rw [z] at this; rw [this, hvl]) g1 hS3 hbn ht hR3 (hrea.fact hF)) ?_))
      exact fun k s4 hc4 hw => wp_pure (hQ k s4 hc4 (fin k s4 hc4 (hw.imp fun ty2 I2 fs2 hm ⟨R, q1, q2⟩ => ⟨R, q1, (hm.fact hwf hF).trans q2⟩)))
    cases r2 with
    | none => exact hf.elim
    | sort _ => exact hf.elim
    | lit _ _ => exact hf.elim
    | var _ _ => exact hf.elim
    | pi _ _ => exact hf.elim
    | app _ _ => exact hf.elim
    | thunk n f => exact node n f (.inr hr2) (by simp only [tagW]; decide) (by simp only [tagW]; decide)
    | lam n f => exact node n f (.inl hr2) (by simp only [tagW]; decide) (by simp only [tagW]; decide)
    | const c ls =>
      subst hG
      obtain ⟨r1, r2, -⟩ := hP3.vrow hhd.1 hr2 rfl
      have hls : ls < fs.atoms.nls := hwf.rows hd _ hr2
      have ec : absV fs hd = .const (fs.atoms.name c) (fs.atoms.lvls ls) := hwf.absV_eq hr2
      refine wp_ev (a := 6) (by exact u1) (wp_ite (fun _ => ?_) fun q => absurd rfl q)
      refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw ls) (by exact r2) (wp_callC hc3 (fun hc => by
        rw [Fd_mrun hctx]
        exact M.run v0 _ t b s3.dec I fs 2 (2 ||| nw as.length <<< (4 : Nat)) (nw c) (nw ls) vs _ (as.map (absV fs)) (ini hm3 hc) (by
          have := hkn_nat (h := 2) (k := as.length) (by decide) hlen
          rw [hvl]; exact this) (.const (.inl rfl) u2.1 hls u2.2) hS3 hbn ht hR3 (by rw [← ec]; exact hrea)) ?_))
      exact fun k s4 hc4 hw => wp_pure (hQ k s4 hc4 (fin k s4 hc4 (by rw [ec]; exact hw)))
    | proj sn j c =>
      subst hG
      refine wp_ev (a := 12) (by exact u1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_ev (a := 12) (by exact u1) (wp_ite (fun _ => ?_) fun q => absurd rfl q))
      refine wp_callC hc3 (fun hc => by
        rw [Fd_mwhp hctx]
        exact whp_wp H wg M (ini hm3 hc) hr2 hhd hS3 hbn ht hR3 hrea) ?_
      exact fun k s4 hc4 hw => wp_pure (hQ k s4 hc4 (fin k s4 hc4 hw))
/-- **The engine's view with the machine as it is.** -/
theorem MPre.act (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b (virt s) I fs) {ms : MStore} (hle : ms.at_.Le ty.pool.ms.at_)
    (e : s.mem MDc = if ms.md then 1 else 0) (hn : ms.md = false → ∀ i, ms.at_ i = none) : EPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ms) b s I fs := by
  obtain ⟨σm, mp, ep, sh, hl, hW, hp⟩ := h.open H.ma
  have gD : MDc.toNat = 68719479312 := rfl
  have own : MaOwn MDc := .inr (.inl (by omega))
  exact h.pre.mput H.env H.ma (s' := s) (.refl _) (fun q hq => (upd1_ne s.mem (1 : W) (show q ≠ MDc from fun c => hq (by rw [c]; exact own))).symm) (hW.act h.pre.wf hp (hle.trans hl) e hn)

/-- **The machine is ready**: a run goes on, or a new one is started. -/
theorem startT_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {vs : List W} (hN : s.clock ≤ N) :
    wp (startT C vs (s.mem MDc)) (fun r s1 => r = .norm vs ∧ s1.mem MDc = s.mem MDc ∧ s1.clock ≤ N ∧ s1.ffi = s.ffi ∧ (∀ q, ¬ MaOwn q → s1.mem q = s.mem q) ∧
      (s.mem MDc = if ty.pool.ms.md then 1 else 0) ∧ (ty.pool.ms.md = false → ∀ i, ty.pool.ms.at_ i = none) ∧
      ∃ σm, ty.pool.ms.at_.Le σm ∧ MPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ⟨σm, true⟩) b (virt s1) I fs) X s := by
  have gP : MPc.toNat = 68719479296 := rfl
  have gE : MEPc.toNat = 68719479304 := rfl
  have gD : MDc.toNat = 68719479312 := rfl
  have gS : MSHc.toNat = 68719479408 := rfl
  have hI := H.ma.get h.tab
  obtain ⟨σm, mp, ep, sh, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hI.rd
  have e5 : s.mem MDc = md := by
    unfold ld64 at a5
    rw [ite_eq_left (H.dom _ (by omega) (by omega) (by omega))] at a5; exact Option.some.inj a5
  have own : MaOwn MDc := .inr (.inl (by omega))
  rw [e5]
  have mk : ∀ (s1 : St σ) (σ1 : MSt) (mp1 : Nat) (ep1 sh1 : W), s1.ffi = s.ffi → (∀ q, ¬ MaOwn q → s1.mem q = s.mem q) → ty.pool.ms.at_.Le σ1 → MW C σ1 mp1 ep1 sh1 (upd1 s1.mem MDc 1) I fs → ld64 C (upd1 s1.mem MDc 1) MPc = some (nw mp1) →
      ∃ σm, ty.pool.ms.at_.Le σm ∧ MPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ⟨σm, true⟩) b (virt s1) I fs := fun s1 σ1 mp1 ep1 sh1 h1 h2 h3 h4 h5 =>
    ⟨σ1, h3, h.mput H.env H.ma (s' := virt s1) (by show SameF s.ffi s1.ffi; rw [h1]; exact .refl _) (fun q hq => (upd1_ne _ _ fun c => hq (by rw [c]; exact own)).trans (h2 q hq)) (h4.inv h5), rfl⟩
  have go : md ≠ 0 ∨ (ep ≠ 0 ∧ mp.toNat ≤ 520093760) → ∃ σm, ty.pool.ms.at_.Le σm ∧ MPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ⟨σm, true⟩) b (virt s) I fs := fun q => by
    have q : ep ≠ 0 ∧ mp.toNat ≤ 520093760 := by
      rcases q with q | q
      · refine a12 ?_
        cases e : ty.pool.ms.md with
        | true => rfl
        | false => rw [e] at a6; exact absurd a6 q
      · exact q
    obtain ⟨b1, b2, b3⟩ := a14 q.1 q.2
    have hm : ∀ q, q ≠ MDc → upd1 s.mem MDc 1 q = s.mem q := fun q hq => upd1_ne _ _ hq
    obtain ⟨c1, c2, c3, c4⟩ := swapMD h.wf hm q.2 hI.fix a11 b2 b3
    have c : ∀ {q x : W}, q ≠ MDc → ld64 C s.mem q = some x → ld64 C (upd1 s.mem MDc 1) q = some x := fun {q x} hq h => by rw [← h]; unfold ld64; rw [hm q hq]
    have emp : nw mp.toNat = mp := BitVec.eq_of_toNat_eq (nw_toNat (Nat.lt_of_le_of_lt q.2 (by decide)))
    exact mk s σm mp.toNat ep sh rfl (fun _ _ => rfl) a1 ⟨c1, c (ne_of_toNat (by omega)) a3, c (ne_of_toNat (by omega)) a4,
      by unfold ld64; rw [ite_eq_left (H.dom _ (by omega) (by omega) (by omega)), upd1_self], q.1, a8, a9, a10 q.1, c2, b1, q.2, c3, c4⟩ (by rw [emp]; exact c (ne_of_toNat (by omega)) a2)
  unfold startT
  refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, e5, hN, rfl, fun _ _ => rfl, a6, a7, go (.inl q)⟩
  refine wp_ev (a := mp) (by exact a2) (wp_ev (a := ep) (by exact a3) (wp_ite (fun q2 => ?_) fun q2 => ?_))
  · by_cases k1 : (67108864 : W) < mp
    · rw [ite_eq_left k1] at q2
      by_cases k2 : ep = 0
      · rw [ite_eq_left k2] at q2; exact absurd q2 (by decide)
      · rw [ite_eq_right k2] at q2; exact absurd q2 (by decide)
    · by_cases k2 : ep = 0
      · rw [ite_eq_right k1, ite_eq_left k2] at q2; exact absurd q2 (by decide)
      · rw [BitVec.lt_def, show (67108864 : W).toNat = 67108864 from rfl] at k1
        exact wp_pure ⟨rfl, e5, hN, rfl, fun _ _ => rfl, a6, a7, go (.inr ⟨k2, by omega⟩)⟩
  · have hmd : ty.pool.ms.md = false := by
      cases e : ty.pool.ms.md with
      | false => rfl
      | true => rw [e] at a6; rw [a6] at q; exact absurd q (by decide)
    refine wp_callC hN (fun hc => start_wp (s := s.dec) H.dom hX (H.cfg h.tab) h.wf hI hmd) ?_
    rintro x s1 hc1 ⟨f1, f2, f3, f4, ep1, sh1, f5⟩
    refine wp_pure ⟨rfl, f3.trans e5, hc1, f1, f2, a6, a7, mk s1 noObj 229376 ep1 sh1 f1 f2 (fun i e q => ?_) f5 ?_⟩
    · rw [a7 hmd i] at q; exact absurd q.symm (Option.some_ne_none _)
    · rw [← f4]; unfold ld64; rw [upd1_ne _ _ (ne_of_toNat (by omega))]
end
theorem upd1_swap (m : W → W) {a c : W} (x y : W) (h : a ≠ c) : upd1 (upd1 m c y) a x = upd1 (upd1 m a x) c y := funext fun q => by
  by_cases h1 : q = a
  · subst h1; rw [upd1_self, upd1_ne _ _ h, upd1_self]
  · by_cases h2 : q = c
    · subst h2; rw [upd1_ne _ _ h1, upd1_self, upd1_self]
    · rw [upd1_ne _ _ h1, upd1_ne _ _ h2, upd1_ne _ _ h2, upd1_ne _ _ h1]

/-- A half word is written, whether the machine runs or not. -/
theorem st32_virt {C : Ctx} {m m' : W → W} {a x : W} (h4 : a.toNat % 4 = 0) (hne : align8 a ≠ MDc) (h : st32 C (upd1 m MDc 1) a x = some m') :
    ∃ m2, st32 C m a x = some m2 ∧ m' = upd1 m2 MDc 1 ∧ m2 MDc = m MDc := by
  rw [st32_eq C _ x h4] at h ⊢
  by_cases d : C.dom (align8 a) = true
  · rw [ite_eq_left d] at h ⊢
    refine ⟨_, rfl, ?_, upd1_ne _ _ (Ne.symm hne)⟩
    rw [← Option.some.inj h, upd1_ne _ _ hne]
    exact upd1_swap _ _ _ hne
  · rw [ite_eq_right d] at h; exact absurd h.symm (Option.some_ne_none _)

/-- The machine's store that the engine sees. -/
def mstA (md : W) : MStore := ⟨noObj, decide (md = 1)⟩

theorem noObj_le (σ : MSt) : noObj.Le σ := fun _ _ q => absurd q.symm (Option.some_ne_none _)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat}
  {ty : Gh} {b base : W} {s : St σ} {I : IdMap} {fs : State}

theorem MPre.actA (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b (virt s) I fs) (hmd : s.mem MDc = 0 ∨ s.mem MDc = 1) :
    EPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin (mstA (s.mem MDc))) b s I fs :=
  h.act H (noObj_le _) (by
    unfold mstA
    rcases hmd with e | e <;> rw [e] <;> rfl) fun _ _ => rfl

set_option maxHeartbeats 1000000 in
/-- **A value that cannot be reduced is its own weak head normal form in the memo.** -/
theorem wrMark_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b (virt s) I fs) (hmd : s.mem MDc = 0 ∨ s.mem MDc = 1) (hN : s.clock ≤ N)
    {k : W} {R : Val} (hR : RefM ty.pool.ms.at_ I fs k R) (hrea : Rea v0 fs R) {tl : List W} :
    wp (wrMark C (k :: tl)) (fun r s' => r = .norm (k :: tl) ∧ s'.mem MDc = s.mem MDc ∧ s'.clock ≤ N ∧ ∃ ty' fs', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty (virt s).mem s.ffi I fs ty' b (virt s') I fs') X s := by
  have hA := h.actA H hmd
  have same : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty (virt s).mem s.ffi I fs ty b (virt s') I fs := fun s' e1 e2 =>
    h.same (s := virt s) (s' := virt s') b (by unfold virt; rw [e1]) e2
  dsimp only [wrMark]
  refine wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, rfl, hN, ty, fs, same s rfl rfl⟩
  have c : k.toNat < 402653184 := c
  obtain ⟨v, hv, rfl, rfl⟩ : ∃ v, VOK fs v ∧ k = I.V v ∧ R = absV fs v := by
    cases hR with
    | lit h1 h2 => omega
    | cell hi hx hs => rw [hx, cref_toNat (by omega)] at c; omega
    | val hv hx => exact ⟨_, hv, hx, rfl⟩
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  have eD := NM.L2.rowD_of hr
  generalize fs.vals[v]'hv.2 = r at hr eD
  obtain ⟨t1, t2⟩ := hA.vtag hv.1 hr
  refine wp_ev (a := tagW r) (by exact t1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, hN, ty, fs, same s rfl rfl⟩) fun q => ?_)
  have hW : WedV fs v := by
    refine ⟨hv, ?_⟩
    rw [eD]
    cases r with
    | lit k x =>
      refine absurd ?_ q
      have h1 := t2.2.1
      have e : (nw k).toNat = k := nw_toNat (by omega)
      rw [show tagW (.lit k x) = nw k from rfl, ite_eq_right fun q => ?_, ite_eq_right fun q => ?_]
      · rfl
      · have := congrArg BitVec.toNat q; rw [e, show (6 : W).toNat = 6 from rfl] at this; omega
      · rw [BitVec.le_def, e, show (11 : W).toNat = 11 from rfl] at q; omega
    | none => exact t2.elim
    | sort _ => exact absurd (show ((if (11 : W) ≤ 1 then (1 : W) else 0) ||| if (1 : W) = 6 then 1 else 0) = 0 by decide) q
    | var _ _ => exact absurd (show ((if (11 : W) ≤ 7 then (1 : W) else 0) ||| if (7 : W) = 6 then 1 else 0) = 0 by decide) q
    | lam _ _ => exact absurd (show ((if (11 : W) ≤ 8 then (1 : W) else 0) ||| if (8 : W) = 6 then 1 else 0) = 0 by decide) q
    | pi _ _ => exact absurd (show ((if (11 : W) ≤ 9 then (1 : W) else 0) ||| if (9 : W) = 6 then 1 else 0) = 0 by decide) q
    | _ => rfl
  obtain ⟨o, o1, -, o3, o4⟩ := h.pre.cellW H.env hW
  have o4 := (o4 v hv (.inr rfl)).2
  obtain ⟨n1, n2⟩ := hA.v28 hv
  have ea : (I.V v <<< (5 : Nat) + 28).toNat = (I.V v).toNat * 32 + 28 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (28 : W).toNat = 28 from rfl]; omega
  have gD : MDc.toNat = 68719479312 := rfl
  have g8 := Memo.align8_toNat (I.V v <<< (5 : Nat) + 28)
  have hne : align8 (I.V v <<< (5 : Nat) + 28) ≠ MDc := ne_of_toNat (by omega)
  have o1 : ld32 C s.mem (I.V v <<< (5 : Nat) + 28) = some o := by
    rw [← o1]; exact ld32_congr (by omega) (upd1_ne _ _ hne).symm
  refine wp_ev (a := o) (by exact o1) (wp_ite (fun q0 => ?_) fun _ => wp_pure ⟨rfl, rfl, hN, ty, fs, same s rfl rfl⟩)
  have q0 : o = 0 := q0
  refine wp_popS (wp_callC hN (fun _ => head_of_wp (s := s.dec) hA.dec hv) ?_)
  rintro x s1 hc1 ⟨rfl, rfl⟩
  obtain ⟨hd, t', hh, hhd, -⟩ := hA.headArgs hv
  rw [hh]
  obtain ⟨u, u1, u2⟩ := hA.tagR hhd
  refine wp_ev (a := u) (by exact u1) (wp_popS (wp_seqI (fun ys s2 => s2 = s.dec ∧ ∃ f, ys = [f, I.V hd, tagW r] ++ I.V v :: tl) ?_ ?_))
  · refine wp_ite (fun q6 => ?_) fun _ => wp_pure ⟨rfl, 0, rfl⟩
    obtain ⟨c, ls, g1, hc, hls, hls', r1, r2⟩ := u2 q6
    obtain ⟨w, w1, q⟩ := H.ct _ _ _ _ _ hA.tab c hc
    exact wp_ev (a := nw c) (by exact r1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact q.kind.1) (wp_ite (fun _ => wp_pure ⟨rfl, 1, rfl⟩) fun _ => wp_pure ⟨rfl, 0, rfl⟩)))
  rintro ys s2 ⟨rfl, f, rfl⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl, hc1, ty, fs, same s.dec rfl rfl⟩
  obtain ⟨m', e1, e2⟩ := o4 q0
  obtain ⟨m2, f1, rfl, f3⟩ := st32_virt (by omega) hne e1
  have hm1 := MStep.eng (Sx := Sx) (v0 := v0) h e2 (.mark (hrea.met ⟨hv, rfl⟩) (.inl (o3 q0)))
  exact wp_upd (m := m2) (by exact f1) (wp_pure ⟨rfl, f3, hc1, _, _, hm1.trans (hm1.pre.same (s' := virt ⟨m2, s.dec.clock, s.ffi⟩) b rfl rfl) (Nat.le_refl _)⟩)
set_option maxHeartbeats 1000000 in
/-- **The result is kept in the table of weak head normal forms**, and the machine is switched back. -/
theorem wrTail_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hN : s.clock ≤ N) {k mo tag b0 md : W} (hmd : md = 0 ∨ md = 1)
    {R : Val} (hR : RefM ty.pool.ms.at_ I fs k R) (hrea : Rea v0 fs R) {v j : Nat} (hv : VOK fs v) (hF : Fact fs (absV fs v) R) (hj : j < 2 ^ 18) :
    wp (wrTail C [k, tag, mo, vcA (2 * j), md, b0, I.V v]) (fun r s' => r = .retv k ∧ s'.mem MDc = md ∧ s'.clock ≤ N ∧
      ∃ ty' fs', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b (virt s') I fs') X s := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hp⟩ := h.open H.ma
  have gP : MPc.toNat = 68719479296 := rfl
  have gE : MEPc.toNat = 68719479304 := rfl
  have gD : MDc.toNat = 68719479312 := rfl
  have gS : MSHc.toNat = 68719479408 := rfl
  have gT : MTNc.toNat = 68719479416 := rfl
  have gO : (68719479400 : W).toNat = 68719479400 := rfl
  have gD' : (68719479312 : W).toNat = 68719479312 := rfl
  have gE' : (68719479304 : W).toNat = 68719479304 := rfl
  have hhi := hW.hi
  have ea := vcA_nat (j := 2 * j) (by omega)
  have eb := vcA_nat (j := 2 * j + 1) (by omega)
  have eab : vcA (2 * j) + 8 = vcA (2 * j + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ea, eb, show (8 : W).toNat = 8 from rfl]; omega
  have stq : ∀ {a : W} (m : W → W) (x : W), a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → st64 C m a x = some (upd1 m a x) := fun m x h1 h2 h3 => by unfold st64; exact ite_eq_left (H.dom _ h1 h2 h3)
  have hmem : s.mem MDc = 1 := by
    have := hW.mdc
    unfold ld64 at this
    rw [ite_eq_left (H.dom _ (by omega) (by omega) (by omega))] at this; exact Option.some.inj this
  obtain ⟨n1, n2⟩ := h.pre.v28 hv
  have hep1 := hW.ep1
  have hep2 := hW.ep2
  dsimp only [wrTail]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [eab]
  refine wp_upd (m := upd1 s.mem 68719479400 mo) (by exact stq _ _ (by omega) (by omega) (by omega)) (wp_upd (m := upd1 (upd1 s.mem 68719479400 mo) MDc md) (by exact stq _ _ (by omega) (by omega) (by omega)) ?_)
  refine wp_ev (a := ep) (by
    rw [← hW.epc]; unfold ld64; dsimp only; rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]; rfl) ?_
  refine wp_upd (m := upd1 (upd1 (upd1 s.mem 68719479400 mo) MDc md) (vcA (2 * j)) (ep ||| I.V v)) (by exact stq _ _ (by omega) (by omega) (by omega)) ?_
  refine wp_upd (m := upd1 (upd1 (upd1 (upd1 s.mem 68719479400 mo) MDc md) (vcA (2 * j)) (ep ||| I.V v)) (vcA (2 * j + 1)) k) (by exact stq _ _ (by omega) (by omega) (by omega)) ?_
  generalize hm4 : upd1 (upd1 (upd1 (upd1 s.mem 68719479400 mo) MDc md) (vcA (2 * j)) (ep ||| I.V v)) (vcA (2 * j + 1)) k = m4
  have b1 : m4 MDc = md := by rw [← hm4, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have b2 : m4 (vcA (2 * j)) = ep ||| I.V v := by rw [← hm4, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have b3 : m4 (vcA (2 * j + 1)) = k := by rw [← hm4, upd1_self]
  have b4 : ∀ q, q ≠ MDc → q ≠ vcA (2 * j) → q ≠ vcA (2 * j + 1) → m4 q = upd1 s.mem 68719479400 mo q := fun q h1 h2 h3 => by rw [← hm4, upd1_ne _ _ h3, upd1_ne _ _ h2, upd1_ne _ _ h1]
  have ew : (ep ||| I.V v).toNat = ep.toNat + (I.V v).toNat := by
    rw [BitVec.toNat_or]
    obtain ⟨e, he⟩ : ∃ e, ep.toNat = 2 ^ 32 * e := ⟨ep.toNat / 2 ^ 32, by omega⟩
    rw [he, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  have hW1 : MW C σm mp ep sh (upd1 s.mem 68719479400 mo) I fs := hW.frame h.pre.wf fun q hq => upd1_ne _ _ fun c => by
    unfold MUse at hq
    rw [c, gO] at hq
    rcases hq with q | q | q | q | q | q | q
    · omega
    · omega
    · omega
    all_goals exact absurd (congrArg BitVec.toNat q) (by omega)
  have hW2 : MW C σm mp ep sh (upd1 m4 MDc 1) I fs := hW1.vcPut h.pre.wf hj (w := ep ||| I.V v) (r := k) (by omega)
    (fun _ => ⟨v, R, hv, by omega, hR.mono hle (fun _ _ => rfl) (.refl _) h.pre.wf, hF⟩) (by rw [upd1_ne _ _ (ne_of_toNat (by omega))]; exact b2) (by rw [upd1_ne _ _ (ne_of_toNat (by omega))]; exact b3) fun q h1 h2 => by
      by_cases e : q = MDc
      · subst e; rw [upd1_self, upd1_ne _ _ (ne_of_toNat (by omega)), hmem]
      · rw [upd1_ne _ _ e]; exact b4 q e h1 h2
  have hp2 : ld64 C (upd1 m4 MDc 1) MPc = some (nw mp) := by
    rw [← hp]; unfold ld64
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), b4 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  have own1 : ∀ q : W, q = MDc ∨ q = vcA (2 * j) ∨ q = vcA (2 * j + 1) ∨ q = 68719479400 → MaOwn q := fun q hq => by
    unfold MaOwn; rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hm := h.own (Sx := Sx) (v0 := v0) (s' := virt ⟨m4, s.clock, s.ffi⟩) H.env H.ma (.refl _) (fun q hq => by
    show upd1 m4 MDc 1 q = _
    have h1 : q ≠ MDc := fun c => hq (own1 q (.inl c))
    have h2 : q ≠ vcA (2 * j) := fun c => hq (own1 q (.inr (.inl c)))
    have h3 : q ≠ vcA (2 * j + 1) := fun c => hq (own1 q (.inr (.inr (.inl c))))
    have h4 : q ≠ 68719479400 := fun c => hq (own1 q (.inr (.inr (.inr c))))
    rw [upd1_ne _ _ h1, b4 q h1 h2 h3, upd1_ne _ _ h4]) hW2 hp2 hle
  have hk := wrMark_wp (Sx := Sx) (v0 := v0) (N := N) (s := ⟨m4, s.clock, s.ffi⟩) H hm.pre (by show m4 MDc = 0 ∨ m4 MDc = 1; rw [b1]; exact hmd) hN (hR.mono hle (fun _ _ => rfl) (.refl _) h.pre.wf) hrea (tl := [tag, mo, vcA (2 * j), md, b0, I.V v])
  dsimp only [wrMark] at hk
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hk
  refine wp_seqS (hk.imp ?_ fun _ _ _ q => q)
  rintro _ s5 ⟨rfl, c1, c2, ty5, fs5, h5⟩
  exact wp_pure ⟨rfl, c1.trans b1, c2, ty5, fs5, hm.trans h5 (Nat.le_refl _)⟩

/-- The slot of a value. -/
theorem slot_of {V y : W} (hy : y = 46 ∨ y = 52) : ∃ j, j < 2 ^ 18 ∧ (271925116928 : W) + (V * 11400714819323198485) >>> BitVec.toNat y <<< (4 : Nat) = vcA (2 * j) := by
  have hb : ((V * 11400714819323198485) >>> BitVec.toNat y).toNat < 2 ^ 18 := by
    rw [BitVec.toNat_ushiftRight]
    have := (V * 11400714819323198485).isLt
    rcases hy with rfl | rfl
    · rw [show (46 : W).toNat = 46 from rfl, Nat.shiftRight_eq_div_pow]; omega
    · rw [show (52 : W).toNat = 52 from rfl, Nat.shiftRight_eq_div_pow]; omega
  generalize (V * 11400714819323198485) >>> BitVec.toNat y = x at hb
  refine ⟨x.toNat, hb, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [vcA_nat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (271925116928 : W).toNat = 271925116928 from rfl]; omega

set_option maxHeartbeats 2000000 in
/-- **`m_wref` once the machine is ready**: from the table, or by a run. -/
theorem wrRest_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N)
    (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b (virt s) I fs) (hmd : s.mem MDc = 0 ∨ s.mem MDc = 1) (hv0 : VOK fs v0) (hN : s.clock ≤ N) {v : Nat} (hv : VOK fs v) (hf : FitsV fs (rowD fs v))
    (hrea : Rea v0 fs (absV fs v)) :
    wp (wrRest C [s.mem MDc, b, I.V v]) (fun r s' => ∃ k, r = .retv k ∧ s'.mem MDc = s.mem MDc ∧ s'.clock ≤ N ∧
      MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty (virt s) I fs b (RedR (absV fs v)) k (virt s')) X s := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hp⟩ := h.open H.ma
  have gE : MEPc.toNat = 68719479304 := rfl
  have gD : MDc.toNat = 68719479312 := rfl
  have gD' : (68719479312 : W).toNat = 68719479312 := rfl
  have gE' : (68719479304 : W).toNat = 68719479304 := rfl
  have gS' : (68719479408 : W).toNat = 68719479408 := rfl
  have gS : MSHc.toNat = 68719479408 := rfl
  have gT : MTNc.toNat = 68719479416 := rfl
  have gO : (68719479400 : W).toNat = 68719479400 := rfl
  have hhi := hW.hi
  have hwf := h.pre.wf
  obtain ⟨n1, n2⟩ := h.pre.v28 hv
  have hep1 := hW.ep1
  have hep2 := hW.ep2
  obtain ⟨j, hj, hsl⟩ := slot_of (V := I.V v) hW.shv
  have ea := vcA_nat (j := 2 * j) (by omega)
  have eb := vcA_nat (j := 2 * j + 1) (by omega)
  have eab : vcA (2 * j) + 8 = vcA (2 * j + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ea, eb, show (8 : W).toNat = 8 from rfl]; omega
  have ew : (ep ||| I.V v).toNat = ep.toNat + (I.V v).toNat := by
    rw [BitVec.toNat_or]
    obtain ⟨e, he⟩ : ∃ e, ep.toNat = 2 ^ 32 * e := ⟨ep.toNat / 2 ^ 32, by omega⟩
    rw [he, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  have ld : ∀ {q x : W}, q ≠ MDc → ld64 C (virt s).mem q = some x → ld64 C s.mem q = some x := fun {q x} hq h => by
    rw [← h]; unfold ld64 virt; dsimp only; rw [upd1_ne _ _ hq]
  obtain ⟨w, r, l1, l2, l3⟩ := hW.dyn.vc j hj
  dsimp only [wrRest]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (a := sh) (by exact ld (ne_of_toNat (by omega)) hW.shc) (wp_ite (fun _ => ?_) fun q => absurd (by rcases hW.shv with rfl | rfl <;> decide) q)
  rw [hsl, eab]
  refine wp_ev (a := w) (by exact ld (ne_of_toNat (by omega)) l1) (wp_ev (a := ep) (by exact ld (ne_of_toNat (by omega)) hW.epc) (wp_ite (fun q => ?_) fun _ => ?_))
  · -- the table has it
    have q : w = ep ||| I.V v := q
    subst q
    obtain ⟨v', R, z1, z2, z3, z4⟩ := l3 (show (ep ||| I.V v).toNat / 2 ^ 32 = ep.toNat / 2 ^ 32 by omega)
    have hvv : v' = v := h.pre.V_inj z1 hv (BitVec.eq_of_toNat_eq (by omega))
    subst hvv
    exact wp_ev (a := r) (by exact ld (ne_of_toNat (by omega)) l2) (wp_pure ⟨r, rfl, rfl, hN, ty.mpin ⟨σm, true⟩, I, fs, h.pin (s' := virt s) H.env H.ma hle hW hp rfl rfl, R, z3, z4⟩)
  -- a run
  obtain ⟨r0, hr0⟩ : ∃ r0, fs.vals[v]? = some r0 := ⟨_, Array.getElem?_eq_getElem hv.2⟩
  rw [NM.L2.rowD_of hr0] at hf
  have dD : C.dom MDc = true := H.dom _ (by omega) (by omega) (by omega)
  have dO : C.dom 68719479400 = true := H.dom _ (by omega) (by omega) (by omega)
  refine wp_upd (m := upd1 s.mem MDc 1) (by unfold st64; exact ite_eq_left dD) ?_
  show wp _ _ X (virt s)
  have hP := h.pre
  obtain ⟨o, o1⟩ : ∃ o, ld32 C (virt s).mem (I.V v <<< (5 : Nat) + 12) = some o := by
    have eo : (I.V v <<< (5 : Nat) + 12).toNat = (I.V v).toNat * 32 + 12 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (12 : W).toNat = 12 from rfl]; omega
    have g8 := Memo.align8_toNat (I.V v <<< (5 : Nat) + 12)
    rw [ld32_eq C _ (by omega), ite_eq_left (H.dom _ (by omega) (by omega) (by omega))]; exact ⟨_, rfl⟩
  refine wp_ev (a := (virt s).mem 68719479400) (by unfold ld64; exact ite_eq_left dO) (wp_ev (a := o) (by exact o1) (wp_upd (m := upd1 (virt s).mem 68719479400 o) (by unfold st64; exact ite_eq_left dO) ?_))
  have hW1 : MW C σm mp ep sh (upd1 (virt s).mem 68719479400 o) I fs := hW.frame hwf fun q hq => upd1_ne _ _ fun c => by
    unfold MUse at hq
    rw [c, gO] at hq
    rcases hq with q | q | q | q | q | q | q
    · omega
    · omega
    · omega
    all_goals exact absurd (congrArg BitVec.toNat q) (by omega)
  have own1 : MaOwn (68719479400 : W) := .inr (.inr (by omega))
  have hm := h.own (Sx := Sx) (v0 := v0) (s' := ⟨upd1 (virt s).mem 68719479400 o, s.clock, s.ffi⟩) H.env H.ma (.refl _) (fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; exact own1)) hW1
    (by rw [← hp]; unfold ld64; dsimp only; rw [upd1_ne _ _ (ne_of_toNat (by rw [gO]; decide))]) hle
  generalize hs1 : (⟨upd1 (virt s).mem 68719479400 o, s.clock, s.ffi⟩ : St σ) = s1 at hm
  show wp _ _ X (⟨upd1 (virt s).mem 68719479400 o, s.clock, s.ffi⟩ : St σ)
  rw [hs1]
  have hN1 : s1.clock ≤ N := by rw [← hs1]; exact hN
  obtain ⟨t1, -⟩ := hm.pre.pre.vtag hv.1 hr0
  refine wp_ev (a := tagW r0) (by exact t1) (wp_popS (wp_seqS ?_))
  have hk := wrRun_wp (N := N) (v0 := v0) H wg M hm.pre hv0 hN1 hv hr0 hf hrea (md := s.mem MDc) (y := sh) (mo := (virt s).mem 68719479400)
    (Q := seqQ (wrTail C) (popQ (fun vs => vs.tail.tail.tail.tail) (fun r s' => ∃ k, r = .retv k ∧ s'.mem MDc = s.mem MDc ∧ s'.clock ≤ N ∧
      MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty (virt s) I fs b (RedR (absV fs v)) k (virt s'))) X) ?_
  · dsimp only [wrRun] at hk
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hk
    rw [hsl] at hk
    exact hk
  rintro k s2 hc2 ⟨ty2, I2, fs2, hm2, R, hR, hF⟩
  have hv2 := hm2.vok hv
  have eV : I.V v = I2.V v := (hm2.ext.V v hv.2).symm
  have hF' : Fact fs2 (absV fs2 v) R := by rw [hm2.later.absV hwf hv.2]; exact hF
  have hrea2 : Rea v0 fs2 R := (hrea.later hv0 hm2.later hwf).fact hF
  rw [hsl, eV]
  refine (wrTail_wp (N := N) (Sx := Sx) (v0 := v0) H hm2.pre hc2 hmd hR hrea2 hv2 hF' hj).imp ?_ fun _ _ _ q => q
  rintro _ s3 ⟨rfl, c1, c2, ty3, fs3, hm3⟩
  exact ⟨k, rfl, c1, c2, ty3, I2, fs3, (hm.trans hm2 (Nat.le_refl _)).trans hm3 (Nat.le_refl _), R, hm3.ref hm2.pre.pre.wf hR, hm3.fact hm2.pre.pre.wf hF⟩
theorem MPre.mem1 (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) : s.mem MDc = 1 := by
  obtain ⟨σm, mp, ep, sh, -, hW, -⟩ := h.open H.ma
  have := hW.mdc
  have gD : MDc.toNat = 68719479312 := rfl
  unfold ld64 at this
  rw [ite_eq_left (H.dom _ (by omega) (by omega) (by omega))] at this; exact Option.some.inj this

/-- **`m_wref`, called by the running machine.** -/
theorem wref_succ (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) :
    WrefAt (lvlSvc hctx hD hX slot S) T Sx nn (N + 1) := fun v0 ty b s I fs v h hv hf hrea => by
  have hP := h.pre
  have h1 := hP.mem1 H
  have gD : MDc.toNat = 68719479312 := rfl
  have hN : s.clock ≤ N := Nat.lt_succ_iff.mp h.clk
  have hv0 := h.v0
  have eq1 := virt_self h1
  unfold Nm.l_m_wref
  show wp (Nm.s_m_wref C _).1 _ _ _
  dsimp only [Nm.s_m_wref]
  refine wp_ev (a := b) (by exact hP.pre.ss.1) (wp_ev (a := s.mem MDc) (by show ld64 C s.mem MDc = _; unfold ld64; exact ite_eq_left (H.dom _ (by omega) (by omega) (by omega))) (wp_retS (wp_seqS (wp_ite (fun q => absurd (h1.symm.trans q) (by decide)) fun _ => ?_))))
  have hk := wrRest_wp (N := N) (Sx := Sx) (v0 := v0) (s := s) H wg M (by rw [eq1]; exact hP) (.inr h1) hv0 hN hv.1 hf hrea
  refine wp_pure (hk.imp ?_ fun _ _ _ q => q)
  rintro _ s' ⟨k, rfl, c1, c2, hr⟩
  rw [eq1, virt_self (c1.trans h1)] at hr
  exact hr

/-- **`m_wref`, whether the machine runs or not.** -/
theorem wref_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hv0 : VOK fs v0) (hN : s.clock ≤ N) {v : Nat} (hv : VOK fs v) (hf : FitsV fs (rowD fs v)) (hrea : Rea v0 fs (absV fs v)) :
    wp (Nm.l_m_wref C (I.V v)) (fun k s' => s'.mem MDc = s.mem MDc ∧ s'.clock ≤ N ∧ (s.mem MDc = if ty.pool.ms.md then 1 else 0) ∧ (ty.pool.ms.md = false → ∀ i, ty.pool.ms.at_ i = none) ∧
      ∃ s1 σm, s1.ffi = s.ffi ∧ (∀ q, ¬ MaOwn q → s1.mem q = s.mem q) ∧ ty.pool.ms.at_.Le σm ∧ MPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ⟨σm, true⟩) b s1 I fs ∧
        MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b (ty.mpin ⟨σm, true⟩) s1 I fs b (RedR (absV fs v)) k (virt s')) X s := by
  have gD : MDc.toNat = 68719479312 := rfl
  have own : MaOwn MDc := .inr (.inl (by omega))
  unfold Nm.l_m_wref
  show wp (Nm.s_m_wref C _).1 _ _ _
  dsimp only [Nm.s_m_wref]
  refine wp_ev (a := b) (by exact h.ss.1) (wp_ev (a := s.mem MDc) (by show ld64 C s.mem MDc = _; unfold ld64; exact ite_eq_left (H.dom _ (by omega) (by omega) (by omega))) (wp_retS (wp_seqS ((startT_wp (vs := [s.mem MDc, b, I.V v]) H h hN).imp ?_ fun _ _ _ q => q))))
  rintro _ s1 ⟨rfl, a1, a2, a3, a4, a5, a6, σm, a7, a8⟩
  have hmd : s1.mem MDc = 0 ∨ s1.mem MDc = 1 := by
    rw [a1, a5]; cases ty.pool.ms.md
    · exact .inl rfl
    · exact .inr rfl
  have hk := wrRest_wp (N := N) (Sx := Sx) (v0 := v0) H wg M a8 hmd hv0 a2 hv hf hrea
  rw [a1] at hk
  refine hk.imp ?_ fun _ _ _ q => q
  rintro _ s' ⟨k, rfl, c1, c2, hr⟩
  exact ⟨c1, c2, a5, a6, virt s1, σm, a3, fun q hq => (upd1_ne _ _ fun c => hq (by rw [c]; exact own)).trans (a4 q hq), a7, a8, hr⟩
end
end ConPanqueque.Lift.Stores
