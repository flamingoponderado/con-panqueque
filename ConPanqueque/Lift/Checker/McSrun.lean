import ConPanqueque.Lift.Checker.McLoop
import ConPanqueque.Lift.Checker.McWref

/-!
# Lift/Checker/McSrun: a step of the machine

`m_srun` runs the machine as `m_run` does, but it stops at the next definition whose hint is regular, at a recursor that may need more than the machine's rules, and at every value: conversion compares there.
The parts that it shares with `m_run` are the same terms; here are the others.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

cut_def srBody := Nm.s_m_srun at k m k m m i
-- its three parts: a node, a reference, a constant
cut_def srNode := srBody at m a
cut_def srRef := srBody at k m a
cut_def srConst := srBody at k k
cut_def srArgs := srNode at k m m a
cut_def srEnter := srRef at m
cut_def srDefn := srConst at k k k m m a
cut_def srRec := srConst at k k k m k m a

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {base : W} {P : Val}
  {ty : Gh} {m : W → W} {φ : HolFfiState σ} {I : IdMap} {fs : State}
  {ty' ty2 : Gh} {b' b2 kb : W} {I' I2 : IdMap} {fs' fs2 : State} {s' s2 : St σ} {ws ws2 : List W} {Ds Ds2 : List Val} {Cur Cur2 : Val} {tr : W}

local notation "RC" => RunC (X := X) hctx hD hX T Sx nn N v0 base P fs Lp Rl
local notation "RS" => RSt hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RI" => RunI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RE" => RunE hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NI" => NodeI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NQ" => NodeQ hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RQ" => RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)
local notation "CI" => ConI (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)
local notation "CQ" => ConQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- **`m_free`** only reads the table; its answer is heuristic. -/
theorem m_free_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) {b : W} {s : St σ} (hP : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c : Nat} (hc : c < 2 ^ 27) (hk : (fs.ct c).kind = 6) :
    wp (Nm.l_m_free C (nw c)) (fun _ s' => s' = s) X s := by
  obtain ⟨w, w1, q⟩ := H.ct _ _ _ _ _ hP.tab c hc
  obtain ⟨fl, f1, -⟩ := q.flags
  obtain ⟨-, -, hl, -, -, r1, r2, r3⟩ := q.recu hk
  show wp (Nm.s_m_free C _).1 _ _ _
  dsimp only [Nm.s_m_free]
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact f1) (wp_ite (fun _ => ?_) fun _ => wp_pure rfl))
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact r2) (wp_ite (fun _ => wp_pure rfl) fun hn => ?_))
  have h0 : 0 < (fs.ct c).rules.length := by
    refine Nat.pos_of_ne_zero fun e => hn ?_
    show nw (fs.ct c).rules.length ≤ 1
    rw [e]; decide
  obtain ⟨g, -⟩ := r3 0 _ (List.getElem?_eq_getElem h0)
  generalize (fs.ct c).rules[0] = re at g
  rw [show Rl c + BitVec.ofNat 64 0 = Rl c from BitVec.add_zero _] at g
  obtain ⟨w', w1', q'⟩ := H.ct _ _ _ _ _ hP.tab re.ctor g.ctorLt
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact r1) (wp_ev (by exact g.ctor) (wp_ev (a := w') (by exact w1') (wp_ev (by exact q'.kind.1) (wp_ite (fun _ => wp_pure rfl) fun h5 => ?_)))))
  have h5 : (fs.ct re.ctor).kind = 5 := nw_inj (by have := q'.kind.2; omega) (by decide) (Classical.not_not.mp h5)
  obtain ⟨-, i1, -, i2, -⟩ := q'.ctor h5
  obtain ⟨w2, w12, q2⟩ := H.ct _ _ _ _ _ hP.tab _ i1
  obtain ⟨fl2, f2, -⟩ := q2.flags
  exact wp_ev (a := w') (by exact w1') (wp_ev (by exact i2) (wp_ev (a := w2) (by exact w12) (wp_ev (by exact q2.kind.1) (wp_ite (fun _ => wp_pure rfl) fun _ =>
    wp_ev (a := w2) (by exact w12) (wp_ev (a := fl2) (by exact f2) (wp_pure rfl))))))

/-- **A node**: the arguments of its spine go on the stack at once. -/
theorem srNode_wp (K : RC) {r tr n e : W} {s1 : St σ} (h : RI tr 0 n e s1) {Q : SR → St σ → Prop} (hQ : RQ Q) : wp (srNode C [r, tr, base, 0, n, e]) Q X s1 := by
  obtain ⟨ty', b', I', fs', ws, Ds, hkn, Hd, hS, hk0, hH⟩ := h
  obtain ⟨a, ii, l, ha, rfl, he, rfl⟩ : ∃ a ii l, a < fs'.nodes.size ∧ n = I'.N a ∧ EnvM ty'.pool.ms.at_ I' fs' e ii l ∧ Hd = clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l := by
    cases hH with
    | node h => obtain ⟨a, ii, l, h1, h2, h3, h4⟩ := h; exact ⟨a, ii, l, h1, h2, h3, h4⟩
    | ref _ => exact absurd hk0 (by decide)
    | const h => rcases h with rfl | rfl <;> exact absurd hk0 (by decide)
  have hwf := hS.wf
  obtain ⟨t, rw2, t1, t2, t3, -⟩ := node_tag hS.st.pre.pre ha
  dsimp only [srNode]
  refine wp_ev (a := t) (by exact t1) (wp_popS ?_)
  have hQ' : NQ (popQ (fun vs => vs.tail.tail) Q) := ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
  refine wp_seqI (fun ys s2 => ∃ t q n', ys = [t, q, r, tr, base, 0, n', e] ∧ NI t q tr n' e s2) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨t, _, _, rfl, ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, t1⟩) ?_
  · refine wp_seqS (wp_callC hS.clk (fun _ => by
      rw [Fd_margs hctx]
      exact args_wp (v0 := v0) Sx K.H hS.st.pre.dec ha he hS.stk) ?_)
    rintro w s2 hc2 ⟨ty2, b2, hd, vs, as, rfl, hhd, hm, hS2, hb2, hV, hsp⟩
    obtain ⟨Vs, v1, v2⟩ := hV.eq hwf hsp
    have hS3 := hS.move (Cur2 := .app (clo (absN fs'.atoms fs'.nodes hd) (fs'.atoms.inst ii) l) (Vs ++ Ds)) hc2 hm (by have := hS.hb; omega) hS2 (by have := hS.hb; rw [List.length_append]; omega) (refs_append v1 (hm.refs hwf hS.refs))
      (FEqv.fact fun env henv => ((v2 env henv).app (.refl _)).trans (NM.eqv_app_app _ _ _))
    obtain ⟨t', rw3, u1, -⟩ := node_tag hS3.st.pre.pre hhd
    exact wp_pure (wp_ev (a := t') (by exact u1) (wp_pure ⟨t', _, _, rfl, ty2, b2, I', fs', _, _, hd, ii, l, hS3, rfl, hhd, hm.env hwf he, rfl, u1⟩))
  · rintro ys s2 ⟨t, q, n', rfl, h⟩
    exact nodeR1_wp K h hQ'

/-- **A reference is entered** where it stands for a node, an application or a constant; otherwise nothing happens. -/
theorem srEnter_wp (K : RC) {r tr n e : W} {s1 : St σ} (h : RI tr 1 n e s1) {Q : SR → St σ → Prop} (hQ : RQ Q) (hn : ∀ {n : W} {s' : St σ}, RI tr 1 n e s' → Q (.norm [r, tr, base, 1, n, e]) s') :
    wp (srEnter C [r, tr, base, 1, n, e]) Q X s1 := by
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, hkn, V, hS, hk0, hH⟩ := h
  have hr : RefM ty'.pool.ms.at_ I' fs' n V := by
    cases hH with
    | node h => exact absurd hk0 (by decide)
    | ref h => exact h
    | const h => rcases h with rfl | rfl <;> exact absurd hk0 (by decide)
  clear hH hk0
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  dsimp only [srEnter]
  refine wp_ite (fun hc => ?_) fun _ => wp_ite (fun hc => ?_) fun _ => wp_pure (hn h0)
  · -- a cell
    obtain ⟨i, z, hi, rfl, hσ⟩ := ref_cell hr hP hc
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
    have hS4 := hS.call hS.clk (hS.st.pre.pin (Sx := Sx) (v0 := v0) (s' := s1) K.H.env K.H.ma hle hW hmp rfl rfl)
    obtain ⟨hob, -, -, -⟩ := hW.at (hle _ _ hσ)
    have em : (265214230528 : W) + (cref i &&& 1073741823) <<< (3 : Nat) = MA i 0 := madr hi
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    rw [em, MA12 hi]
    rcases hob with ⟨-, ⟨k, x, y, rr, nd, ii, l, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩⟩ | ⟨c, ls, rr, as, Es, v1, -⟩
    · refine wp_ev (a := k) (by exact v1) (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure (wp_ite (fun _ => wp_pure (hn h0)) fun q0 => ?_))))
      · obtain ⟨-, v9⟩ : k = 5 ∧ RefM σm I' fs' rr V := by
          rcases v9 with ⟨c | c, -⟩ | v9 | ⟨c | c | c, -⟩ <;> first | exact v9 | (rw [q] at c; exact absurd c (by decide))
        exact wp_ev (a := rr) (by exact v4) (wp_pure (hQ.cont ⟨_, b', I', fs', ws, Ds, 1, _, hS4, rfl, .ref v9⟩))
      · subst v6 v8
        exact wp_ev (a := I'.N nd) (by rw [← MA4 hi] at v2; exact v2) (wp_ev (a := y) (by rw [← MA8 hi] at v3; exact v3) (wp_pure (hQ.cont ⟨_, b', I', fs', ws, Ds, 0, _, hS4, rfl, .node ⟨nd, ii, l, v5, rfl, v7, rfl⟩⟩)))
    · exact wp_ev (a := 2) (by exact v1) (wp_popS (wp_seqS (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure (wp_ite (fun _ => wp_pure (hn h0)) fun q => (q (by simp only [List.getD_cons_zero]; decide)).elim))))
  · -- a value
    have hc : n.toNat < 402653184 := hc
    obtain ⟨v, hv, rfl, rfl⟩ : ∃ v, VOK fs' v ∧ n = I'.V v ∧ V = absV fs' v := by
      cases hr with
      | lit h1 h2 => omega
      | cell hi hx hs => rw [hx, cref_toNat (by omega)] at hc; omega
      | val hv hx => exact ⟨_, hv, hx, rfl⟩
    have hrow : fs'.vals[v]? = some (fs'.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
    generalize fs'.vals[v]'hv.2 = rr at hrow
    obtain ⟨g1, g2⟩ := hP.vtag hv.1 hrow
    refine wp_ev (a := tagW rr) (by exact g1) (wp_popS (wp_seqI (fun ys s2 => s2 = s1 ∧ ys = [tagW rr, r, tr, base, 1, I'.V v, e]) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
    · obtain ⟨nd, f, rfl⟩ := tagW_thunk g2 q
      obtain ⟨r1, r2, V, k1, k2⟩ := node_entry hP (σm := ty'.pool.ms.at_) hv (.inr hrow)
      exact wp_ev (a := I'.F f) (by exact r2) (wp_ev (a := I'.N nd) (by exact r1) (wp_pure (hQ.cont ⟨ty', b', I', fs', ws, Ds, 0, _, hS.red fun env henv => .head _ (k2.fact env henv), rfl, k1⟩)))
    rintro ys s2 ⟨rfl, rfl⟩
    refine wp_seqI (fun ys s3 => s3 = s2 ∧ ys = [tagW rr, r, tr, base, 1, I'.V v, e]) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · obtain ⟨hd, as, rfl⟩ := tagW_app g2 q
      have ea : argsD fs' v = as := by unfold argsD; rw [hrow]
      have ev : absV fs' v = .app (absV fs' hd) (as.map (absV fs')) := hwf.absV_eq hrow
      obtain ⟨y, w', y1, y2, y3, -⟩ := hP.args hv.1 hrow
      obtain ⟨g3, g4⟩ : as.length < 2 ^ 31 ∧ MSrcW C ty'.pool.ms.at_ s2.mem (y <<< (2 : Nat)) (as.map I'.V) ∧ RefsM ty'.pool.ms.at_ I' fs' (as.map I'.V) (as.map (absV fs')) := by
        by_cases hne : as = []
        · subst hne; exact ⟨by decide, fun j x hj => by simp at hj, rfl, fun j w V q => by simp at q⟩
        · obtain ⟨y', u1, u2, u3, u4⟩ := val_src hP hv (by rw [ea]; exact hne)
          obtain rfl := Option.some.inj (y1.symm.trans u1)
          rw [ea] at u2 u3 u4; exact ⟨u2, u3, u4⟩
      have hpp := hS.pushs (Cur2 := .app (absV fs' hd) (as.map (absV fs') ++ Ds)) K g4.1 (by rw [List.length_map]; exact g3) g4.2 fun env _ => by rw [ev]; exact (NM.eqv_app_app _ _ _).red
      rw [List.length_map] at hpp
      refine wp_ev (a := y) (by exact y1) (wp_ev (a := w') (by exact y2) ?_)
      rw [show w' >>> (16 : Nat) = nw as.length from y3]
      refine wp_seqS (wp_callC hS.clk (fun _ => hpp) ?_)
      rintro _ s6 hc6 hw
      obtain ⟨b6, hS6⟩ := hw hc6
      exact wp_pure (wp_ev (a := I'.V hd) (by exact hS6.st.pre.pre.vhead hv.1 hrow) (wp_pure (hQ.cont ⟨ty', b6, I', fs', _, _, 1, _, hS6, rfl, .ref (.val g2.1 rfl)⟩)))
    rintro ys s3 ⟨rfl, rfl⟩
    refine wp_ite (fun q => ?_) fun _ => wp_pure (hn h0)
    obtain ⟨u, u1, u2⟩ := hP.tagR hv
    obtain rfl := Option.some.inj (g1.symm.trans u1)
    obtain ⟨c, ls, k1, hc27, hls, hls', r1, r2⟩ := u2 q
    have ev : absV fs' v = .const (fs'.atoms.name c) (fs'.atoms.lvls ls) := hwf.absV_eq k1
    rw [ev] at hS
    exact wp_ev (a := nw ls) (by exact r2) (wp_ev (a := nw c) (by exact r1) (wp_pure (hQ.cont ⟨ty', b', I', fs', ws, Ds, 2, _, hS, rfl, .const (.inl rfl) hc27 hls' hls⟩)))

/-- **A definition whose hint is not regular** is unfolded, if the step may still pass one (`r` counts); otherwise the step ends. -/
theorem srDefn_wp (K : RC) {r tr hk n e sp kn : W} {s1 : St σ} (h : CI kn ((sp - base) >>> (2 : Nat)) sp tr n e s1) (hk2 : kn = 2) {Q : SR → St σ → Prop} (hQ : CQ Q)
    (hn : Q (.norm [kn, (sp - base) >>> (2 : Nat), sp, r, tr, base, hk, n, e]) s1) : wp (srDefn C [r, tr, base, hk, n, e] sp kn) Q X s1 := by
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, ena, rfl⟩ := h
  have hP := hS.st.pre.pre
  obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
  have hkc : (fs'.ct c).kind = 2 := nw_inj (by have := q.kind.2; omega) (by decide) hk2
  obtain ⟨fl, fl1, -⟩ := q.flags
  obtain ⟨l1, l2⟩ := K.H.ct.rd.len ty' b' s1 I' fs' ls hP hls
  obtain ⟨c0, hb0⟩ : ∃ c0, ld8 C s1.mem (272730423296 + (nw c &&& 4095)) = some c0 := by
    obtain ⟨σm, mp, ep, sh, -, hW, -⟩ := hS.st.pre.open K.H.ma
    obtain ⟨o, o1, -⟩ := hW.fix.ot (c % 4096) (Nat.mod_lt _ (by decide))
    have e2 : otA (c % 4096) = 272730423296 + (nw c &&& 4095) := by
      apply BitVec.eq_of_toNat_eq
      rw [otA_nat (Nat.mod_lt _ (by decide)), BitVec.toNat_add, BitVec.toNat_and, nw_toNat (by omega), show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (272730423296 : W).toNat = 272730423296 from rfl]; omega
    exact ⟨o, by rw [← e2]; exact o1⟩
  dsimp only [srDefn]
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact fl1) (wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => wp_pure hn) fun _ => wp_pure hn))
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact q.nlps.1) (wp_ev (by exact l1) (wp_ite (fun q1 => ?_) fun _ => wp_pure hn)))
  refine wp_ev (a := c0) (by exact hb0) (wp_ite (fun _ => ?_) fun _ => wp_pure hn)
  exact defDelta_wp (hk := hk) K hS hc hkc hls hls' (nw_inj q.nlps.2 l2 q1) hQ

/-- **A recursor** whose family is never a proposition: ι, or the step ends. -/
theorem srRec_wp (K : RC) {kn na sp r tr hk n e : W} {s1 : St σ} (h : CI kn na sp tr n e s1) (hk6 : kn = 6) {Q : SR → St σ → Prop} (hQ : CQ Q) (hn : ∀ {s' : St σ}, CI kn na sp tr n e s' → Q (.norm [kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (srRec C [kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, rfl, rfl⟩ := h
  have hP := hS.st.pre.pre
  have hhi := hS.top.hi
  have hbb := hS.hb
  have hlo := K.bt.lo
  have hl := hS.stk.len
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
  have hkc : (fs'.ct c).kind = 6 := nw_inj (by have := q.kind.2; omega) (by decide) hk6
  obtain ⟨g1, -, -, g2, -⟩ := q.recu hkc
  dsimp only [srRec]
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact g2) (wp_ite (fun q1 => wp_popS ?_) fun _ => wp_pure (hn h0)))
  have hlt : (fs'.ct c).mi < ws.length := by
    have q1 : nw (fs'.ct c).mi < nw ws.length := q1
    rw [BitVec.lt_def, nw_toNat g1, nw_toNat (by omega)] at q1; exact q1
  obtain ⟨f0, hf0⟩ : ∃ f0, ws[(fs'.ct c).mi]? = some f0 := ⟨_, List.getElem?_eq_getElem hlt⟩
  have es : b' - 4 - nw (fs'.ct c).mi <<< (2 : Nat) = stA b' (fs'.ct c).mi := stA_sub (by omega) (by omega)
  refine wp_callC hS.clk (fun _ => m_free_wp K.H hP.dec hc hkc) ?_
  rintro fr s2 hc2 rfl
  have hS2 := hS.same (s2 := s1.dec) rfl rfl (Nat.sub_le _ _)
  refine wp_ite (fun _ => wp_pure (hn ⟨ty', b', I', fs', ws, Ds, c, ls, hS2, hc, hls, hls', rfl, rfl, rfl, rfl, rfl⟩)) fun _ => ?_
  obtain ⟨a1, m0, a2, a3⟩ := hS2.arg hf0
  refine wp_ev (a := f0) (by show ld32 C s1.dec.mem (b' - 4 - nw (fs'.ct c).mi <<< (2 : Nat)) = _; rw [es]; exact a1) (wp_popS ?_)
  refine wp_seqI (fun ys s3 => ∃ f ty3 I3 fs3 M, ys = [f, b' - 4 - nw (fs'.ct c).mi <<< (2 : Nat), fr, nw (fs'.ct c).mi, nw (fs'.ct c).kind, nw ws.length, b', r, tr, base, hk, nw c, nw ls] ∧
    RS ty3 b' I3 fs3 s3 ws Ds (.app (.const (fs3.atoms.name c) (fs3.atoms.lvls ls)) Ds) tr ∧ fs3.ct = fs'.ct ∧ ls < fs3.atoms.nls ∧ RefM ty3.pool.ms.at_ I3 fs3 f M ∧ Fact fs3 m0 M)
    (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨f0, ty', I', fs', m0, rfl, hS2, rfl, hls, a3, .refl _ _⟩) ?_
  · refine wp_callC hS2.clk (fun hc' => by
      rw [Fd_mforce hctx]
      exact K.M.force v0 ty' b' s1.dec.dec I' fs' f0 m0 (hS2.ini K hc') a3 ((hS2.rea K).arg (List.mem_of_getElem? a2))) ?_
    rintro f s3 hc3 ⟨ty3, I3, fs3, hm, M, r1, r2⟩
    obtain ⟨hS3, hls3, hct⟩ := hS2.conC hls hc3 hm
    exact wp_pure ⟨f, ty3, I3, fs3, M, rfl, hS3, hct, hls3, r1, r2⟩
  rintro ys s3 ⟨f, ty3, I3, fs3, M, rfl, hS3, hct, hls3, r1, r2⟩
  refine wp_callC hS3.clk (fun _ => by
    have := m_iota_wp (Sx := Sx) (v0 := v0) (base := base) (s := s3.dec) K.H hS3.st.pre.dec hc (by rw [hct]; exact hkc) hls3 hls' r1 (by rw [hct]; exact a2) r2 hS3.stk hS3.hb K.bt hS3.refs
    rw [hct] at this; exact this) ?_
  rintro x s4 hc4 (⟨rfl, ty4, I4, fs4, hm⟩ | ⟨ty4, b4, I4, fs4, n', ii, l', x0, hm, eb, hn', g1, g2, g3, g4⟩)
  · obtain ⟨hS4, hls4, hct4⟩ := hS3.conC hls3 hc4 hm
    refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
    exact hn ⟨ty4, b', I4, fs4, ws, Ds, c, ls, hS4, hc, hls4, hls', rfl, rfl, rfl, rfl, by rw [hct4, hct]⟩
  · have hS4 := hS3.move (kb := base) (Ds2 := Ds.drop ((fs'.ct c).mi + 1)) hc4 hm (Nat.le_refl _) g3 (by rw [List.length_drop]; omega) (Cur2 := .app (clo (absN fs4.atoms fs4.nodes n') (fs4.atoms.inst ii) l') (Ds.drop ((fs'.ct c).mi + 1))) ?_ g4
    · exact wp_ite (fun q => absurd q x0) fun _ => wp_ev (by exact g1) (wp_pure (hQ.cont (kn := nw (fs'.ct c).kind) (na := nw ws.length) (sp := b') (r := r) ⟨ty4, b4, I4, fs4, _, _, 0, _, hS4, rfl, .node ⟨n', ii, l', hn', rfl, g2, rfl⟩⟩))
    · have hR := hm.refs hS3.wf hS3.refs
      exact ⟨by rw [List.length_drop, List.length_drop, hR.1], fun j w V q q' => hR.2 (_ + j) w V (by rwa [List.getElem?_drop] at q) (by rwa [List.getElem?_drop] at q')⟩

/-- **A constant.** -/
theorem srConst_wp (K : RC) {hkn : Nat} {r tr n e : W} {s1 : St σ} (h : RI tr (nw hkn) n e s1) (h2 : nw hkn ≠ 0) (h1 : nw hkn ≠ 1) {Q : SR → St σ → Prop} (hQ : RQ Q) :
    wp (srConst C [r, tr, base, nw hkn, n, e]) Q X s1 := by
  obtain ⟨ty', b', I', fs', ws, Ds, hkm, Hd, hS, ek, hH⟩ := h
  cases hH with
  | node _ => exact absurd ek h2
  | ref _ => exact absurd ek h1
  | @const _ c ls hk hc hls hls' =>
    have hP := hS.st.pre.pre
    have hhi := hS.top.hi
    have hbb := hS.hb
    have hlo := K.bt.lo
    have eS : SSE = 148176367616 := rfl
    have eB : SSBn = 143881404416 := rfl
    obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
    have ena : (b' - base) >>> (2 : Nat) = nw ws.length := stk_cnt hbb (by omega)
    have hCI : CI (nw (fs'.ct c).kind) ((b' - base) >>> (2 : Nat)) b' tr (nw c) (nw ls) s1 := ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, ena, rfl⟩
    have hQ' : CQ (popQ (fun vs => vs.tail.tail.tail) Q) := ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
    dsimp only [srConst]
    refine wp_ev (a := b') (by exact hP.ss.1) (wp_ev (a := w) (by exact w1) (wp_ev (by exact q.kind.1) (wp_popS ?_)))
    refine wp_seqI (fun ys s2 => ys = [nw (fs'.ct c).kind, (b' - base) >>> (2 : Nat), b', r, tr, base, nw hkn, nw c, nw ls] ∧ CI (nw (fs'.ct c).kind) ((b' - base) >>> (2 : Nat)) b' tr (nw c) (nw ls) s2)
      (wp_ite (fun q2 => srDefn_wp K hCI q2 ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ ⟨rfl, hCI⟩) fun _ => wp_pure ⟨rfl, hCI⟩) ?_
    rintro ys s2 ⟨rfl, h⟩
    refine wp_seqI (fun ys s2 => ys = [nw (fs'.ct c).kind, (b' - base) >>> (2 : Nat), b', r, tr, base, nw hkn, nw c, nw ls] ∧ CI (nw (fs'.ct c).kind) ((b' - base) >>> (2 : Nat)) b' tr (nw c) (nw ls) s2)
      (wp_ite (fun q6 => srRec_wp K h q6 ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => ⟨rfl, h⟩) fun _ => wp_pure ⟨rfl, h⟩) ?_
    rintro ys s2 ⟨rfl, h⟩
    exact constObj_wp K h hQ'

/-- **The loop's body.** -/
theorem srBody_wp (K : RC) {r tr hk n e : W} {s1 : St σ} (h : RI tr hk n e s1) {Q : SR → St σ → Prop} (hQ : RQ Q) : wp (srBody C [r, tr, base, hk, n, e]) Q X s1 := by
  have h0 := h
  obtain ⟨-, -, -, -, -, -, hkn, -, -, rfl, -⟩ := h
  have hQ' : ∀ J : List W → St σ → Prop, RQ (midQ J Q) := fun J => ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
  refine wp_seqI (fun ys s2 => ys = [r, tr, base, nw hkn, n, e] ∧ nw hkn ≠ 0 ∧ s2 = s1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, q, rfl⟩) ?_
  · have q : nw hkn = 0 := q
    rw [q] at h0 ⊢
    exact srNode_wp K h0 (hQ' _)
  rintro ys s2 ⟨rfl, q0, rfl⟩
  refine wp_seqI (fun ys s3 => ys = [r, tr, base, nw hkn, n, e] ∧ nw hkn ≠ 1 ∧ s3 = s2) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, q, rfl⟩) ?_
  · have q : nw hkn = 1 := q
    rw [q] at h0 ⊢
    refine wp_seqI (fun ys s3 => ∃ n, ys = [r, tr, base, 1, n, e] ∧ RI tr 1 n e s3) (srEnter_wp K h0 ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩ fun h => ⟨_, rfl, h⟩) ?_
    rintro ys s3 ⟨n, rfl, h⟩
    exact refRest_wp K h (hQ' _)
  rintro ys s3 ⟨rfl, q1, rfl⟩
  exact srConst_wp K h0 q0 q1 hQ
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N : Nat}

/-- **`m_srun`.** -/
theorem srun_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N)
    {v0 : Nat} {ty : Gh} {b base : W} {s : St σ} {I : IdMap} {fs : State} {hk : Nat} {w n e : W} {ws : List W} {Hd : NM.Val} {Ds : List NM.Val}
    (hN : s.clock ≤ N) (hM : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hv0 : VOK fs v0) (hw : w.toNat = hk + 16 * ws.length) (hH : HeadM ty.pool.ms.at_ I fs hk n e Hd) (hS : Stk C s.mem b ws)
    (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) (hrea : Rea v0 fs (.app Hd Ds)) :
    wp (Nm.l_m_srun C w n e) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty s I fs base (RedR (.app Hd Ds))) X s := by
  have hP := hM.pre
  have hhi := hP.top.hi
  have hlo := hbt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have K : RunC (X := X) hctx hD hX T Sx nn N v0 base (.app Hd Ds) fs Lp Rl := ⟨H, wg, M, hv0, hP.wf, hrea, hbt⟩
  have hk4 : hk < 16 := by cases hH with
    | node _ => decide
    | ref _ => decide
    | const h _ _ _ => omega
  unfold Nm.l_m_srun
  show wp (Nm.s_m_srun C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_srun]
  have hl : ws.length < 2 ^ 31 := by omega
  have e4 : (w >>> (4 : Nat)).toNat = ws.length := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw]; omega
  have hst : RSt hctx hD hX T Sx nn N v0 base (.app Hd Ds) ty s.mem s.ffi I fs ty b I fs s ws Ds (.app Hd Ds) 0 := ⟨hN, (hM.same (Sx := Sx) (v0 := v0) b rfl rfl).low (by omega), hS, hb, hR, .refl _ _, .nil⟩
  refine wp_ev (a := b) (by exact hP.ss.1) ?_
  apply wp_retS
  refine wp_seqI (fun ys s2 => s2 = s ∧ ys = [base, nw hk, n, e]) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · have q0 : ws.length = 0 := by rw [← e4, show w >>> (4 : Nat) = 0 from q]; rfl
      rw [show b = base from BitVec.eq_of_toNat_eq (by rw [hb, q0]; rfl), show w = nw hk from BitVec.eq_of_toNat_eq (by rw [hw, q0, nw_toNat (by omega)]; rfl)]
    · have e5 : b - (w >>> (4 : Nat)) <<< (2 : Nat) = base := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e4]; have := base.isLt; omega
      have e6 : w &&& 15 = nw hk := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hw, show (15 : W).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega
      rw [e5, e6]
  rintro ys s2 ⟨rfl, rfl⟩
  refine wp_popS (wp_seqI (fun ys s3 => ∃ r tr hk n e, ys = [r, tr, base, hk, n, e] ∧ RunE hctx hD hX T Sx nn N v0 base (.app Hd Ds) ty s2.mem s2.ffi I fs r tr s3) ?_ ?_)
  · refine wp_while (fun ys s3 => ∃ r tr hk n e, ys = [r, tr, base, hk, n, e] ∧ RunI hctx hD hX T Sx nn N v0 base (.app Hd Ds) ty s2.mem s2.ffi I fs tr hk n e s3) ?_ ⟨_, 0, _, n, e, rfl, ty, b, I, fs, ws, Ds, hk, Hd, hst, rfl, hH⟩
    rintro ys s3 ⟨r, tr, hk, n, e, rfl, ty', b', I', fs', ws', Ds', hkn, Hd', g1, g2, g3⟩
    exact ⟨1, rfl, fun q => absurd q (by decide), fun _ => srBody_wp K ⟨ty', b', I', fs', ws', Ds', hkn, Hd', g1.dec, g2, g3⟩ ⟨fun h => ⟨_, _, _, _, _, rfl, h⟩, fun h => ⟨_, _, _, _, _, rfl, h⟩⟩⟩
  rintro ys s3 ⟨r, tr, hk, n, e, rfl, ty', I', fs', R, -, hm, hr, hF, -⟩
  exact wp_pure ⟨ty', I', fs', hm, R, hr, hF⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.srun_wp
