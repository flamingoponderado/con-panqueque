import ConPanqueque.Lift.Trial.GtMid

/-!
# Trial: `pk_value` at a gated name

**`pk_gated_wp`**: a definition or an opaque constant whose name con-leche treats specially.  The engine's run is that of the same record at a numeric name; the gate adds what the name asks for, and both together are the
semantic step `Oth2`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (defnC)
open NM (ValueRows)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN CtOK kindOf Bnd NR recStart QP2 Oth2)

variable {σ : Type}

theorem gt_special {n : Name} (h : natOpName n = true) : NM.L2.special n = true := by
  have k : ∀ n ∈ gtNm, NM.L2.special n = true := by decide +kernel
  exact k _ (gtNm_mem h)

universe w
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {V : Type w} [ConLeche.SetTheory V]
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pk_value`**, at a name with a gate. -/
theorem pk_gated_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : cmp.OK)
    (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (h : FInv hctx hA (hE 11) slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn) (hv : vn < nn)
    {kd lpp rk fl : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 133143986176 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 133211095040)
    (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) (hEv : Ev3 C env s.mem) (hng : (kd = 2 ∧ natOpName (fs.atoms.name c) = true) ∨ (kd = 7 ∧ fs.atoms.name c ∈ reduceOpNames)) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    {cv : ConstantVal} {value : Expr} {D : Declaration} {ci : ConstantInfo} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hval : value = absN fs.atoms fs.nodes vn)
    (hD : ∀ gt, gt ≠ 0 → NamesR (fs.atoms.name c) kd gt → GtC cv value kd gt rk fl D ci) :
    wp (Nm.l_pk_value C (nw c) (I.N tn) (I.N vn) kd lpp (nw xs.length) rk fl) (fun _ s' => env.find? cv.name = none ∧ ∃ g' L, Oth2 V env g D (env.consC ci) g' L ∧ SameF s.ffi s'.ffi ∧
      (∀ q, AreaG q → ¬ ChgP q → ¬ QuW q → ¬ GtWr q → ¬ InW q → s'.mem q = s.mem q) ∧ ∃ Q : Bst (⟨hctx, hA, hE, cmp, nnm, env.consC ci⟩ : Gx σ C X) g' s', nn ≤ Q.nn ∧ (∀ n, n < nn → Q.I.N n = I.N n) ∧ Q.fs.atoms.name = fs.atoms.name ∧
        (∀ n, n < nn → absN Q.fs.atoms Q.fs.nodes n = absN fs.atoms fs.nodes n) ∧ PinC C s'.mem Q.fs.atoms Q.fs.nodes Q.I Q.nn nnm Q.S.nm ∧ Ev3 C (env.consC ci) s'.mem) X s := by
  have hB := h.bB
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have ec : (nw c).toNat = c := nw_toNat (by omega)
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have wn := watch_nat hcn
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  obtain ⟨ek, hek⟩ : ∃ ek : W, ek = if kd = 7 then 1 else kd := ⟨_, rfl⟩
  have ek3 : ek ≠ 3 := by rw [hek]; rcases hng with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have enm : nms fs.atoms (xs.map nw) = xs.map fs.atoms.name := by
    unfold nms; rw [List.map_map]
    exact List.map_congr_left fun x hx => by show fs.atoms.name (nw x).toNat = _; rw [nw_toNat (by have := hxs' x hx; omega)]
  have hlp : ∀ w ∈ xs.map nw, w.toNat < nnm := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    rw [nw_toNat (by have := hxs' x hx; omega)]; exact hxs x hx
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B := fun n q => ⟨by have := h.hi n q; omega, h.hi n q⟩
  have hK : LitK fs.atoms := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, L⟩ := hp0.evm.lvl.2.2
    refine fun k x hx => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rcases e with rfl | rfl
      · exact ⟨_, L.natV x ((L.nat x).1 hx)⟩
      · obtain ⟨a, b⟩ := (L.big x).1 hx; exact ⟨_, L.bigV x a b⟩
    · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.str x).1 hx; obtain ⟨z, z1, -⟩ := L.strV x a b d; exact ⟨z, z1⟩
    · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.byt x).1 hx; obtain ⟨z, z1, -⟩ := L.bytV x a b d; exact ⟨z, z1⟩
  -- a term of a node, after some tests
  have den0 := den_of_rep hA hp0.evm.nod h.pre.wf.nodes hh h.mono
  have pden : ∀ {s1 : St σ} {N t}, PStep s.mem s1.mem → Den C s.mem fs.atoms B N t → Den C s1.mem fs.atoms B N t := fun p d =>
    d.keep (.refl _) (Nat.le_refl _) fun N h1 h2 _ => by obtain ⟨e1, e2, e3, e4, -⟩ := p.node hA h1 h2; exact ⟨e1, e2, e3, e4⟩
  have pgo : ∀ {m1 : W → W} {q : W}, PStep s.mem m1 → 115964116992 ≤ q.toNat → q.toNat < 179048546304 → (q.toNat < 120259084288 ∨ 120393302016 ≤ q.toNat) → m1 q = s.mem q := fun p a b c => p.same fun x => by have := x.num; omega
  have pL : ∀ {s1 : St σ}, PStep s.mem s1.mem → LpA C s1.mem lpp (nw xs.length) (xs.map nw) := fun p => by
    refine ⟨⟨hL.ids.1, fun i hi => ?_⟩, hL.len, hL.al, hL.lo, hL.hi⟩
    have e := ad4_toNat (p := lpp) (i := i) (by have := hL.ids.1; omega)
    have hi' : i < xs.length := by rwa [List.length_map] at hi
    have := hL.al
    exact (ld32_congr (by omega) (pgo p (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))).trans (hL.ids.2 i hi)
  show wp (Nm.s_pk_value C _ _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_value]
  refine wp_ev (a := s.mem 68719484768) (ld64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  refine wp_retS ?_
  refine wp_seqI (fun vs s' => vs = [nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · -- a gated name is watched: its owner's check is done here too
    obtain ⟨pw, w1, w2⟩ := h.nam.watch c hc
    refine wp_ev w1 (wp_ite (fun e => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    obtain ⟨e1, e2⟩ := w2 e
    rcases hng with ⟨-, g⟩ | ⟨-, g⟩
    · simp [NM.L2.special, g] at e1
    · simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false] at g
      exact absurd (by rcases g with g | g <;> rw [g] <;> decide) e2
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_call ((pk_names_wp (s := s.dec) hctx hA hE (hP.cellK h.nam hc) h.nam hc).imp (fun al s1 h1 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨⟨m1, f1⟩, hR⟩ := h1
  have m1 : s1.mem = s.mem := m1
  have f1 : s1.ffi = s.ffi := f1
  have al0 : al ≠ 0 := by
    rintro rfl
    rcases hR with ⟨-, h1, -, h3⟩ | ⟨h0, -⟩
    · rcases hng with ⟨-, h⟩ | ⟨-, h⟩
      · rw [gt_special h] at h1; exact nomatch h1
      · exact h3 h
    · exact h0 rfl
  have hC := hD al al0 hR
  have k1 : Kst C fs.atoms B env s s1 := by
    have e : ∀ q, ¬ Scr q → s1.mem q = s.mem q := fun q _ => by rw [m1]
    exact ⟨by rw [f1]; exact .refl _, .scr e, h.fr.scr hA hB e, fun q _ => by rw [m1]⟩
  clear m1 f1
  have sweep : ∀ n, n < nn → wp (Fd C Nm.prog (nm [102, 101, 95, 111, 107, 95, 115, 119, 101, 101, 112]) [I.N n]) (fun _ s' => Kst C fs.atoms B env s s') X s1.dec := fun n hn => by
    unfold Fd
    rw [Nm.F_fe_ok_sweep hctx]
    refine (sweep_wp hctx hA hK (s := s1.dec) (hh n hn).1 k1.fr.dep fun N h1 h2 => ?_).imp (fun _ s' q => k1.chk (by rw [q.1]; exact .refl _) q.2.1.chk (k1.fr.okStep hA q.2.1 q.2.2.1)) fun _ _ _ x => x
    obtain ⟨t', ht'⟩ := h.dens N h1 (by have := (hh n hn).2; omega)
    exact ⟨_, pden (s1 := s1) k1.st ht'⟩
  refine wp_popS (wp_seqI (fun vs s' => vs = [al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ Kst C fs.atoms B env s s')
    (wp_ite (fun _ => wp_call ((sweep vn hv).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) fun _ => wp_call ((sweep tn ht).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s2 ⟨rfl, k2⟩
  nrm
  refine wp_seqI (fun vs s' => vs = [al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ Kst C fs.atoms B env s s' ∧ HdN env cv) ?_ ?_
  · unfold Fd
    rw [Nm.F_pk_const_syn hctx]
    refine wp_call ((const_syn_wp hctx hA hK hE (s := s2.dec) (Lp := xs.map nw) (nn := nnm) (c := nw c) (h.drop.same k2.sf) k2.fr (pden (s1 := s2) k2.st (den0 tn ht)) (pL (s1 := s2) k2.st)
      (h.nam.move rfl fun q q1 q2 => pgo k2.st (by omega) (by omega) (by omega)) (by rw [ec]; exact hc) hlp).imp (fun _ s' q => wp_pure ⟨rfl, k2.chk q.1 q.2.1 q.2.2.1, ?_⟩) fun _ _ _ x => wp_throw x)
    have := q.2.2.2; rw [ec, enm] at this; rw [hcv]; exact ⟨this.1, Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq this.2.2.1), this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  rintro vs s3 ⟨rfl, k3, hH⟩
  nrm
  refine wp_popS (wp_seqI (fun vs s' => vs = [ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s3) (wp_ite (fun q => wp_pure ⟨by rw [hek, ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [hek, ite_eq_right q], rfl⟩) ?_)
  rintro vs s3 ⟨rfl, rfl⟩
  nrm
  unfold Fd
  rw [Nm.F_pk_term_syn hctx]
  refine wp_call ((term_syn_wp hctx hA hK (hE 11) (s := s3.dec) (Lp := xs.map nw) (h.drop.same k3.sf) k3.fr (pden (s1 := s3) k3.st (den0 vn hv)) (pL (s1 := s3) k3.st)).imp (fun w s4 q => ?_) fun _ _ _ x => wp_throw x)
  have k4 := k3.chk q.1 q.2.1 q.2.2.1
  refine wp_popS (wp_seqI (fun vs s' => vs = [w, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s4 ∧ w = 0) (wp_ite (fun q0 => wp_pure ⟨rfl, rfl, q0⟩) fun _ => ?_) ?_)
  · -- the value is bad
    refine wp_call ((sort_zero_wp hcmp (hE 1) hXp (h.step (s' := s4.dec) k4.sf k4.st k4.fr) ht (by have := hH.nofvar; rw [hcv] at this; exact this)).imp (fun w1 s' q => ?_) fun _ _ _ x => wp_throw x)
    refine wp_popS (wp_seqI (fun _ _ => True) (wp_ite (fun _ => wp_call (q.imp (fun _ _ _ => wp_ite (fun _ => wp_throw (hE _ _)) fun _ => wp_pure trivial) fun _ _ _ x => wp_throw x)) fun _ => wp_pure trivial) fun _ _ _ => wp_throw (hE _ _))
  rintro vs s4 ⟨rfl, rfl, w0⟩
  try nrm
  have hV : NM.valueB env cv value = true := by
    have := value_of (cv := cv) (v := value) (env := env) (by rw [hcv, hval]; have := q.2.2.2 w0; rw [enm] at this; exact this)
    exact this
  have gv := NM.valueB_sound hV
  obtain ⟨k0, hg0⟩ := hH.num
  -- `nm_check`
  refine wp_seqI (fun vs s' => vs = [w, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ SameF s4.ffi s'.ffi ∧ (∀ q, AreaG q → s'.mem q = s4.mem q) ∧
      ∃ S' ty' b' I' fs0 fs' c', FInv hctx hA (hE 11) slot cmp B nnm env S' Lp Rl nn ty' b' s' I' fs' fs' [] c' ∧ I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ S'.nm = S.nm ∧ Bnd g fs0 ∧
        (∃ seg, NM.L2.Rec2G (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' ⟨NM.L2.numNm k0, cv.levelParams, cv.type⟩ value false seg) ∧ (∀ n, n < nn → NR fs' n (absN fs.atoms fs.nodes n))) ?_ ?_
  · have h6 := h.step k4.sf k4.st k4.fr
    rw [Nm.F_nm_check hctx]
    refine wp_call ((nm_check_wp hA hcmp hz (hE 1) hXp h6.pre.dec h6.lt h6.inj h6.stat.stat ht hv).imp (fun _ s7 a => wp_pure ?_) fun _ _ _ x => wp_throw x)
    obtain ⟨a1, fs0, fs', I', ty', b', c', a2, ⟨a3, a4, a5, a6⟩, a7, a8, a9, a10, a11, a12, a13, a14⟩ := a
    obtain ⟨o1, o2⟩ := h6.after (fs' := fs0) a3 a4 a5 a6
    rw [decide_eq_false ek3] at a7
    obtain ⟨N, seg, mh, mhl, hr⟩ := a7
    have r : NM.L2.Rec2G (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' ⟨NM.L2.numNm k0, cv.levelParams, cv.type⟩ value false seg :=
      ⟨hg0, ⟨gv.closed, gv.nofvar, gv.lps, gv.resolve⟩, tn, vn, N, N, N, mh ++ [], o1, by rw [hcv]; exact o2 tn ht, by rw [hval]; exact o2 vn hv, hr (N, N) (Nat.le_refl _) (Nat.le_refl _) []⟩
    have bg := h.near.bnd a2
    have hc0 : ∃ t, NM.L2.Carry env fs0 t := by
      obtain ⟨t, hc⟩ := h.car
      obtain ⟨hI0, t0, -, -, hT0⟩ := bg.rel hc
      exact ⟨t0, hI0, env, NM.L2.EnvLe.refl _, hT0⟩
    have h7 := h6.check a1 a14 a8 a9 a10 a11 a12 a13 (r.carry (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok hcmp hc0)
    exact ⟨rfl, a1, a14, _, ty', b', I', fs0, fs', c', h7, a12, a9, a8.name, rfl, bg, ⟨seg, r⟩, (h6.after a8 a9 a10 a11).2⟩
  rintro vs s8 ⟨rfl, f8, m8, S', ty', b', I', fs0, fs', c', h8, a12, a9, an, sn, bg, ⟨seg, r⟩, nr⟩
  -- the front end's memory so far
  have so : ∀ q : W, AreaG q → ¬ ChgP q → s8.mem q = s.mem q := fun q q1 q2 => by
    by_cases hq : Prs q
    · exact (m8 q q1).trans (k4.pr q hq)
    · have q2 : ¬ Chg q := fun x => q2 ⟨x, hq⟩
      exact (m8 q q1).trans (k4.st.same q2)
  have ab' : ∀ n, n < nn → absN fs'.atoms fs'.nodes n = absN fs.atoms fs.nodes n := fun n hn => (nr n hn).2
  have hP8 : PinC C s8.mem fs'.atoms fs'.nodes I' nn nnm S'.nm := hP.grow (fun q hq => so q (by unfold PinA at hq; unfold AreaG; omega) fun x => by have := x.num; unfold PinA at hq; omega) an (Nat.le_refl _) ab' (fun n _ => by rw [a12]) fun p ps x => by rw [sn]; exact x
  have hE8 : Ev3 C env s8.mem := hEv.keep hA hEv.of fun q hq => so q (by unfold AreaG; omega) fun x => by have := x.num; omega
  have hL8 : LpA C s8.mem lpp (nw xs.length) (xs.map nw) := by
    refine ⟨⟨hL.ids.1, fun i hi => ?_⟩, hL.len, hL.al, hL.lo, hL.hi⟩
    have e := ad4_toNat (p := lpp) (i := i) (by have := hL.ids.1; omega)
    have hi' : i < xs.length := by rwa [List.length_map] at hi
    have := hL.al
    exact (ld32_congr (by omega) (so _ (by unfold AreaG; rw [align8_toNat]; omega) fun x => by have := x.num; rw [align8_toNat] at this; omega)).trans (hL.ids.2 i hi)
  have hlen : xs.length < 2 ^ 28 := by omega
  let G : Gx σ C X := ⟨hctx, hA, hE, cmp, nnm, env⟩
  let Q0 : Bst G fs' s8 := ⟨slot, B, S', Lp, Rl, nn, ty', b', I', fs', [], c', h8⟩
  have key := gtMd_wp (V := V) (G := G) ⟨hcmp, hz, hXp⟩ Q0 (w := w) (tn := tn) (vn := vn) (c := c) (ek := ek) hP8 hE8 hL8 hcn c00 ht hv hxs' hlen p1 p2 hfl hf hf8 (by
    show cv = ⟨fs'.atoms.name c, xs.map fs'.atoms.name, absN fs'.atoms fs'.nodes tn⟩
    rw [an, ab' tn ht]; exact hcv) (by show value = absN fs'.atoms fs'.nodes vn; rw [ab' vn hv]; exact hval) hH gv hC hek
  rw [← a12]
  refine (show wp (gtMd C _) _ _ _ from key).imp (fun r s' hr => ?_) fun _ _ _ x => x
  cases r with
  | retv r0 =>
    obtain ⟨g', sg, P, q1, q2, q3, q4, Q, q5, q6, q7, q8, q9, q10⟩ := (show GtR V Q0 D cv value (env.consC ci) s' from hr)
    refine ⟨hH.fresh, g', _, ⟨_, ((QP2.bnd bg).seq (QP2.recG (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok hcmp r)).seq q1 |>.mono fun m _ x => ⟨x.1.2.1, x.2⟩, q2⟩, (k4.sf.trans f8).trans q3,
      fun q a1 a2 a3 a4 a5 => (q4 q a1 a3 a4 a5).trans (so q a1 a2), Q, q5, fun n hn => (q6 n hn).trans (by show I'.N n = _; rw [a12]), q7.trans an, fun n hn => (q8 n hn).trans (ab' n hn), q9, q10⟩
  | _ => exact hr.elim
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_gated_wp
