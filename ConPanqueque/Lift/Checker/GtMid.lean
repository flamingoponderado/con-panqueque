import ConPanqueque.Lift.Checker.GtHdr

/-!
# a gated name, from the engine's answer to the end

**`gtMd_wp`**: the gate of the name runs with the pins at hand, then the constant is stored.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (defnC)
open ConLeche.Model NM
open NM (hintRank HeaderG ValueGuards ValueRows)
open NM.L2 (State Atoms CtOK absN kindOf NR hintReg QP2)

variable {σ : Type}

/-- The words of a gate, by their addresses. -/
def GtWr (q : W) : Prop := q.toNat = 68719483224 ∨ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) ∨ q.toNat = 68719478160 ∨
  (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) ∨ (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨
  (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) ∨ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 32) ∨ (68719478872 ≤ q.toNat ∧ q.toNat < 68719478912) ∨ (68719478288 ≤ q.toNat ∧ q.toNat < 68719478304) ∨
  (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∨ (300647972864 ≤ q.toNat ∧ q.toNat < 300648014336) ∨ (300647743744 ≤ q.toNat ∧ q.toNat < 300647841792)

theorem DgW.num {q : W} (h : DgW q) : GtWr q := by
  have cell : ∀ w : W, q = w → q.toNat = w.toNat := fun w e => by rw [e]
  unfold GtWr
  rcases h with (((h | h) | h | h) | h | h | h) | h | h
  · rcases h with h | (h | h) | h
    · have := h.num; omega
    · have := rwOwn_num h; omega
    · have := pnOwn_num h; omega
    · omega
  · have e := cell _ h; rw [show (68719478888 : W).toNat = 68719478888 from rfl] at e; omega
  · rcases h with h | h | h
    · have e := cell _ h; rw [show (68719478288 : W).toNat = 68719478288 from rfl] at e; omega
    · have e := cell _ h; rw [show (68719478296 : W).toNat = 68719478296 from rfl] at e; omega
    · have := ownXO h; omega
  · unfold DmW at h; omega
  · unfold StaW at h; omega
  · unfold GtPW at h; omega
  · unfold BuW at h; omega
  · unfold VtW at h; omega
  · rcases h with h | h
    · have e := cell _ h; rw [show (68719478872 : W).toNat = 68719478872 from rfl] at e; omega
    · have e := cell _ h; rw [show (68719478880 : W).toNat = 68719478880 from rfl] at e; omega

/-- The gates of a name, and the end of `pk_value`; the locals as in `gtTl`. -/
noncomputable def gtMd (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 3 0 = 0 then PM.pure (SR.norm x)
    else PM.upd (fun x => st64 C x 68719478904 1)
      ((if x.getD 3 0 = 5 then (Fd C Nm.prog (nm [112, 103, 95, 114, 101, 100, 117, 99, 101]) [x.getD 4 0, x.getD 5 0, x.getD 6 0, x.getD 8 0, x.getD 9 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw
        else (Fd C Nm.prog (nm [112, 103, 95, 100, 101, 102, 110, 95, 103, 97, 116, 101, 115]) [x.getD 3 0, x.getD 4 0, x.getD 5 0, x.getD 6 0, x.getD 9 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        PM.upd (fun x => st64 C x 68719478904 0) (PM.pure (SR.norm x)))).seqS fun x => gtTl C x

/-- What a gated record is. -/
inductive GtC (cv : ConstantVal) (value : Expr) (kd gt rk fl : W) : Declaration → ConstantInfo → Prop
  | defn (hint : ReducibilityHint) (hk : kd = 2) (h0 : gt ≠ 0) (h5 : gt ≠ 5) (hc : ClsN cv.name gt) (hop : natOpName cv.name = true) (hr : rk = rkW (hintRank hint)) (hb : ∀ r, hintRank hint = some r → r < 18446744073709551615)
      (hg : fl &&& 1 = 0 ↔ hintReg hint = false) : GtC cv value kd gt rk fl (.defnDecl cv value hint) (defnC cv value hint)
  | red (hk : kd = 7) (h5 : gt = 5) (hr : cv.name ∈ reduceOpNames) : GtC cv value kd gt rk fl (.opaqueDecl cv value) (.axiomInfo cv)

universe w

/-- **A gated record has been accepted**, once the engine has shown `ValueRows`. -/
def GtR {C : Ctx} {X : MlS → W → St σ → Prop} (V : Type w) [ConLeche.SetTheory V] {G : Gx σ C X} {g : State} {s : St σ} (Q0 : Bst G g s) (D : Declaration) (cv : ConstantVal) (value : Expr) (env' : Env) (s' : St σ) : Prop :=
  ∃ g' sg P, QP2 V G.env g g' sg P ∧ SemStep V G.env D env' (fun m => ValueRows m.M cv value ∧ P m) ∧ SameF s.ffi s'.ffi ∧ (∀ q, AreaG q → ¬ QuW q → ¬ GtWr q → ¬ InW q → s'.mem q = s.mem q) ∧
    ∃ Q : Bst { G with env := env' } g' s', Q0.nn ≤ Q.nn ∧ (∀ n, n < Q0.nn → Q.I.N n = Q0.I.N n) ∧ Q.fs.atoms.name = Q0.fs.atoms.name ∧ (∀ n, n < Q0.nn → absN Q.fs.atoms Q.fs.nodes n = absN Q0.fs.atoms Q0.fs.nodes n) ∧
      PinC C s'.mem Q.fs.atoms Q.fs.nodes Q.I Q.nn G.nnm Q.S.nm ∧ Ev3 C env' s'.mem

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {G : Gx σ C X} {g : State} {s : St σ} {V : Type w} [ConLeche.SetTheory V]

theorem sco_nf {e : Expr} (h1 : e.looseBVarsBounded 0 = true) (h2 : e.hasFvar = false) (d : Nat) : NM.Sco d e := ⟨Expr.fvarsBelow_mono (Nat.zero_le d) (ConLeche.Model.fvarsBelow_zero_of_hasFvar h2), h1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem gtMd_wp (Y : Gy G) (Q0 : Bst G g s) {cv : ConstantVal} {value : Expr} {D : Declaration} {ci : ConstantInfo} {c tn vn : Nat} {w ek gt kd lpp rk fl : W} {xs : List Nat}
    (hP : PinC C s.mem Q0.fs.atoms Q0.fs.nodes Q0.I Q0.nn G.nnm Q0.S.nm) (hEv : Ev3 C G.env s.mem) (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hcn : c < 2 ^ 27) (c00 : c ≠ 0) (ht : tn < Q0.nn) (hvn : vn < Q0.nn)
    (hxs : ∀ x ∈ xs, x < 2 ^ 27) (hlen : xs.length < 2 ^ 28) (p1 : 133143986176 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 133211095040) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    (hcv : cv = ⟨Q0.fs.atoms.name c, xs.map Q0.fs.atoms.name, absN Q0.fs.atoms Q0.fs.nodes tn⟩) (hval : value = absN Q0.fs.atoms Q0.fs.nodes vn) (hH : HdN G.env cv) (gv : ValueGuards G.env cv value)
    (hC : GtC cv value kd gt rk fl D ci) (hek : ek = if kd = 7 then 1 else kd) :
    wp (gtMd C [w, ek, ek, gt, nw c, Q0.I.N tn, Q0.I.N vn, kd, lpp, nw xs.length, rk, fl]) (retQ fun _ s' => GtR V Q0 D cv value (G.env.consC ci) s') X s := by
  have hA := G.hA
  have hE := G.hE
  have gd : C.dom (68719478904 : W) = true := hA _ (by decide) (by decide) (by decide)
  have en : (nw xs.length).toNat = xs.length := nw_toNat (by omega)
  have enm : nms Q0.fs.atoms (xs.map nw) = xs.map Q0.fs.atoms.name := by
    unfold nms; rw [List.map_map]
    exact List.map_congr_left fun x hx => by show Q0.fs.atoms.name (nw x).toNat = _; rw [nw_toNat (by have := hxs x hx; omega)]
  let Z : W → Prop := fun q => DgW q ∨ q = 68719478904
  have zn : ∀ q, Z q → GtWr q := fun q x => x.elim (fun h => h.num) fun h => by subst h; unfold GtWr; decide
  have hz : ∀ q, DgW q → Z q := fun _ x => .inl x
  have kR : Kept Z (RcR (G := G) cv c lpp (nw xs.length) (Q0.I.N tn)) := RcR.kept p1 (by rw [en]; exact p2) hL.al (fun q a b => by have := zn q b; unfold PinB PinA at a; unfold GtWr at this; omega)
    fun q a b x => by have := zn q x; unfold GtWr at this; omega
  have kD : Kept DgW (RcR (G := G) cv c lpp (nw xs.length) (Q0.I.N tn)) := kR.sub hz
  have kGa : Kept GaW (RcR (G := G) cv c lpp (nw xs.length) (Q0.I.N tn)) := kD.sub fun _ x => x.elim (fun x => .inl (.inl x)) fun x => .inr (.inl x)
  have kX : Kept (fun q => q = 68719478904) (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; subst x; revert this; decide
  have kN : Kept NoW (And2 (RcR (G := G) cv c lpp (nw xs.length) (Q0.I.N tn)) XoT) := ⟨fun Q Q' l r => ⟨kR.keep Q Q' l.no r.1, kX.keep Q Q' l.no r.2⟩⟩
  have rx : RcR cv c lpp (nw xs.length) (Q0.I.N tn) g s Q0 := ⟨hP, tn, xs.map nw, ⟨hcn, by rw [hcv], hL.ids, by rw [en, List.length_map], by rw [enm, hcv], ht, by rw [hcv]⟩, rfl⟩
  -- the flag that a gate runs
  obtain ⟨Q1, l1, -, -⟩ := Q0.scr (Z := fun q => q = 68719478904) (s' := { s with mem := upd1 s.mem 68719478904 1 }) (.refl _) (fun q hq => upd1_ne _ _ hq) fun q hq => by subst hq; exact .inl (by unfold RkW; decide)
  have l1' : Q0.Le Z Q1 := l1.mono fun _ x => .inr x
  have hB : Blt V Z (And2 (RcR cv c lpp (nw xs.length) (Q0.I.N tn)) XoT) Q0 (fun _ => True) [(Q0.I.N vn, value), (Q0.I.N tn, cv.type)] { s with mem := upd1 s.mem 68719478904 1 } :=
    ⟨g, [], Q1, .nil fun _ => trivial, l1', ⟨kR.keep _ _ l1' rx, kX.keep _ _ l1 hEv.xo⟩, fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [hval]; exact l1.den _ _ (Q0.dn hvn)
      · rw [hcv]; exact l1.den _ _ (Q0.dn ht)⟩
  have hvS := sco_nf gv.closed gv.nofvar
  have gt0 : gt ≠ 0 := by cases hC with
    | defn _ _ h0 => exact h0
    | red _ h5 => rw [h5]; decide
  -- the gate
  unfold gtMd
  refine wp_seqI (fun vs s' => vs = [w, ek, ek, gt, nw c, Q0.I.N tn, Q0.I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ ∃ P, SemStep V G.env D (G.env.consC ci) (fun m => ValueRows m.M cv value ∧ P m) ∧ EnvWF (G.env.consC ci) ∧ OfI (G.env.consC ci) ∧
      Blt V Z (And2 (RcR cv c lpp (nw xs.length) (Q0.I.N tn)) XoT) Q0 P [(Q0.I.N vn, value), (Q0.I.N tn, cv.type)] s') ?_ ?_
  · refine wp_ite (fun q => absurd q gt0) fun _ => wp_upd (m := upd1 s.mem 68719478904 1) (st64_dom gd) ?_
    refine wp_seqI (fun vs s' => vs = [w, ek, ek, gt, nw c, Q0.I.N tn, Q0.I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ ∃ P, SemStep V G.env D (G.env.consC ci) (fun m => ValueRows m.M cv value ∧ P m) ∧ EnvWF (G.env.consC ci) ∧ OfI (G.env.consC ci) ∧
      Blt V Z (And2 (RcR cv c lpp (nw xs.length) (Q0.I.N tn)) XoT) Q0 P [(Q0.I.N vn, value), (Q0.I.N tn, cv.type)] s') ?_ ?_
    · cases hC with
      | defn hint hk h0 h5 hc hop hr hb hg =>
        refine wp_ite (fun q => absurd q h5) fun _ => wp_call ((defn_gates_wp Y hint (n := xs.length) hz hvS gv.nofvar hcn (by rw [hcv]) h0 hc (by omega) (by rw [hcv]; exact List.length_map ..) (hB.dec) (List.mem_cons_self ..)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))).imp (fun _ s' ⟨h1, h2⟩ => wp_pure ⟨rfl, fun m => GateSem m.M G.env cv value hint, ?_, ?_, ?_, ?_⟩) fun _ _ _ x => wp_throw x)
        · exact SemStep.gate (gate_hdr hH hop h1 (by rw [hcv]; exact List.length_map ..)) gv
        · exact NM.envWF_defn Q0.inv.ct.wf hint (gate_hdr hH hop h1 (by rw [hcv]; exact List.length_map ..)) gv
        · exact hEv.of.gate Q0.inv.ct.wf hH.fresh h1 (by rw [hcv]; exact List.length_map ..) (str_stored Q0.inv.ct Q0.inv.inj.name Q0.inv.fr.dep.lits Q0.inv.rul)
        · obtain ⟨g1, sg, Q, hq, r⟩ := h2
          exact ⟨g1, sg, Q, hq.mono fun _ _ x => x.2, r⟩
      | red hk h5 hr =>
        obtain ⟨r1, r2⟩ := red_hdr hH hr
        refine wp_ite (fun _ => ?_) fun q => absurd h5 q
        have hB' : Blt V Z (RcR cv c lpp (nw xs.length) (Q0.I.N tn)) Q0 (fun _ => True) [(Q0.I.N vn, value), (Q0.I.N tn, cv.type)] (St.dec { s with mem := upd1 s.mem 68719478904 1 }) := hB.dec.re fun _ _ x => x.1
        refine wp_call ((reduce_wp Y hr (fun q x => hz q (x.elim (fun x => .inl (.inl x)) fun x => .inr (.inl x))) hvS hB.dec hB' (List.mem_cons_self ..)).imp (fun _ s' ⟨⟨h1, h1'⟩, h2⟩ =>
          wp_pure ⟨rfl, fun m => ReducePinSem m.M (fun _ => 0) G.env (G.env.consC (.axiomInfo cv)) cv.name value, ?_, ?_, ?_, ?_⟩) fun _ _ _ x => wp_throw x)
        · exact SemStep.reduce r1 gv r2 hr
        · exact NM.envWF_axiom Q0.inv.ct.wf r1
        · exact hEv.of.consOp Q0.inv.ct.wf hH.fresh r2
        · obtain ⟨g1, sg, Q, hq, r⟩ := h2
          refine ⟨g1, sg, Q, hq.mono fun m _ x => ⟨?_, h1', ReE.sem x.2 _⟩, r⟩
          unfold reduceStoredOk
          rw [show (G.env.consC (.axiomInfo cv)).find? cv.name = some (.axiomInfo cv) by rw [find_cons]; exact ite_eq_left rfl]
          exact h1
    · rintro _ s2 ⟨rfl, P, h1, h2, h3, g1, sg, Q, hq, l2, ⟨r1, r2⟩, h4⟩
      refine wp_upd (m := upd1 s2.mem 68719478904 0) (st64_dom gd) (wp_pure ⟨rfl, P, h1, h2, h3, ?_⟩)
      obtain ⟨Q', l3, -, -⟩ := Q.scr (Z := fun q => q = 68719478904) (s' := { s2 with mem := upd1 s2.mem 68719478904 0 }) (.refl _) (fun q hq => upd1_ne _ _ hq) fun q hq => by subst hq; exact .inl (by unfold RkW; decide)
      have l3' : Q.Le Z Q' := l3.mono fun _ x => .inr x
      exact ⟨g1, sg, Q', hq, l2.trans l3', ⟨kR.keep _ _ l3' r1, kX.keep _ _ l3 r2⟩, fun p hp => l3.den _ _ (h4 p hp)⟩
  -- the constant is stored
  rintro _ s3 ⟨rfl, P, h1, h2, h3, g1, sg, Q, hq, l2, ⟨r1, r2⟩, -⟩
  have htn : tn < Q.nn := Nat.lt_of_lt_of_le ht l2.le
  have hvn' : vn < Q.nn := Nat.lt_of_lt_of_le hvn l2.le
  have mm : ∀ q, AreaG q → ¬ QuW q → ¬ GtWr q → s3.mem q = s.mem q := fun q q1 q2 q3 => l2.mem q q2 (fun x => q3 (zn q x)) q1
  have args : ArgsAt C s3.mem lpp (xs.map nw) := by
    refine ⟨hL.al, hL.ids.1, fun j x hj => ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have e : slot4 lpp j = ad4 lpp j := by unfold slot4 ad4 nw; bv_omega
    have e2 := ad4_toNat (p := lpp) (i := j) (by have := hL.ids.1; omega)
    have hj2 : j < xs.length := by rwa [List.length_map] at hj'
    have := hL.al
    rw [e]
    refine (ld32_congr (by omega) (mm _ (by unfold AreaG; rw [align8_toNat]; omega) (quW_lps (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)) fun x => by unfold GtWr at x; rw [align8_toNat] at x; omega)).trans ((hL.ids.2 j hj').trans ?_)
    rw [← hj, List.getElem?_eq_getElem hj']
  have e1 : ci.toConstantVal = cv ∧ NM.L2.PlainC ci ∧ ek = nw (kindOf (some ci)) ∧ (kd = 2 ↔ kindOf (some ci) = 2) := by
    cases hC with
    | defn hint hk => subst hk; exact ⟨rfl, trivial, by rw [hek]; rfl, fun _ => rfl, fun _ => rfl⟩
    | red hk => subst hk; exact ⟨rfl, trivial, by rw [hek]; rfl, fun x => absurd x (by decide), fun x => absurd x (by simp [kindOf])⟩
  obtain ⟨e1, e2, e3, e4⟩ := e1
  have e5 : ci.name = cv.name := by rw [← e1]; rfl
  rw [← l2.id tn ht, ← l2.id vn hvn]
  have sz : ∀ {n}, n < Q.nn → NR Q.fs n (absN Q.fs.atoms Q.fs.nodes n) := fun {n} q => ⟨by rw [Q.inv.sz]; exact q, rfl⟩
  refine gtTl_wp hE Q.inv hcn c00 gt0 e3 e4 args hxs hlen (by omega) (by omega) hfl hf hf8 (by rw [l2.name, e5, hcv]) (by rw [e5]; exact hH.fresh) e2 h2 h3 htn hvn' (by rw [e1, hcv]; have := sz htn; rwa [l2.ab tn ht] at this) (by rw [e1, hcv, l2.name])
    (rank := match ci with | .defnInfo _ _ hint => hintRank hint | _ => none) (reg := match ci with | .defnInfo _ _ hint => hintReg hint | _ => false) ?_ ?_ ?_
  · intro e
    cases hC with
    | defn hint _ _ _ _ _ a b d => exact ⟨a, b, d⟩
    | red => exact absurd e (by simp [kindOf])
  · intro cv' value' hint' e
    cases hC with
    | defn hint =>
      obtain ⟨-, rfl, rfl⟩ := ConstantInfo.defnInfo.inj e
      exact ⟨by rw [hval]; have := sz hvn'; rwa [l2.ab vn hvn] at this, rfl, rfl⟩
    | red => exact nomatch e
  · intro s4 S' Lp' fs' f4 o4 h4 n4 a4 s4' b4
    have o4' : ∀ q, AreaG q → ¬ InW q → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s4.mem q = s3.mem q := fun q q1 q2 q3 => o4 q q2 (fun x => by have := (show LvA q from .inr (.inl x.ls)).num; unfold AreaG at q1; omega) q3
    refine ⟨g1, sg, P, hq, h1, l2.ffi.trans f4, fun q q1 q2 q3 q4 => (o4' q q1 q4 fun x => q3 ?_).trans (mm q q1 q2 q3), ⟨Q.slot, Q.B, S', Lp', Q.Rl, Q.nn, Q.ty, Q.b, Q.I, fs', Q.l, Q.c, h4⟩, l2.le, l2.id, a4.trans l2.name, fun n hn => ?_, ?_, ?_⟩
    · unfold GtWr; omega
    · show absN fs'.atoms fs'.nodes n = _
      rw [n4, b4 n (Nat.lt_of_lt_of_le hn l2.le)]; exact l2.ab n hn
    · refine r1.1.growB (fun q hq => o4' q ?_ ?_ ?_) a4 (Nat.le_refl _) (fun n hn => ?_) (fun _ _ => rfl) s4'
      · unfold PinB PinA at hq; unfold AreaG; omega
      · exact (pinA_out hq.1).2
      · unfold PinB PinA at hq; omega
      · show absN fs'.atoms fs'.nodes n = _
        rw [n4]; exact b4 n hn
    · exact ⟨h3, r2.imp fun _ x => x.frame (layXO hA) fun q hq => o4' q (by have := ownXO hq; unfold AreaG; omega) (by have := ownXO hq; unfold InW; omega) (by have := ownXO hq; omega)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gtMd_wp
