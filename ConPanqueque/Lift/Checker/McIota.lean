import ConPanqueque.Lift.Checker.McRule
import ConPanqueque.Lift.Checker.LitCtor

/-!
# `m_iota`

A recursor on its evaluated major: the environment of the rule's body.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (natZeroName Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2 bools2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}


section
variable {fs fs' : State}

/-- **`lit_to_ctor`**, as a step. -/
theorem lit_ctor_fact (hwf : fs.WF) (hc : fs.COK) {v r : Nat} (hv : VOK fs v) (hz : fs.atoms.name fs.cfg.natZero = natZeroName) (hs : fs.atoms.name fs.cfg.natSucc = natSuccName)
    (h : Runs (fun _ => NM.L2.litToCtor2 litOps v) fs r fs') : Mv fs fs' ∧ Fact fs' (absV fs v) (absV fs' r) := by
  have keep : fs' = fs → r = v → Mv fs fs' ∧ Fact fs' (absV fs v) (absV fs' r) := fun e1 e2 => by subst e1; subst e2; exact ⟨.refl _, .refl _ _⟩
  have gr : ∀ {a b : State}, NM.L2.Grow a b → Mv a b := fun g => .plain g.le g.wf g.cok g.inj (by rw [g.c]) (by rw [g.c]) g.plain
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = rr at hr
  obtain ⟨N, seg, l, -, h⟩ := h
  have h := h (N, N) (Nat.le_refl _) (Nat.le_refl _) []
  unfold NM.L2.litToCtor2 at h
  obtain ⟨q, s1, _, _, _, e1, h2⟩ := kbind_ok h
  obtain ⟨rfl, rfl⟩ : (NM.L2.rowLit fs v, fs.cfg) = q ∧ fs = s1 := by
    unfold NM.L2.K.read at e1; injection e1 with a1 a2; exact ⟨a1, a2⟩
  dsimp only at h2
  have pu : ∀ {l2 : List _} {sg}, (Pure.pure v : NM.L2.K Nat) fs l2 = .ok r fs' sg → Mv fs fs' ∧ Fact fs' (absV fs v) (absV fs' r) := fun e => by
    have e : NM.L2.Res.ok v fs [] = _ := e
    injection e with a1 a2; exact keep a2.symm a1.symm
  split at h2
  case isFalse => exact pu h2
  have lf : ∀ {m : NM.L2.M Nat} {l2 : List _} {sg}, NM.L2.K.lift m fs l2 = .ok r fs' sg → m fs = .ok (r, fs') := fun {m l2 sg} e => by
    unfold NM.L2.K.lift at e; split at e
    · rename_i a s' e0; injection e with a1 a2; subst a1; subst a2; exact e0
    · exact nomatch e
  have hab : ∀ {l0}, NM.L2.rowLit fs v = some l0 → absV fs v = .lit l0 := fun {l0} e => by
    unfold NM.L2.rowLit at e; rw [NM.L2.rowD_of hr] at e
    split at e
    · rename_i k x; rw [hwf.absV_eq hr]; injection e with e; rw [← e]; rfl
    · exact nomatch e
  cases e0 : NM.L2.rowLit fs v with
  | none => rw [e0] at h2; exact pu h2
  | some l0 =>
    rw [e0] at h2
    cases l0 with
    | strVal _ => exact pu h2
    | byteArrayVal _ => exact pu h2
    | natVal n =>
      cases n with
      | zero =>
        obtain ⟨g1, g2, g3⟩ := NM.L2.constG hwf hc hwf.atoms.nls (lf h2)
        refine ⟨gr g1, fun env _ => ?_⟩
        rw [hab e0, g3, hz, hwf.atoms.lvls0]; exact .lit (.lit (.natVal 0))
      | succ n =>
        have h2 := lf h2
        unfold NM.L2.litSuccM at h2
        split at h2
        · exact nomatch h2
        rename_i m1 s1 h1
        split at h2
        · exact nomatch h2
        rename_i hd s2 h3
        obtain ⟨g1, hv1, ha1⟩ := NM.L2.natG litOps_ok hwf hc h1
        obtain ⟨g2, hv2, ha2⟩ := NM.L2.constG g1.wf g1.cok g1.wf.atoms.nls h3
        obtain ⟨g3, hv3, ha3⟩ := NM.L2.appG g2.wf g2.cok hv2 (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hv1.mono g2.le) h2
        refine ⟨gr ((g1.trans g2).trans g3), fun env _ => ?_⟩
        rw [hab e0, ha3, ha2, List.map_singleton, NM.L2.absV_le' g1.wf g2.le hv1.2, ha1, g1.le.atoms.name, hs, g1.wf.atoms.lvls0]
        exact .lit (.lit (.natVal (n + 1)))

/-- The rule of a constructor, on both sides. -/
theorem rules_find {a : Atoms} (hinj : ∀ i j, a.name i = a.name j → i = j) {ns : Array NEnt} {rP cj : Nat} :
    ∀ {l : List NM.L2.RuleEnt} {l' : List ConLeche.RecRule} {re : NM.L2.RuleEnt}, NM.L2.RulesR a ns rP l l' → l.find? (fun re => re.ctor == cj) = some re →
      ∃ rl, l'.find? (fun r' => r'.ctor == a.name cj) = some rl ∧ re.nfields = rl.nfields ∧ absN a ns re.body = rl.rhs.lamBody (rP + rl.nfields) ∧ NM.L2.FireR a ns re rl
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, h, _ => h.elim
  | x :: l, rl :: l', re, ⟨hr, h⟩, hf => by
    by_cases hc : x.ctor = cj
    · have hc' : rl.ctor = a.name cj := by rw [← hr.1, hc]
      simp only [List.find?_cons, hc, beq_self_eq_true] at hf
      obtain rfl := Option.some.inj hf
      exact ⟨rl, by simp only [List.find?_cons, hc', beq_self_eq_true], hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
    · have hc' : rl.ctor ≠ a.name cj := fun h' => hc (hinj _ _ (hr.1.trans h'))
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hc] at hf
      obtain ⟨rl', q1, q2⟩ := rules_find hinj h hf
      exact ⟨rl', by simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hc']; exact q1, q2⟩

/-- **The step of a recursor**, from the words of its rule, at any levels. -/
theorem iota_gen (hwf : fs.WF) (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) {n cj body rp nf cnp nl : Nat} {br : W} (hR : RuleP fs n cj body rp nf cnp nl br) {us : List ConLeche.Level} {ei : NM.Inst} {usj : List ConLeche.Level} {Ds margs : List Val} {m0 M : Val} (hl : us.length = nl)
    (hm0 : Ds[(fs.ct n).mi]? = some m0) (hF : Fact fs m0 M) (hh : M.headArgs = (.const (fs.atoms.name cj) usj, margs)) (hlen : margs.length = cnp + nf)
    (hii : ei = NM.Inst.mk' (fs.ct n).lps us ∨ (us = [] ∧ ei = NM.Inst.id)) :
    Fact fs (.app (.const (fs.atoms.name n) us) Ds) (.app (clo (absN fs.atoms fs.nodes body) ei (Ds.take rp ++ margs.drop cnp).reverse) (Ds.drop ((fs.ct n).mi + 1))) := by
  rintro env ⟨t, hle, htw, hct⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, rfl, rfl, rfl, re, r1, rfl, rfl, r4, r5, r6, -⟩ := hR
  have en := hle.atoms.name
  have t1 : t.ct n = fs.ct n := hle.ct n (.inl (by rw [h1]; decide))
  have t2 : t.ct cj = fs.ct cj := hle.ct cj (.inl (by rw [h5]; decide))
  have t3 : t.ct (fs.ct cj).induct = fs.ct (fs.ct cj).induct := hle.ct _ (.inl (by rw [h6]; decide))
  have k1 := hct.kind n
  have k2 := hct.kind cj
  have k3 := hct.kind (fs.ct cj).induct
  rw [t1, h1] at k1
  rw [t2, h5] at k2
  rw [t3, h6] at k3
  obtain ⟨cv, mI, rP, isK, rules, f1⟩ := NM.L2.kindOf_eq_six.mp k1.symm
  obtain ⟨cvj, np, nf', T, f2⟩ := NM.L2.kindOf_eq_five.mp k2.symm
  obtain ⟨cvT, caps, f3⟩ := NM.L2.kindOf_eq_four.mp k3.symm
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hct.recr _ _ _ _ _ _ f1
  have a7 := hct.isk _ _ _ _ _ _ f1
  obtain ⟨b1, -, -⟩ := hct.ctor _ _ _ _ _ f2
  have b4 := hct.clps _ _ _ _ _ f2
  have b5 := hct.induct _ _ _ _ _ f2
  obtain ⟨-, c2, -⟩ := hct.ind _ _ _ f3
  have c4 := hct.nz _ _ _ f3
  rw [t1] at a1 a2 a3 a4 a5 a6 a7
  rw [t2] at b1 b4 b5
  rw [t3] at c2 c4
  rw [a7] at h2
  subst h2
  rw [en] at f1 f2 f3 b5
  obtain ⟨rl, g1, g2, g3, g4⟩ := rules_find (a := t.atoms) (by rw [en]; exact hinj) a6 r1
  rw [en] at g1
  have hps : us.length = cv.levelParams.length := by rw [hl, a2]
  have ep : (Expr.peelPis ((fs.ct n).mi + 1) cv.type).isSome = true := (a5 _).mp h4
  have hn3 : re.nfields = rl.nfields := g2
  have hlv : (NM.fireLevels rl cv.levelParams us cvj.levelParams).length = cvT.levelParams.length := by
    rw [← c2]
    unfold NM.fireLevels ConLeche.recFireComparands
    unfold NM.L2.FireR at g4
    cases hfi : rl.fire with
    | plain => rw [hfi] at g4; dsimp only at g4 ⊢; rw [List.length_map, ← b4]; exact r5 g4
    | nested lvls pins =>
      rw [hfi] at g4; dsimp only at g4 ⊢
      obtain ⟨q1, ⟨q2, q3⟩, -⟩ := g4
      obtain ⟨q4, q5⟩ := r6 (by rw [q1]; decide)
      rw [List.length_map, ← q3, hle.atoms.lvls _ q4]; exact q5
    | levels lvls =>
      rw [hfi] at g4; dsimp only at g4 ⊢
      obtain ⟨q1, q2, q3⟩ := g4
      obtain ⟨q4, q5⟩ := r6 (by rw [q1]; decide)
      rw [List.length_map, ← q3, hle.atoms.lvls _ q4]; exact q5
  have key := NM.step_iota (H := rowsA fs) f1 hps (by rw [← a3]; exact ep) (all := Ds) (by rw [← a3]; exact hm0) (hF env ⟨t, hle, htw, hct⟩) hh f2 g1 (by rw [hlen, b1, hn3]) (by
    unfold NM.case3Static ConLeche.iotaNoCert ConLeche.ctorFamily
    rw [← b5, f3]
    dsimp only
    rw [hlv, ← c4, h7]
    simp)
  rw [← a4, ← hn3] at g3
  rw [← a3, ← a4, ← b1, ← hn3, ← g3, hle.absN hwf r4] at key
  have hi : NM.Inst.mk' cv.levelParams us = ei := by
    rcases hii with q | ⟨q1, q2⟩
    · rw [q, a1]
    · rw [q1] at hps ⊢; rw [q2, List.eq_nil_of_length_eq_zero hps.symm]; rfl
  rw [hi] at key; exact key

/-- **The step of a recursor**, from the words of its rule. -/
theorem iota_fact (hwf : fs.WF) (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) {n cj body rp nf cnp nl : Nat} {br : W} (hR : RuleP fs n cj body rp nf cnp nl br) {e ii : Nat} {usj : List ConLeche.Level} {Ds margs : List Val} {m0 M : Val} (hl : (fs.atoms.lvls e).length = nl)
    (hm0 : Ds[(fs.ct n).mi]? = some m0) (hF : Fact fs m0 M) (hh : M.headArgs = (.const (fs.atoms.name cj) usj, margs)) (hlen : margs.length = cnp + nf)
    (hii : fs.atoms.inst ii = NM.Inst.mk' (fs.ct n).lps (fs.atoms.lvls e) ∨ (fs.atoms.lvls e = [] ∧ fs.atoms.inst ii = NM.Inst.id)) :
    Fact fs (.app (.const (fs.atoms.name n) (fs.atoms.lvls e)) Ds) (.app (clo (absN fs.atoms fs.nodes body) (fs.atoms.inst ii) (Ds.take rp ++ margs.drop cnp).reverse) (Ds.drop ((fs.ct n).mi + 1))) := iota_gen hwf hinj hR hl hm0 hF hh hlen hii
end
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- The words `as`, one after the other from `p` on, in the pool of arguments or in an object of the machine. -/
def MSrcW (C : Ctx) (σm : MSt) (m : W → W) (p : W) (as : List W) : Prop := ∀ (j : Nat) w, as[j]? = some w → ld32 C m (p + nw (4 * j)) = some w ∧ (p + nw (4 * j)).toNat % 4 = 0 ∧
  ((6442450944 ≤ (p + nw (4 * j)).toNat ∧ (p + nw (4 * j)).toNat < 7516192768) ∨ ∃ i e, σm i = some e ∧ 265214230528 + 8 * i ≤ (p + nw (4 * j)).toNat ∧ (p + nw (4 * j)).toNat + 4 ≤ 265214230528 + 8 * (i + e.sz))

theorem headArgs_const (hwf : fs.WF) {r hd cj ls : Nat} (hr : VOK fs r) (hh : NM.L2.headArgs2 fs r = (hd, argsD fs r)) (hv : fs.vals[hd]? = some (.const cj ls)) :
    (absV fs r).headArgs = (.const (fs.atoms.name cj) (fs.atoms.lvls ls), (argsD fs r).map (absV fs)) := by
  have h1 : fs.vals[r]? = some (fs.vals[r]'hr.2) := Array.getElem?_eq_getElem hr.2
  generalize fs.vals[r]'hr.2 = rr at h1
  have hc := hwf.absV_eq hv
  unfold NM.L2.headArgs2 at hh
  rw [NM.L2.rowD_of h1] at hh
  rw [hwf.absV_eq h1]
  have other : (∀ a as, rr ≠ .app a as) → r = hd → (absRow fs.atoms fs.nodes fs.frames (absV fs) rr).headArgs = (.const (fs.atoms.name cj) (fs.atoms.lvls ls), (argsD fs r).map (absV fs)) := fun q e => by
    subst e; rw [h1] at hv; obtain rfl := Option.some.inj hv
    unfold argsD; rw [h1]; rfl
  cases rr with
  | app a as =>
    injection hh with q1 q2; subst q1
    unfold argsD; rw [h1]
    show (NM.Val.app (absV fs a) (as.map (absV fs))).headArgs = _
    rw [hc]; rfl
  | _ => exact other (fun _ _ => by simp) (by injection hh)

theorem tag_const {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {hd : Nat} (hv : VOK fs hd) : ∃ t, ld8 C s.mem (I.V hd <<< (5 : Nat) + 20) = some t ∧
    (t = 6 → ∃ cj ls, fs.vals[hd]? = some (.const cj ls) ∧ cj < 2 ^ 27 ∧ ld32 C s.mem (I.V hd <<< (5 : Nat)) = some (nw cj)) := by
  have hr : fs.vals[hd]? = some (fs.vals[hd]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[hd]'hv.2 = rr at hr
  obtain ⟨ht, hrng⟩ := h.vtag hv.1 hr
  refine ⟨_, ht, fun e => ?_⟩
  cases rr with
  | const c ls => exact ⟨c, ls, hr, hrng.1, (h.vrow hv.1 hr rfl).1⟩
  | lit k x =>
    have h1 := hrng.2.1
    have e := congrArg BitVec.toNat e
    rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at e; omega
  | none => exact hrng.elim
  | _ => simp only [tagW] at e; exact absurd e (by decide)

/-- **`inst_mk`**, which writes in the store of the levels alone. -/
theorem inst_fr {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {p ls : Nat} {ps : List Name}
    (hls : ls < fs.atoms.nls) (hp : InstP C s.mem fs.atoms p ps ls) :
    wp (Nm.l_inst_mk C (nw p) (nw ls)) (fun x s' => ∃ i fs' ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I fs' ∧ x = nw i ∧ i < 2 ^ 32 ∧ i < fs'.atoms.nin ∧
      fs'.atoms.inst i = NM.Inst.mk' ps (fs.atoms.lvls ls) ∧ Mv fs fs' ∧ ∀ q, ¬ AtA q → s'.mem q = s.mem q) X s := by
  have hIn : InstAt (lvlSvc hctx hD hX slot S) (lvlInst slot) (InstP C) := instAt_lvl hctx hD hX (fun s => h.evc.hX 1 s) slot S _
  have hwf := h.wf
  have hcok := h.cok
  obtain ⟨cells, hq, -⟩ := h.far
  refine (hIn s fs.atoms p ls ps hq.evm.lvl hp hq.evm.hint).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, i, a', e2, e3, e4, e5, e6⟩
  obtain ⟨x1, x2, x3, x4⟩ := (lvlInst_ok slot).instMk _ _ _ _ _ hls e2
  obtain ⟨ty', q⟩ := h.atoms' hV e1 x1 e5 e6
  exact ⟨i, _, ty', q, e3, e4, x2, x3, .plain q.le q.pre.wf q.pre.cok x4 rfl rfl (.of_vals rfl), e6⟩

theorem rc_key {n cj : Nat} (hn : n < 2 ^ 27) (hc : cj < 2 ^ 27) : nw n <<< (32 : Nat) ||| nw cj = BitVec.ofNat 64 (n * 2 ^ 32 + cj) := by
  have e1 : (nw n <<< (32 : Nat)).toNat = n * 2 ^ 32 := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e : nw n <<< (32 : Nat) ||| nw cj = nw n <<< (32 : Nat) + nw cj := by
    refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e1, nw_toNat (by omega), Nat.mul_comm]
    show _ = 0
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.zero_testBit]
    by_cases c : i < 32
    · simp [Nat.not_le.mpr c]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show cj < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
  rw [e]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, e1, nw_toNat (by omega), BitVec.toNat_ofNat]

theorem rc_slot (k : W) : ∃ j, j < 1024 ∧ (272730554368 : W) + (k * 11400714819323198485) >>> (54 : Nat) <<< (5 : Nat) = mrA j 0 := by
  generalize k * 11400714819323198485 = y
  have e1 : (y >>> (54 : Nat)).toNat = y.toNat / 2 ^ 54 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hy := y.isLt
  have hj : y.toNat / 2 ^ 54 < 1024 := by omega
  refine ⟨y.toNat / 2 ^ 54, hj, BitVec.eq_of_toNat_eq ?_⟩
  rw [mrA_nat hj (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq, show (272730554368 : W).toNat = 272730554368 from rfl]; omega

/-- What `m_iota` leaves: 0 and the stack as it was; or the environment, the rule's body in `G_MX`, and the arguments after the major. -/
def IotaR {ops : AtomOps} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat) (base : W) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (P : Val) (ws : List W) (Ds : List Val) (mi : Nat)
    (x : W) (s' : St σ) : Prop :=
  (x = 0 ∧ ∃ ty' I' fs', MStep L T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I' fs') ∨
  ∃ (ty' : Gh) (b' : W) (I' : IdMap) (fs' : State) (n' ii : Nat) (l' : List Val), x ≠ 0 ∧ MStep L T Sx nn v0 base ty s.mem s.ffi I fs ty' b' s' I' fs' ∧ b'.toNat + 4 * (mi + 1) = b.toNat ∧ n' < fs'.nodes.size ∧
    ld64 C s'.mem MXc = some (I'.N n') ∧ EnvM ty'.pool.ms.at_ I' fs' x ii l' ∧ Stk C s'.mem b' (ws.drop (mi + 1)) ∧
    Fact fs' P (.app (clo (absN fs'.atoms fs'.nodes n') (fs'.atoms.inst ii) l') (Ds.drop (mi + 1)))

/-- The state after the major is read. -/
def MajQ {ops : AtomOps} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (M : Val) (R : List W) (ys : List W) (s1 : St σ) : Prop :=
  ∃ (ty1 : Gh) (I1 : IdMap) (fs1 : State) (one fp fl : W) (cj ls : Nat) (as : List W) (margs : List Val) (M1 : Val), MStep L T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧
    ys = one :: fp :: nw as.length :: nw cj :: (R ++ [fl]) ∧ cj < 2 ^ 27 ∧ as.length < 2 ^ 31 ∧ Fact fs1 M M1 ∧ M1.headArgs = (.const (fs1.atoms.name cj) (fs1.atoms.lvls ls), margs) ∧
    RefsM ty1.pool.ms.at_ I1 fs1 as margs ∧ ((one = 0 ∧ MSrcW C ty1.pool.ms.at_ s1.mem fp as) ∨ (one ≠ 0 ∧ as = [one]))

/-- The environment of a rule while its words are written: `k` of the entries `es` are there. -/
structure EnvW (C : Ctx) (m0 : W → W) (mp z : Nat) (b' bd : W) (ii N : Nat) (es : List W) (k : Nat) (m : W → W) : Prop where
  p : m MPc = nw (mp + z)
  g : m GSS = b'
  x : m MXc = bd
  u : ∀ q : W, ¬ MFreeW mp q → q ≠ GSS → m q = m0 q
  w0 : ld32 C m (MA mp 0) = some (nw ii)
  w1 : ld32 C m (MA mp 1) = some (nw N)
  w2 : ld32 C m (MA mp 2) = some 0
  rd : ∀ (i : Nat) w, i < k → es[i]? = some w → ld32 C m (MA mp (3 + i)) = some w

theorem EnvW.step {m0 m : W → W} {mp z ii N k : Nat} {b' bd w : W} {es : List W} (h : EnvW C m0 mp z b' bd ii N es k m) (hd : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true)
    (hi : mp + z ≤ 2 ^ 29) (h3 : 3 + N ≤ 2 * z) (hk : k < N) (hw : es[k]? = some w) (h32 : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (MA mp (3 + k)) w = some m' ∧ EnvW C m0 mp z b' bd ii N es (k + 1) m' := by
  obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) hd (show mp < 2 ^ 29 by omega) (show 3 + k < 2 * z by omega) hi w
  have g0 := GSS_nat
  have g1 := MPc_nat
  have g2 := MXc_nat
  rw [lo32_small h32] at a2
  refine ⟨m', a1, (a4 _ (by rw [g1]; omega)).trans h.p, (a4 _ (by rw [g0]; omega)).trans h.g, (a4 _ (by rw [g2]; omega)).trans h.x, fun q q1 q2 => (a4 q fun c => q1 (.inl (by omega))).trans (h.u q q1 q2),
    (a3 0 (by omega) (by omega)).trans h.w0, (a3 1 (by omega) (by omega)).trans h.w1, (a3 2 (by omega) (by omega)).trans h.w2, fun i x hx q => ?_⟩
  by_cases c : i = k
  · subst c; rw [hw] at q; obtain rfl := Option.some.inj q; exact a2
  · rw [a3 _ (by omega) (by omega)]; exact h.rd i x (by omega) q

theorem refs_append {σm : MSt} {as bs : List W} {As Bs : List Val} (h : RefsM σm I fs as As) (h' : RefsM σm I fs bs Bs) : RefsM σm I fs (as ++ bs) (As ++ Bs) := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, h'.1], fun j w V q q' => ?_⟩
  rw [List.getElem?_append] at q q'
  rw [h.1] at q
  split at q
  · rename_i c; rw [ite_eq_left c] at q'; exact h.2 j w V q q'
  · rename_i c; rw [ite_eq_right c] at q'; exact h'.2 _ w V q q'

theorem refs_drop {σm : MSt} {as : List W} {As : List Val} (h : RefsM σm I fs as As) (k : Nat) : RefsM σm I fs (as.drop k) (As.drop k) := by
  refine ⟨by rw [List.length_drop, List.length_drop, h.1], fun j w V q q' => ?_⟩
  rw [List.getElem?_drop] at q q'; exact h.2 _ w V q q'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`m_iota`.** -/
theorem m_iota_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n e : Nat} {f base : W} {M m0 : Val} {ws : List W} {Ds : List Val}
    (hn : n < 2 ^ 27) (hk : (fs.ct n).kind = 6) (he : e < fs.atoms.nls) (he32 : e < 2 ^ 32) (hf : RefM ty.pool.ms.at_ I fs f M) (hm0 : Ds[(fs.ct n).mi]? = some m0) (hF : Fact fs m0 M)
    (hS : Stk C s.mem b ws) (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) :
    wp (Nm.l_m_iota C (nw n) (nw e) (nw (fs.ct n).mi) f) (IotaR (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty b s I fs (.app (.const (fs.atoms.name n) (fs.atoms.lvls e)) Ds) ws Ds (fs.ct n).mi) X s := by
  have hP := h.pre
  have hwf := hP.wf
  have cfg := H.cfg hP.tab
  unfold Nm.l_m_iota
  show wp (Nm.s_m_iota C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_m_iota]
  refine wp_retS (wp_seqI (MajQ (lvlSvc hctx hD hX slot S) T Sx nn v0 ty b s I fs M [nw n, nw e, nw (fs.ct n).mi]) ?_ ?_)
  · -- the major
    refine wp_ite (fun q1 => ?_) fun q1 => ?_
    · have q1 := is_lit.mp q1
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · -- a cell
        have q2 := is_cell.mp q2
        obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
        obtain ⟨i, z, hi, rfl, hσ⟩ : ∃ i z, i < 2 ^ 29 ∧ f = cref i ∧ σm i = some ⟨.cell M, z⟩ := by
          cases hf.mono hle (fun _ _ => rfl) (.refl _) hwf with
          | lit h1 h2 => omega
          | val hv hx => have := (hP.v28 hv).2; rw [← hx] at this; omega
          | cell hi hx hs => exact ⟨_, _, hi, hx, hs⟩
        obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ
        have hhi := hW.hi
        have r3 : i + z ≤ mp := r3
        rw [madr hi]
        rcases hob with ⟨-, hcl⟩ | ⟨c, ls, r0, as, Ds', a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl, -⟩
        · obtain ⟨k, _, k0, -, k1⟩ := hcl.kinds
          refine wp_ev (by exact k0) (wp_ite (fun _ => wp_pure (.inl ⟨rfl, _, I, fs, h.same (Sx := Sx) (v0 := v0) b rfl rfl⟩)) fun q => absurd q ?_)
          rcases k1 with ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl | rfl | rfl, -⟩ <;> decide
        refine wp_ev (by exact a0) (wp_ite (fun q => absurd rfl q) fun _ => ?_)
        refine wp_ev (a := nw c) (by show ld32 C s.mem (MA i 0 + 4) = _; rw [MA4 hi]; exact a1) (wp_ev (a := nw as.length) (by show ld32 C s.mem (MA i 0 + 16) = _; rw [MA16 hi]; exact a4) (wp_pure ?_))
        have hpn := h.pin (Sx := Sx) (v0 := v0) (s' := s) H.env H.ma hle hW hmp rfl rfl
        rw [MA20 hi]
        refine ⟨_, I, fs, 0, MA i 5, cref i, c, ls, as, Ds', _, hpn, rfl, a6, by omega, .refl _ _, rfl, a10, .inl ⟨rfl, fun j w hj => ?_⟩⟩
        have hj' := (List.getElem?_eq_some_iff.mp hj).1
        have ea : MA i 5 + nw (4 * j) = MA i (5 + j) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, nw_toNat (by omega), MA_toNat (by omega), MA_toNat (by omega)]; omega
        rw [ea, MA_toNat (by omega)]
        exact ⟨a5 j w hj, by omega, .inr ⟨i, _, hσ, by omega, by show _ ≤ 265214230528 + 8 * (i + z); omega⟩⟩
      · -- a value
        have q2 : ¬ (2 ^ 30 ≤ f.toNat ∧ f.toNat < 2 ^ 31) := fun c => q2 (is_cell.mpr c)
        obtain ⟨v, hv, rfl, rfl⟩ : ∃ v, VOK fs v ∧ f = I.V v ∧ M = absV fs v := by
          cases hf with
          | lit h1 h2 => omega
          | val hv hx => exact ⟨_, hv, hx, rfl⟩
          | cell hi hx hs => rw [hx, cref_toNat (by omega)] at q2; omega
        refine wp_seqI (fun ys s1 => ∃ r ty1 I1 fs1, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ VOK fs1 r ∧ Fact fs1 (absV fs v) (absV fs1 r) ∧
          ys = [0, 0, 0, 0, nw n, nw e, nw (fs.ct n).mi, I1.V r]) ?_ ?_
        · refine wp_call ((litCtorAt_of H.env H.cfg H.dB H.dS ty b s.dec I fs v hP.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
          rintro w s1 ⟨r, fs1, I1, ty1, ⟨g1, g2, rfl⟩, g3⟩
          obtain ⟨g4, g5⟩ := lit_ctor_fact hwf hP.cok hv cfg.zero.2 cfg.succ.2 g1
          have hm1 := (h.same (Sx := Sx) (v0 := v0) b (s' := s.dec) rfl rfl).trans (.eng h.dec g3 (.move g4)) (Nat.le_refl _)
          refine wp_pure ⟨r, ty1, I1, fs1, hm1, g2, ?_, rfl⟩
          exact g5
        rintro ys s1 ⟨r, ty1, I1, fs1, hm1, hr, hFr, rfl⟩
        have hP1 := hm1.pre.pre
        obtain ⟨hd, t, g1, hhd, -⟩ := hP1.headArgs hr
        refine wp_call ((head_of_wp (s := s1.dec) hP1.dec hr).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s2 ⟨rfl, rfl⟩
        rw [g1]
        obtain ⟨tg, g2, g3⟩ := tag_const hP1 hhd
        refine wp_ev (a := tg) (by exact g2) (wp_ite (fun _ => wp_pure (.inl ⟨rfl, _, I1, fs1, hm1.dc⟩)) fun q3 => ?_)
        obtain ⟨cj, ls, g4, g5, g6⟩ := g3 (Classical.byContradiction q3)
        refine wp_ev (a := nw cj) (by exact g6) (wp_popS (wp_seqI (fun ys s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ ys = [I1.V hd, 0, 0, nw (argsD fs1 r).length, nw cj, nw n, nw e, nw (fs.ct n).mi, I1.V r] ∧ (argsD fs1 r).length < 2 ^ 32) ?_ ?_))
        · refine wp_call ((nargs_of_wp (s := s1.dec.dec) hP1.dec.dec hr).imp ?_ fun _ _ _ x => wp_throw x)
          rintro w s2 ⟨rfl, rfl, g7⟩
          exact wp_pure ⟨rfl, rfl, rfl, g7⟩
        rintro ys s2 ⟨e1, e2, rfl, g7⟩
        have hm2 := hm1.trans (hm1.pre.same (Sx := Sx) (v0 := v0) b e1 e2) (Nat.le_refl _)
        have hh := headArgs_const hm1.pre.pre.wf hr g1 g4
        have hAs := args_ok hm1.pre.pre.wf hr.2
        have hRf : RefsM ty1.pool.ms.at_ I1 fs1 ((argsD fs1 r).map I1.V) ((argsD fs1 r).map (absV fs1)) := by
          refine ⟨by rw [List.length_map, List.length_map], fun j w V q q' => ?_⟩
          rw [List.getElem?_map] at q q'
          obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.mp q
          rw [x1] at q'; obtain rfl := Option.some.inj q'
          exact .val (hAs x (List.mem_of_getElem? x1)) rfl
        obtain ⟨y, y1, y2⟩ : ∃ y, ld32 C s2.mem (I1.V r <<< (5 : Nat)) = some y ∧ (argsD fs1 r).length < 2 ^ 31 ∧ MSrcW C ty1.pool.ms.at_ s2.mem (y <<< (2 : Nat)) ((argsD fs1 r).map I1.V) := by
          have hrr : fs1.vals[r]? = some (fs1.vals[r]'hr.2) := Array.getElem?_eq_getElem hr.2
          generalize fs1.vals[r]'hr.2 = rr at hrr
          rw [e1]
          by_cases c : ∃ a as, rr = .app a as
          · obtain ⟨a, as, rfl⟩ := c
            obtain ⟨w, w', z1, -, -, z4, z5, z6⟩ := hP1.args hr.1 hrr
            have ea : argsD fs1 r = as := by unfold argsD; rw [hrr]
            rw [ea]
            refine ⟨w, z1, by omega, fun j x hj => ?_⟩
            have hjl := (List.getElem?_eq_some_iff.mp hj).1
            rw [List.length_map] at hjl
            have ea : (w <<< (2 : Nat) + nw (4 * j)).toNat = (w <<< (2 : Nat)).toNat + 4 * j := by rw [BitVec.toNat_add, nw_toNat (by omega)]; omega
            have al := z4.al
            exact ⟨z4.rd j x hj, by omega, .inl (by omega)⟩
          · have ea : argsD fs1 r = [] := by
              unfold argsD; rw [hrr]
              cases rr <;> first | rfl | exact absurd ⟨_, _, rfl⟩ c
            obtain rfl : r = hd := by
              unfold NM.L2.headArgs2 at g1; rw [NM.L2.rowD_of hrr] at g1
              have q := congrArg Prod.fst g1
              cases rr <;> first | exact absurd ⟨_, _, rfl⟩ c | exact q
            exact ⟨_, g6, by rw [ea]; decide, by rw [ea]; exact fun j w q => by simp at q⟩
        refine wp_ev (by exact y1) (wp_pure ?_)
        refine ⟨ty1, I1, fs1, 0, _, I1.V r, cj, ls, _, _, _, hm2, by rw [List.length_map]; rfl, g5, by rw [List.length_map]; exact y2.1, hFr, hh, hRf, .inl ⟨rfl, y2.2⟩⟩
    · -- a number
      have q1 : 2 ^ 31 ≤ f.toNat := Nat.le_of_not_lt fun c => q1 (is_lit.mpr c)
      obtain ⟨k, hk31, hk32, rfl⟩ : ∃ k, f.toNat = 2 ^ 31 + k ∧ f.toNat < 2 ^ 32 ∧ M = .lit (.natVal k) := by
        cases hf with
        | lit h1 h2 => exact ⟨f.toNat - 2 ^ 31, by omega, h2, rfl⟩
        | val hv hx => have := (hP.v28 hv).2; rw [← hx] at this; omega
        | cell hi hx hs => rw [hx, cref_toNat (by omega)] at q1; omega
      have e31 : (2147483648 : W).toNat = 2 ^ 31 := rfl
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · obtain rfl : k = 0 := by have := congrArg BitVec.toNat q2; omega
        refine wp_ev (by exact cfg.zero.1.1) (wp_pure ?_)
        refine ⟨_, I, fs, 0, 0, f, fs.cfg.natZero, 0, [], [], .const natZeroName [], h.same (Sx := Sx) (v0 := v0) b rfl rfl, rfl, cfg.zero.1.2, by decide, fun env _ => .lit (.lit (.natVal 0)), ?_, ⟨rfl, fun j w V q => by simp at q⟩, .inl ⟨rfl, fun j w q => by simp at q⟩⟩
        rw [cfg.zero.2, hwf.atoms.lvls0]; rfl
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
          have : k ≠ 0 := fun c => q2 (BitVec.eq_of_toNat_eq (by omega))
          omega⟩
        have ef : (f - 1).toNat = 2 ^ 31 + k := by rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega
        refine wp_ev (by exact cfg.succ.1.1) (wp_pure ?_)
        refine ⟨_, I, fs, f - 1, 0, f, fs.cfg.natSucc, 0, [f - 1], [.lit (.natVal k)], .app (.const natSuccName []) [.lit (.natVal k)], h.same (Sx := Sx) (v0 := v0) b rfl rfl, rfl, cfg.succ.1.2, by show 1 < _; decide,
          fun env _ => .lit (.lit (.natVal (k + 1))), ?_, ⟨rfl, fun j w V q q' => ?_⟩, .inr ⟨fun c => ?_, rfl⟩⟩
        · rw [cfg.succ.2, hwf.atoms.lvls0]; rfl
        · obtain rfl : j = 0 := by have := (List.getElem?_eq_some_iff.mp q).1; simp at this; exact this
          obtain rfl : f - 1 = w := Option.some.inj q
          obtain rfl : NM.Val.lit (.natVal k) = V := Option.some.inj q'
          have := RefM.lit (σ := ty.pool.ms.at_) (I := I) (s := fs) (r := f - 1) (by omega) (by omega)
          rw [show (f - 1).toNat - 2 ^ 31 = k by omega] at this; exact this
        · rw [c] at ef; have : (0 : W).toNat = 0 := rfl
          omega
  rintro ys s1 ⟨ty1, I1, fs1, one, fp, fl, cj, ls, as, margs, M1, hm1, rfl, hcj, hal, hF1, hh1, hR1, hsrc⟩
  have hP1 := hm1.pre.pre
  have hwf1 := hP1.wf
  have ect : fs1.ct n = fs.ct n := by rw [hm1.le.ct]
  have hkor := rc_key hn hcj
  obtain ⟨j, hj, hsl⟩ := rc_slot (nw n <<< (32 : Nat) ||| nw cj)
  have hn0 : n ≠ 0 := fun c => by rw [c, H.z0 _ _ _ _ _ hP.tab] at hk; exact absurd hk (by decide)
  obtain ⟨σ1, mp1, ep1, sh1, hle1, hW1, hmp1⟩ := hm1.pre.open H.ma
  obtain ⟨k0, k1, k2⟩ := hW1.fix.rc j hj
  -- the row of the rule
  refine wp_ev (a := k0) ((congrArg (ld64 C s1.mem) hsl).trans k1) (wp_popS (wp_seqI (fun ys s2 => (∃ sl key, ys = [sl, key, one, fp, nw as.length, nw cj, nw n, nw e, nw (fs.ct n).mi, fl] ∧ sl = mrA j 0 ∧ key = BitVec.ofNat 64 (n * 2 ^ 32 + cj)) ∧
    (∃ ty2, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 ty2 b s2 I1 fs1) ∧
    (∀ q, ¬ MRcRow j q → s2.mem q = s1.mem q) ∧ ld64 C s2.mem (mrA j 0) = some (BitVec.ofNat 64 (n * 2 ^ 32 + cj))) ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun q => ?_
    · have hru := rule_wp (Sx := Sx) (v0 := v0) (s := s1.dec) H hm1.dc.pre (n := n) (cj := cj) (j := j) hn hcj (by rw [ect]; exact hk) hj
      rw [ect, ← hkor, ← hsl] at hru
      refine wp_call (hru.imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨⟨ty2, hm2⟩, h2, h3⟩
      refine wp_ite (fun q => wp_pure (.inl ⟨rfl, _, _, _, hm1.trans hm2 (Nat.le_refl _)⟩)) fun q => wp_pure ⟨⟨_, _, rfl, hsl, hkor⟩, ⟨ty2, hm2⟩, h2, ?_⟩
      rcases h3 with h3 | ⟨-, h3⟩
      · exact absurd h3 q
      · rw [hkor] at h3; exact h3
    · have q : k0 = nw n <<< (32 : Nat) ||| nw cj := Classical.byContradiction q
      exact wp_pure ⟨⟨_, _, rfl, hsl, hkor⟩, ⟨ty1, hm1.pre.refl b⟩, fun _ _ => rfl, by rw [k1, q, hkor]⟩
  clear k0 k1 k2 hW1 hmp1 hle1 σ1 mp1 ep1 sh1
  rintro ys s2 ⟨⟨sl, key, rfl, rfl, hkey⟩, ⟨ty2, hm2⟩, hfr2, hky⟩
  obtain ⟨σ2, mp2, ep2, sh2, hle2, hW2, hmp2⟩ := hm2.pre.open H.ma
  obtain ⟨k0, k1, k2⟩ := hW2.fix.rc j hj
  obtain rfl := Option.some.inj (k1.symm.trans hky)
  have hP2 := hm2.pre.pre
  obtain ⟨body, rp, nf, cnp, nl, br, t8, t12, t16, t20, t24, hrn, hc32, hl32, hRP⟩ : ∃ body rp nf cnp nl br, ld32 C s2.mem (mrA j 8) = some (I1.N body) ∧ ld32 C s2.mem (mrA j 12) = some (nw rp) ∧
      ld32 C s2.mem (mrA j 16) = some (nw nf) ∧ ld32 C s2.mem (mrA j 20) = some (nw cnp) ∧ ld32 C s2.mem (mrA j 24) = some (nw nl) ∧ rp + nf ≤ 2 ^ 16 ∧ cnp < 2 ^ 32 ∧ nl < 2 ^ 32 ∧ RuleP fs1 n cj body rp nf cnp nl br := by
    rcases k2 with k2 | ⟨n', cj', body, rp, nf, cnp, nl, br, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩
    · have := congrArg BitVec.toNat k2; rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at this; omega
    · have := congrArg BitVec.toNat u3; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      obtain ⟨rfl, rfl⟩ : n = n' ∧ cj = cj' := by omega
      exact ⟨body, rp, nf, cnp, nl, br, u4, u5, u6, u7, u8, u10, u11, u12, u13⟩
  clear hW2 hmp2 hle2 σ2 mp2 ep2 sh2 k1 k2
  have a0 := mrA_nat (k := 0) hj (by omega)
  have ak : ∀ d : Nat, d < 32 → mrA j 0 + nw d = mrA j d := fun d hd => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), a0, mrA_nat hj hd]; omega)
  refine wp_ev (a := nw nf) ((congrArg (ld32 C s2.mem) (ak 16 (by decide))).trans t16) (wp_ev (a := nw cnp) ((congrArg (ld32 C s2.mem) (ak 20 (by decide))).trans t20)
    (wp_ite (fun _ => wp_pure (.inl ⟨rfl, _, _, _, hm1.trans hm2 (Nat.le_refl _)⟩)) fun q1 => ?_))
  have hlen : as.length = cnp + nf := by
    have := congrArg BitVec.toNat (Classical.byContradiction q1 : nw as.length = nw cnp + nw nf)
    rw [nw_toNat (by omega), BitVec.toNat_add, nw_toNat hc32, nw_toNat (by omega)] at this; omega
  -- the instance
  have he1 : e < fs1.atoms.nls := Nat.lt_of_lt_of_le he hm1.le.atoms.nls
  refine wp_popS (wp_seqI (fun ys s3 => ∃ ii fs3 ty3, ys = [nw ii, nw cnp, nw nf, mrA j 0, key, one, fp, nw as.length, nw cj, nw n, nw e, nw (fs.ct n).mi, fl] ∧ ii < 2 ^ 32 ∧
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 ty3 b s3 I1 fs3 ∧ (∀ q, ¬ AtA q → s3.mem q = s2.mem q) ∧ (fs1.atoms.lvls e).length = nl ∧ ii < fs3.atoms.nin ∧
    (fs3.atoms.inst ii = NM.Inst.mk' (fs1.ct n).lps (fs1.atoms.lvls e) ∨ (fs1.atoms.lvls e = [] ∧ fs3.atoms.inst ii = NM.Inst.id))) ?_ ?_)
  · refine wp_ite (fun q2 => ?_) fun q2 => ?_
    · obtain rfl : e = 0 := nw_inj he32 (by decide) q2
      refine wp_ev (a := nw nl) ((congrArg (ld32 C s2.mem) (ak 24 (by decide))).trans t24) (wp_ite (fun q3 => wp_pure ?_) fun _ => wp_pure (.inl ⟨rfl, _, _, _, hm1.trans hm2 (Nat.le_refl _)⟩))
      obtain rfl : nl = 0 := nw_inj hl32 (by decide) q3
      exact ⟨0, fs1, ty2, rfl, by decide, hm2, fun _ _ => rfl, by rw [hwf1.atoms.lvls0]; rfl, hwf1.atoms.nin, .inr ⟨hwf1.atoms.lvls0, hwf1.atoms.inst0⟩⟩
    · obtain ⟨l1, l2⟩ := H.ct.rd.len ty2 b s2 I1 fs1 e hP2 he1
      refine wp_ev (by exact l1) (wp_ev (a := nw nl) ((congrArg (ld32 C s2.mem) (ak 24 (by decide))).trans t24) (wp_ite (fun _ => wp_pure (.inl ⟨rfl, _, _, _, hm1.trans hm2 (Nat.le_refl _)⟩)) fun q3 => ?_))
      have q3 : (fs1.atoms.lvls e).length = nl := nw_inj l2 hl32 (Classical.byContradiction q3)
      obtain ⟨wn, n1, qn⟩ := H.ct ty2 _ _ _ _ hP2.tab n hn
      refine wp_ev (by exact n1) (wp_ev (by exact qn.lps.1) (wp_call ((inst_fr (s := s2.dec) H.env hP2.dec he1 ⟨hP2.rep.2.1 _ _ qn.lps.2, he1⟩).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro w s3 ⟨ii, fs3, ty3, g1, rfl, g2, g3, g4, g5, g6⟩
      exact wp_pure ⟨ii, fs3, ty3, rfl, g2, hm2.dc.trans (.eng hm2.dc.pre g1 (.move g5)) (Nat.le_refl _), g6, q3, g3, .inl g4⟩
  rintro ys s3 ⟨ii, fs3, ty3, rfl, hii32, hm3, hfr3, hnl, hiin, hinst⟩
  have hm13 := hm1.trans hm3 (Nat.le_refl _)
  have h3 := hm3.pre
  have hP3 := h3.pre
  have hwf3 := hP3.wf
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h3.open H.ma
  have hhi := hW.hi
  have ho := hP3.ss
  have ht := hP3.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have g0 := GSS_nat
  have g1 := MPc_nat
  have g2 := MXc_nat
  have hmp8 : (nw mp).toNat = mp := nw_toNat (by omega)
  have cr : ∀ d, d < 32 → ld32 C s3.mem (mrA j d) = ld32 C s2.mem (mrA j d) ∨ d % 4 ≠ 0 := fun d hd => by
    by_cases c : d % 4 = 0
    · refine .inl (Memo.ld32_congr (by rw [mrA_nat hj hd]; omega) (hfr3 _ fun q => ?_))
      have e := Memo.align8_toNat (mrA j d); rw [mrA_nat hj hd] at e
      rcases q with q | q
      · have := q.num; omega
      · have := q.num; omega
    · exact .inr c
  have t12' : ld32 C s3.mem (mrA j 12) = some (nw rp) := ((cr 12 (by decide)).resolve_right (by decide)).trans t12
  have t8' : ld32 C s3.mem (mrA j 8) = some (I1.N body) := ((cr 8 (by decide)).resolve_right (by decide)).trans t8
  refine wp_ev (a := nw rp) ((congrArg (ld32 C s3.mem) (ak 12 (by decide))).trans t12') ?_
  refine wp_ev (a := nw mp) (by exact hmp) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hcap : mp + 65536 ≤ 520093696 := by
    have q : ¬ (520093696 : W).toNat < (nw mp + 65536).toNat := q
    rw [BitVec.toNat_add, hmp8, show (520093696 : W).toNat = 520093696 from rfl, show (65536 : W).toNat = 65536 from rfl] at q; omega
  clear q
  have hi : mp < 2 ^ 29 := by omega
  have eN : nw rp + nw nf = nw (rp + nf) := (BitVec.ofNat_add _ _).symm
  rw [MA_zero hi, MA4 hi, MA8 hi, MA12 hi]
  obtain ⟨z, hz⟩ : ∃ z, (19 + 4 * (rp + nf)) / 8 = z := ⟨_, rfl⟩
  have hz1 : 3 + (rp + nf) ≤ 2 * z := by omega
  have hz2 : z ≤ 40000 := by omega
  have ez : nw mp + (19 + (nw rp + nw nf) <<< (2 : Nat)) >>> (3 : Nat) = nw (mp + z) := by
    apply BitVec.eq_of_toNat_eq
    have e : ((nw rp + nw nf) <<< (2 : Nat)).toNat = 4 * (rp + nf) := by rw [eN, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    rw [nw_toNat (by omega), BitVec.toNat_add, hmp8, BitVec.toNat_ushiftRight, BitVec.toNat_add, e, show (19 : W).toNat = 19 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have wr : ∀ {m : W → W} {k : Nat} (x : W), k < 2 * z → ∃ m', st32 C m (MA mp k) x = some m' ∧ ld32 C m' (MA mp k) = some (lo32 x) ∧ (∀ j, j < 2 * z → j ≠ k → ld32 C m' (MA mp j) = ld32 C m (MA mp j)) ∧
      ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m' q = m q := fun {m k} x hk => by
    obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) H.dom hi hk (by omega) x
    exact ⟨m', a1, a2, a3, fun q hq => a4 q (by omega)⟩
  obtain ⟨m2, b1, b2, b3, b4⟩ := wr (m := s3.mem) (nw ii) (show 0 < 2 * z by omega)
  obtain ⟨m3, c1, c2, c3, c4⟩ := wr (m := m2) (nw rp + nw nf) (show 1 < 2 * z by omega)
  obtain ⟨m4, d1, d2, d3, d4⟩ := wr (m := m3) 0 (show 2 < 2 * z by omega)
  rw [lo32_small (by rw [nw_toNat hii32]; exact hii32)] at b2
  rw [eN, lo32_small (by rw [nw_toNat (by omega)]; omega)] at c2
  rw [lo32_small (by decide)] at d2
  have hdP : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
  have hdX : C.dom MXc = true := H.dom _ (by decide) (by decide) (by decide)
  have hdG : C.dom GSS = true := ho.2
  refine wp_upd (by exact b1) (wp_upd (by exact c1) (wp_upd (by exact d1) (wp_st64 (by exact hdP) ?_)))
  have hG4 : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m4 q = s3.mem q := fun q hq => by rw [d4 q hq, c4 q hq, b4 q hq]
  obtain ⟨b', hb'⟩ : ∃ b' : W, b - (nw (fs.ct n).mi + 1) <<< (2 : Nat) = b' := ⟨_, rfl⟩
  have hmi : (fs.ct n).mi < ws.length := by have := (List.getElem?_eq_some_iff.mp hm0).1; rw [hR.1]; exact this
  have hwl : 4 * ws.length < 2 ^ 33 := by have := ht.hi; have := hbt.lo; omega
  have hb4 : b'.toNat + 4 * ((fs.ct n).mi + 1) = b.toNat := by
    have e : ((nw (fs.ct n).mi + 1) <<< (2 : Nat) : W).toNat = 4 * ((fs.ct n).mi + 1) := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl, Nat.shiftLeft_eq]; omega
    have := b.isLt
    rw [← hb', BitVec.toNat_sub, e]; omega
  have hrpmi : rp ≤ (fs.ct n).mi := by obtain ⟨-, -, r3, -, -, -, -, r8, -⟩ := hRP; rw [r8, ← ect]; exact r3
  refine wp_ev (a := b) (by
    show ld64 C (upd1 m4 MPc _) GSS = _
    unfold ld64; rw [ite_eq_left hdG, upd1_ne _ _ (by decide), hG4 _ (by omega)]
    have := ho.1; unfold ld64 at this; rw [ite_eq_left hdG] at this; exact this) (wp_st64 (by exact hdG) ?_)
  refine wp_ev (a := I1.N body) (by
    show ld32 C (upd1 (upd1 m4 MPc _) GSS _) (mrA j 0 + 8) = _
    rw [show mrA j 0 + 8 = mrA j 8 from ak 8 (by decide)]
    have e := Memo.align8_toNat (mrA j 8); rw [mrA_nat hj (by omega)] at e
    rw [← t8']; exact Memo.ld32_congr (by rw [mrA_nat hj (by omega)]; omega) (by rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), hG4 _ (by omega)])) (wp_st64 (by exact hdX) ?_)
  show wp _ _ X (⟨upd1 (upd1 (upd1 m4 MPc (nw mp + (19 + (nw rp + nw nf) <<< (2 : Nat)) >>> (3 : Nat))) GSS (b - (nw (fs.ct n).mi + 1) <<< (2 : Nat))) MXc (I1.N body), s3.clock, s3.ffi⟩ : St σ)
  rw [ez, hb']
  -- the entries
  obtain ⟨es, hes⟩ : ∃ es, ws.take rp ++ as.drop cnp = es := ⟨_, rfl⟩
  have hesl : es.length = rp + nf := by rw [← hes, List.length_append, List.length_take, List.length_drop]; omega
  have hR3 : RefsM σm I1 fs3 ws Ds := ((hm13.refs hwf hR).mono hle (fun _ _ => rfl) (.refl _) hwf3)
  have hA3 : RefsM σm I1 fs3 as margs := ((hm3.refs hwf1 hR1).mono hle (fun _ _ => rfl) (.refl _) hwf3)
  have hE3 : RefsM σm I1 fs3 es (Ds.take rp ++ margs.drop cnp) := hes ▸ refs_append (hR3.take rp) (refs_drop hA3 cnp)
  have hpn := h3.pin (Sx := Sx) (v0 := v0) (s' := s3) H.env H.ma hle hW hmp rfl rfl
  have he32 : ∀ (i : Nat) (w : W), es[i]? = some w → w.toNat < 2 ^ 32 := fun i w hw => by
    have := (List.getElem?_eq_some_iff.mp hw).1
    exact (hpn.pre.pre.ref32 (hE3.2 i w _ hw (List.getElem?_eq_getElem (by rw [← hE3.1]; exact this)))).1
  have hw0 : EnvW C s3.mem mp z b' (I1.N body) ii (rp + nf) es 0 (upd1 (upd1 (upd1 m4 MPc (nw (mp + z))) GSS b') MXc (I1.N body)) := by
    generalize hmf : upd1 (upd1 (upd1 m4 MPc (nw (mp + z))) GSS b') MXc (I1.N body) = mf
    have hG : ∀ q : W, q ≠ GSS → q ≠ MXc → q ≠ MPc → mf q = m4 q := fun q q1 q2 q3 => by rw [← hmf, upd1_ne _ _ q2, upd1_ne _ _ q1, upd1_ne _ _ q3]
    have rk : ∀ k, k < 2 * z → ld32 C mf (MA mp k) = ld32 C m4 (MA mp k) := fun k hk => by
      have := MA_toNat (i := mp) (k := k) (by omega); have := Memo.align8_toNat (MA mp k)
      exact Memo.ld32_congr (by omega) (hG _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
    refine ⟨by rw [← hmf, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide)]; exact upd1_self _ _ _, by rw [← hmf, upd1_ne _ _ (by decide)]; exact upd1_self _ _ _, by rw [← hmf]; exact upd1_self _ _ _,
      fun q q1 q2 => ?_, ?_, ?_, ?_, fun i w q => absurd q (Nat.not_lt_zero _)⟩
    · rw [hG q q2 (fun c => q1 (.inr (.inr c))) fun c => q1 (.inr (.inl c)), hG4 q fun c => q1 (.inl c)]
    · rw [rk 0 (by omega), d3 0 (by omega) (by omega), c3 0 (by omega) (by omega)]; exact b2
    · rw [rk 1 (by omega), d3 1 (by omega) (by omega)]; exact c2
    · rw [rk 2 (by omega)]; exact d2
  generalize upd1 (upd1 (upd1 m4 MPc (nw (mp + z))) GSS b') MXc (I1.N body) = mw at hw0
  -- the end
  have fin : ∀ s4 : St σ, s4.ffi = s3.ffi → EnvW C s3.mem mp z b' (I1.N body) ii (rp + nf) es (rp + nf) s4.mem →
      IotaR (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty b s I fs (.app (.const (fs.atoms.name n) (fs.atoms.lvls e)) Ds) ws Ds (fs.ct n).mi (cref mp) s4 := by
    intro s4 f4 w4
    have hWf : MW C σm mp ep sh s4.mem I1 fs3 := hW.frame hwf3 fun q hq => w4.u q (fun c => c.not_use hq hhi) fun c => by
      have e1 := MEPc_nat; have e2 := MDc_nat; have e3 := MSHc_nat; have e4 := MTNc_nat
      rw [c] at hq; unfold MUse at hq
      rcases hq with q | q | q | q | q | q | q <;> first | omega | (have := congrArg BitVec.toNat q; omega)
    generalize hEn : (⟨.chunk ii ((Ds.take rp ++ margs.drop cnp).reverse ++ []), z⟩ : MEnt) = En
    have hW2 := hWf.add hwf3 (e := En) (by rw [← hEn]; show 0 < z; omega) (mp' := mp + z) (by rw [← hEn]; exact Nat.le_refl _) (by omega) (by
      rw [← hEn]
      refine ⟨es, 0, 0, [], Ds.take rp ++ margs.drop cnp, w4.w0, by rw [hesl]; exact w4.w1, w4.w2, fun i w q => w4.rd i w (by rw [← hesl]; exact (List.getElem?_eq_some_iff.mp q).1) q, hiin, hii32, by omega, ?_, .nil rfl, rfl, .inl rfl⟩
      rw [hEn]
      exact ⟨hE3.1, fun i w V q q' => .inr ((hE3.2 i w V q q').mono (hWf.leSet _) (fun _ _ => rfl) (.refl fs3) hwf3)⟩)
    have hkeep : ∀ kb : W, kb.toNat ≤ SSE + 128 → Keep C kb s3.mem s4.mem := fun kb hkb a a1 a2 a3 => by
      have h8 := Memo.align8_toNat a
      refine Memo.ld32_congr a2 (w4.u _ (fun c => ?_) (ne_of_toNat (by omega)))
      have := c.own; unfold MaOwn at this; omega
    have hbt' : TopOK b' := ⟨by have := hbt.lo; omega, by have := ht.hi; omega, by have := ht.al; omega⟩
    have hst := h3.put (Sx := Sx) (v0 := v0) (kb := base) (b' := b') (s' := s4) H.env H.ma (by rw [f4]; exact .refl _)
      (fun q q1 _ q3 => w4.u q (fun c => q1 c.own) q3) w4.g hbt' (hkeep _ hbt.hi) hW2 (by unfold ld64; rw [ite_eq_left hdP, w4.p]) (hle.trans (hWf.leSet _))
    have hmb := ((h.same (Sx := Sx) (v0 := v0) base (s' := s) rfl rfl).trans hm13 (by omega)).trans hst (Nat.le_refl _)
    have en3 : fs3.atoms.name = fs.atoms.name := hm13.le.atoms.name
    have en31 : fs3.atoms.name = fs1.atoms.name := hm3.le.atoms.name
    have ec31 : fs3.ct n = fs1.ct n := by rw [hm3.le.ct]
    have hnx := hm3.later.next hwf1
    have hRP3 := hRP.mono hnx
    have el : fs3.atoms.lvls e = fs1.atoms.lvls e := hm3.le.atoms.lvls e he1
    have el0 : fs3.atoms.lvls e = fs.atoms.lvls e := hm13.le.atoms.lvls e he
    have key3 := iota_fact (Ds := Ds) hwf3 hP3.rep.1.lv.name hRP3 (by rw [el]; exact hnl) (by rw [ec31, ect]; exact hm0) (((hF.later hm1.later hwf).trans hF1).later hm3.later hwf1)
      (by rw [en31]; exact hh1) (by rw [← hR1.1]; exact hlen) (ii := ii) (by rw [ec31, el]; exact hinst)
    rw [ec31, ect, en3, el0] at key3
    refine .inr ⟨_, b', I1, fs3, body, ii, _, ?_, hmb, hb4, hRP3.body_lt, by unfold ld64; rw [ite_eq_left hdX, w4.x], .chunk hi rfl hiin (by rw [← hEn]; exact MSt.set_self _ _ _),
      ((hS.keep ht.al hm13.keep (Nat.le_refl _)).drop hmi hb4).keep hbt'.al (hkeep _ hbt'.hi) (Nat.le_refl _), by rw [List.append_nil]; exact key3⟩
    intro c
    have := congrArg BitVec.toNat c; rw [cref_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  -- the leading arguments
  have esr : (b - nw rp <<< (2 : Nat)).toNat + 4 * rp = b.toNat := by
    have e : (nw rp <<< (2 : Nat) : W).toNat = 4 * rp := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    have := b.isLt
    rw [BitVec.toNat_sub, e]; omega
  have hS3 : Stk C s3.mem b ws := hS.keep ht.al hm13.keep (Nat.le_refl _)
  have es1 : ∀ k, k < rp → es[k]? = ws[k]? := fun k hk => by rw [← hes, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take, ite_eq_left hk]
  have es2 : ∀ k, es[rp + k]? = as[cnp + k]? := fun k => by
    rw [← hes, List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_drop]
  have hzi : mp + z ≤ 2 ^ 29 := by omega
  refine wp_popS (wp_seqI (fun ys s4 => s4.ffi = s3.ffi ∧ EnvW C s3.mem mp z b' (I1.N body) ii (rp + nf) es rp s4.mem ∧
    ys = [b - nw rp <<< (2 : Nat), nw rp + nw nf, MA mp (3 + rp), nw mp, nw rp, nw ii, nw cnp, nw nf, mrA j 0, key, one, fp, nw as.length, nw cj, nw n, nw e, nw (fs.ct n).mi, fl]) ?_ ?_)
  · refine wp_popS (wp_while (fun ys s4 => s4.ffi = s3.ffi ∧ ∃ k t, k ≤ rp ∧ t.toNat + 4 * k = b.toNat ∧ EnvW C s3.mem mp z b' (I1.N body) ii (rp + nf) es k s4.mem ∧
      ys = [b - nw rp <<< (2 : Nat), t, nw rp + nw nf, MA mp (3 + k), nw mp, nw rp, nw ii, nw cnp, nw nf, mrA j 0, key, one, fp, nw as.length, nw cj, nw n, nw e, nw (fs.ct n).mi, fl]) ?_ ⟨rfl, 0, b, Nat.zero_le _, rfl, hw0, rfl⟩)
    rintro ys s4 ⟨f4, k, t, hk, htk, w4, rfl⟩
    refine ⟨if t ≠ b - nw rp <<< (2 : Nat) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have q : t = b - nw rp <<< (2 : Nat) := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      obtain rfl : k = rp := by rw [q] at htk; omega
      exact ⟨f4, w4, by rw [q]; rfl⟩
    · have q : t ≠ b - nw rp <<< (2 : Nat) := fun c => q (ite_eq_right fun x => x c)
      have hk : k < rp := Nat.lt_of_le_of_ne hk fun c => q (BitVec.eq_of_toNat_eq (by omega))
      have hwk : ws[k]? = some ws[k] := List.getElem?_eq_getElem (by omega)
      have et : t - 4 = stA b k := by
        apply BitVec.eq_of_toNat_eq
        have := t.isLt; have := hbt.lo
        rw [stA_toNat (by omega), BitVec.toNat_sub, show (4 : W).toNat = 4 from rfl]; omega
      have hld : ld32 C s4.mem (stA b k) = some ws[k] := by
        rw [← hS3.rd k _ hwk]
        have e1 := stA_toNat (sp := b) (j := k) (by omega)
        have h8 := Memo.align8_toNat (stA b k)
        have := hbt.lo; have := ht.hi; have := ht.al
        refine Memo.ld32_congr (by omega) (w4.u _ (fun c => ?_) (ne_of_toNat (by omega)))
        have := c.own; unfold MaOwn at this; omega
      obtain ⟨m', x1, x2⟩ := w4.step H.dom hzi hz1 (by omega) ((es1 k hk).trans hwk) (he32 k _ ((es1 k hk).trans hwk))
      refine wp_ev (a := ws[k]) (by show ld32 C s4.mem (t - 4) = _; rw [et]; exact hld) (wp_upd (m := m') (by exact x1) (wp_pure ⟨f4, k + 1, t - 4, hk, ?_, x2, ?_⟩))
      · rw [et, stA_toNat (by omega)]; have := hbt.lo; omega
      · show [_, t - 4, _, MA mp (3 + k) + 4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [show MA mp (3 + k) + 4 = MA mp (3 + (k + 1)) from MA_add (d := 1) (by omega)]
  rintro ys s4 ⟨f4, w4, rfl⟩
  have hret : nw mp ||| 1073741824 = cref mp := cref_or hi
  refine wp_seqS (wp_ite (fun q1 => wp_pure ?_) fun q1 => ?_)
  rotate_left
  · -- the predecessor of a number
    rcases hsrc with ⟨c, -⟩ | ⟨-, hs⟩
    · exact absurd c q1
    rw [hs, List.length_singleton] at hlen
    refine wp_seqS (wp_ite (fun q2 => wp_pure (wp_pure ?_)) fun q2 => ?_)
    · obtain rfl : nf = 0 := nw_inj (by omega) (by decide) q2
      show IotaR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (nw mp ||| 1073741824) _
      rw [hret]; exact fin s4 f4 w4
    · have : nf ≠ 0 := fun c => q2 (by rw [c]; rfl)
      obtain ⟨rfl, rfl⟩ : nf = 1 ∧ cnp = 0 := by omega
      have h1 : es[rp]? = some one := by have := es2 0; rw [Nat.add_zero] at this; rw [this, hs]; rfl
      obtain ⟨m', x1, x2⟩ := w4.step H.dom hzi hz1 (by omega) h1 (he32 rp _ h1)
      refine wp_upd (m := m') (by exact x1) (wp_pure (wp_pure ?_))
      show IotaR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (nw mp ||| 1073741824) _
      rw [hret]; exact fin ⟨m', s4.clock, s4.ffi⟩ f4 x2
  -- the fields
  obtain ⟨-, hsw⟩ := hsrc.resolve_right fun c => c.1 q1
  have epn : ∀ k, k ≤ nf → (nw (4 * (cnp + k)) : W).toNat = 4 * (cnp + k) := fun k hk => by show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have e2 : ∀ x : Nat, x < 2 ^ 32 → (nw x <<< (2 : Nat) : W) = nw (4 * x) := fun x hx => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_shiftLeft, nw_toNat hx, Nat.shiftLeft_eq]; show _ = (BitVec.ofNat 64 _).toNat; rw [BitVec.toNat_ofNat]; omega)
  have eadd : ∀ x y : Nat, (nw x + nw y : W) = nw (x + y) := fun x y => (BitVec.ofNat_add _ _).symm
  have efe : fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) = fp + nw (4 * (cnp + nf)) := by rw [e2 _ hc32, e2 _ (by omega), BitVec.add_assoc, eadd, Nat.mul_add]
  have efp : fp + nw cnp <<< (2 : Nat) = fp + nw (4 * (cnp + 0)) := by rw [e2 _ hc32, Nat.add_zero]
  refine wp_popS (wp_seqI (fun ys s5 => s5.ffi = s3.ffi ∧ EnvW C s3.mem mp z b' (I1.N body) ii (rp + nf) es (rp + nf) s5.mem ∧ ys.getD 4 0 = nw mp) ?_ ?_)
  · refine wp_while (fun ys s5 => s5.ffi = s3.ffi ∧ ∃ k p, k ≤ nf ∧ p = fp + nw (4 * (cnp + k)) ∧ EnvW C s3.mem mp z b' (I1.N body) ii (rp + nf) es (rp + k) s5.mem ∧
      ys = [fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat), b - nw rp <<< (2 : Nat), nw rp + nw nf, MA mp (3 + (rp + k)), nw mp, nw rp, nw ii, nw cnp, nw nf, mrA j 0, key, one, p, nw as.length, nw cj, nw n, nw e, nw (fs.ct n).mi, fl]) ?_
      ⟨f4, 0, _, Nat.zero_le _, efp, w4, rfl⟩
    rintro ys s5 ⟨f5, k, p, hk, hp, w5, rfl⟩
    have hpe : p = fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) ↔ k = nf := by
      rw [efe, hp]
      refine ⟨fun c => ?_, fun c => by rw [c]⟩
      have c := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp c)
      rw [epn k hk, epn nf (Nat.le_refl _)] at c; omega
    refine ⟨if p ≠ fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have q : p = _ := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      obtain rfl := hpe.mp q
      exact ⟨f5, w5, rfl⟩
    · have q : p ≠ fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) := fun c => q (ite_eq_right fun x => x c)
      have hk : k < nf := Nat.lt_of_le_of_ne hk fun c => q (hpe.mpr c)
      have hak : as[cnp + k]? = some as[cnp + k] := List.getElem?_eq_getElem (by omega)
      obtain ⟨l1, l2, l3⟩ := hsw _ _ hak
      rw [← hp] at l1 l2 l3
      have h8 := Memo.align8_toNat p
      have hob : ∀ i e, ty1.pool.ms.at_ i = some e → i + e.sz ≤ mp := fun i e he => (hW.obj.rng i e (hle _ _ (hm3.pm _ _ he))).2.2
      have hld : ld32 C s5.mem p = some as[cnp + k] := by
        rw [← l1]
        have o1 : s5.mem (align8 p) = s3.mem (align8 p) := w5.u _ (fun c => by
          rcases c with c | c | c
          · rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩
            · omega
            · have := hob i e o1; omega
          · rw [c] at h8; rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩ <;> omega
          · rw [c] at h8; rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩ <;> omega) (ne_of_toNat (by rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩ <;> omega))
        have o2 : s3.mem (align8 p) = s2.mem (align8 p) := hfr3 _ fun c => by
          have c := c.imp LvA.num LtA.num
          rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩
          · omega
          · have := hob i e o1; omega
        have o3 : s2.mem (align8 p) = s1.mem (align8 p) := hfr2 _ fun c => by
          unfold MRcRow at c
          rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩
          · omega
          · have := hob i e o1; omega
        exact Memo.ld32_congr l2 (o1.trans (o2.trans o3))
      have h1 := (es2 k).trans hak
      obtain ⟨m', x1, x2⟩ := w5.step H.dom hzi hz1 (by omega) h1 (he32 _ _ h1)
      refine wp_ev (a := as[cnp + k]) (by exact hld) (wp_upd (m := m') (by exact x1) (wp_pure ⟨f5, k + 1, p + 4, hk, ?_, x2, ?_⟩))
      · rw [hp, BitVec.add_assoc, show nw (4 * (cnp + k)) + 4 = nw (4 * (cnp + (k + 1))) from eadd _ 4]
      · show [_, _, _, MA mp (3 + (rp + k)) + 4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [show MA mp (3 + (rp + k)) + 4 = MA mp (3 + (rp + (k + 1))) from MA_add (d := 1) (by omega)]
        rfl
  rintro ys s5 ⟨f5, w5, h5⟩
  refine wp_pure ?_
  show IotaR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ys.getD 4 0 ||| 1073741824) _
  rw [h5, hret]; exact fin s5 f5 w5
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.m_iota_wp
