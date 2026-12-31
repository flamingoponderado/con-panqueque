import ConPanqueque.Lift.Trial.McArgs
import ConPanqueque.Lift.Trial.McIota

/-!
# Trial: a recursor application whose major is evaluated first (`m_case`)
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)

variable {σ : Type}

/-- Two lists of values that mean the same, one by one. -/
def FEqvs (fs : State) (Ds Vs : List Val) : Prop := ∀ env, EnvAt env fs → Eqvs env Ds Vs

section
variable {fs : State}

theorem eqvs_len {env : ConLeche.Env} {xs ys : List Val} (h : Eqvs env xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

theorem absN_row (hwf : fs.WF) {n : Nat} {r : NRec} (h : RowIs fs.nodes n r) : absN fs.atoms fs.nodes n = absNRow fs.atoms (absN fs.atoms fs.nodes) r := by
  obtain ⟨e, h1, rfl⟩ := h; exact NM.L2.absN_eq (hwf.nodes.kids n e h1) h1

/-- The environment of a rule: the parameters and minors, then the fields. -/
theorem slot_env {P F : List Val} {k : Nat} : (k < F.length → slot (P ++ F).reverse k = F.getD (F.length - 1 - k) .dummy) ∧
    (F.length ≤ k → k < P.length + F.length → slot (P ++ F).reverse k = P.getD (P.length - 1 - (k - F.length)) .dummy) := by
  rw [List.reverse_append]
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · rw [slot_append_left (by rw [List.length_reverse]; exact h), slot_rev h]
  · rw [slot_append_right (by rw [List.length_reverse]; exact h), List.length_reverse, slot_rev (by omega)]

/-- **A rule that selects a branch**: the recursor's application is the branch at the fields, at `nr` more arguments and at the arguments behind the major. -/
theorem case_fact (hwf : fs.WF) (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) {n h c ls cj body rp nf cnp nl pos nr a am : Nat} {br : W} {as : List Nat} (hS : Spn fs.nodes n h as) (hc : RowIs fs.nodes h (.const c ls))
    (hR : RuleP fs c cj body rp nf cnp nl br) (hB : BranchP fs.nodes body rp nf pos nr) (hnl : (fs.ct c).nlps = (fs.atoms.lvls ls).length) (hmi : (fs.ct c).mi < as.length)
    (ham : as[as.length - 1 - (fs.ct c).mi]? = some am) (ha : as[as.length - pos]? = some a) {i : NM.Inst} {l : List Val} {M : Val} {usj : List ConLeche.Level} {margs : List Val}
    (hF : Fact fs (clo (absN fs.atoms fs.nodes am) i l) M) (hh : M.headArgs = (.const (fs.atoms.name cj) usj, margs)) (hlen : margs.length = cnp + nf) :
    ∃ Xs : List Val, Xs.length = nr ∧ Fact fs (clo (absN fs.atoms fs.nodes n) i l) (.app (clo (absN fs.atoms fs.nodes a) i l) (margs.drop cnp ++ Xs ++ (as.reverse.map fun a => clo (absN fs.atoms fs.nodes a) i l).drop ((fs.ct c).mi + 1))) := by
  obtain ⟨hv, v, xs, bs, b1, b2, -, b4, b5, b6, b7, b8, b9, b10⟩ := hB
  have hrp : (fs.ct c).rp ≤ (fs.ct c).mi := hR.2.2.1
  have erp : rp = (fs.ct c).rp := hR.2.2.2.2.2.2.2.1
  have enl : nl = (fs.ct c).nlps := hR.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Ds, hDs⟩ : ∃ Ds, Ds = as.reverse.map fun a => clo (absN fs.atoms fs.nodes a) i l := ⟨_, rfl⟩
  have hDl : Ds.length = as.length := by rw [hDs, List.length_map, List.length_reverse]
  have hDg : ∀ (t x : Nat), t < as.length → as[as.length - 1 - t]? = some x → Ds[t]? = some (clo (absN fs.atoms fs.nodes x) i l) := fun t x ht hx => by
    rw [hDs, List.getElem?_map, List.getElem?_reverse ht, hx]; rfl
  obtain ⟨us, hus⟩ : ∃ us, us = (fs.atoms.lvls ls).map (ConLeche.Level.subst i.ps i.us) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (Ds.take rp ++ margs.drop cnp).reverse := ⟨_, rfl⟩
  have hTl : (Ds.take rp).length = rp := by rw [List.length_take]; omega
  have hFl : (margs.drop cnp).length = nf := by rw [List.length_drop]; omega
  have key := iota_gen hwf hinj hR (us := us) (ei := NM.Inst.mk' (fs.ct c).lps us) (usj := usj) (Ds := Ds) (margs := margs) (by rw [hus, List.length_map, enl, hnl]) (hDg _ _ hmi ham) hF hh hlen (.inl rfl)
  rw [← hE] at key
  obtain ⟨J, hJ⟩ : ∃ J, J = NM.Inst.mk' (fs.ct c).lps us := ⟨_, rfl⟩
  rw [← hJ] at key
  refine ⟨xs.reverse.map fun a => clo (absN fs.atoms fs.nodes a) J E, by rw [List.length_map, List.length_reverse, b2], fun env q => ?_⟩
  rw [← hDs]
  -- the spine, its head
  have s1 : Eqv env (clo (absN fs.atoms fs.nodes n) i l) (.app (.const (fs.atoms.name c) us) Ds) := by
    refine (spine_eqv hwf hS).trans ?_
    rw [← hDs]
    refine NM.Eqv.app ?_ (.refl _)
    rw [absN_row hwf hc, hus]; exact NM.clo_const _ _ _ _
  -- the head of the rule's body
  have s2 : Eqv env (clo (absN fs.atoms fs.nodes hv) J E) (clo (absN fs.atoms fs.nodes a) i l) := by
    rw [absN_row hwf b6]
    refine (NM.clo_bvar v J E).trans ?_
    rw [hE, (slot_env (P := Ds.take rp) (F := margs.drop cnp)).2 (by omega) (by omega), hTl, hFl, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      hDg _ a (by omega) (by rw [show as.length - 1 - (rp - 1 - (v - nf)) = as.length - pos by omega]; exact ha)]
    exact .refl _
  -- the fields
  have s3 : Eqvs env (bs.reverse.map fun a => clo (absN fs.atoms fs.nodes a) J E) (margs.drop cnp) := by
    refine eqvs_of (by rw [List.length_map, List.length_reverse, hFl]; omega) fun t x y hx hy => ?_
    rw [List.getElem?_map] at hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
    have htl := (List.getElem?_eq_some_iff.mp hb).1
    rw [List.length_reverse] at htl
    rw [List.getElem?_reverse htl] at hb
    rw [absN_row hwf (b5 _ _ hb)]
    refine (NM.clo_bvar _ J E).trans ?_
    rw [hE, (slot_env (P := Ds.take rp) (F := margs.drop cnp)).1 (by omega), hFl, show nf - 1 - (bs.length - 1 - t) = t by omega, List.getD_eq_getElem?_getD, hy]
    exact .refl _
  have s4 : Eqv env (clo (absN fs.atoms fs.nodes body) J E) (.app (clo (absN fs.atoms fs.nodes a) i l) (margs.drop cnp ++ xs.reverse.map fun a => clo (absN fs.atoms fs.nodes a) J E)) := by
    refine (spine_eqv hwf b1).trans (NM.Eqv.app s2 ?_)
    rw [List.reverse_append, List.map_append]
    exact s3.append (.refl _)
  exact s1.red.trans ((key env q).trans ((NM.Eqv.app s4 (.refl _)).trans (NM.eqv_app_app _ _ _)).red)

/-- **The branch is entered** under all the fields at once. -/
theorem lam_fact (hwf : fs.WF) {k a b : Nat} (hL : LamN fs.nodes k a b) {ii : Nat} {Ds : List Val} {P : Val} : ∀ {l : List Val} {j : Nat}, j + k ≤ Ds.length →
    Fact fs P (.app (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) ((Ds.take j).reverse ++ l)) (Ds.drop j)) → Fact fs P (.app (clo (absN fs.atoms fs.nodes b) (fs.atoms.inst ii) ((Ds.take (j + k)).reverse ++ l)) (Ds.drop (j + k))) := by
  induction hL with
  | nil a => exact fun _ h => h
  | @cons k a t c b h1 _ ih =>
    intro l j hj h
    have := ih (l := l) (j := j + 1) (by omega) (beta_fact (by omega) (absN_row hwf h1) h)
    rw [show j + (k + 1) = j + 1 + k by omega]; exact this

/-- The entries that the branch does not use are not needed. -/
theorem clo_unused {e : Expr} {i : NM.Inst} {nr : Nat} {F Xs l : List Val} (hX : Xs.length = nr) (hu : ∀ k, k < nr → uses e k = false) :
    clo e i ((F ++ Xs).reverse ++ l) = clo e i ((F ++ List.replicate nr Val.dummy).reverse ++ l) := by
  refine NM.clo_congr (fun _ => rfl) fun k hk => ?_
  have hk : nr ≤ k := Nat.le_of_not_lt fun c => by rw [hu k c] at hk; exact nomatch hk
  have hs : ∀ Ys : List Val, Ys.length = nr → slot ((F ++ Ys).reverse ++ l) k = slot (F.reverse ++ l) (k - nr) := fun Ys hY => by
    rw [List.reverse_append, List.append_assoc, slot_append_right (by rw [List.length_reverse]; omega), List.length_reverse, hY]
  rw [hs Xs hX, hs _ List.length_replicate]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty' : Gh} {b b' kb : W} {s s' : St σ} {I I' : IdMap} {fs fs' : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **The pool of arguments is pinned** as it is. -/
theorem MPre.pinP (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) : ∃ sp p, MPre (lvlSvc hctx hD hX slot S) T nn (ty.pin sp p) b s I fs ∧ ty.sp ≤ sp ∧
    (∀ a : W, a.toNat % 4 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 4 * ty.sp → p a = ty.pool a) ∧
    ∀ v hd as, 0 < v → fs.vals[v]? = some (.app hd as) → ∃ w w', ld32 C s.mem (I.V v <<< (5 : Nat)) = some w ∧
      ld32 C s.mem (I.V v <<< (5 : Nat) + 20) = some w' ∧ w' >>> (16 : Nat) = BitVec.ofNat 64 as.length ∧ ArgSrc C sp b s.mem I (w <<< (2 : Nat)) as := by
  obtain ⟨sp, p, h1, h2, h3, h4⟩ := h.pre.pin
  exact ⟨sp, p, ⟨h1, h.md⟩, h2, h3, h4⟩

/-- **The pin taken off.** -/
theorem MStep.unpin {sp : Nat} {p : W → W} {m : W → W} {φ : HolFfiState σ} (hs : ty.sp ≤ sp) (hp : ∀ a : W, a.toNat % 4 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 4 * ty.sp → p a = ty.pool a)
    (h : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb (ty.pin sp p) m φ I fs ty' b' s' I' fs') : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs (ty'.pin ty.sp ty.pool.w) b' s' I' fs' := by
  have g1 : ty'.sp = sp := h.sp
  have g2 : ty'.pool.w = p := h.pw
  obtain ⟨⟨⟨cells, q1, q2⟩, q3, q4⟩, hmd⟩ := h.pre
  refine ⟨h.sf, h.ext, h.nodes, h.grow, h.le, rfl, rfl, h.pm, ⟨⟨⟨cells, ⟨q1.evm.reghost fun S F hM => { hM with col := ⟨hM.col.rd, hM.col.zero, hM.col.lrd⟩, pool := ?_ }, q1.evc, q1.top, q1.wf, q1.cok⟩, q2⟩, q3.repool, T.pool q4⟩, hmd⟩, h.keep, h.mr⟩
  refine ⟨Nat.le_trans hs (g1 ▸ hM.pool.le), fun a a1 a2 a3 => ?_⟩
  have a3 : a.toNat < 4 * ty.sp := a3
  rw [hM.pool.rd a a1 a2 (by omega), g2]; exact congrArg some (hp a a1 a2 a3)

/-- **Where the arguments `margs` of an evaluated major are**: in a constructor's cell, or in the pool below the mark. -/
inductive SrcP (ty : Gh) (I : IdMap) (fs : State) (p : W) (margs : List Val) : Prop
  | cell {i z : Nat} {c : Name} {us : List ConLeche.Level} : i < 2 ^ 29 → p = MA i 5 → ty.pool.ms.at_ i = some ⟨.cell (.app (.const c us) margs), z⟩ → SrcP ty I fs p margs
  | pool {as : List W} : RefsM ty.pool.ms.at_ I fs as margs → (∀ (j : Nat) w, as[j]? = some w → (p + nw (4 * j)).toNat % 4 = 0 ∧ 2 ^ 30 ≤ (p + nw (4 * j)).toNat ∧ (p + nw (4 * j)).toNat < 4 * ty.sp ∧ ty.pool.w (p + nw (4 * j)) = w) → SrcP ty I fs p margs

theorem SrcP.step {p : W} {margs : List Val} {m : W → W} {φ : HolFfiState σ} (h : SrcP ty I fs p margs) (hs : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty' b' s' I' fs') (hwf : fs.WF) : SrcP ty' I' fs' p margs := by
  cases h with
  | cell h1 h2 h3 => exact .cell h1 h2 (hs.pm _ _ h3)
  | pool h1 h2 => exact .pool (hs.refs hwf h1) fun j w q => by rw [hs.sp, hs.pw]; exact h2 j w q

/-- They can be read there. -/
theorem SrcP.words {p : W} {margs : List Val} (h : SrcP ty I fs p margs) (hP : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hle : ty.pool.ms.at_.Le σm) (hW : MW C σm mp ep sh s.mem I fs) :
    ∃ as, RefsM σm I fs as margs ∧ MSrcW C σm s.mem p as := by
  have hhi := hW.hi
  cases h with
  | @cell i z c us h1 h2 h3 =>
    have hσ := hle _ _ h3
    obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ
    have r3 : i + z ≤ mp := r3
    rcases hob with ⟨-, hcl⟩ | ⟨c', ls, r0, as, Ds', a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩
    · obtain ⟨⟨_, _, _, _, n, ii, l, -, -, -, -, -, -, -, q, -⟩⟩ := hcl
      exact nomatch q
    · injection a11 with b1 b2
      subst b2
      refine ⟨as, a10, fun j w hj => ?_⟩
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      have ea : p + nw (4 * j) = MA i (5 + j) := by
        rw [h2]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, nw_toNat (by omega), MA_toNat (by omega), MA_toNat (by omega)]; omega
      rw [ea, MA_toNat (by omega)]
      exact ⟨a5 j w hj, by omega, .inr ⟨i, _, hσ, by omega, by show _ ≤ 265214230528 + 8 * (i + z); omega⟩⟩
  | @pool as h1 h2 =>
    refine ⟨as, h1.mono hle (fun _ _ => rfl) (.refl _) hP.wf, fun j w hj => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := h2 j w hj
    obtain ⟨sp, q1, q2⟩ := hP.pool
    have := q1.rd _ g1 g2 g3
    have hl := q1.le
    exact ⟨this.trans (congrArg some g4), g1, .inl ⟨g2, by omega⟩⟩

theorem RefR.step {V : Val} {x : W} {m : W → W} {φ : HolFfiState σ} (h : RefR V x ty.pool.ms.at_ I fs) (hs : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty' b' s' I' fs') (hwf : fs.WF) : RefR V x ty'.pool.ms.at_ I' fs' := by
  obtain ⟨R, h1, h2⟩ := h; exact ⟨R, hs.ref hwf h1, h2.later hs.later⟩
theorem RedR.step {V : Val} {x : W} {m : W → W} {φ : HolFfiState σ} (h : RedR V x ty.pool.ms.at_ I fs) (hs : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty' b' s' I' fs') (hwf : fs.WF) : RedR V x ty'.pool.ms.at_ I' fs' := by
  obtain ⟨R, h1, h2⟩ := h; exact ⟨R, hs.ref hwf h1, h2.later hs.later hwf⟩

theorem Fd_margs {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 97, 114, 103, 115]) [a, b] = Nm.l_m_args C a b := by unfold Fd; rw [Nm.F_m_args h]; rfl

/-- `wp_seqI`, where the clock's bound is kept. -/
theorem wp_seqC {c : Nat} {s : St σ} (hc : s.clock ≤ c) (M : List W → St σ → Prop) {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (h : wp m (midQ M Q) X s)
    (hk : ∀ vs s', s'.clock ≤ c → M vs s' → wp (k vs) Q X s') : wp (PM.seqS m k) Q X s :=
  wp_seqI (fun vs s' => s'.clock ≤ c ∧ M vs s') (Sat.mono h (Nat.le_refl _) (fun r _s' h1 hr => match r, hr with
    | .norm _, hr => ⟨Nat.le_trans h1 hc, hr⟩
    | .brk _, hr => hr
    | .cont _, hr => hr
    | .retv _, hr => hr) fun _ _ _ _ x => x) fun vs s' q => hk vs s' q.1 q.2

/-- **One word on the stack.** -/
theorem push1 (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {ws : List W} (hS : Stk C s.mem b ws) (hb : b.toNat < SSE) {x : W} (hx : x.toNat < 2 ^ 32) :
    C.dom GSS = true ∧ ld64 C s.mem GSS = some b ∧ ∃ m1, st32 C s.mem b x = some m1 ∧ (b + 4).toNat = b.toNat + 4 ∧ ∀ s' : St σ, s'.mem = upd1 m1 GSS (b + 4) → s'.ffi = s.ffi →
      MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty (b + 4) s' I fs ∧ Stk C s'.mem (b + 4) (x :: ws) := by
  have ho := h.pre.ss
  have ht := h.pre.top
  have eS : SSE = 148176367616 := rfl
  have h1 := ht.lo; have h2 := ht.hi; have h3 := ht.al
  have e4 : (b + 4).toNat = b.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
  obtain ⟨m1, g1, g2, g3, -, g5⟩ := h.push (Sx := Sx) (v0 := v0) (kb := b) (a := b) H.env h3 h1 (by omega) (Nat.le_refl _) x
  refine ⟨ho.2, ho.1, m1, g1, e4, fun s' k1 k2 => ?_⟩
  have q1 := g5 { s with mem := m1 } rfl rfl
  obtain ⟨q2, q3⟩ := q1.pre.top (Sx := Sx) (v0 := v0) (kb := b) (b' := b + 4) (s' := s') H.env ⟨by omega, by omega, by omega⟩ k1 k2
  refine ⟨q1.trans q2 (Nat.le_refl _), hS.push h3 (fun c c1 c2 c3 => ?_) ?_ e4⟩
  · rw [q3 c c2 c1]; exact g3 c c2 (ne_of_toNat (by omega))
  · rw [q3 b h3 h1]; show ld32 C m1 b = _; rw [g2, lo32_small hx]

/-- **The branch entered**: without recursive calls at the fields and the arguments behind the major; else its body under the fields, where the entries of the recursive calls do not count. -/
theorem branch_fact (hwf : fs.WF) (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) {n h c ls cj body rp nf cnp nl pos nr am ii : Nat} {br : W} {as : List Nat} (hS : Spn fs.nodes n h as) (hc : RowIs fs.nodes h (.const c ls))
    (hR : RuleP fs c cj body rp nf cnp nl br) (hB : BranchP fs.nodes body rp nf pos nr) (hnl : (fs.ct c).nlps = (fs.atoms.lvls ls).length) (hmi : (fs.ct c).mi < as.length)
    (hlam : ∀ re ∈ (fs.ct c).rules, ∀ pos nr, BranchP fs.nodes re.body (fs.ct c).rp re.nfields pos nr → 0 < nr → ∃ a b, as[as.length - pos]? = some a ∧ LamN fs.nodes (re.nfields + nr) a b ∧ ∀ i, i < nr → NM.uses (absN fs.atoms fs.nodes b) i = false)
    (ham : as[as.length - 1 - (fs.ct c).mi]? = some am) {a : Nat} (ha : as[as.length - pos]? = some a) {l : List Val} {M : Val} {usj : List ConLeche.Level} {margs : List Val}
    (hF : Fact fs (clo (absN fs.atoms fs.nodes am) (fs.atoms.inst ii) l) M) (hh : M.headArgs = (.const (fs.atoms.name cj) usj, margs)) (hlen : margs.length = cnp + nf) {Es : List Val}
    (hE : (as.reverse.map fun a => clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l).drop ((fs.ct c).mi + 1) = Es) :
    (nr = 0 → Fact fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (.app (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) (margs.drop cnp ++ Es))) ∧
    (0 < nr → ∃ b, LamN fs.nodes (nf + nr) a b ∧ Fact fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (.app (clo (absN fs.atoms fs.nodes b) (fs.atoms.inst ii) ((margs.drop cnp ++ List.replicate nr Val.dummy).reverse ++ l)) Es)) := by
  obtain ⟨Xs, x1, x2⟩ := case_fact hwf hinj hS hc hR hB hnl hmi ham ha hF hh hlen
  rw [hE] at x2
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [q] at x1
    rw [List.eq_nil_of_length_eq_zero x1, List.append_nil] at x2; exact x2
  · obtain ⟨-, -, -, -, -, -, -, r8, -, -, re, i1, rfl, rfl, -⟩ := hR
    rw [r8] at hB
    obtain ⟨a', b, j1, j2, j3⟩ := hlam re (List.mem_of_find?_eq_some i1) pos nr hB q
    obtain rfl := Option.some.inj (ha.symm.trans j1)
    refine ⟨b, j2, ?_⟩
    have fl : (margs.drop cnp ++ Xs).length = re.nfields + nr := by rw [List.length_append, List.length_drop, x1]; omega
    have := lam_fact hwf j2 (ii := ii) (l := l) (j := 0) (Ds := margs.drop cnp ++ Xs ++ Es) (P := clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (by rw [List.length_append, fl]; omega) x2
    have t1 : (margs.drop cnp ++ Xs ++ Es).take (re.nfields + nr) = margs.drop cnp ++ Xs := by rw [← fl, List.take_left]
    have t2 : (margs.drop cnp ++ Xs ++ Es).drop (re.nfields + nr) = Es := by rw [← fl, List.drop_left]
    rw [Nat.zero_add, t1, t2, clo_unused x1 j3] at this
    exact this

/-- **What `m_case` gives**: a node, in `G_MX` its environment (or -1: the one of before), and arguments on the stack. -/
def CaseR (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat)
    (b : W) (ty : Gh) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (P : Val) (e : W) (ws : List W) (w : W) (s' : St σ) : Prop :=
  ∃ ty' b' I' fs' vs Vs x a ii l, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty m φ I fs ty' b' s' I' fs' ∧ Stk C s'.mem b' (vs ++ ws) ∧ b'.toNat = b.toNat + 4 * vs.length ∧ RefsM ty'.pool.ms.at_ I' fs' vs Vs ∧
    ld64 C s'.mem MXc = some x ∧ w = I'.N a ∧ a < fs'.nodes.size ∧ EnvM ty'.pool.ms.at_ I' fs' (if x = 4294967295 then e else x) ii l ∧ Fact fs' P (.app (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) Vs)

/-- The words of a node of a spine, read in a later state. -/
theorem app_rd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f a k : Nat} (hr : RowIs fs.nodes n (.app f a k)) :
    ld32 C s.mem (I.N n <<< (4 : Nat)) = some (I.N f) ∧ ld32 C s.mem (I.N n <<< (4 : Nat) + 4) = some (I.N a) ∧ f < fs.nodes.size ∧ a < fs.nodes.size := by
  obtain ⟨t, r, -, c1, c2, c3, -⟩ := node_tag h hr.lt
  obtain rfl := c1.det hr
  obtain ⟨-, w1, w2, -⟩ := c2
  exact ⟨w1, w2, Nat.lt_trans (c3 f (by simp [NRec.kids])) hr.lt, Nat.lt_trans (c3 a (by simp [NRec.kids])) hr.lt⟩

/-- The words of a lambda's node. -/
theorem lam_rd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n t a : Nat} (hr : RowIs fs.nodes n (.lam t a)) :
    ld32 C s.mem (I.N n <<< (4 : Nat) + 4) = some (I.N a) ∧ a < fs.nodes.size := by
  obtain ⟨t, r, -, c1, c2, c3, -⟩ := node_tag h hr.lt
  obtain rfl := c1.det hr
  obtain ⟨-, w1, w2, -⟩ := c2
  exact ⟨w2, Nat.lt_trans (c3 a (by simp [NRec.kids])) hr.lt⟩

/-- The environment of a branch while its words are written: `k` of the entries `es` are there. -/
structure CaseW (C : Ctx) (m0 : W → W) (mp z : Nat) (e : W) (ii N : Nat) (es : List W) (k : Nat) (m : W → W) : Prop where
  p : m MPc = nw (mp + z)
  u : ∀ q : W, ¬ MFreeW mp q → m q = m0 q
  w0 : ld32 C m (MA mp 0) = some (nw ii)
  w1 : ld32 C m (MA mp 1) = some (nw N)
  w2 : ld32 C m (MA mp 2) = some e
  rd : ∀ (i : Nat) w, i < k → es[i]? = some w → ld32 C m (MA mp (3 + i)) = some w

theorem CaseW.step {m0 m : W → W} {mp z ii N k : Nat} {e w : W} {es : List W} (h : CaseW C m0 mp z e ii N es k m) (hd : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true)
    (hi : mp + z ≤ 2 ^ 29) (h3 : 3 + N ≤ 2 * z) (hk : k < N) (hw : es[k]? = some w) (h32 : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (MA mp (3 + k)) w = some m' ∧ CaseW C m0 mp z e ii N es (k + 1) m' := by
  obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) hd (show mp < 2 ^ 29 by omega) (show 3 + k < 2 * z by omega) hi w
  have g1 := MPc_nat
  rw [lo32_small h32] at a2
  refine ⟨m', a1, (a4 _ (by rw [g1]; omega)).trans h.p, fun q q1 => (a4 q fun c => q1 (.inl (by omega))).trans (h.u q q1),
    (a3 0 (by omega) (by omega)).trans h.w0, (a3 1 (by omega) (by omega)).trans h.w1, (a3 2 (by omega) (by omega)).trans h.w2, fun i x hx q => ?_⟩
  by_cases c : i = k
  · subst c; rw [hw] at q; obtain rfl := Option.some.inj q; exact a2
  · rw [a3 _ (by omega) (by omega)]; exact h.rd i x (by omega) q

/-- The spine from its `j`-th node on. -/
theorem Spn.at {nodes : Array NEnt} {n h : Nat} {as : List Nat} (q : Spn nodes n h as) {j : Nat} (hj : j < as.length) : ∃ m f k, Spn nodes n m (as.take j) ∧ Spn nodes m h (as.drop j) ∧ RowIs nodes m (.app f (as[j]) k) ∧ Spn nodes f h (as.drop (j + 1)) := by
  induction q generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | @cons n f a hh h e as h1 h2 h3 ih =>
    cases j with
    | zero => exact ⟨n, f, hh, .nil _, .cons h1 h2 h3, ⟨e, h1, h2⟩, h3⟩
    | succ j =>
      obtain ⟨m, f', k, a1, a2, a3, a4⟩ := ih (Nat.lt_of_succ_lt_succ hj)
      exact ⟨m, f', k, .cons h1 h2 a1, a2, a3, a4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`m_case`.** -/
theorem case_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn (N + 1) v0 ty b s I fs) {n ii L top : Nat} {l : List Val} {e : W} {ws : List W}
    (hn : n < fs.nodes.size) (he : EnvM ty.pool.ms.at_ I fs e ii l) (hS : Stk C s.mem b ws) (hrea : Rea v0 fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l))
    (hL : ListP C s.mem I fs n L top) (_h27 : top ≤ 2 ^ 27) (h31 : ∀ cw, ld32 C s.mem (tpA (L + 1)) = some cw → 2 ^ 31 ≤ cw.toNat) :
    wp (Nm.l_m_case C (I.N n) e (tpA L)) (CaseR hctx hD hX slot S T Sx nn v0 b ty s.mem s.ffi I fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) e ws) X s := by
  have hP := h.pre.pre
  have hwf := hP.wf
  have ht := hP.top
  have hN : s.clock ≤ N := Nat.le_of_lt_succ h.clk
  obtain ⟨hd, as, lws, cw, i2, i3, i4, i5, i6, i7, i8, i9, i10, -, -, -, i14, -⟩ := hL
  have hCP := i14 (h31 _ i9)
  obtain ⟨c, ls, hrow, hk6, hrp, hmi, -, -, -⟩ := id hCP
  obtain ⟨hcr1, hcr2, hcr3⟩ : ld32 C s.mem (I.N hd <<< (4 : Nat)) = some (nw c) ∧ c < 2 ^ 27 ∧ True := by
    obtain ⟨t, r, -, c1, c2, -⟩ := node_tag hP i7
    obtain rfl := c1.det hrow
    exact ⟨c2.2.1, c2.2.2.2.1, trivial⟩
  obtain ⟨wn, n1, qn⟩ := H.ct ty _ _ _ _ hP.tab c hcr2
  obtain ⟨r1, -, -, r4, -⟩ := qn.recu hk6
  obtain ⟨mi, hmie⟩ : ∃ mi, mi = (fs.ct c).mi := ⟨_, rfl⟩
  rw [← hmie] at r1 r4 hmi hrp
  obtain ⟨E, hE⟩ : ∃ E : Nat → Val, E = fun a => clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l := ⟨_, rfl⟩
  obtain ⟨am, ham⟩ : ∃ am, am = as[as.length - 1 - mi]'(by omega) := ⟨_, rfl⟩
  have ham' : as[as.length - 1 - mi]? = some am := by rw [ham]; exact List.getElem?_eq_getElem (by omega)
  have hams : am < fs.nodes.size := i6 am (List.mem_of_getElem? ham')
  have hiin := he.lt hP
  have ecw : cw &&& 1073741823 = nw as.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1073741823 : W).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega), i10]
  have hreaA : ∀ a ∈ as, Rea v0 fs (E a) := fun a ha => by
    have := hrea.feqv fun env _ => spine_eqv hwf i5
    exact this.arg (List.mem_map.mpr ⟨a, List.mem_reverse.mpr ha, by rw [hE]⟩)
  unfold Nm.l_m_case
  show wp (Nm.s_m_case C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_case]
  refine wp_ev (by rw [show tpA L + 4 = tpA (L + 1) from tpA_plus _ 1]; exact i9) (wp_ev (by exact i8) (wp_ev (by exact hcr1) (wp_ev (by exact n1) (wp_ev (by exact r4) (wp_retS ?_)))))
  rw [ecw]
  have ej : nw as.length - 1 - nw mi = nw (as.length - 1 - mi) := by
    apply BitVec.eq_of_toNat_eq
    rw [nw_toNat (n := as.length - 1 - mi) (by omega), BitVec.toNat_sub, BitVec.toNat_sub, nw_toNat r1, nw_toNat (n := as.length) (by omega), show (1 : W).toNat = 1 from rfl]; omega
  rw [ej]
  refine wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ s1.clock ≤ s.clock ∧ ∃ cur, ys = [0, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ Spn fs.nodes n cur (as.take (as.length - 1 - mi)) ∧ ∃ f k, RowIs fs.nodes cur (.app f am k)) ?_ ?_
  · refine wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ s1.clock ≤ s.clock ∧ ∃ t cur, ys = [nw t, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ t + mi + 1 ≤ as.length ∧ Spn fs.nodes n cur (as.take (as.length - 1 - mi - t)) ∧ cur < fs.nodes.size) ?_
      ⟨rfl, rfl, Nat.le_refl _, as.length - 1 - mi, n, rfl, by omega, by rw [Nat.sub_self]; exact .nil _, hn⟩
    rintro ys s1 ⟨e1, e2, e3, t, cur, rfl, ht1, hsp, hcu⟩
    have hte : (nw t).toNat = t := nw_toNat (by omega)
    obtain ⟨m, f, k, a1, a2, a3, a4⟩ := i5.at (j := as.length - 1 - mi - t) (by omega)
    obtain ⟨rfl, -⟩ := hsp.det a1 rfl
    refine ⟨nw t, rfl, fun q => ?_, fun q => ?_⟩
    · obtain rfl : t = 0 := by have := congrArg BitVec.toNat q; rw [hte] at this; exact this
      exact ⟨e1, e2, e3, cur, rfl, by rw [Nat.sub_zero] at a1; exact a1, f, k, by rw [ham]; exact a3⟩
    · obtain ⟨x1, -, x3, -⟩ := app_rd hP a3
      have ht0 : t ≠ 0 := fun c => q (by rw [c]; rfl)
      refine wp_ev (a := I.N f) (by show ld32 C s1.mem _ = _; rw [e1]; exact x1) (wp_pure ⟨e1, e2, Nat.le_trans (Nat.sub_le _ _) e3, t - 1, f, ?_, by omega, ?_, x3⟩)
      · show [nw t - 1, I.N f, nw mi, nw c, nw as.length, I.N n, e, tpA L] = _
        rw [show nw t - 1 = nw (t - 1) by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hte, nw_toNat (n := t - 1) (by omega), show (1 : W).toNat = 1 from rfl]; omega]
      · rw [show as.length - 1 - mi - (t - 1) = (as.length - 1 - mi - t) + 1 by omega, List.take_succ_eq_append_getElem (by omega)]; exact a1.snoc a3
  rintro ys s1 ⟨e1, e2, e3, cur, rfl, hsp1, f, k, hcur⟩
  have hs1 := h.pre.same (Sx := Sx) (v0 := v0) b e1 e2
  have hP1 := hs1.pre.pre
  obtain ⟨-, x2, -, -⟩ := app_rd hP1 hcur
  obtain ⟨t, r, b1, b2, b3, b4, b5, b6, -⟩ := node_tag hP1 hams
  obtain ⟨w, fl, m1, m2, m3, m4⟩ := hP1.maskRd hams
  refine wp_ev (by exact x2) (wp_ev (by exact b1) (wp_ev (by exact m1) (wp_popS (wp_seqI (fun ys s2 => s2.clock ≤ N ∧ ∃ ty2 I2 fs2 af f, ys = [af, f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty2 b s2 I2 fs2 ∧ RedR (E am) f ty2.pool.ms.at_ I2 fs2 ∧ (af = 0 ∨ RefR (E am) af ty2.pool.ms.at_ I2 fs2)) ?_ ?_))))
  · have hE1 : clo (absN fs.atoms fs.nodes am) (fs.atoms.inst ii) l = E am := by rw [hE]
    have hrA := hreaA am (List.mem_of_getElem? ham')
    have he1 := he.up hs1.pm hwf
    refine wp_ite (fun _ => ?_) fun _ => ?_
    · refine wp_seqS (wp_callC (Nat.le_trans e3 hN) (fun hc => by
        rw [Fd_mref hctx]
        exact m_ref_wp (Sx := Sx) H ⟨hc, hs1.pre.dec, h.v0⟩ hams he1 (by rw [hE1]; exact hrA)) fun af s2 hc2 hw => wp_pure ?_)
      obtain ⟨ty2, I2, fs2, hm2, haf⟩ := hw
      rw [hE1] at haf
      have hm2 := hs1.trans hm2 (Nat.le_refl _)
      obtain ⟨R, hR1, hR2⟩ := id haf
      refine wp_callC hc2 (fun hc => by rw [Fd_mforce hctx]; exact M.force v0 ty2 b s2.dec I2 fs2 af R ⟨hc, hm2.pre.dec, hm2.vok h.v0⟩ hR1 ((hm2.rea hwf h.v0 hrA).feqv hR2)) fun f s3 hc3 hw => wp_pure ?_
      obtain ⟨ty3, I3, fs3, hm3, hf⟩ := hw
      have hwf2 := hm2.pre.pre.wf
      obtain ⟨R', f1, f2⟩ := hf
      exact ⟨hc3, ty3, I3, fs3, af, f, rfl, hm2.trans hm3 (Nat.le_refl _), ⟨R', f1, ((hR2.fact.later hm3.later hwf2)).trans f2⟩, .inr (haf.step hm3 hwf2)⟩
    · have hrun := fun hc : s1.dec.clock < N => M.run v0 ty b b s1.dec I fs 0 0 (I.N am) e [] (E am) [] ⟨hc, hs1.pre.dec, h.v0⟩ rfl (.node ⟨am, ii, l, hams, rfl, he1, by rw [hE]⟩) (.nil ht.lo) rfl ht ⟨rfl, fun _ _ _ q => by simp at q⟩
        (hrA.feqv fun env _ => NM.eqv_nil_app _)
      refine wp_callC (Nat.le_trans e3 hN) (fun hc => by rw [Fd_mrun hctx]; exact hrun hc) fun f s2 hc2 hw => wp_pure ?_
      obtain ⟨ty2, I2, fs2, hm2, R', f1, f2⟩ := hw
      exact ⟨hc2, ty2, I2, fs2, 0, f, rfl, hs1.trans hm2 (Nat.le_refl _), ⟨R', f1, (FEqv.fact fun env _ => NM.eqv_nil_app _).trans f2⟩, .inl rfl⟩
  clear hP1 hs1 e1 e2 e3 b1 b2 b3 b4 b5 b6 m1 m2 m3 m4 x2 hcur hsp1 s1 f k cur t r w fl
  rintro ys s2 ⟨hc2, ty2, I2, fs2, af, f, rfl, hm2, hf, haf⟩
  have hwf2 := hm2.pre.pre.wf
  have eN2 : I2.N = I.N := hm2.ext.N
  have cfg := H.cfg hm2.pre.pre.tab
  -- the pool is pinned
  obtain ⟨sp, pl, hP2, hp1, hp2, hp3⟩ := hm2.pre.pinP
  obtain ⟨tyP, htyP⟩ : ∃ tyP, tyP = ty2.pin sp pl := ⟨_, rfl⟩
  have hat : tyP.pool.ms.at_ = ty2.pool.ms.at_ := by rw [htyP]; rfl
  rw [← htyP] at hP2
  rw [← hat] at hf haf
  obtain ⟨M0, hf1, hf2⟩ := id hf
  refine wp_popS (wp_seqI (fun ys s3 => s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ s2.clock ∧ ∃ one fp nm cjw, ys = [one, fp, nm, cjw, af, f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
    (cjw = 0 ∨ ∃ cj usj margs M1, cjw = nw cj ∧ cj < 2 ^ 27 ∧ nm = nw margs.length ∧ margs.length < 2 ^ 31 ∧ Fact fs2 (E am) M1 ∧ M1.headArgs = (.const (fs2.atoms.name cj) usj, margs) ∧
      ((one = 0 ∧ SrcP tyP I2 fs2 fp margs) ∨ (one ≠ 0 ∧ ∃ V, margs = [V] ∧ RefM tyP.pool.ms.at_ I2 fs2 one V)))) ?_ ?_)
  · have hPe := hP2.pre
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ite (fun q1 => ?_) fun q1 => ?_
    · have q1 : f.toNat < 2 ^ 31 := is_lit.mp q1
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · -- a cell
        have q2 : 2 ^ 30 ≤ f.toNat ∧ f.toNat < 2 ^ 31 := is_cell.mp q2
        obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hP2.open H.ma
        obtain ⟨i, z, hi, rfl, hσ0⟩ : ∃ i z, i < 2 ^ 29 ∧ f = cref i ∧ tyP.pool.ms.at_ i = some ⟨.cell M0, z⟩ := by
          cases hf1 with
          | lit h1 h2 => omega
          | val hv hx => have := (hPe.v28 hv).2; rw [← hx] at this; omega
          | cell hi hx hs => exact ⟨_, _, hi, hx, hs⟩
        have hσ := hle _ _ hσ0
        obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ
        have hhi := hW.hi
        have r3 : i + z ≤ mp := r3
        rw [madr hi]
        rcases hob with ⟨-, hcl⟩ | ⟨c', ls', r0, as', Ds', a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl, -⟩
        · obtain ⟨k, _, k0, -, k1⟩ := hcl.kinds
          refine wp_ev (by exact k0) (wp_ite (fun q => absurd q ?_) fun _ => wp_pure ⟨rfl, rfl, Nat.le_refl _, 0, 0, 0, 0, rfl, .inl rfl⟩)
          rcases k1 with ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl | rfl | rfl, -⟩ <;> decide
        refine wp_ev (by exact a0) (wp_ite (fun _ => ?_) fun q => absurd rfl q)
        refine wp_ev (a := nw c') (by show ld32 C s2.mem (MA i 0 + 4) = _; rw [MA4 hi]; exact a1) (wp_ev (a := nw as'.length) (by show ld32 C s2.mem (MA i 0 + 16) = _; rw [MA16 hi]; exact a4) (wp_pure ?_))
        rw [MA20 hi]
        exact ⟨rfl, rfl, Nat.le_refl _, 0, MA i 5, _, _, rfl, .inr ⟨c', _, Ds', _, rfl, a6, by rw [a10.1], by rw [← a10.1]; omega, hf2, rfl, .inl ⟨rfl, .cell hi rfl hσ0⟩⟩⟩
      · -- a value
        have q2 : ¬ (2 ^ 30 ≤ f.toNat ∧ f.toNat < 2 ^ 31) := fun c => q2 (is_cell.mpr c)
        obtain ⟨v, hv, rfl, rfl⟩ : ∃ v, VOK fs2 v ∧ f = I2.V v ∧ M0 = absV fs2 v := by
          cases hf1 with
          | lit h1 h2 => omega
          | val hv hx => exact ⟨_, hv, hx, rfl⟩
          | cell hi hx hs => rw [hx, cref_toNat (by omega)] at q2; omega
        obtain ⟨hd', t, g1, hhd, -⟩ := hPe.headArgs hv
        refine wp_call ((head_of_wp (s := s2.dec) hPe.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s3 ⟨rfl, rfl⟩
        rw [g1]
        obtain ⟨tg, g2, g3⟩ := tag_const hPe hhd
        refine wp_ev (a := tg) (by exact g2) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨rfl, rfl, Nat.sub_le _ _, 0, 0, 0, 0, rfl, .inl rfl⟩)
        obtain ⟨cj, ls', g4, g5, g6⟩ := g3 q3
        have hh := headArgs_const hwf2 hv g1 g4
        have hAs := args_ok hwf2 hv.2
        have hRf : RefsM tyP.pool.ms.at_ I2 fs2 ((argsD fs2 v).map I2.V) ((argsD fs2 v).map (absV fs2)) := by
          refine ⟨by rw [List.length_map, List.length_map], fun j w V q q' => ?_⟩
          rw [List.getElem?_map] at q q'
          obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.mp q
          rw [x1] at q'; obtain rfl := Option.some.inj q'
          exact .val (hAs x (List.mem_of_getElem? x1)) rfl
        refine wp_ev (a := nw cj) (by exact g6) (wp_popS (wp_seqI (fun ys s3 => s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ s2.clock ∧ ys = [I2.V hd', 0, 0, nw (argsD fs2 v).length, nw cj, af, I2.V v, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ (argsD fs2 v).length < 2 ^ 32) ?_ ?_))
        · refine wp_call ((nargs_of_wp (s := s2.dec.dec) hPe.dec.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
          rintro w s3 ⟨rfl, rfl, g7⟩
          exact wp_pure ⟨rfl, rfl, by show s2.clock - 1 - 1 ≤ _; omega, rfl, g7⟩
        rintro ys s3 ⟨k1, k2, k3, rfl, g7⟩
        have wrap : ∀ fp : W, (argsD fs2 v).length < 2 ^ 31 → SrcP tyP I2 fs2 fp ((argsD fs2 v).map (absV fs2)) → s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ s2.clock ∧ ∃ one fp' nm cjw, [0, fp, nw (argsD fs2 v).length, nw cj, af, I2.V v, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] =
            [one, fp', nm, cjw, af, I2.V v, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ (cjw = 0 ∨ ∃ cj usj margs M1, cjw = nw cj ∧ cj < 2 ^ 27 ∧ nm = nw margs.length ∧ margs.length < 2 ^ 31 ∧ Fact fs2 (E am) M1 ∧ M1.headArgs = (.const (fs2.atoms.name cj) usj, margs) ∧
              ((one = 0 ∧ SrcP tyP I2 fs2 fp' margs) ∨ (one ≠ 0 ∧ ∃ V, margs = [V] ∧ RefM tyP.pool.ms.at_ I2 fs2 one V))) := fun fp hl q =>
          ⟨k1, k2, k3, 0, fp, _, _, rfl, .inr ⟨cj, _, _, _, rfl, g5, by rw [List.length_map], by rw [List.length_map]; exact hl, hf2, hh, .inl ⟨rfl, q⟩⟩⟩
        refine wp_ite (fun q0 => wp_pure (wrap 0 ?_ ?_)) fun q0 => ?_
        all_goals (have q0 := q0; simp only [List.getD_cons_zero, List.getD_cons_succ] at q0)
        · have := congrArg BitVec.toNat q0; rw [nw_toNat g7, show (0 : W).toNat = 0 from rfl] at this; omega
        · have h0 : (argsD fs2 v).length = 0 := by have := congrArg BitVec.toNat q0; rw [nw_toNat g7, show (0 : W).toNat = 0 from rfl] at this; exact this
          refine .pool hRf fun j w q => ?_
          rw [List.eq_nil_of_length_eq_zero h0] at q; exact nomatch q
        · have hrr : fs2.vals[v]? = some (fs2.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
          generalize fs2.vals[v]'hv.2 = rr at hrr
          obtain ⟨a, aa, rfl⟩ : ∃ a aa, rr = .app a aa := by
            have : (argsD fs2 v).length ≠ 0 := fun c => q0 (by show nw _ = _; rw [c]; rfl)
            unfold argsD at this; rw [hrr] at this
            cases rr <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl this
          have ea : argsD fs2 v = aa := by unfold argsD; rw [hrr]
          obtain ⟨w, w', z1, -, -, z4, z5⟩ := hp3 v a aa hv.1 hrr
          obtain ⟨wq, wq', z1', -, -, -, z6, z7⟩ := hP2.pre.args hv.1 hrr
          obtain rfl := Option.some.inj (z1.symm.trans z1')
          refine wp_ev (a := w) (by show ld32 C s3.mem _ = _; rw [k1]; exact z1) (wp_pure (wrap _ (by rw [ea]; omega) (.pool hRf fun j x hj => ?_)))
          have hj' := (List.getElem?_eq_some_iff.mp hj).1
          rw [List.length_map, ea] at hj'
          have g8 := z4.rd j x (by rw [← ea]; exact hj)
          have hal := z4.al
          have hsl : slot4 (w <<< (2 : Nat)) j = w <<< (2 : Nat) + nw (4 * j) := rfl
          rw [hsl] at g8
          have e4 : (w <<< (2 : Nat) + nw (4 * j)).toNat = (w <<< (2 : Nat)).toNat + 4 * j := by rw [BitVec.toNat_add, nw_toNat (by omega)]; omega
          have hlt : (w <<< (2 : Nat)).toNat + 4 * aa.length ≤ 4 * sp := by
            rcases z5 with q | q
            · exact q.2
            · have : SSBn = 143881404416 := rfl
              omega
          have hsp : tyP.sp = sp := by rw [htyP]; rfl
          refine ⟨by omega, by omega, by rw [hsp]; omega, ?_⟩
          obtain ⟨sp', q1, -⟩ := hPe.pool
          exact Option.some.inj ((q1.rd _ (by omega) (by omega) (by rw [hsp]; omega)).symm.trans g8)
    · -- a number
      have q1 : 2 ^ 31 ≤ f.toNat := Nat.le_of_not_lt fun c => q1 (is_lit.mpr c)
      obtain ⟨k, hk31, hk32, rfl⟩ : ∃ k, f.toNat = 2 ^ 31 + k ∧ f.toNat < 2 ^ 32 ∧ M0 = .lit (.natVal k) := by
        cases hf1 with
        | lit h1 h2 => exact ⟨f.toNat - 2 ^ 31, by omega, h2, rfl⟩
        | val hv hx => have := (hPe.v28 hv).2; rw [← hx] at this; omega
        | cell hi hx hs => rw [hx, cref_toNat (by omega)] at q1; omega
      have e31 : (2147483648 : W).toNat = 2 ^ 31 := rfl
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · obtain rfl : k = 0 := by have := congrArg BitVec.toNat q2; omega
        refine wp_ev (by exact cfg.zero.1.1) (wp_pure ⟨rfl, rfl, Nat.le_refl _, 0, 0, 0, _, rfl, .inr ⟨fs2.cfg.natZero, [], [], .const natZeroName [], rfl, cfg.zero.1.2, rfl, by decide, hf2.trans fun env _ => .lit (.lit (.natVal 0)), ?_, .inl ⟨rfl, .pool (as := []) ⟨rfl, fun j w V q => by simp at q⟩ fun j w q => by simp at q⟩⟩⟩)
        rw [cfg.zero.2]; rfl
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
          have : k ≠ 0 := fun c => q2 (BitVec.eq_of_toNat_eq (by omega))
          omega⟩
        have ef : (f - 1).toNat = 2 ^ 31 + k := by rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega
        refine wp_ev (by exact cfg.succ.1.1) (wp_pure ⟨rfl, rfl, Nat.le_refl _, f - 1, 0, 1, _, rfl, .inr ⟨fs2.cfg.natSucc, [], [.lit (.natVal k)], .app (.const natSuccName []) [.lit (.natVal k)], rfl, cfg.succ.1.2, rfl, by show 1 < _; decide, hf2.trans fun env _ => .lit (.lit (.natVal (k + 1))), ?_,
          .inr ⟨fun c => ?_, _, rfl, ?_⟩⟩⟩)
        · rw [cfg.succ.2]; rfl
        · rw [c] at ef; have : (0 : W).toNat = 0 := rfl
          omega
        · have := RefM.lit (σ := tyP.pool.ms.at_) (I := I2) (s := fs2) (r := f - 1) (by omega) (by omega)
          rw [show (f - 1).toNat - 2 ^ 31 = k by omega] at this; exact this
  rintro ys s3 ⟨e1, e2, e3, one, fp, nm, cjw, rfl, hcj⟩
  have hmP : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 tyP b s3 I2 fs2 := hP2.same (Sx := Sx) (v0 := v0) b e1 e2
  have hEe : ∀ {fs' : State}, fs.Le fs' → ∀ a, a < fs.nodes.size → clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l = E a := fun hl a ha => by
    rw [NM.L2.absN_le hwf hl ha, (Later.of_le hl).atoms.inst ii (he.nin hwf), hE]
  have ect : fs2.ct c = fs.ct c := by rw [hm2.le.ct]
  have hsz2 : fs2.nodes.size = fs.nodes.size := by rw [hm2.nodes]
  refine wp_seqI (fun ys s4 => ∃ ty4 I4 fs4 one fp nm cjw, ys = [one, fp, nm, cjw, af, f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty4 b s4 I4 fs4) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨tyP, I2, fs2, one, fp, nm, cjw, rfl, hmP⟩) fun q => ?_
    obtain ⟨cj, usj, margs, M1, rfl, hcj2, rfl, hml, hF1, hh1, hsrc⟩ := hcj.resolve_left q
    have hkor := rc_key hcr2 hcj2
    obtain ⟨j, hj, hsl⟩ := rc_slot (nw c <<< (32 : Nat) ||| nw cj)
    have hc0 : c ≠ 0 := fun x => by rw [x, H.z0 _ _ _ _ _ hP.tab] at hk6; exact absurd hk6 (by decide)
    obtain ⟨σ1, mp1, ep1, sh1, hle1, hW1, hmp1⟩ := hmP.pre.open H.ma
    obtain ⟨k0, k1, -⟩ := hW1.fix.rc j hj
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hsl]
    refine wp_ev (a := k0) (by exact k1) (wp_popS (wp_seqC (Nat.le_trans e3 hc2) (fun ys s4 => ∃ ok ty4, ys = [ok, mrA j 0, nw c <<< (32 : Nat) ||| nw cj, one, fp, nw margs.length, nw cj, af, f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
      MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty4 b s4 I2 fs2 ∧ (ok = 0 ∨ ld64 C s4.mem (mrA j 0) = some (BitVec.ofNat 64 (c * 2 ^ 32 + cj)))) ?_ ?_))
    · refine wp_ite (fun _ => ?_) fun q => ?_
      · have hru := rule_wp (Sx := Sx) (v0 := v0) (s := s3.dec) H hmP.dc.pre (n := c) (cj := cj) (j := j) hcr2 hcj2 (by rw [ect]; exact hk6) hj
        rw [ect, ← hmie, ← hkor] at hru
        refine wp_call (hru.imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s4 ⟨⟨ty4, hm4⟩, h2, h3⟩
        refine wp_pure ⟨w, ty4, rfl, hmP.dc.trans hm4 (Nat.le_refl _), ?_⟩
        rcases h3 with h3 | ⟨-, h3⟩
        · exact .inl h3
        · rw [hkor] at h3; exact .inr h3
      · have q : k0 = nw c <<< (32 : Nat) ||| nw cj := Classical.byContradiction q
        exact wp_pure ⟨1, tyP, rfl, hmP, .inr (by rw [k1, q, hkor])⟩
    clear k1 k0 hW1 hmp1 hle1 σ1 mp1 ep1 sh1
    rintro ys s4 hc4 ⟨ok, ty4, rfl, hm4, hok⟩
    have fall : ∀ s5 : St σ, s5.mem = s4.mem → s5.ffi = s4.ffi → ∃ ty4 I4 fs4 one' fp' nm cjw, [one, fp, nw margs.length, nw cj, af, f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] =
        [one', fp', nm, cjw, af, f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty4 b s5 I4 fs4 := fun s5 k1 k2 =>
      ⟨ty4, I2, fs2, one, fp, _, _, rfl, hm4.trans (hm4.pre.same (Sx := Sx) (v0 := v0) b k1 k2) (Nat.le_refl _)⟩
    refine wp_ite (fun _ => wp_pure (fall _ rfl rfl)) fun q0 => ?_
    have hky := hok.resolve_left q0
    obtain ⟨σ2, mp2, ep2, sh2, hle2, hW2, hmp2⟩ := hm4.pre.open H.ma
    obtain ⟨k0, k1, k2⟩ := hW2.fix.rc j hj
    obtain rfl := Option.some.inj (k1.symm.trans hky)
    obtain ⟨body, rp, nf, cnp, nl, br, t16, t20, t28, hrn, hc32, hRP⟩ : ∃ body rp nf cnp nl br, ld32 C s4.mem (mrA j 16) = some (nw nf) ∧ ld32 C s4.mem (mrA j 20) = some (nw cnp) ∧ ld32 C s4.mem (mrA j 28) = some br ∧
        rp + nf ≤ 2 ^ 16 ∧ cnp < 2 ^ 32 ∧ RuleP fs2 c cj body rp nf cnp nl br := by
      rcases k2 with k2 | ⟨n', cj', body, rp, nf, cnp, nl, br, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩
      · have := congrArg BitVec.toNat k2; rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at this; omega
      · have := congrArg BitVec.toNat u3; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        obtain ⟨rfl, rfl⟩ : c = n' ∧ cj = cj' := by omega
        exact ⟨body, rp, nf, cnp, nl, br, u6, u7, u9, u10, u11, u13⟩
    clear hW2 hmp2 hle2 σ2 mp2 ep2 sh2 k1 k2
    have a0 := mrA_nat (k := 0) hj (by omega)
    have ak : ∀ d : Nat, d < 32 → mrA j 0 + nw d = mrA j d := fun d hd => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), a0, mrA_nat hj hd]; omega)
    refine wp_ev (a := br) (by show ld32 C s4.mem (mrA j 0 + 28) = _; rw [show mrA j 0 + 28 = mrA j 28 from ak 28 (by decide)]; exact t28) (wp_ite (fun _ => wp_pure (fall _ rfl rfl)) fun qbr => ?_)
    refine wp_ev (a := nw nf) (by show ld32 C s4.mem (mrA j 0 + 16) = _; rw [show mrA j 0 + 16 = mrA j 16 from ak 16 (by decide)]; exact t16) (wp_ev (a := nw cnp) (by show ld32 C s4.mem (mrA j 0 + 20) = _; rw [show mrA j 0 + 20 = mrA j 20 from ak 20 (by decide)]; exact t20) ?_)
    refine wp_ite (fun _ => wp_pure (fall _ rfl rfl)) fun q1 => ?_
    obtain ⟨hlen, hone⟩ : margs.length = cnp + nf ∧ (one = 0 ∨ 65535 < br.toNat) := by
      by_cases c1 : nw margs.length = nw cnp + nw nf
      · refine ⟨?_, ?_⟩
        · have := congrArg BitVec.toNat c1
          rw [nw_toNat (by omega), BitVec.toNat_add, nw_toNat hc32, nw_toNat (by omega)] at this; omega
        · by_cases c2 : one = 0
          · exact .inl c2
          · by_cases c3 : (65535 : W) < br
            · exact .inr c3
            · exact absurd (by show ((if nw margs.length = nw cnp + nw nf then (1 : W) else 0) &&& ((if one = 0 then (1 : W) else 0) ||| if (65535 : W) < br then (1 : W) else 0)) = 0; rw [ite_eq_right c2, ite_eq_right c3]; simp) q1
      · exact absurd (by show ((if nw margs.length = nw cnp + nw nf then (1 : W) else 0) &&& _) = 0; rw [ite_eq_right c1]; simp) q1
    clear q1 q0 hok fall
    have hBR := hRP
    obtain ⟨-, -, -, -, -, -, -, rp1, -, -, re, -, re1, re2, -, -, -, hbr⟩ := hBR
    obtain ⟨pos, nr, hBr, hbre⟩ := hbr.resolve_left qbr
    rw [← re1] at hBr
    clear hbr re1 re2 re
    have hwf4 : fs2.WF := hwf2
    rw [hsz2.symm] at hams
    obtain ⟨hp1', hp2', hnr⟩ : 0 < pos ∧ pos ≤ rp ∧ nr ≤ 60 := by
      obtain ⟨hv, v, xs, bs, -, -, b3, -, -, -, b7, b8, -, b10⟩ := hBr
      omega
    rw [ect] at rp1
    obtain ⟨m0, hm0⟩ : ∃ m0, m0 = as.length - 1 - mi := ⟨_, rfl⟩
    -- the arguments behind the major
    refine wp_popS (wp_seqC hc4 (fun ys s5 => ∃ ty5 b5 I5 fs5 vs Vs cur, ys = [nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp, nw margs.length, nw cj, af, f, 0, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
      MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty5 b5 s5 I5 fs5 ∧ vs.length = m0 ∧ b5.toNat = b.toNat + 4 * vs.length ∧ Stk C s5.mem b5 (vs ++ ws) ∧ RefsM ty5.pool.ms.at_ I5 fs5 vs Vs ∧
      FEqvs fs5 ((as.take m0).reverse.map E) Vs ∧ Spn fs.nodes n cur (as.take m0)) ?_ ?_)
    · refine wp_while (fun ys s5 => s5.clock ≤ N ∧ ∃ t ty5 b5 I5 fs5 vs Vs cur, ys = [nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp, nw margs.length, nw cj, af, f, nw t, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
        MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty5 b5 s5 I5 fs5 ∧ t + vs.length = m0 ∧ b5.toNat = b.toNat + 4 * vs.length ∧ Stk C s5.mem b5 (vs ++ ws) ∧ RefsM ty5.pool.ms.at_ I5 fs5 vs Vs ∧
        FEqvs fs5 ((as.take vs.length).reverse.map E) Vs ∧ Spn fs.nodes n cur (as.take vs.length)) ?_
        ⟨hc4, m0, ty4, b, I2, fs2, [], [], n, by rw [hm0, ← ej, ← hkor]; rfl, hm4, rfl, rfl, (hS.keep ht.al (hm2.keep) (Nat.le_refl _)).keep ht.al hm4.keep (Nat.le_refl _), ⟨rfl, fun j w V q => nomatch q⟩, fun _ _ => .nil, .nil _⟩
      rintro ys s5 ⟨hc5, t, ty5, b5, I5, fs5, vs, Vs, cur, rfl, hm5, h1, h2, hS5, hR5, hE5, hsp⟩
      have hte : (nw t).toNat = t := nw_toNat (by omega)
      refine ⟨nw t, rfl, fun q => ?_, fun q => ?_⟩
      · obtain rfl : t = 0 := by have := congrArg BitVec.toNat q; rw [hte] at this; exact this
        obtain rfl : vs.length = m0 := by omega
        exact ⟨ty5, b5, I5, fs5, vs, Vs, cur, rfl, hm5, rfl, h2, hS5, hR5, hE5, hsp⟩
      have ht0 : t ≠ 0 := fun c => q (by rw [c]; rfl)
      have hc5 : s5.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc5
      have hm5 := hm5.dc
      have hS5 : Stk C s5.dec.mem b5 (vs ++ ws) := hS5
      generalize s5.dec = s5 at hc5 hm5 hS5 ⊢
      have hwf5 := hm5.pre.pre.wf
      have eN5 : I5.N = I.N := hm5.ext.N.trans eN2
      have hm25 := hm2.le.trans hm5.le
      have enod : fs5.nodes = fs.nodes := hm5.nodes.trans hm2.nodes
      obtain ⟨m, g, k', a1, a2, a3, a4⟩ := i5.at (j := vs.length) (by omega)
      obtain ⟨rfl, -⟩ := hsp.det a1 rfl
      obtain ⟨x1, x2, x3, x4⟩ := app_rd hm5.pre.pre (by rw [enod]; exact a3)
      rw [eN5] at x1 x2
      have he5 : EnvM ty5.pool.ms.at_ I5 fs5 e ii l := hm5.env hwf2 (hat.symm ▸ hm2.env hwf he)
      have hax : as[vs.length] ∈ as := List.getElem_mem _
      have hEa : clo (absN fs5.atoms fs5.nodes as[vs.length]) (fs5.atoms.inst ii) l = E as[vs.length] := hEe hm25 _ (i6 _ hax)
      have hra5 : Rea v0 fs5 (E as[vs.length]) := hm5.rea hwf2 (hm2.vok h.v0) (hm2.rea hwf h.v0 (hreaA _ hax))
      refine wp_ev (a := I.N as[vs.length]) (by exact x2) (wp_callC hc5 (fun hc => by
        rw [Fd_mref hctx, ← eN5]
        exact m_ref_wp (Sx := Sx) (v0 := v0) H ⟨hc, hm5.pre.dec, hm5.vok (hm2.vok h.v0)⟩ x4 he5 (by rw [hEa]; exact hra5)) fun w s6 hc6 hw => ?_)
      rw [hEa] at hw
      obtain ⟨ty6, I6, fs6, hm6, Vw, hw1, hw2⟩ := hw
      have ho6 := hm6.pre.pre.ss
      refine wp_ev (a := b5) (by exact ho6.1) (wp_ite (fun _ => wp_throw (hX _)) fun q8 => ?_)
      have hb5 : b5.toNat < SSE := Nat.lt_of_not_le fun c => q8 c
      have hS6 := hS5.keep hm5.pre.pre.top.al hm6.keep (Nat.le_refl _)
      obtain ⟨d1, d2, m1, d3, d4, d5⟩ := push1 (Sx := Sx) (v0 := v0) H hm6.pre hS6 hb5 (hm6.pre.pre.ref32 hw1).1
      obtain ⟨d6, d7⟩ := d5 { s6 with mem := upd1 m1 GSS (b5 + 4) } rfl rfl
      have hm56 := hm6.trans d6 (Nat.le_refl _)
      refine wp_upd (by exact d3) (wp_st64 (by exact d1) (wp_ev (a := I.N g) ?_ (wp_pure ?_)))
      · obtain ⟨y1, -⟩ := app_rd d6.pre.pre (by rw [hm56.nodes, enod]; exact a3)
        rw [hm56.ext.N, eN5] at y1; exact y1
      refine ⟨hc6, t - 1, ty6, b5 + 4, I6, fs6, w :: vs, Vw :: Vs, g, ?_, hm5.trans hm56 (by omega), by rw [List.length_cons]; omega, by rw [d4, h2, List.length_cons]; omega, d7, ?_, ?_, ?_⟩
      · show [_, _, _, _, _, _, _, _, _, _, _, _, nw t - 1, I.N g, _, _, _, _, _, _] = _
        rw [show nw t - 1 = nw (t - 1) by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hte, nw_toNat (n := t - 1) (by omega), show (1 : W).toNat = 1 from rfl]; omega]
      · exact refs_append (as := [w]) (As := [Vw]) ⟨rfl, fun j w' V q q' => by
          cases j with
          | zero => obtain rfl := Option.some.inj q; obtain rfl := Option.some.inj q'; exact hw1
          | succ j => exact nomatch q⟩ (hm56.refs hwf5 hR5)
      · intro env henv
        rw [List.length_cons, List.take_succ_eq_append_getElem (by omega), List.reverse_append, List.map_append]
        exact .cons (hw2 env henv) (hE5 env (henv.back hm56.later))
      · rw [List.length_cons, List.take_succ_eq_append_getElem (by omega)]; exact a1.snoc a3
    rintro ys s5 hc5 ⟨ty5, b5, I5, fs5, vs, Vs, cur, rfl, hm5, h1, h2, hS5, hR5, hE5, hsp⟩
    have hm25 := hm2.le.trans hm5.le
    have enod : fs5.nodes = fs.nodes := hm5.nodes.trans hm2.nodes
    have eN5 : I5.N = I.N := hm5.ext.N.trans eN2
    have hbr1 : br &&& 65535 = nw pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (65535 : W).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hbre, nw_toNat (by omega), nw_toNat (by omega)]; omega
    have hbr2 : br >>> (16 : Nat) = nw nr := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hbre, nw_toNat (by omega), nw_toNat (by omega)]; omega
    have ej2 : nw mi + 1 - nw pos = nw (mi + 1 - pos) := by
      apply BitVec.eq_of_toNat_eq
      rw [nw_toNat (n := mi + 1 - pos) (by omega), BitVec.toNat_sub, BitVec.toNat_add, nw_toNat r1, nw_toNat (n := pos) (by omega), show (1 : W).toNat = 1 from rfl]; omega
    obtain ⟨a, ha⟩ : ∃ a, as[as.length - pos]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hap : as[as.length - pos]'(by omega) = a := (List.getElem?_eq_some_iff.mp ha).2
    have hasz : a < fs.nodes.size := i6 a (List.mem_of_getElem? ha)
    -- the branch
    refine wp_popS (wp_seqI (fun ys s6 => s6.mem = s5.mem ∧ s6.ffi = s5.ffi ∧ s6.clock ≤ s5.clock ∧ ∃ cur, ys = [nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp, nw margs.length, nw cj, af, f, 0, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
      ∃ g k, RowIs fs.nodes cur (.app g a k)) ?_ ?_)
    · refine wp_while (fun ys s6 => s6.mem = s5.mem ∧ s6.ffi = s5.ffi ∧ s6.clock ≤ s5.clock ∧ ∃ t cur, ys = [nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp, nw margs.length, nw cj, af, f, nw t, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
          t + pos ≤ mi + 1 ∧ Spn fs.nodes n cur (as.take (as.length - pos - t))) ?_
        ⟨rfl, rfl, Nat.le_refl _, mi + 1 - pos, cur, by rw [← hbr2, ← ej2, ← hbr1]; rfl, by omega, by rw [show as.length - pos - (mi + 1 - pos) = m0 by omega]; exact hsp⟩
      rintro ys s6 ⟨e1, e2, e3, t, cur, rfl, ht1, hsp⟩
      have hte : (nw t).toNat = t := nw_toNat (by omega)
      obtain ⟨m, g, k', a1, a2, a3, a4⟩ := i5.at (j := as.length - pos - t) (by omega)
      obtain ⟨rfl, -⟩ := hsp.det a1 rfl
      refine ⟨nw t, rfl, fun q => ?_, fun q => ?_⟩
      · obtain rfl : t = 0 := by have := congrArg BitVec.toNat q; rw [hte] at this; exact this
        refine ⟨e1, e2, e3, cur, rfl, g, k', ?_⟩
        simp only [Nat.sub_zero] at a3; rw [hap] at a3; exact a3
      · obtain ⟨x1, -, -, -⟩ := app_rd hm5.pre.pre (by rw [enod]; exact a3)
        rw [eN5] at x1
        have ht0 : t ≠ 0 := fun c => q (by rw [c]; rfl)
        refine wp_ev (a := I.N g) (by show ld32 C s6.mem _ = _; rw [e1]; exact x1) (wp_pure ⟨e1, e2, Nat.le_trans (Nat.sub_le _ _) e3, t - 1, g, ?_, by omega, ?_⟩)
        · show [_, _, _, _, _, _, _, _, _, _, _, _, _, nw t - 1, I.N g, _, _, _, _, _, _] = _
          rw [show nw t - 1 = nw (t - 1) by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hte, nw_toNat (n := t - 1) (by omega), show (1 : W).toNat = 1 from rfl]; omega]
        · rw [show as.length - pos - (t - 1) = (as.length - pos - t) + 1 by omega, List.take_succ_eq_append_getElem (by omega)]; exact a1.snoc a3
    clear hsp cur
    rintro ys s6 ⟨e1, e2, e3, cur, rfl, g, k', hcur⟩
    have hm6 := hm5.trans (hm5.pre.same (Sx := Sx) (v0 := v0) b5 e1 e2) (by omega)
    have hS6 : Stk C s6.mem b5 (vs ++ ws) := by rw [e1]; exact hS5
    clear hm5 hS5 e1 e2 e3
    have hP6 := hm6.pre.pre
    obtain ⟨-, x2, -, -⟩ := app_rd hP6 (by rw [enod]; exact hcur)
    rw [eN5] at x2
    refine wp_ev (a := I.N a) (by exact x2) ?_
    -- what the branch is
    obtain ⟨Es, hEs⟩ : ∃ Es, Es = (as.take m0).reverse.map E := ⟨_, rfl⟩
    have hE2 : ∀ x ∈ as, clo (absN fs2.atoms fs2.nodes x) (fs2.atoms.inst ii) l = E x := fun x hx => hEe hm2.le x (i6 x hx)
    have hEn : clo (absN fs2.atoms fs2.nodes n) (fs2.atoms.inst ii) l = clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l := by rw [hEe hm2.le n hn, hE]
    have hes : (as.reverse.map fun a => clo (absN fs2.atoms fs2.nodes a) (fs2.atoms.inst ii) l).drop ((fs2.ct c).mi + 1) = Es := by
      rw [List.map_congr_left fun x hx => hE2 x (List.mem_reverse.mp hx), ← List.map_drop, List.drop_reverse, hEs, ect, ← hmie, show as.length - (mi + 1) = m0 by omega]
    have hfact : (nr = 0 → Fact fs2 (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (.app (E a) (margs.drop cnp ++ Es))) ∧
        (0 < nr → ∃ b, b < fs.nodes.size ∧ LamN fs.nodes (nf + nr) a b ∧ Fact fs2 (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (.app (clo (absN fs2.atoms fs2.nodes b) (fs2.atoms.inst ii) ((margs.drop cnp ++ List.replicate nr Val.dummy).reverse ++ l)) Es)) := by
      obtain ⟨c', ls', z1, z2, z3, z4, z5, z6, z7⟩ := hCP.mono (hm2.later.next hwf) hwf i6
      have z1' : RowIs fs2.nodes hd (.const c ls) := by rw [hm2.nodes]; exact hrow
      obtain ⟨rfl, rfl⟩ : c' = c ∧ ls' = ls := by have := z1.det z1'; injection this with u1 u2; exact ⟨u1, u2⟩
      obtain ⟨y1, y2⟩ := branch_fact (fs := fs2) (ii := ii) (l := l) (am := am) (n := n) (as := as) hwf2 hP2.pre.rep.1.lv.name (by rw [hm2.nodes]; exact i5) z1 hRP hBr
        z5 z4 z7 (by rw [ect, ← hmie]; exact ham') ha (by rw [hE2 am (List.mem_of_getElem? ham')]; exact hF1) hh1 hlen hes
      rw [hEn, hE2 a (List.mem_of_getElem? ha)] at y1
      rw [hEn] at y2
      refine ⟨y1, fun q => ?_⟩
      obtain ⟨b, y3, y4⟩ := y2 q
      rw [hm2.nodes] at y3
      exact ⟨b, y3.lt hwf hasz, y3, y4⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    clear hcur x2 g k' cur
    -- the fields' words
    have fin0 : ∀ {b7 : W} {ty7 : Gh} {s7 : St σ} {I7 : IdMap} {fs7 : State} {vs' : List W} {Vs' Ds' : List Val} {x : W} {a' ii' : Nat} {l' : List Val}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty7 b7 s7 I7 fs7 →
        Stk C s7.mem b7 (vs' ++ ws) → b7.toNat = b.toNat + 4 * vs'.length → RefsM ty7.pool.ms.at_ I7 fs7 vs' Vs' → FEqvs fs7 Ds' Vs' → ld64 C s7.mem MXc = some x → a' < fs.nodes.size → EnvM ty7.pool.ms.at_ I7 fs7 (if x = 4294967295 then e else x) ii' l' →
        Fact fs7 (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (.app (clo (absN fs7.atoms fs7.nodes a') (fs7.atoms.inst ii') l') Ds') →
        CaseR hctx hD hX slot S T Sx nn v0 b ty s.mem s.ffi I fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) e ws (I.N a') s7 := by
      intro b7 ty7 s7 I7 fs7 vs' Vs' Ds' x a' ii' l' q1 q2 q3 q4 q5 q6 q7 q8 q9
      have u := hm2.trans ((htyP ▸ q1 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b (ty2.pin sp pl) s2.mem s2.ffi I2 fs2 ty7 b7 s7 I7 fs7).unpin hp1 hp2) (Nat.le_refl _)
      exact ⟨_, b7, I7, fs7, vs', Vs', x, a', ii', l', u, q2, q3, q4, q6, by rw [u.ext.N], by rw [u.nodes]; exact q7, q8, q9.trans (FEqv.fact fun env henv => .app (.refl _) (q5 env henv))⟩
    refine wp_seqI (fun ys s7 => nr ≠ 0 ∧ s7 = s6 ∧ ys = [nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp + nw cnp <<< (2 : Nat), nw margs.length, nw cj, af, f, 0, I.N a, nw mi, nw c, nw as.length, I.N n, e, tpA L]) ?_ ?_
    · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨fun c => q (by rw [c]; rfl), rfl, rfl⟩
      obtain rfl : nr = 0 := nw_inj (by omega) (by decide) q
      have hone0 : one = 0 := hone.resolve_right fun c => by rw [hbre, nw_toNat (by omega)] at c; omega
      obtain ⟨-, hSr⟩ := hsrc.resolve_right fun c => c.1 hone0
      have hsw6 := hSr.step hm6 hwf2
      obtain ⟨σ6, mp6, ep6, sh6, hle6, hW6, hmp6⟩ := hm6.pre.open H.ma
      obtain ⟨fw, hfw, hsw⟩ := hsw6.words hP6 hle6 hW6
      have hpn := hm6.trans (hm6.pre.pin (Sx := Sx) (v0 := v0) (s' := s6) H.env H.ma hle6 hW6 hmp6 rfl rfl) (by omega)
      have hfl : fw.length = cnp + nf := by rw [hfw.1]; exact hlen
      have hfd : (fw.drop cnp).length = nf := by rw [List.length_drop, hfl]; omega
      have hF6 : RefsM σ6 I5 fs5 (fw.drop cnp ++ vs) (margs.drop cnp ++ Vs) := refs_append (refs_drop hfw cnp) (hR5.mono hle6 (fun _ _ => rfl) (.refl _) hP6.wf)
      have hQ5 : FEqvs fs5 (margs.drop cnp ++ Es) (margs.drop cnp ++ Vs) := fun env henv => NM.Eqvs.append (.refl _) (hEs ▸ hE5 env henv)
      have hF5 := (hfact.1 rfl).later hm6.later hwf2
      have e2 : ∀ x : Nat, x < 2 ^ 32 → (nw x <<< (2 : Nat) : W) = nw (4 * x) := fun x hx => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_shiftLeft, nw_toNat hx, Nat.shiftLeft_eq]; show _ = (BitVec.ofNat 64 _).toNat; rw [BitVec.toNat_ofNat]; omega)
      have he6 := hpn.env hwf2 (hat.symm ▸ hm2.env hwf he)
      have hin5 : ii < fs2.atoms.nin := Nat.lt_of_lt_of_le (he.nin hwf) hm2.later.atoms.nin
      have hEa5 : clo (absN fs5.atoms fs5.nodes a) (fs5.atoms.inst ii) l = E a := hEe hm25 a hasz
      -- the end of this case
      have fin1 : ∀ {b7 : W} {ty7 : Gh} {s7 : St σ}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty7 b7 s7 I5 fs5 → Stk C s7.mem b7 (fw.drop cnp ++ vs ++ ws) → b7.toNat = b.toNat + 4 * (fw.drop cnp ++ vs).length →
          RefsM ty7.pool.ms.at_ I5 fs5 (fw.drop cnp ++ vs) (margs.drop cnp ++ Vs) → EnvM ty7.pool.ms.at_ I5 fs5 e ii l →
          ∀ {Q : SR → St σ → Prop}, (∀ s', CaseR hctx hD hX slot S T Sx nn v0 b ty s.mem s.ffi I fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) e ws (I.N a) s' → Q (.retv (I.N a)) s') →
          wp (PM.upd (fun m => st64 C m 68719479320 e) (PM.pure (SR.retv (I.N a)))) Q X s7 := by
        intro b7 ty7 s7 q1 q2 q3 q4 q5 Q hQ
        obtain ⟨g1, g2⟩ := q1.pre.mx (Sx := Sx) (v0 := v0) H e
        obtain ⟨g3, ty8, g4⟩ := g2 { s7 with mem := upd1 s7.mem MXc e } rfl rfl
        refine wp_st64 g1 (wp_pure (hQ _ ?_))
        exact fin0 (q1.trans g4 (by omega)) (q2.keep q1.pre.pre.top.al g4.keep (Nat.le_refl _)) q3 (g4.refs hP6.wf q4) hQ5 g3 hasz (by rw [ite_self]; exact g4.env hP6.wf q5) (by rw [hEa5]; exact hF5)
      refine wp_seqS (wp_ite (fun q2 => wp_pure ?_) fun q2 => ?_)
      · obtain rfl : nf = 0 := nw_inj (by omega) (by decide) q2
        have hnil := List.eq_nil_of_length_eq_zero hfd
        rw [hnil, List.nil_append] at hF6 fin1
        exact fin1 hpn hS6 h2 hF6 he6 fun _ q => q
      · have hpw := mpush_wp (Sx := Sx) (v0 := v0) (s := s6.dec) (vs := fw.drop cnp) (a := fp + nw cnp <<< (2 : Nat)) H hpn.dc.pre hS6 (fun m' hm' j w hj => ?_) (by omega) (fun w hw => ?_)
        rotate_left
        · rw [List.getElem?_drop] at hj
          obtain ⟨u1, u2, u3⟩ := hsw _ _ hj
          have hjl := (List.getElem?_eq_some_iff.mp hj).1
          have ea : fp + nw cnp <<< (2 : Nat) + nw j <<< (2 : Nat) = fp + nw (4 * (cnp + j)) := by
            rw [e2 _ hc32, e2 _ (by omega), BitVec.add_assoc, show (nw (4 * cnp) + nw (4 * j) : W) = nw (4 * cnp + 4 * j) from (BitVec.ofNat_add _ _).symm, Nat.mul_add]
          rw [ea, ← u1]
          have h8 := Memo.align8_toNat (fp + nw (4 * (cnp + j)))
          have g0 := GSS_nat
          have eB : SSBn = 143881404416 := rfl
          refine Memo.ld32_congr u2 (hm' _ (fun c => ?_) (ne_of_toNat ?_))
          · unfold AreaT at c
            rcases u3 with u3 | ⟨i, e, o1, o2, o3⟩ <;> omega
          · rcases u3 with u3 | ⟨i, e, o1, o2, o3⟩ <;> omega
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
          have hjl := (List.getElem?_eq_some_iff.mp hj).1
          have hrd := refs_drop hfw cnp
          exact (hpn.pre.pre.ref32 (hrd.2 j w _ hj (List.getElem?_eq_getElem (by rw [← hrd.1]; exact hjl)))).1
        rw [hfd] at hpw
        refine wp_call (hpw.imp ?_ fun _ _ _ x => wp_throw x)
        rintro _ s7 ⟨b7, u1, u2, -, -, u5⟩
        have hm7 := hpn.dc.trans u5 (by omega)
        exact wp_pure (fin1 hm7 (by rw [List.append_assoc]; exact u2) (by rw [u1, h2, List.length_append, hfd]; omega) (u5.refs hP6.wf hF6) (u5.env hP6.wf he6) fun _ q => q)
    rintro ys s7 ⟨hnr0, rfl, rfl⟩
    obtain ⟨bb, hbb, hLam, hF2⟩ := hfact.2 (by omega)
    have hF5 := hF2.later hm6.later hwf2
    have hin5 : ii < fs2.atoms.nin := Nat.lt_of_lt_of_le (he.nin hwf) hm2.later.atoms.nin
    rw [hm6.later.absN hwf2 (by rw [hsz2]; exact hbb) |>.symm, ← hm6.later.atoms.inst ii hin5] at hF5
    have he6 : EnvM ty5.pool.ms.at_ I5 fs5 e ii l := hm6.env hwf2 (hat.symm ▸ hm2.env hwf he)
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hm6.pre.open H.ma
    have hhi := hW.hi
    have hmp8 : (nw mp).toNat = mp := nw_toNat (by omega)
    refine wp_ev (a := nw mp) (by exact hmp) (wp_ite (fun _ => wp_throw (hX _)) fun q => ?_)
    have hcap : mp + 65536 ≤ 520093696 := by
      have q : ¬ (520093696 : W).toNat < (nw mp + 65536).toNat := q
      rw [BitVec.toNat_add, hmp8, show (520093696 : W).toNat = 520093696 from rfl, show (65536 : W).toNat = 65536 from rfl] at q; omega
    clear q
    have hi : mp < 2 ^ 29 := by omega
    have g1 := MPc_nat
    have g2 := MXc_nat
    have he7 : EnvM σm I5 fs5 e ii l := he6.mono hle (fun _ _ => rfl) (.refl _) hP6.wf
    refine wp_popS (wp_call ((m_inst_wp (s := s7.dec) hP6.dec hW he7).imp ?_ fun _ _ _ x => wp_throw x))
    rintro w s8 ⟨k1, k2, rfl, hii32⟩
    have k1 : s8.mem = s7.mem := k1
    have k2 : s8.ffi = s7.ffi := k2
    have eN : nw nf + nw nr = nw (nf + nr) := (BitVec.ofNat_add _ _).symm
    show wp (PM.upd (fun m => st32 C m (265214230528 + nw mp <<< (3 : Nat)) _) _) _ _ _
    rw [MA_zero hi, MA4 hi, MA8 hi]
    obtain ⟨z, hz⟩ : ∃ z, (19 + 4 * (nf + nr)) / 8 = z := ⟨_, rfl⟩
    have hz1 : 3 + (nf + nr) ≤ 2 * z := by omega
    have hz2 : z ≤ 40000 := by omega
    have hzi : mp + z ≤ 2 ^ 29 := by omega
    have ez : nw mp + (19 + (nw nf + nw nr) <<< (2 : Nat)) >>> (3 : Nat) = nw (mp + z) := by
      apply BitVec.eq_of_toNat_eq
      have e : ((nw nf + nw nr) <<< (2 : Nat)).toNat = 4 * (nf + nr) := by rw [eN, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
      rw [nw_toNat (by omega), BitVec.toNat_add, hmp8, BitVec.toNat_ushiftRight, BitVec.toNat_add, e, show (19 : W).toNat = 19 from rfl, Nat.shiftRight_eq_div_pow]; omega
    have wr : ∀ {m : W → W} {k : Nat} (x : W), k < 2 * z → ∃ m', st32 C m (MA mp k) x = some m' ∧ ld32 C m' (MA mp k) = some (lo32 x) ∧ (∀ j, j < 2 * z → j ≠ k → ld32 C m' (MA mp j) = ld32 C m (MA mp j)) ∧
        ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m' q = m q := fun {m k} x hk => by
      obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) H.dom hi hk hzi x
      exact ⟨m', a1, a2, a3, fun q hq => a4 q (by omega)⟩
    obtain ⟨m2, b1, b2, b3, b4⟩ := wr (m := s8.mem) (nw ii) (show 0 < 2 * z by omega)
    obtain ⟨m3, c1, c2, c3, c4⟩ := wr (m := m2) (nw nf + nw nr) (show 1 < 2 * z by omega)
    obtain ⟨m4, d1, d2, d3, d4⟩ := wr (m := m3) e (show 2 < 2 * z by omega)
    rw [lo32_small (by rw [nw_toNat hii32]; exact hii32)] at b2
    rw [eN, lo32_small (by rw [nw_toNat (by omega)]; omega)] at c2
    rw [lo32_small hiin] at d2
    have hdP : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
    refine wp_upd (by exact b1) (wp_upd (by exact c1) (wp_upd (by exact d1) (wp_st64 (by exact hdP) ?_)))
    show wp _ _ X (⟨upd1 m4 MPc (nw mp + (19 + (nw nf + nw nr) <<< (2 : Nat)) >>> (3 : Nat)), s8.clock, s8.ffi⟩ : St σ)
    rw [ez]
    -- the entries
    obtain ⟨fw, hfw, hsw⟩ : ∃ fw, RefsM σm I5 fs5 fw margs ∧ ((one = 0 ∧ MSrcW C σm s7.mem fp fw) ∨ (one ≠ 0 ∧ fw = [one])) := by
      rcases hsrc with ⟨u1, u2⟩ | ⟨u1, V, rfl, u3⟩
      · obtain ⟨fw, u3, u4⟩ := (u2.step hm6 hwf2).words hP6 hle hW
        exact ⟨fw, u3, .inl ⟨u1, u4⟩⟩
      · refine ⟨[one], ⟨rfl, fun j w V' q q' => ?_⟩, .inr ⟨u1, rfl⟩⟩
        cases j with
        | zero => obtain rfl := Option.some.inj q; obtain rfl := Option.some.inj q'; exact (hm6.ref hwf2 u3).mono hle (fun _ _ => rfl) (.refl _) hP6.wf
        | succ j => exact nomatch q
    have hfl : fw.length = cnp + nf := by rw [hfw.1]; exact hlen
    have hfd : (fw.drop cnp).length = nf := by rw [List.length_drop, hfl]; omega
    obtain ⟨es, hesd⟩ : ∃ es, fw.drop cnp ++ List.replicate nr (0 : W) = es := ⟨_, rfl⟩
    have hesl : es.length = nf + nr := by rw [← hesd, List.length_append, hfd, List.length_replicate]
    have es1 : ∀ k, k < nf → es[k]? = fw[cnp + k]? := fun k hk => by rw [← hesd, List.getElem?_append_left (by omega), List.getElem?_drop]
    have es2 : ∀ k, k < nr → es[nf + k]? = some 0 := fun k hk => by
      rw [← hesd, List.getElem?_append_right (by omega), hfd, Nat.add_sub_cancel_left, List.getElem?_replicate, ite_eq_left hk]
    have hfd2 := refs_drop hfw cnp
    have hE3 : EntsM σm I5 fs5 es (margs.drop cnp ++ List.replicate nr Val.dummy) := by
      refine ⟨by rw [hesl, List.length_append, List.length_replicate, ← hfd2.1, hfd], fun j w V q q' => ?_⟩
      by_cases hj : j < nf
      · refine .inr (hfd2.2 j w V ?_ ?_)
        · rw [es1 j hj] at q; rw [List.getElem?_drop]; exact q
        · rw [List.getElem?_append_left (by rw [← hfd2.1, hfd]; exact hj)] at q'; exact q'
      · have hj2 := (List.getElem?_eq_some_iff.mp q).1
        obtain ⟨t, rfl⟩ : ∃ t, j = nf + t := ⟨j - nf, by omega⟩
        rw [es2 t (by omega)] at q
        rw [List.getElem?_append_right (by rw [← hfd2.1, hfd]; omega), ← hfd2.1, hfd, Nat.add_sub_cancel_left, List.getElem?_replicate, ite_eq_left (by omega)] at q'
        exact .inl ⟨(Option.some.inj q).symm, (Option.some.inj q').symm⟩
    have hpn := hm6.pre.pin (Sx := Sx) (v0 := v0) (s' := s7) H.env H.ma hle hW hmp rfl rfl
    have he32 : ∀ (i : Nat) (w : W), es[i]? = some w → w.toNat < 2 ^ 32 := fun i w hw => by
      have := (List.getElem?_eq_some_iff.mp hw).1
      rcases hE3.2 i w _ hw (List.getElem?_eq_getElem (by rw [← hE3.1]; exact this)) with ⟨rfl, -⟩ | q
      · decide
      · exact (hpn.pre.pre.ref32 q).1
    have hw0 : CaseW C s7.mem mp z e ii (nf + nr) es 0 (upd1 m4 MPc (nw (mp + z))) := by
      generalize hmf : upd1 m4 MPc (nw (mp + z)) = mf
      have hG : ∀ q : W, q ≠ MPc → mf q = m4 q := fun q q1 => by rw [← hmf, upd1_ne _ _ q1]
      have rk : ∀ k, k < 2 * z → ld32 C mf (MA mp k) = ld32 C m4 (MA mp k) := fun k hk => by
        have := MA_toNat (i := mp) (k := k) (by omega); have := Memo.align8_toNat (MA mp k)
        exact Memo.ld32_congr (by omega) (hG _ (ne_of_toNat (by omega)))
      refine ⟨by rw [← hmf]; exact upd1_self _ _ _, fun q q1 => ?_, ?_, ?_, ?_, fun i w q => absurd q (Nat.not_lt_zero _)⟩
      · rw [hG q fun c => q1 (.inr (.inl c)), d4 q fun c => q1 (.inl c), c4 q fun c => q1 (.inl c), b4 q fun c => q1 (.inl c), k1]
      · rw [rk 0 (by omega), d3 0 (by omega) (by omega), c3 0 (by omega) (by omega)]; exact b2
      · rw [rk 1 (by omega), d3 1 (by omega) (by omega)]; exact c2
      · rw [rk 2 (by omega)]; exact d2
    generalize upd1 m4 MPc (nw (mp + z)) = mw at hw0
    clear b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 m2 m3 m4 wr hfact
    -- the end
    have fin : ∀ s9 : St σ, s9.ffi = s8.ffi → CaseW C s7.mem mp z e ii (nf + nr) es (nf + nr) s9.mem → ld64 C s9.mem MXc = some (cref mp) →
        CaseR hctx hD hX slot S T Sx nn v0 b ty s.mem s.ffi I fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) e ws (I.N bb) s9 := by
      intro s9 f9 w9 x9
      generalize hEnt : (⟨.chunk ii ((margs.drop cnp ++ List.replicate nr Val.dummy).reverse ++ l), z⟩ : MEnt) = En
      have hle2 : σm.Le (σm.set mp En) := hW.leSet En
      have hst := hm6.pre.alloc (Sx := Sx) (v0 := v0) (s' := s9) H.env H.ma hle hW (e := En) (by rw [← hEnt]; show 0 < z; omega) (mp' := mp + z) (by rw [← hEnt]; exact Nat.le_refl _) (by omega) (by rw [f9, k2]; exact .refl _)
        w9.u (by unfold ld64; rw [ite_eq_left hdP, w9.p]) (by
          rw [← hEnt]
          refine ⟨es, e, ii, l, margs.drop cnp ++ List.replicate nr Val.dummy, w9.w0, by rw [hesl]; exact w9.w1, w9.w2, fun i w q => w9.rd i w (by rw [← hesl]; exact (List.getElem?_eq_some_iff.mp q).1) q, Nat.lt_of_lt_of_le hin5 hm6.later.atoms.nin, hii32, by omega, ?_, ?_, rfl, .inr rfl⟩
          · rw [hEnt]; exact hE3.mono hle2 (fun _ _ => rfl) (.refl _) hP6.wf
          · rw [hEnt]; exact he7.mono hle2 (fun _ _ => rfl) (.refl _) hP6.wf)
      have hcn : (cref mp : W) ≠ 4294967295 := fun c => by
        have := congrArg BitVec.toNat c; rw [cref_toNat (by omega), show (4294967295 : W).toNat = 4294967295 from rfl] at this; omega
      exact fin0 (hm6.trans hst (by omega)) (hS6.keep hP6.top.al hst.keep (Nat.le_refl _)) h2 (hst.refs hP6.wf hR5) (hEs ▸ hE5) x9 hbb
        (by rw [ite_eq_right hcn]; exact .chunk hi rfl (Nat.lt_of_lt_of_le hin5 hm6.later.atoms.nin) (by rw [← hEnt]; exact MSt.set_self _ _ _)) hF5
    -- under the lambdas
    refine wp_popS (wp_seqI (fun ys s9 => s9.ffi = s8.ffi ∧ s9.mem = mw ∧ ys = [nw ii, MA mp 0, nw mp, nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp + nw cnp <<< (2 : Nat), nw margs.length, nw cj, af, f, 0, I.N bb, nw mi, nw c, nw as.length, I.N n, e, tpA L]) ?_ ?_)
    · refine wp_while (fun ys s9 => s9.ffi = s8.ffi ∧ s9.mem = mw ∧ ∃ t cur, ys = [nw ii, MA mp 0, nw mp, nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, fp + nw cnp <<< (2 : Nat), nw margs.length, nw cj, af, f, nw t, I.N cur, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧
          t < 2 ^ 17 ∧ LamN fs.nodes t cur bb ∧ cur < fs.nodes.size) ?_ ⟨rfl, rfl, nf + nr, a, by rw [← eN]; rfl, by omega, hLam, hasz⟩
      rintro ys s9 ⟨f9, e9, t, cur, rfl, ht1, hla, hcu⟩
      have hte : (nw t).toNat = t := nw_toNat (by omega)
      refine ⟨nw t, rfl, fun q => ?_, fun q => ?_⟩
      · obtain rfl : t = 0 := by have := congrArg BitVec.toNat q; rw [hte] at this; exact this
        cases hla; exact ⟨f9, e9, rfl⟩
      · cases hla with
        | nil => exact absurd rfl q
        | @cons t _ ty' g _ q1 q2 =>
          obtain ⟨x1, x2⟩ := lam_rd hP6 (by rw [enod]; exact q1)
          rw [eN5] at x1
          have hnn := H.nd _ _ _ _ _ hP6.tab cur (by rw [enod]; exact hcu)
          rw [eN5] at hnn
          have ha4 : (I.N cur <<< (4 : Nat) + 4 : W).toNat = 16 * (I.N cur).toNat + 4 := by
            rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (4 : W).toNat = 4 from rfl]; omega
          have h8 := Memo.align8_toNat (I.N cur <<< (4 : Nat) + 4)
          refine wp_ev (a := I.N g) ?_ (wp_pure ⟨f9, e9, t, g, ?_, by omega, q2, by rw [enod] at x2; exact x2⟩)
          · show ld32 C s9.mem (I.N cur <<< (4 : Nat) + 4) = _
            rw [e9, ← x1]
            refine Memo.ld32_congr (by omega) (hw0.u _ fun c => ?_)
            unfold MFreeW at c
            rcases c with c | c | c
            · omega
            · have := congrArg BitVec.toNat c; omega
            · have := congrArg BitVec.toNat c; omega
          · show [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nw (t + 1) - 1, I.N g, _, _, _, _, _, _] = _
            rw [show nw (t + 1) - 1 = nw t by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hte, nw_toNat (n := t) (by omega), show (1 : W).toNat = 1 from rfl]; omega]
    rintro ys s9 ⟨f9, e9, rfl⟩
    have hw9 : CaseW C s7.mem mp z e ii (nf + nr) es 0 s9.mem := by rw [e9]; exact hw0
    clear hw0 e9 mw
    -- the fields
    refine wp_seqI (fun ys s10 => s10.ffi = s8.ffi ∧ CaseW C s7.mem mp z e ii (nf + nr) es nf s10.mem ∧ ∃ p1 p2, ys = [nw ii, MA mp (3 + nf), nw mp, nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, p1, nw margs.length, nw cj, af, f, p2, I.N bb, nw mi, nw c, nw as.length, I.N n, e, tpA L]) ?_ ?_
    · refine wp_ite (fun q1 => ?_) fun q1 => ?_
      · have q1 : one = 0 := q1
        obtain ⟨-, hsw⟩ := hsw.resolve_right fun c => c.1 q1
        have epn : ∀ k, k ≤ nf → (nw (4 * (cnp + k)) : W).toNat = 4 * (cnp + k) := fun k hk => by show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
        have e2 : ∀ x : Nat, x < 2 ^ 32 → (nw x <<< (2 : Nat) : W) = nw (4 * x) := fun x hx => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_shiftLeft, nw_toNat hx, Nat.shiftLeft_eq]; show _ = (BitVec.ofNat 64 _).toNat; rw [BitVec.toNat_ofNat]; omega)
        have eadd : ∀ x y : Nat, (nw x + nw y : W) = nw (x + y) := fun x y => (BitVec.ofNat_add _ _).symm
        have efe : fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) = fp + nw (4 * (cnp + nf)) := by rw [e2 _ hc32, e2 _ (by omega), BitVec.add_assoc, eadd, Nat.mul_add]
        have efp : fp + nw cnp <<< (2 : Nat) = fp + nw (4 * (cnp + 0)) := by rw [e2 _ hc32, Nat.add_zero]
        refine wp_while (fun ys s5 => s5.ffi = s8.ffi ∧ ∃ k p1, k ≤ nf ∧ p1 = fp + nw (4 * (cnp + k)) ∧ CaseW C s7.mem mp z e ii (nf + nr) es k s5.mem ∧
          ys = [nw ii, MA mp (3 + k), nw mp, nw nr, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, p1, nw margs.length, nw cj, af, f, fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat), I.N bb, nw mi, nw c, nw as.length, I.N n, e, tpA L]) ?_
          ⟨f9, 0, _, Nat.zero_le _, efp, hw9, by rw [show MA mp (3 + 0) = MA mp 0 + 12 from (MA12 hi ▸ MA_zero hi ▸ rfl)]; rfl⟩
        rintro ys s5 ⟨f5, k, p, hk, hp, w5, rfl⟩
        have hpe : p = fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) ↔ k = nf := by
          rw [efe, hp]
          refine ⟨fun c => ?_, fun c => by rw [c]⟩
          have c := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp c)
          rw [epn k hk, epn nf (Nat.le_refl _)] at c; omega
        refine ⟨if p ≠ fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
        · have q : p = _ := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
          obtain rfl := hpe.mp q
          exact ⟨f5, w5, _, _, rfl⟩
        · have q : p ≠ fp + nw cnp <<< (2 : Nat) + nw nf <<< (2 : Nat) := fun c => q (ite_eq_right fun x => x c)
          have hk : k < nf := Nat.lt_of_le_of_ne hk fun c => q (hpe.mpr c)
          have hak : fw[cnp + k]? = some fw[cnp + k] := List.getElem?_eq_getElem (by omega)
          obtain ⟨l1, l2, l3⟩ := hsw _ _ hak
          rw [← hp] at l1 l2 l3
          have h8 := Memo.align8_toNat p
          have hob : ∀ i e, σm i = some e → i + e.sz ≤ mp := fun i e he => (hW.obj.rng i e he).2.2
          have hld : ld32 C s5.mem p = some fw[cnp + k] := by
            rw [← l1]
            refine Memo.ld32_congr l2 (w5.u _ fun c => ?_)
            rcases c with c | c | c
            · rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩
              · omega
              · have := hob i e o1; omega
            · rw [c] at h8; rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩ <;> omega
            · rw [c] at h8; rcases l3 with l3 | ⟨i, e, o1, o2, o3⟩ <;> omega
          have h1 := (es1 k hk).trans hak
          obtain ⟨m', x1, x2⟩ := w5.step H.dom hzi hz1 (by omega) h1 (he32 _ _ h1)
          refine wp_ev (a := fw[cnp + k]) (by exact hld) (wp_upd (m := m') (by exact x1) (wp_pure ⟨f5, k + 1, p + 4, hk, ?_, x2, ?_⟩))
          · rw [hp, BitVec.add_assoc, show nw (4 * (cnp + k)) + 4 = nw (4 * (cnp + (k + 1))) from eadd _ 4]
          · show [_, MA mp (3 + k) + 4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
            rw [show MA mp (3 + k) + 4 = MA mp (3 + (k + 1)) from MA_add (d := 1) (by omega)]; rfl
      · -- the predecessor of a number
        have q1 : one ≠ 0 := q1
        obtain ⟨-, hs⟩ := hsw.resolve_left fun c => q1 c.1
        have hln := hfl
        rw [hs, List.length_singleton] at hln
        have h12 : MA mp 0 + 12 = MA mp (3 + 0) := MA_add (i := mp) (k := 0) (d := 3) (by omega)
        refine wp_ite (fun q2 => ?_) fun q2 => ?_
        · obtain rfl : nf = 0 := nw_inj (by omega) (by decide) q2
          exact wp_pure ⟨f9, hw9, _, _, by rw [← h12]; rfl⟩
        · have : nf ≠ 0 := fun c => q2 (by show nw nf = 0; rw [c]; rfl)
          obtain ⟨rfl, rfl⟩ : nf = 1 ∧ cnp = 0 := by omega
          have h1 : es[0]? = some one := by rw [es1 0 (by decide), hs]; rfl
          obtain ⟨m', x1, x2⟩ := hw9.step H.dom hzi hz1 (by omega) h1 (he32 0 _ h1)
          refine wp_upd (m := m') (by show st32 C s9.mem (MA mp 0 + 12) one = _; rw [h12]; exact x1) (wp_pure ⟨f9, x2, fp + nw 0 <<< (2 : Nat), 0, ?_⟩)
          show [_, MA mp 0 + 12 + 4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
          rw [h12, show MA mp (3 + 0) + 4 = MA mp (3 + 1) from MA_add (d := 1) (by omega)]
    rintro ys s10 ⟨f10, w10, p1, p2, rfl⟩
    -- the recursive calls
    refine wp_seqI (fun ys s11 => s11.ffi = s8.ffi ∧ CaseW C s7.mem mp z e ii (nf + nr) es (nf + nr) s11.mem ∧ ∃ x1 p1 p2, ys = [nw ii, x1, nw mp, 0, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, p1, nw margs.length, nw cj, af, f, p2, I.N bb, nw mi, nw c, nw as.length, I.N n, e, tpA L]) ?_ ?_
    · refine wp_while (fun ys s11 => s11.ffi = s8.ffi ∧ ∃ t k, t + k = nr ∧ CaseW C s7.mem mp z e ii (nf + nr) es (nf + k) s11.mem ∧ ys = [nw ii, MA mp (3 + (nf + k)), nw mp, nw t, nw cnp, nw nf, br, ok, mrA j 0, BitVec.ofNat 64 (c * 2 ^ 32 + cj), one, p1, nw margs.length, nw cj, af, f, p2, I.N bb, nw mi, nw c, nw as.length, I.N n, e, tpA L]) ?_
        ⟨f10, nr, 0, rfl, w10, rfl⟩
      rintro ys s11 ⟨f11, t, k, htk, w11, rfl⟩
      have hte : (nw t).toNat = t := nw_toNat (by omega)
      refine ⟨nw t, rfl, fun q => ?_, fun q => ?_⟩
      · obtain rfl : t = 0 := by have := congrArg BitVec.toNat q; rw [hte] at this; exact this
        obtain rfl : k = nr := by omega
        exact ⟨f11, w11, _, p1, p2, rfl⟩
      · have ht0 : t ≠ 0 := fun c => q (by rw [c]; rfl)
        obtain ⟨m', x1, x2⟩ := w11.step H.dom hzi hz1 (by omega) (es2 k (by omega)) (by decide)
        refine wp_upd (m := m') (by exact x1) (wp_pure ⟨f11, t - 1, k + 1, by omega, x2, ?_⟩)
        show [_, MA mp (3 + (nf + k)) + 4, _, nw t - 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [show MA mp (3 + (nf + k)) + 4 = MA mp (3 + (nf + (k + 1))) from MA_add (d := 1) (by omega),
          show nw t - 1 = nw (t - 1) by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hte, nw_toNat (n := t - 1) (by omega), show (1 : W).toNat = 1 from rfl]; omega]
    rintro ys s11 ⟨f11, w11, x1, p1', p2', rfl⟩
    have hdX : C.dom MXc = true := H.dom _ (by decide) (by decide) (by decide)
    refine wp_st64 (by exact hdX) (wp_pure ?_)
    have hret : nw mp ||| 1073741824 = cref mp := cref_or hi
    show CaseR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (⟨upd1 s11.mem MXc (nw mp ||| 1073741824), s11.clock, s11.ffi⟩ : St σ)
    rw [hret]
    have hG : ∀ q : W, q ≠ MXc → upd1 s11.mem MXc (cref mp) q = s11.mem q := fun q hq => upd1_ne _ _ hq
    have rk : ∀ k, k < 2 * z → ld32 C (upd1 s11.mem MXc (cref mp)) (MA mp k) = ld32 C s11.mem (MA mp k) := fun k hk => by
      have := MA_toNat (i := mp) (k := k) (by omega); have := Memo.align8_toNat (MA mp k)
      exact Memo.ld32_congr (by omega) (hG _ (ne_of_toNat (by omega)))
    refine fin _ f11 ⟨(hG _ (by decide)).trans w11.p, fun q q1 => (hG q fun c => q1 (.inr (.inr c))).trans (w11.u q q1), (rk 0 (by omega)).trans w11.w0, (rk 1 (by omega)).trans w11.w1, (rk 2 (by omega)).trans w11.w2,
      fun i w hi q => (rk _ (by omega)).trans (w11.rd i w hi q)⟩ (by unfold ld64; rw [ite_eq_left hdX]; show some (upd1 s11.mem MXc (cref mp) MXc) = _; rw [upd1_self])
  -- no branch: all arguments
  clear hcj hmP e1 e2 e3 one fp nm cjw
  rintro ys s4 ⟨ty4, I4, fs4, one, fp, nm, cjw, rfl, hm4⟩
  have hP4 := hm4.pre.pre
  have hwf4 := hP4.wf
  have hm24 := hm2.le.trans hm4.le
  have eN4 : I4.N = I.N := hm4.ext.N.trans eN2
  have enod : fs4.nodes = fs.nodes := hm4.nodes.trans hm2.nodes
  have hS4 : Stk C s4.mem b ws := (hS.keep ht.al hm2.keep (Nat.le_refl _)).keep ht.al hm4.keep (Nat.le_refl _)
  have he4 : EnvM ty4.pool.ms.at_ I4 fs4 e ii l := hm4.env hwf2 (hat.symm ▸ hm2.env hwf he)
  refine wp_ev (a := b) (by exact hP4.ss.1) (wp_popS (wp_call ?_))
  have har := args_wp (v0 := v0) (s := s4.dec) Sx H hm4.dc.pre (n := n) (by rw [enod]; exact hn) he4 hS4
  rw [eN4, ← Fd_margs hctx] at har
  refine har.imp ?_ fun _ _ _ x => wp_throw x
  rintro w s5 ⟨ty5, b5, hd', vs, as', rfl, hhd', hm5, hS5, hb5, hV5, hsp5⟩
  have hm45 := hm4.dc.trans hm5 (Nat.le_refl _)
  have hP5 := hm45.pre.pre
  have hbt5 := hP5.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hvl : vs.length = as'.length := by rw [hV5.len, List.length_reverse]
  have hEa : ∀ x ∈ as, clo (absN fs4.atoms fs4.nodes x) (fs4.atoms.inst ii) l = E x := fun x hx => hEe hm24 x (i6 x hx)
  have hPn : clo (absN fs4.atoms fs4.nodes n) (fs4.atoms.inst ii) l = clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l := by rw [hEe hm24 n hn, hE]
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = as.length - 1 - mi := ⟨_, rfl⟩
  have es0 : (b + (nw as.length - 1 - nw mi) <<< (2 : Nat) : W).toNat = b.toNat + 4 * m0 := by
    have := ht.hi
    rw [ej, ← hm0, BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  -- the end
  have fin2 : ∀ {ty7 : Gh} {s7 : St σ} {vs' : List W}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty7 b5 s7 I4 fs4 → Stk C s7.mem b5 (vs' ++ ws) → vs'.length = vs.length →
      ArV ty7.pool.ms.at_ I4 fs4 (fs4.atoms.inst ii) l vs' as'.reverse →
      ∀ {Q : SR → St σ → Prop}, (∀ s', CaseR hctx hD hX slot S T Sx nn v0 b ty s.mem s.ffi I fs (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) e ws (I4.N hd') s' → Q (.retv (I4.N hd')) s') →
      wp (PM.upd (fun m => st64 C m 68719479320 4294967295) (PM.pure (SR.retv (I4.N hd')))) Q X s7 := by
    intro ty7 s7 vs' q1 q2 q3 q4 Q hQ
    obtain ⟨g1, g2⟩ := q1.pre.mx (Sx := Sx) (v0 := v0) H 4294967295
    obtain ⟨g3, ty8, g4⟩ := g2 { s7 with mem := upd1 s7.mem MXc 4294967295 } rfl rfl
    refine wp_st64 g1 (wp_pure (hQ _ ?_))
    obtain ⟨Vs, v1, v2⟩ := q4.vals
    have u := hm2.trans ((htyP ▸ (q1.trans g4 (by omega)) : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b (ty2.pin sp pl) s2.mem s2.ffi I2 fs2 ty8 b5 _ I4 fs4).unpin hp1 hp2) (Nat.le_refl _)
    exact ⟨_, b5, I4, fs4, vs', Vs, _, hd', ii, l, u, q2.keep q1.pre.pre.top.al g4.keep (Nat.le_refl _), by rw [q3]; exact hb5, g4.refs hwf4 v1, g3, rfl, hhd', by rw [ite_eq_left rfl]; exact g4.env hwf4 (q1.env hwf2 (hat.symm ▸ hm2.env hwf he)),
      hPn ▸ (FEqv.fact fun env _ => spine_eqv hwf4 hsp5).trans (FEqv.fact fun env henv => .app (.refl _) (v2 env henv))⟩
  refine wp_ev (a := b5) (by exact hP5.ss.1) (wp_popS (wp_seqI (fun ys s7 => ∃ ty7 vs' rest, ys = I4.N hd' :: rest ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty7 b5 s7 I4 fs4 ∧
    Stk C s7.mem b5 (vs' ++ ws) ∧ vs'.length = vs.length ∧ ArV ty7.pool.ms.at_ I4 fs4 (fs4.atoms.inst ii) l vs' as'.reverse) ?_ ?_))
  rotate_left
  · rintro ys s7 ⟨ty7, vs', rest, rfl, q1, q2, q3, q4⟩
    exact fin2 q1 q2 q3 q4 fun _ q => q
  refine wp_ite (fun q => ?_) fun q => wp_pure ⟨ty5, vs, _, rfl, hm45, hS5, rfl, hV5⟩
  have hlt : m0 < vs.length := by
    have q : (b + (nw as.length - 1 - nw mi) <<< (2 : Nat) : W).toNat < b5.toNat := q
    omega
  clear q
  have ham5 : as'.reverse[vs.length - 1 - m0]? = some am := by
    rw [List.getElem?_reverse (by omega), show as'.length - 1 - (vs.length - 1 - m0) = m0 by omega]
    obtain ⟨m, g, k, a1, a2, a3, a4⟩ := i5.at (j := m0) (by omega)
    obtain ⟨m', g', k', c1, c2, c3, c4⟩ := hsp5.at (j := m0) (by omega)
    rw [enod] at c1 c3
    obtain ⟨rfl, -⟩ := a1.det c1 (by rw [List.length_take, List.length_take]; omega)
    have e := a3.det c3
    injection e with _ e _
    rw [List.getElem?_eq_getElem (by omega), ← e, ← ham', ← hm0, List.getElem?_eq_getElem (by omega)]
  have hEam := hEa am (List.mem_of_getElem? ham')
  refine wp_seqI (fun ys s6 => ∃ ty6 af', ys = [I4.N hd', b + (nw as.length - 1 - nw mi) <<< (2 : Nat), one, fp, nm, cjw, af', f, 0, I.N am, nw mi, nw c, nw as.length, I.N n, e, tpA L] ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b tyP s2.mem s2.ffi I2 fs2 ty6 b5 s6 I4 fs4 ∧
    Stk C s6.mem b5 (vs ++ ws) ∧ ArV ty6.pool.ms.at_ I4 fs4 (fs4.atoms.inst ii) l vs as'.reverse ∧ RefR (E am) af' ty6.pool.ms.at_ I4 fs4) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨ty5, af, rfl, hm45, hS5, hV5, (haf.resolve_left q).step hm45 hwf2⟩
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hm45.pre.open H.ma
    refine wp_seqS (wp_call ((m_new_wp (s := s5.dec) hm45.pre.pre.evc.hX hmp hW.hi (a := 16) (by decide)).imp ?_ fun _ _ _ x => wp_throw x))
    rintro w s6 ⟨z, hz, rfl, hz2, hm1, hf1⟩
    obtain rfl : z = 2 := hz
    have hj : mp < 2 ^ 29 := by omega
    have g1 := MPc_nat
    refine wp_pure ?_
    show wp (PM.upd (fun m => st32 C m (265214230528 + (cref mp &&& 1073741823) <<< (3 : Nat)) 3) _) _ _ _
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    rw [madr hj, MA4 hj, MA8 hj, MA12 hj]
    obtain ⟨m1, b1, b2, b3, b4⟩ := st32_obj (m := s6.mem) H.dom hj (show 0 < 2 * 2 by decide) (by omega) 3
    obtain ⟨m2, c1, c2, c3, c4⟩ := st32_obj (m := m1) H.dom hj (show 1 < 2 * 2 by decide) (by omega) (I.N am)
    obtain ⟨m3, d1, d2, d3, d4⟩ := st32_obj (m := m2) H.dom hj (show 2 < 2 * 2 by decide) (by omega) e
    obtain ⟨m4, e1, e2, e3, e4⟩ := st32_obj (m := m3) H.dom hj (show 3 < 2 * 2 by decide) (by omega) f
    have hpn := hm45.pre.pin (Sx := Sx) (v0 := v0) (s' := s5) H.env H.ma hle hW hmp rfl rfl
    obtain ⟨R, f1, f2⟩ := hf.step hm45 hwf2
    have f3 := f1.mono hle (fun _ _ => rfl) (.refl _) hwf4
    have hf32 := (hpn.pre.pre.ref32 f3).1
    have hN32 : (I.N am).toNat < 2 ^ 32 := by have := H.nd _ _ _ _ _ hP.tab am (i6 am (List.mem_of_getElem? ham')); omega
    rw [lo32_small (by decide)] at b2
    rw [lo32_small hN32] at c2
    rw [lo32_small hiin] at d2
    rw [lo32_small hf32] at e2
    refine wp_upd (by exact b1) (wp_upd (by exact c1) (wp_upd (by exact d1) (wp_upd (by exact e1) (wp_pure ?_))))
    have he5 : EnvM σm I4 fs4 e ii l := (hm5.env hwf4 he4).mono hle (fun _ _ => rfl) (.refl _) hwf4
    have hst := hm45.pre.alloc (Sx := Sx) (v0 := v0) (s' := { s6 with mem := m4 }) (e := ⟨.cell (E am), 2⟩) H.env H.ma hle hW (by show 0 < 2; decide) (Nat.le_refl _) (by show mp + 2 ≤ _; omega) (by show SameF _ s6.ffi; rw [hf1]; exact .refl _)
      (fun q hq => by
        show m4 q = _
        have hq1 : ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (mp + 2)) := fun c => hq (.inl (by omega))
        rw [e4 q hq1, d4 q hq1, c4 q hq1, b4 q hq1, hm1]; exact upd1_ne _ _ fun c => hq (.inr (.inl c)))
      (by
        show ld64 C m4 MPc = _
        have hq1 : ¬ (265214230528 + 8 * mp ≤ MPc.toNat ∧ MPc.toNat < 265214230528 + 8 * (mp + 2)) := by omega
        have hdP : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
        unfold ld64; rw [ite_eq_left hdP, e4 _ hq1, d4 _ hq1, c4 _ hq1, b4 _ hq1, hm1]; exact congrArg some (upd1_self _ _ _))
      (.inl ⟨rfl, ⟨3, I.N am, e, f, am, ii, l, ((e3 0 (by decide) (by decide)).trans ((d3 0 (by decide) (by decide)).trans ((c3 0 (by decide) (by decide)).trans b2))), ((e3 1 (by decide) (by decide)).trans ((d3 1 (by decide) (by decide)).trans c2)),
        ((e3 2 (by decide) (by decide)).trans d2), e2, by rw [enod]; exact i6 am (List.mem_of_getElem? ham'), by rw [eN4], he5.mono (hW.leSet _) (fun _ _ => rfl) (.refl _) hwf4, hEam.symm, .inl ⟨.inl rfl, R, f3.mono (hW.leSet _) (fun _ _ => rfl) (.refl _) hwf4, f2⟩⟩⟩)
    exact ⟨_, cref mp, rfl, hm45.trans hst (by omega), hS5.keep hbt5.al hst.keep (Nat.le_refl _), hV5.up hst.pm hwf4, E am, .cell hj rfl (MSt.set_self _ _ _), .refl _ _⟩
  rintro ys s6 ⟨ty6, af', rfl, hm6, hS6, hV6, haf'⟩
  have hP6 := hm6.pre.pre
  obtain ⟨R, r5, r6⟩ := haf'
  have hsl : stA b5 (vs.length - 1 - m0) = b + (nw as.length - 1 - nw mi) <<< (2 : Nat) := by
    apply BitVec.eq_of_toNat_eq
    rw [stA_toNat (by omega), es0]; omega
  have hh := hbt5.hi; have hl := ht.lo; have ha := ht.al
  obtain ⟨m', g1, g2, g3, -, g5⟩ := hm6.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := b + (nw as.length - 1 - nw mi) <<< (2 : Nat)) H.env (by omega) (by omega) (by omega) (by omega) af'
  have hm7 := g5 { s6 with mem := m' } rfl rfl
  rw [lo32_small (hP6.ref32 r5).1] at g2
  refine wp_upd (by exact g1) (wp_pure ⟨ty6, vs.set (vs.length - 1 - m0) af', _, rfl, hm6.trans hm7 (Nat.le_refl _), ?_, List.length_set, hV6.set ham5 (by rw [hEam]; exact ⟨R, r5, r6⟩)⟩)
  rw [← List.set_append_left _ _ (by omega)]
  exact hS6.set hbt5.al (by rw [List.length_append]; omega) (by rw [hsl]; exact g2) fun c c1 c2 => g3 c c1 (by rw [← hsl]; exact c2)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.case_wp
