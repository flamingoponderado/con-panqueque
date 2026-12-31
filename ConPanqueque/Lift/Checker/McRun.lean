import ConPanqueque.Lift.Checker.McCut

/-!
# the machine's loop (`m_run`): its state, and what is under a node

The loop's body is cut into parts (`McCut`).  Each part gets one lemma: from a state of the loop (`RunI`) it goes on in a state of the loop, or ends with a result (`RunE`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)

variable {σ : Type}

theorem Fd_mcase {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 99, 97, 115, 101]) [a, b, c] = Nm.l_m_case C a b c := by unfold Fd; rw [Nm.F_m_case h]; rfl
theorem Fd_mpre {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 112, 114, 101]) [a] = Nm.l_m_pre C a := by unfold Fd; rw [Nm.F_m_pre h]; rfl
theorem Fd_mproj {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 112, 114, 111, 106]) [a, b] = Nm.l_m_proj C a b := by unfold Fd; rw [Nm.F_m_proj h]; rfl
theorem Fd_mprojst {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 112, 114, 111, 106, 115, 116]) [a, b] = Nm.l_m_projst C a b := by unfold Fd; rw [Nm.F_m_projst h]; rfl

/-- The value of a lambda is its closure. -/
theorem lam_clo {env : ConLeche.Env} (t b : ConLeche.Expr) (i : NM.Inst) (l : List Val) : Eqv env (.lam t b i l) (clo (.lam t b) i l) := by
  refine ⟨fun d hg => ?_, fun hg => NM.clo_ok.mpr (NM.thunk_ok (i := i) (NM.Val.ok_thunk.mpr (NM.Val.ok_lam.mp hg)))⟩
  have h := (NM.SlotsAt.of_lam hg).ok
  exact ⟨by rw [h.rb, NM.Val.rb], NM.clo_good.mpr h⟩

/-- **The trail**: rows of the state memo whose states all reduce to the present one. -/
inductive Trl (σm : MSt) (fs : State) (Cur : Val) : W → Prop
  | nil : Trl σm fs Cur 0
  | cons {j z : Nat} {S : Val} {tr : W} : j < 2 ^ 29 → σm j = some ⟨.row S tr, z⟩ → Fact fs S Cur → Trl σm fs Cur tr → Trl σm fs Cur (cref j)

theorem Trl.lt {σm : MSt} {fs : State} {Cur : Val} {tr : W} (h : Trl σm fs Cur tr) : tr.toNat < 2 ^ 32 := by
  cases h with
  | nil => decide
  | cons h _ _ _ => rw [cref_toNat (by omega)]; omega

theorem Trl.red {σm : MSt} {fs : State} {Cur Cur' : Val} {tr : W} (h : Trl σm fs Cur tr) (hF : Fact fs Cur Cur') : Trl σm fs Cur' tr := by
  induction h with
  | nil => exact .nil
  | cons a b c _ ih => exact .cons a b (c.trans hF) ih

theorem Trl.later {σm σ' : MSt} {fs fs' : State} {Cur : Val} {tr : W} (h : Trl σm fs Cur tr) (hl : σm.Le σ') (hs : Later fs fs') (hwf : fs.WF) : Trl σ' fs' Cur tr := by
  induction h with
  | nil => exact .nil
  | cons a b c _ ih => exact .cons a (hl _ _ b) (c.later hs hwf) ih

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} (hctx : CtxOK C Nm.prog Nm.exns)
  (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N v0 : Nat) (base : W) (P : Val)
  (ty : Gh) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State)

/-- What does not change while the machine runs. -/
structure RunC (Lp : Nat → Nat) (Rl : Nat → W) : Prop where
  H : McE C X hctx hD hX slot S Lp Rl T nn
  wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N
  M : MK (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N
  vk : VOK fs v0
  wf : fs.WF
  rea : Rea v0 fs P
  bt : TopOK base

/-- **A state of the machine**: the arguments `ws` on the stack mean `Ds`; the run's start `P` reduces to `Cur`, and so do the states of the trail. -/
structure RSt (ty' : Gh) (b' : W) (I' : IdMap) (fs' : State) (s' : St σ) (ws : List W) (Ds : List Val) (Cur : Val) (tr : W) : Prop where
  clk : s'.clock ≤ N
  st : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty m φ I fs ty' b' s' I' fs'
  stk : Stk C s'.mem b' ws
  hb : b'.toNat = base.toNat + 4 * ws.length
  refs : RefsM ty'.pool.ms.at_ I' fs' ws Ds
  fact : Fact fs' P Cur
  trl : Trl ty'.pool.ms.at_ fs' Cur tr

/-- The loop's invariant. -/
def RunI (tr hk n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds hkn Hd, RSt hctx hD hX T Sx nn N v0 base P ty m φ I fs ty' b' I' fs' s' ws Ds (.app Hd Ds) tr ∧ hk = nw hkn ∧ HeadM ty'.pool.ms.at_ I' fs' hkn n e Hd

/-- The loop's end. -/
def RunE (r tr : W) (s' : St σ) : Prop := ∃ ty' I' fs' R, s'.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty m φ I fs ty' base s' I' fs' ∧ RefM ty'.pool.ms.at_ I' fs' r R ∧ Fact fs' P R ∧ Trl ty'.pool.ms.at_ fs' R tr

/-- At a node with the tag `t`. -/
def NodeI (t q tr n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds a ii l, RSt hctx hD hX T Sx nn N v0 base P ty m φ I fs ty' b' I' fs' s' ws Ds (.app (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) Ds) tr ∧
  n = I'.N a ∧ a < fs'.nodes.size ∧ EnvM ty'.pool.ms.at_ I' fs' e ii l ∧ q = n <<< (4 : Nat) ∧ ld8 C s'.mem (n <<< (4 : Nat) + 12) = some t

/-- What must hold when a part of the loop goes on or breaks, with `t` and `q` in front. -/
structure NodeQ (Q : SR → St σ → Prop) : Prop where
  cont : ∀ {t q r tr hk n e : W} {s' : St σ}, RunI hctx hD hX T Sx nn N v0 base P ty m φ I fs tr hk n e s' → Q (.cont [t, q, r, tr, base, hk, n, e]) s'
  brk : ∀ {t q r tr hk n e : W} {s' : St σ}, RunE hctx hD hX T Sx nn N v0 base P ty m φ I fs r tr s' → Q (.brk [t, q, r, tr, base, hk, n, e]) s'
end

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

theorem RSt.wf (h : RS ty' b' I' fs' s' ws Ds Cur tr) : fs'.WF := h.st.pre.pre.wf
theorem RSt.rea (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) : Rea v0 fs' Cur := (h.st.rea K.wf K.vk K.rea).fact h.fact
theorem RSt.vok (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) : VOK fs' v0 := h.st.vok K.vk
theorem RSt.ini (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) (hc : s'.dec.clock < N) : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty' b' s'.dec I' fs' := ⟨hc, h.st.pre.dec, h.vok K⟩
theorem RSt.top (h : RS ty' b' I' fs' s' ws Ds Cur tr) : TopOK b' := h.st.pre.pre.top
theorem RSt.red (h : RS ty' b' I' fs' s' ws Ds Cur tr) (hF : Fact fs' Cur Cur2) : RS ty' b' I' fs' s' ws Ds Cur2 tr := ⟨h.clk, h.st, h.stk, h.hb, h.refs, h.fact.trans hF, h.trl.red hF⟩

/-- **A step that changes the stack.** -/
theorem RSt.move (h : RS ty' b' I' fs' s' ws Ds Cur tr) (hc : s2.clock ≤ N) (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty' s'.mem s'.ffi I' fs' ty2 b2 s2 I2 fs2) (hk : base.toNat ≤ kb.toNat)
    (hS : Stk C s2.mem b2 ws2) (hb : b2.toNat = base.toNat + 4 * ws2.length) (hR : RefsM ty2.pool.ms.at_ I2 fs2 ws2 Ds2) (hF : Fact fs2 Cur Cur2) : RS ty2 b2 I2 fs2 s2 ws2 Ds2 Cur2 tr :=
  ⟨hc, h.st.trans hm hk, hS, hb, hR, (hm.fact h.wf h.fact).trans hF, (h.trl.later hm.pm hm.later h.wf).red hF⟩

/-- A step above the stack. -/
theorem RSt.call (h : RS ty' b' I' fs' s' ws Ds Cur tr) (hc : s2.clock ≤ N) (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s'.mem s'.ffi I' fs' ty2 b' s2 I2 fs2) : RS ty2 b' I2 fs2 s2 ws Ds Cur tr :=
  h.move hc hm (by have := h.hb; omega) (h.stk.keep h.top.al hm.keep (Nat.le_refl _)) h.hb (hm.refs h.wf h.refs) (.refl _ _)

theorem RSt.same (h : RS ty' b' I' fs' s' ws Ds Cur tr) (e1 : s2.mem = s'.mem) (e2 : s2.ffi = s'.ffi) (hc : s2.clock ≤ s'.clock) : RS ty' b' I' fs' s2 ws Ds Cur tr :=
  h.call (Nat.le_trans hc h.clk) (h.st.pre.same (Sx := Sx) (v0 := v0) b' e1 e2)

/-- **The end**, by a function that gives the value of the whole state. -/
theorem RSt.fin (h : RS ty' b' I' fs' s' ws Ds Cur tr) (hc : s2.clock ≤ N) {r : W} (hm : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty' s' I' fs' base (RedR Cur) r s2) : RE r tr s2 := by
  obtain ⟨ty2, I2, fs2, hm, R, h1, h2⟩ := hm
  exact ⟨ty2, I2, fs2, R, hc, h.st.trans hm (Nat.le_refl _), h1, (hm.fact h.wf h.fact).trans h2, (h.trl.later hm.pm hm.later h.wf).red h2⟩

/-- One more argument. -/
theorem RSt.push (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) (hlt : b'.toNat < SSE) {x : W} {V : Val} (hx : RefM ty'.pool.ms.at_ I' fs' x V) (hF : Fact fs' Cur Cur2) :
    C.dom GSS = true ∧ ld64 C s'.mem GSS = some b' ∧ ∃ m1, st32 C s'.mem b' x = some m1 ∧ ∀ s2 : St σ, s2.mem = upd1 m1 GSS (b' + 4) → s2.ffi = s'.ffi → s2.clock ≤ N → RS ty' (b' + 4) I' fs' s2 (x :: ws) (V :: Ds) Cur2 tr := by
  obtain ⟨d1, d2, m1, d3, d4, d5⟩ := push1 (Sx := Sx) (v0 := v0) K.H h.st.pre h.stk hlt (h.st.pre.pre.ref32 hx).1
  refine ⟨d1, d2, m1, d3, fun s2 e1 e2 hc => ?_⟩
  obtain ⟨d6, d7⟩ := d5 s2 e1 e2
  exact h.move hc d6 (by have := h.hb; omega) d7 (by rw [d4, h.hb, List.length_cons]; omega) (refs_append (as := [x]) (As := [V]) ⟨rfl, fun j w' V q q' => by
          cases j with
          | zero => obtain rfl := Option.some.inj q; obtain rfl := Option.some.inj q'; exact hx
          | succ j => exact nomatch q⟩ h.refs) hF

/-! ## The parts under a node -/

/-- What the tags say. -/
theorem node_inv (h : EPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs') {a : Nat} (ha : a < fs'.nodes.size) {t : W} (ht : ld8 C s'.mem (I'.N a <<< (4 : Nat) + 12) = some t) :
    ∃ rw', RowIs fs'.nodes a rw' ∧ NRow C s'.mem I' nn (I'.N a) rw' ∧ (∀ m ∈ rw'.kids, m < a) ∧ absN fs'.atoms fs'.nodes a = absNRow fs'.atoms (absN fs'.atoms fs'.nodes) rw' ∧
      (t = 1 → ∃ i, rw' = .bvar i) ∧ (t = 3 → ∃ c ls, rw' = .const c ls) ∧ (t = 4 → ∃ f x hd, rw' = .app f x hd) ∧ (t = 5 → ∃ ty b, rw' = .lam ty b) ∧ (t = 7 → ∃ ty v b, rw' = .letE ty v b) ∧ (t = 12 → ∃ sn j x, rw' = .proj sn j x) := by
  obtain ⟨t', rw', h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := node_tag h ha
  obtain rfl := Option.some.inj (ht.symm.trans h1)
  have key : ∀ {k : W}, ld8 C s'.mem (I'.N a <<< (4 : Nat) + 12) = some k → t = k := fun q => Option.some.inj (ht.symm.trans q)
  refine ⟨rw', h2, h3, h4, h5, h7.mp, h8, h6.mp, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;> subst q <;> cases rw' with
  | lit k x =>
    obtain ⟨q, q1, q2, -⟩ := h3
    have := congrArg BitVec.toNat (key q)
    rw [nw_toNat (by omega)] at this
    first | (rw [show (5 : W).toNat = 5 from rfl] at this; omega) | (rw [show (7 : W).toNat = 7 from rfl] at this; omega) | (rw [show (12 : W).toNat = 12 from rfl] at this; omega)
  | _ => first | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, rfl⟩ | exact absurd (key h3.1) (by decide)

/-- **Four words of a new object.** -/
theorem mfour (hd : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (m : W → W) {i : Nat} (hi : i + 2 ≤ 2 ^ 29) {w0 w1 w2 w3 : W} (h0 : w0.toNat < 2 ^ 32) (h1 : w1.toNat < 2 ^ 32)
    (h2 : w2.toNat < 2 ^ 32) (h3 : w3.toNat < 2 ^ 32) : ∃ m1 m2 m3 m4, st32 C m (MA i 0) w0 = some m1 ∧ st32 C m1 (MA i 1) w1 = some m2 ∧ st32 C m2 (MA i 2) w2 = some m3 ∧ st32 C m3 (MA i 3) w3 = some m4 ∧
      ld32 C m4 (MA i 0) = some w0 ∧ ld32 C m4 (MA i 1) = some w1 ∧ ld32 C m4 (MA i 2) = some w2 ∧ ld32 C m4 (MA i 3) = some w3 ∧ ∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + 2)) → m4 q = m q := by
  have hj : i < 2 ^ 29 := by omega
  obtain ⟨m1, b1, b2, b3, b4⟩ := st32_obj (m := m) hd hj (show 0 < 2 * 2 by decide) hi w0
  obtain ⟨m2, c1, c2, c3, c4⟩ := st32_obj (m := m1) hd hj (show 1 < 2 * 2 by decide) hi w1
  obtain ⟨m3, d1, d2, d3, d4⟩ := st32_obj (m := m2) hd hj (show 2 < 2 * 2 by decide) hi w2
  obtain ⟨m4, e1, e2, e3, e4⟩ := st32_obj (m := m3) hd hj (show 3 < 2 * 2 by decide) hi w3
  rw [lo32_small h0] at b2; rw [lo32_small h1] at c2; rw [lo32_small h2] at d2; rw [lo32_small h3] at e2
  exact ⟨m1, m2, m3, m4, b1, c1, d1, e1, (e3 0 (by decide) (by decide)).trans ((d3 0 (by decide) (by decide)).trans ((c3 0 (by decide) (by decide)).trans b2)), (e3 1 (by decide) (by decide)).trans ((d3 1 (by decide) (by decide)).trans c2),
    (e3 2 (by decide) (by decide)).trans d2, e2, fun q hq => by rw [e4 q hq, d4 q hq, c4 q hq, b4 q hq]⟩

/-- **A new object of 16 bytes**: the words are written after `m_new` moved the counter. -/
theorem MPre.alloc2 (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs') {σm : MSt} {mp : Nat} {ep sh : W} (hle : ty'.pool.ms.at_.Le σm) (hW : MW C σm mp ep sh s'.mem I' fs')
    (hc : mp + 2 ≤ 520093696) {s6 : St σ} {m4 : W → W} {k : Nat} (hm1 : s6.mem = upd1 s'.mem MPc (nw (mp + 2))) (hf1 : s6.ffi = s'.ffi)
    (hq : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (mp + 2)) → m4 q = s6.mem q) {e : MEnt} (he : e.sz = 2) (ho : ObjOK C (σm.set mp e) m4 I' fs' mp e) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s'.mem s'.ffi I' fs' (ty'.mpin ⟨σm.set mp e, true⟩) b' (⟨m4, k, s6.ffi⟩ : St σ) I' fs' := by
  have g1 := MPc_nat
  have hdP : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
  refine h.alloc H.env H.ma hle hW (by omega) (mp' := mp + 2) (by omega) (by omega) (by show SameF _ s6.ffi; rw [hf1]; exact .refl _) (fun q hq' => ?_) ?_ ho
  · show m4 q = _
    rw [hq q fun c => hq' (.inl (by omega)), hm1]; exact upd1_ne _ _ fun c => hq' (.inr (.inl c))
  · show ld64 C m4 MPc = _
    unfold ld64; rw [ite_eq_left hdP, hq _ (by omega), hm1]; exact congrArg some (upd1_self _ _ _)

/-- **A constant.** -/
theorem nodeConst_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 3 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeConst C [3, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeConst]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨t', rw', h1, h2, h3, -, h5, -, -, h8, -⟩ := node_tag hP ha
  obtain rfl := Option.some.inj (ht.symm.trans h1)
  obtain ⟨c, ls, rfl⟩ := h8 rfl
  obtain ⟨-, w1, w2, hc27, hl32⟩ := h3
  have hlsn : ls < fs'.atoms.nls := by
    obtain ⟨e', a1, a2⟩ := h2; have := hwf.nodes.atoms _ e' a1; rw [a2] at this; exact this
  refine wp_ev (a := nw ls) (by exact w2) (wp_popS (wp_seqI (fun ys s2 => ∃ ls' ty2 I2 fs2, ys = [nw ls', 3, I'.N a <<< (4 : Nat), r, tr, base, 0, I'.N a, e] ∧ ls' < 2 ^ 32 ∧ ls' < fs2.atoms.nls ∧
    RS ty2 b' I2 fs2 s2 ws Ds (.app (.const (fs2.atoms.name c) (fs2.atoms.lvls ls')) Ds) tr ∧ I2.N = I'.N ∧ fs2.nodes = fs'.nodes ∧ a < fs2.nodes.size) ?_ ?_))
  · have hF : Fact fs' (.app (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) Ds) (.app (.const (fs'.atoms.name c) ((fs'.atoms.lvls ls).map (ConLeche.Level.subst (fs'.atoms.inst ii).ps (fs'.atoms.inst ii).us))) Ds) := fun env _ => by
      rw [h5]; exact NM.step_const _ _ _ _ _
    refine wp_ite (fun q => ?_) fun _ => ?_
    · obtain rfl : ls = 0 := nw_inj hl32 (by decide) q
      refine wp_pure ⟨0, ty', I', fs', rfl, by decide, hlsn, hS.red ?_, rfl, rfl, ha⟩
      rw [hwf.atoms.lvls0] at hF ⊢; exact hF
    · obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
      refine wp_callC hS.clk (fun _ => m_inst_wp (s := s1.dec) hP.dec hW (he.mono hle (fun _ _ => rfl) (.refl _) hwf)) ?_
      rintro w s2 hc2 ⟨k1, k2, rfl, hii⟩
      have hS2 := hS.call hc2 (hS.st.pre.same (Sx := Sx) (v0 := v0) (s' := s2) b' k1 k2)
      have hP2 := hS2.st.pre.pre
      refine wp_popS (wp_callC hc2 (fun _ => lsinst_eng (s := s2.dec) (lvlOps_ok slot) K.H.env hP2.dec hlsn (he.nin hwf)) ?_)
      rintro w s3 hc3 ⟨l', a', ty3, g1, rfl, g2, g3, g4, g5⟩
      obtain ⟨-, x2, x3⟩ := (lvlOps_ok slot).lsinst _ _ _ _ _ hlsn (he.nin hwf) g1
      have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s2.dec.mem s2.dec.ffi I' fs' ty3 b' s3 I' { fs' with atoms := a' } :=
        .eng hS2.st.pre.dec g5 (.move (Mv.plain g5.le g5.pre.wf g5.pre.cok (fun hi => (lvlOps_keepsInj slot).lsinst _ _ _ _ _ hi g1) rfl rfl (.of_vals rfl)))
      have en : a'.name = fs'.atoms.name := g3.name
      refine wp_pure ⟨l', ty3, I', _, rfl, g2, g4, (hS2.call hc3 hm).red ?_, rfl, rfl, ha⟩
      show Fact { fs' with atoms := a' } _ (.app (.const (a'.name c) (a'.lvls l')) Ds)
      rw [x3, en]; exact hF.later hm.later hwf
  · rintro ys s2 ⟨ls', ty2, I2, fs2, rfl, z1, z2, z3, z4, z5, z6⟩
    obtain ⟨t', rw', h1', h2', h3', -⟩ := node_tag z3.st.pre.pre z6
    rw [z5] at h2'
    obtain rfl := h2.det h2'
    obtain ⟨-, w1', -⟩ := h3'
    rw [z4] at w1'
    exact wp_ev (a := nw c) (by exact w1') (wp_pure (hQ.cont ⟨ty2, b', I2, fs2, ws, Ds, 2, _, z3, rfl, .const (.inl rfl) hc27 z2 z1⟩))

/-- **An application**: its argument goes on the stack. -/
theorem nodeApp2_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 4 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeApp2 C [4, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeApp2]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨rw', h2, h3, h4, h5, -, -, h6, -⟩ := node_inv hP ha ht
  obtain ⟨f, x, hd, rfl⟩ := h6 rfl
  obtain ⟨x1, x2, x3, x4⟩ := app_rd hP h2
  have hF : ∀ env, EnvAt env fs' → Eqv env (.app (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) Ds) (.app (clo (absN fs'.atoms fs'.nodes f) (fs'.atoms.inst ii) l) (clo (absN fs'.atoms fs'.nodes x) (fs'.atoms.inst ii) l :: Ds)) := fun env _ => by
    rw [h5]; exact ((NM.clo_app _ _ _ _).app (.refl _)).trans (NM.eqv_app_app _ [_] _)
  have hra : Rea v0 fs' (clo (absN fs'.atoms fs'.nodes x) (fs'.atoms.inst ii) l) := ((hS.rea K).feqv hF).arg List.mem_cons_self
  refine wp_ev (a := I'.N x) (by exact x2) (wp_callC hS.clk (fun hc => by
    rw [Fd_mref hctx]
    exact m_ref_wp (Sx := Sx) K.H (hS.ini K hc) x4 he hra) ?_)
  intro w s2 hc2 hw
  obtain ⟨ty2, I2, fs2, hm, R, r1, r2⟩ := hw
  have hS2 := (hS.red (FEqv.fact hF)).call hc2 hm
  refine wp_ev (a := b') (by exact hS2.st.pre.pre.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun q8 => ?_)
  have h2' : RowIs fs2.nodes a (.app f x hd) := by rw [hm.nodes]; exact h2
  have ea := hm.later.absN hwf x3
  have ei := hm.later.atoms.inst ii (he.nin hwf)
  obtain ⟨d1, -, m1, d3, d4⟩ := hS2.push (Cur2 := .app (clo (absN fs2.atoms fs2.nodes f) (fs2.atoms.inst ii) l) (R :: Ds)) K (Nat.lt_of_not_le fun c => q8 c) r1 (fun env henv => by
    rw [ea, ei]; exact (Eqv.app (.refl _) (.cons (r2 env henv) (.refl _))).red)
  have hS3 := d4 ⟨upd1 m1 GSS (b' + 4), s2.clock, s2.ffi⟩ rfl rfl hc2
  obtain ⟨y1, -⟩ := app_rd hS3.st.pre.pre h2'
  rw [hm.ext.N] at y1
  refine wp_upd (by exact d3) (wp_st64 (by exact d1) (wp_ev (a := I'.N f) (by exact y1) (wp_pure (hQ.cont ⟨ty2, _, I2, fs2, _, _, 0, _, hS3, rfl, .node ⟨f, ii, l, by rw [hm.nodes]; exact x3, by rw [hm.ext.N], hm.env hwf he, rfl⟩⟩))))

/-- **Any other node** (a sort, a product, a literal): a reference to it, read back. -/
theorem nodeLast_wp (K : RC) {t q r tr n e : W} {s1 : St σ} (h : NI t q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeLast C [t, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeLast]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hwf := hS.wf
  refine wp_seqS (wp_callC hS.clk (fun hc => by
    rw [Fd_mref hctx]
    exact m_ref_wp (Sx := Sx) K.H (hS.ini K hc) ha he (hS.rea K).head) ?_)
  intro w s2 hc2 hw
  obtain ⟨ty2, I2, fs2, hm, R, r1, r2⟩ := hw
  have hS2 := (hS.call hc2 hm).red (Cur2 := .app R Ds) (fun env henv => (Eqv.app (r2 env henv) (.refl _)).red)
  refine wp_pure (wp_seqI (fun ys s3 => ∃ w, ys = [t, I'.N a <<< (4 : Nat), r, tr, base, 0, w, e] ∧ ∃ ty3 I3 fs3 R3, RS ty3 b' I3 fs3 s3 ws Ds (.app R3 Ds) tr ∧ RefM ty3.pool.ms.at_ I3 fs3 w R3) ?_ ?_)
  · refine wp_ite (fun _ => wp_callC hc2 (fun hc => by rw [Fd_mrb hctx]; exact K.M.rb v0 _ b' s2.dec _ _ w R (hS2.ini K hc) r1 (hS2.rea K).head) ?_) fun _ => wp_pure ⟨w, rfl, ty2, I2, fs2, R, hS2, r1⟩
    intro w3 s3 hc3 hw
    obtain ⟨ty3, I3, fs3, hm3, v, v1, rfl, v3⟩ := hw
    exact wp_pure ⟨_, rfl, ty3, I3, fs3, _, (hS2.call hc3 hm3).red (fun env henv => (Eqv.app (v3 env henv) (.refl _)).red), .val v1 rfl⟩
  · rintro ys s3 ⟨w, rfl, ty3, I3, fs3, R3, hS3, r3⟩
    exact wp_pure (hQ.cont ⟨ty3, b', I3, fs3, ws, Ds, 1, R3, hS3, rfl, .ref r3⟩)

theorem NExt32 (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs') {a : Nat} (ha : a < fs'.nodes.size) : (I'.N a).toNat < 2 ^ 32 := by
  have := H.nd _ _ _ _ _ h.tab a ha; omega

/-- **`let`**: the body under the value. -/
theorem nodeLet_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 7 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeLet C [7, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeLet]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨rw', h2, h3, h4, h5, -, -, -, -, h6, -⟩ := node_inv hP ha ht
  obtain ⟨tyn, x, f, rfl⟩ := h6 rfl
  obtain ⟨-, -, x2, x1, -, x4, x3⟩ := h3
  rw [← hP.nsz.1] at x3 x4
  have hrs := hS.rea K
  have hra : Rea v0 fs' (clo (absN fs'.atoms fs'.nodes x) (fs'.atoms.inst ii) l) := by
    have := hrs.head
    rw [h5] at this; exact this.letV
  refine wp_ev (a := I'.N x) (by exact x2) (wp_callC hS.clk (fun hc => by
    rw [Fd_mref hctx]
    exact m_ref_wp (Sx := Sx) K.H (hS.ini K hc) x4 he hra) ?_)
  intro w s2 hc2 hw
  obtain ⟨ty2, I2, fs2, hm, R, r1, r2⟩ := hw
  have hS2 := hS.call hc2 hm
  have hwf2 := hS2.wf
  have hP2 := hS2.st.pre.pre
  refine wp_ev (a := b') (by exact hP2.ss.1) (wp_popS ?_)
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS2.st.pre.open K.H.ma
  have hhi := hW.hi
  refine wp_callC hc2 (fun _ => m_new_wp (s := s2.dec) hP2.evc.hX hmp hhi (a := 16) (by decide)) ?_
  rintro c s3 hc3 ⟨z, hz, rfl, hz2, hm1, hf1⟩
  obtain rfl : z = 2 := hz
  have hj : mp < 2 ^ 29 := by omega
  have he2 : EnvM σm I2 fs2 e ii l := (hm.env hwf he).mono hle (fun _ _ => rfl) (.refl _) hwf2
  have g1 := MPc_nat
  have hdP : C.dom MPc = true := K.H.dom _ (by decide) (by decide) (by decide)
  -- the counter has moved already
  have hown := hS2.st.pre.own (Sx := Sx) (v0 := v0) (s' := s3.dec) (σm := σm) (mp := mp + 2) (ep := ep) (sh := sh) K.H.env K.H.ma (by show SameF _ s3.ffi; rw [hf1]; exact .refl _) (fun q hq => by
      show s3.mem q = _
      rw [hm1]; exact upd1_ne _ _ fun c => hq (by rw [c]; unfold MaOwn; omega))
    ((hW.frame hwf2 fun q hq => by
      show s3.mem q = _
      rw [hm1]; exact upd1_ne _ _ fun c => (MFreeW.not_use (mp := mp) (.inr (.inl c)) hq hhi)).skip (by omega) (by omega)) (by
      show ld64 C s3.mem MPc = _
      unfold ld64; rw [ite_eq_left hdP, hm1]; exact congrArg some (upd1_self _ _ _)) hle
  refine wp_popS (wp_callC hc3 (fun _ => m_inst_wp (s := s3.dec) hown.pre.pre ((hW.frame hwf2 fun q hq => by
      show s3.mem q = _
      rw [hm1]; exact upd1_ne _ _ fun c => (MFreeW.not_use (mp := mp) (.inr (.inl c)) hq hhi)) : MW C σm mp ep sh s3.mem I2 fs2) he2) ?_)
  rintro w' s4 hc4 ⟨k1, k2, rfl, hii⟩
  have k1 : s4.mem = s3.mem := k1
  have k2 : s4.ffi = s3.ffi := k2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [madr hj, MA4 hj, MA8 hj, MA12 hj]
  have hxr := r1.mono hle (fun _ _ => rfl) (.refl _) hwf2
  have hpn := hS2.st.pre.pin (Sx := Sx) (v0 := v0) (s' := s2) K.H.env K.H.ma hle hW hmp rfl rfl
  have he32 := he.lt hP
  obtain ⟨m1, m2, m3, m4, f1, f2, f3, f4, w0, w1, w2, w3, fr⟩ := mfour K.H.dom s4.mem (i := mp) (by omega) (w0 := nw ii) (w1 := 1) (w2 := e) (w3 := w) (by rw [nw_toNat hii]; exact hii) (by decide) he32 (hP2.ref32 r1).1
  have hle2 := hW.leSet ⟨.chunk ii (R :: l), 2⟩
  have hst := hS2.st.pre.alloc2 (Sx := Sx) (v0 := v0) (s6 := s4) (m4 := m4) (k := s4.clock) (e := ⟨.chunk ii (R :: l), 2⟩) K.H hle hW hz2 (by rw [k1, hm1]; rfl) (by rw [k2, hf1]; rfl) fr rfl
    ⟨[w], e, ii, l, [R], w0, w1, w2, fun j x q => (by
      cases j with
      | zero => obtain rfl := Option.some.inj q; exact w3
      | succ j => exact nomatch q), (he.nin hwf |> fun h => Nat.lt_of_lt_of_le h hm.later.atoms.nin), hii, Nat.le_refl 4, ⟨rfl, fun j x V q q' => (by
      cases j with
      | zero => obtain rfl := Option.some.inj q; obtain rfl := Option.some.inj q'; exact .inr (hxr.mono hle2 (fun _ _ => rfl) (.refl _) hwf2)
      | succ j => exact nomatch q)⟩, he2.mono hle2 (fun _ _ => rfl) (.refl _) hwf2, rfl, .inr rfl⟩
  refine wp_upd (by exact f1) (wp_upd (by exact f2) (wp_upd (by exact f3) (wp_upd (by exact f4) ?_)))
  show wp _ _ X (⟨m4, s4.clock, s4.ffi⟩ : St σ)
  have hS4 := hS2.call (s2 := ⟨m4, s4.clock, s4.ffi⟩) hc4 hst
  obtain ⟨_, rw2, -, z4, z5, -⟩ := node_tag hS4.st.pre.pre (a := a) (by rw [hm.nodes]; exact ha)
  rw [hm.nodes] at z4
  obtain rfl := h2.det z4
  obtain ⟨-, -, -, z6, -⟩ := z5
  rw [hm.ext.N] at z6
  refine wp_ev (a := I'.N f) (by exact z6) (wp_pure ?_)
  have ea := hm.later.absN hwf x3
  have ei := hm.later.atoms.inst ii (he.nin hwf)
  refine hQ.cont ⟨_, b', I2, fs2, ws, Ds, 0, _, hS4.red (Cur2 := .app (clo (absN fs2.atoms fs2.nodes f) (fs2.atoms.inst ii) (R :: l)) Ds) (fun env henv => ?_), rfl, .node ⟨f, ii, R :: l, by rw [hm.nodes]; exact x3, by rw [hm.ext.N], .chunk hj rfl (Nat.lt_of_lt_of_le (he.nin hwf) hm.later.atoms.nin) (MSt.set_self _ _ _), rfl⟩⟩
  rw [ea, ei, h5]
  exact NM.step_zeta (r2 env henv) _

/-- **A lambda**: without arguments it is the result; else β for as many as there are. -/
theorem nodeLam_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 5 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeLam C [5, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeLam]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  refine wp_ev (a := b') (by exact hP.ss.1) (wp_seqI (fun ys s2 => s2 = s1 ∧ ys = [5, I'.N a <<< (4 : Nat), r, tr, base, 0, I'.N a, e]) (wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
  · obtain rfl : b' = base := c
    have hws : ws = [] := List.eq_nil_of_length_eq_zero (by have := hS.hb; omega)
    subst hws
    obtain rfl : Ds = [] := List.eq_nil_of_length_eq_zero hS.refs.1.symm
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
    refine wp_seqS (wp_callC hS.clk (fun _ => m_new_wp (s := s1.dec) hP.evc.hX hmp hW.hi (a := 16) (by decide)) ?_)
    rintro c s3 hc3 ⟨z, hz, rfl, hz2, hm1, hf1⟩
    obtain rfl : z = 2 := hz
    have hj : mp < 2 ^ 29 := by omega
    refine wp_pure ?_
    show wp (PM.upd _ _) _ _ _
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    rw [madr hj, MA4 hj, MA8 hj, MA12 hj]
    obtain ⟨m1, m2, m3, m4, f1, f2, f3, f4, w0, w1, w2, w3, fr⟩ := mfour K.H.dom s3.mem (i := mp) (by omega) (w0 := 1) (w1 := I'.N a) (w2 := e) (w3 := 0) (by decide) (NExt32 K.H hP ha) (he.lt hP) (by decide)
    have hle2 := hW.leSet ⟨.cell (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l), 2⟩
    have hst := hS.st.pre.alloc2 (Sx := Sx) (v0 := v0) (s6 := s3) (m4 := m4) (k := s3.clock) (e := ⟨.cell (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l), 2⟩) K.H hle hW hz2 hm1 hf1 fr rfl
      (.inl ⟨rfl, ⟨1, I'.N a, e, 0, a, ii, l, w0, w1, w2, w3, ha, rfl, he.mono (fun i e h => hle2 i e (hle i e h)) (fun _ _ => rfl) (.refl _) hwf, rfl, .inr (.inr ⟨.inr (.inl rfl), .inl rfl⟩)⟩⟩)
    refine wp_upd (by exact f1) (wp_upd (by exact f2) (wp_upd (by exact f3) (wp_upd (by exact f4) (wp_pure ?_))))
    have hS4 := hS.call (s2 := ⟨m4, s3.clock, s3.ffi⟩) hc3 hst
    exact hQ.brk ⟨_, I', fs', _, hc3, hS4.st, .cell hj rfl (MSt.set_self _ _ _), hS4.fact.trans (FEqv.fact fun env _ => NM.eqv_app_nil _), hS4.trl.red (FEqv.fact fun env _ => NM.eqv_app_nil _)⟩
  · rintro ys s2 ⟨rfl, rfl⟩
    refine wp_seqS (wp_callC hS.clk (fun _ => beta_wp (Sx := Sx) (v0 := v0) (s := s2.dec) (base := base) K.H hS.st.pre.dec ha he hS.stk hS.hb K.bt hS.refs) ?_)
    rintro w s3 hc3 ⟨ty3, b3, k, n', ii', l', g1, g2, g3, g4, g5, g6, g7, g8⟩
    refine wp_pure (wp_ev (a := I'.N n') (by exact g5) (wp_pure (hQ.cont ⟨ty3, b3, I', fs', ws.drop k, Ds.drop k, 0, _, hS.move hc3 g1 (Nat.le_refl _) g7 ?_ (refs_drop (g1.refs hwf hS.refs) k) g8, rfl, .node ⟨n', ii', l', g4, rfl, g6, rfl⟩⟩)))
    have := hS.hb; rw [List.length_drop]; omega

/-- **A projection.** -/
theorem nodeProj_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 12 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeProj C [12, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeProj]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨rw', h2, h3, h4, h5, -, -, -, -, -, h6⟩ := node_inv hP ha ht
  obtain ⟨sn, j, x, rfl⟩ := h6 rfl
  have hE : FEqv fs' (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) (.proj (fs'.atoms.name sn) j (clo (absN fs'.atoms fs'.nodes x) (fs'.atoms.inst ii) l)) := fun env _ => by
    rw [h5]; exact NM.clo_proj _ _ _ _ _
  have hS0 := hS.red (Cur2 := .app (.proj (fs'.atoms.name sn) j (clo (absN fs'.atoms fs'.nodes x) (fs'.atoms.inst ii) l)) Ds) (FEqv.fact fun env henv => .app (hE env henv) (.refl _))
  refine wp_seqS (wp_callC hS.clk (fun hc => by
    rw [Fd_mproj hctx]
    exact proj_node_wp K.H K.wg K.M (hS.ini K hc) ha h2 he (hS.rea K).head) ?_)
  intro w s2 hc2 hw
  obtain ⟨ty2, I2, fs2, hm, hR⟩ := hw
  have hS2 := hS0.call hc2 hm
  refine wp_pure (wp_seqI (fun ys s3 => ∃ w, ys = [12, I'.N a <<< (4 : Nat), r, tr, base, 0, w, e] ∧ s3 = s2 ∧ RedR (.proj (fs'.atoms.name sn) j (clo (absN fs'.atoms fs'.nodes x) (fs'.atoms.inst ii) l)) w ty2.pool.ms.at_ I2 fs2) (wp_ite (fun c => ?_) fun c => ?_) ?_)
  · have c : w = 0 := c
    rcases hR with ⟨c', -⟩ | ⟨-, v, sn', c', v1, v2, v3, v4, v5⟩
    · exact absurd c c'
    have hS3 := hS2.red (Cur2 := .app (absV fs2 v) Ds) fun env henv => .head _ (v5 env henv)
    refine wp_ev (a := I2.V v) (by exact v2) (wp_seqS (wp_callC hc2 (fun hc => by
      rw [Fd_mprojst hctx]
      exact projst_wp K.H K.wg K.M (hS3.ini K hc) v3 v1 (.refl _ _) hS3.stk hS3.hb K.bt hS3.refs (hS3.rea K)) fun y s3 hc3 hw => wp_pure (wp_pure (hQ.brk (hS3.fin hc3 hw)))))
  · rcases hR with ⟨c', hr⟩ | ⟨c', -⟩
    · exact wp_pure ⟨w, rfl, rfl, hr⟩
    · exact absurd c' c
  · rintro ys s3 ⟨w, rfl, rfl, R, r1, r2⟩
    exact wp_pure (hQ.cont ⟨ty2, b', I2, fs2, ws, Ds, 1, R, hS2.red fun env henv => .head _ (r2 env henv), rfl, .ref r1⟩)

/-- What a reference to a cell says. -/
theorem ref_cell {σm : MSt} {w : W} {V : Val} (h : RefM σm I' fs' w V) (hP : EPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs') (hc : w >>> (30 : Nat) = 1) : ∃ i z, i < 2 ^ 29 ∧ w = cref i ∧ σm i = some ⟨.cell V, z⟩ := by
  have hc := is_cell.mp hc
  cases h with
  | lit h1 h2 => omega
  | val hv hx => have := (hP.v28 hv).2; rw [← hx] at this; omega
  | cell hi hx hs => exact ⟨_, _, hi, hx, hs⟩

/-- **A variable**: what it stands for; the closure of a lambda that is applied is entered at once. -/
theorem nodeVar_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 1 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) :
    wp (nodeVar C [1, q, r, tr, base, 0, n, e]) Q X s1 := by
  dsimp only [nodeVar]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨rw', h2, h3, h4, h5, h6, -⟩ := node_inv hP ha ht
  obtain ⟨k, rfl⟩ := h6 rfl
  obtain ⟨-, x1, x2⟩ := h3
  have hE : FEqv fs' (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) (NM.slot l k) := fun env _ => by rw [h5]; exact NM.clo_bvar _ _ _
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
  have hS0 := (hS.red (Cur2 := .app (NM.slot l k) Ds) (FEqv.fact fun env henv => .app (hE env henv) (.refl _))).call hS.clk (hS.st.pre.pin (Sx := Sx) (v0 := v0) (s' := s1) K.H.env K.H.ma hle hW hmp rfl rfl)
  refine wp_ev (a := nw k) (by exact x1) (wp_seqS (wp_callC hS.clk (fun _ => m_look_wp (s := s1.dec) hP.dec hW (k := nw k) (by rw [nw_toNat x2]; exact x2) (he.mono hle (fun _ _ => rfl) (.refl _) hwf)) ?_))
  rintro w s2 hc2 ⟨k1, k2, hr⟩
  rw [nw_toNat x2] at hr
  have k1 : s2.mem = s1.mem := k1
  have hS2 := hS0.call hc2 (hS0.st.pre.same (Sx := Sx) (v0 := v0) b' k1 k2)
  have hW2 : MW C σm mp ep sh s2.mem I' fs' := by rw [k1]; exact hW
  clear hS0 hS hW hle
  have hP2 := hS2.st.pre.pre
  refine wp_pure (wp_seqI (fun ys s3 => s3 = s2 ∧ ys = [1, I'.N a <<< (4 : Nat), r, tr, base, 0, w, e]) ?_ ?_)
  rotate_left
  · rintro ys s3 ⟨rfl, rfl⟩
    exact wp_pure (hQ.cont ⟨_, b', I', fs', ws, Ds, 1, _, hS2, rfl, .ref hr⟩)
  have same : (fun ys s3 => s3 = s2 ∧ ys = [1, I'.N a <<< (4 : Nat), r, tr, base, 0, w, e]) [1, I'.N a <<< (4 : Nat), r, tr, base, 0, w, e] s2 := ⟨rfl, rfl⟩
  refine wp_ite (fun c1 => ?_) fun _ => wp_pure same
  have c1 : w >>> (30 : Nat) = 1 := c1
  refine wp_ev (a := b') (by exact hP2.ss.1) (wp_ite (fun _ => ?_) fun _ => wp_pure same)
  obtain ⟨kw, y1, -, y3⟩ := follow_rd hP2 hW2 hr c1
  obtain ⟨i, z, hi, ew, hσ⟩ := ref_cell hr hP2 c1
  have em : (265214230528 : W) + (w &&& 1073741823) <<< (3 : Nat) = MA i 0 := by rw [ew]; exact madr hi
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [em] at y1 y3 ⊢
  refine wp_ev (a := kw) (by exact y1) (wp_popS (wp_seqI (fun ys s3 => s3 = s2 ∧ ∃ kw i z V, ys = [kw, MA i 0, 1, I'.N a <<< (4 : Nat), r, tr, base, 0, w, e] ∧ i < 2 ^ 29 ∧ σm i = some ⟨.cell V, z⟩ ∧ ld32 C s2.mem (MA i 0) = some kw ∧ Fact fs' (NM.slot l k) V) ?_ ?_))
  · refine wp_ite (fun c3 => ?_) fun _ => wp_pure ⟨rfl, kw, i, z, _, rfl, hi, hσ, y1, .refl _ _⟩
    obtain ⟨x, R, u1, u2, u3⟩ := y3 c3
    refine wp_ev (a := x) (by exact u1) (wp_ite (fun c4 => ?_) fun _ => wp_pure ⟨rfl, kw, i, z, _, rfl, hi, hσ, y1, .refl _ _⟩)
    obtain ⟨i2, z2, hi2, ew2, hσ2⟩ := ref_cell u2 hP2 c4
    obtain ⟨kw2, y5, -⟩ := follow_rd hP2 hW2 u2 c4
    rw [ew2, madr hi2] at y5
    rw [ew2, madr hi2]
    exact wp_ev (a := kw2) (by exact y5) (wp_pure ⟨rfl, kw2, i2, z2, _, rfl, hi2, hσ2, y5, u3⟩)
  rintro ys s3 ⟨rfl, kw, i, z, V, rfl, hi, hσ, y1, hF⟩
  refine wp_ite (fun _ => wp_pure same) fun c5 => ?_
  have c5 : kw = 0 ∨ kw = 1 ∨ kw = 4 := by
    simp only [List.getD_cons_zero] at c5
    by_cases h0 : kw = 0
    · exact .inl h0
    by_cases h1 : kw = 1
    · exact .inr (.inl h1)
    by_cases h4 : kw = 4
    · exact .inr (.inr h4)
    exact absurd (by simp only [h0, h1, h4, ite_false]; decide) c5
  obtain ⟨hob, r1, r2, r3⟩ := hW2.at hσ
  rcases hob with ⟨hz, ⟨kk, x, y, rr, n', ii', l', v1, v2, v3, v4, v5, v6, v7, v8, v9⟩⟩ | ⟨c, ls, rr, as, Es, v1, -⟩
  rotate_left
  · obtain rfl := Option.some.inj (y1.symm.trans v1)
    exact absurd c5 (by decide)
  obtain rfl : z = 2 := hz
  obtain rfl := Option.some.inj (y1.symm.trans v1)
  subst v6
  obtain ⟨tg, rw2, t1, t2, t3, -⟩ := node_tag hP2 v5
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [MA4 hi, MA8 hi]
  refine wp_ev (a := I'.N n') (by exact v2) (wp_ev (a := tg) (by exact t1) (wp_ite (fun _ => ?_) fun _ => wp_pure same))
  refine wp_ev (a := y) (by exact v3) ?_
  have hhi := hW2.hi
  have r3 : i + 2 ≤ mp := r3
  obtain ⟨m1, b1, b2, b3, b4⟩ := st32_obj (m := s3.mem) K.H.dom hi (show 0 < 2 * 2 by decide) (by omega) 1
  refine wp_upd (by exact b1) (wp_pure ?_)
  show Q _ (⟨m1, s3.clock, s3.ffi⟩ : St σ)
  have hst := hS2.st.pre.poke (Sx := Sx) (v0 := v0) (s' := (⟨m1, s3.clock, s3.ffi⟩ : St σ)) K.H.env K.H.ma (fun _ _ h => h) hW2 (by rw [k1]; exact hmp) hσ rfl b4
    (.inl ⟨rfl, ⟨1, I'.N n', y, rr, n', ii', l', b2, (b3 1 (by decide) (by decide)).trans v2, (b3 2 (by decide) (by decide)).trans v3, (b3 3 (by decide) (by decide)).trans v4, v5, rfl, v7, v8, .inr (.inr ⟨.inr (.inl rfl), ?_⟩)⟩⟩)
  rotate_left
  · rcases v9 with ⟨q, -⟩ | ⟨q, -⟩ | ⟨-, q⟩
    · rcases c5 with rfl | rfl | rfl <;> exact absurd q (by decide)
    · rcases c5 with rfl | rfl | rfl <;> exact absurd q (by decide)
    · exact q
  have hS3 := (hS2.red (Cur2 := .app V Ds) fun env henv => .head _ (hF env henv)).call (s2 := ⟨m1, s3.clock, s3.ffi⟩) hS2.clk hst
  exact hQ.cont ⟨_, b', I', fs', ws, Ds, 0, _, hS3, rfl, .node ⟨n', ii', l', v5, rfl, v7, v8⟩⟩

/-- At a node, whatever its tag. -/
def NodeX (tr n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds a ii l, RS ty' b' I' fs' s' ws Ds (.app (clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l) Ds) tr ∧ n = I'.N a ∧ a < fs'.nodes.size ∧ EnvM ty'.pool.ms.at_ I' fs' e ii l

/-- **An application, first**: a branch is selected, or all the arguments of the spine go on the stack at once. -/
theorem nodeApp1_wp (K : RC) {q r tr n e : W} {s1 : St σ} (h : NI 4 q tr n e s1) {Q : SR → St σ → Prop} (hQ : NQ Q) (hn : ∀ {t q r tr n e : W} {s' : St σ}, NI t q tr n e s' → Q (.norm [t, q, r, tr, base, 0, n, e]) s') :
    wp (nodeApp1 C [r, tr, base, 0, n, e] 4) Q X s1 := by
  dsimp only [nodeApp1]
  obtain ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, ht⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
  obtain ⟨li, top, w1, w2, w3⟩ := K.H.list hP hW ha
  have hli : li.toNat + 1 < 2 ^ 27 := by
    rcases w3 with c | ⟨h, as, lws, cw, -, i3, -⟩
    · omega
    · omega
  have ea : (273267294208 : W) + li <<< (2 : Nat) + 4 = tpA (li.toNat + 1) := tpA_word (k := 1) hli
  have ea0 : (273267294208 : W) + li <<< (2 : Nat) = tpA li.toNat := by
    have := tpA_word (w := li) (k := 0) (by omega); exact (BitVec.add_zero _).symm.trans this
  obtain ⟨cw, c1⟩ : ∃ v, ld32 C s1.mem (tpA (li.toNat + 1)) = some v := by
    have e1 := tpA_nat hli
    have a8 := align8_toNat (tpA (li.toNat + 1))
    rw [ld32_eq C _ (by omega), ite_eq_left (K.H.dom _ (by omega) (by omega) (by omega))]; exact ⟨_, rfl⟩
  refine wp_ev (a := li) (by exact w1) (wp_ev (a := cw) (by exact (congrArg (ld32 C s1.mem) ea).trans c1) (wp_popS (wp_seqI (fun ys s2 => ∃ n', ys = [273267294208 + li <<< (2 : Nat), li, 4, I'.N a <<< (4 : Nat), r, tr, base, 0, n', e] ∧
    NodeX (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs) tr n' e s2) (wp_ite (fun _ => ?_) fun cb => ?_) ?_)))
  · refine wp_callC hS.clk (fun _ => by
      rw [Fd_margs hctx]
      exact args_wp (v0 := v0) Sx K.H hS.st.pre.dec ha he hS.stk) ?_
    rintro w s2 hc2 ⟨ty2, b2, hd, vs, as, rfl, hhd, hm, hS2, hb2, hV, hsp⟩
    obtain ⟨Vs, v1, v2⟩ := hV.eq hwf hsp
    refine wp_pure ⟨_, rfl, ty2, b2, I', fs', vs ++ ws, Vs ++ Ds, hd, ii, l, hS.move hc2 hm (by have := hS.hb; omega) hS2 (by have := hS.hb; rw [List.length_append]; omega) (refs_append v1 (hm.refs hwf hS.refs)) (FEqv.fact fun env henv => ?_), rfl, hhd, hm.env hwf he⟩
    exact ((v2 env henv).app (.refl _)).trans (NM.eqv_app_app _ _ _)
  · have cb : 1 < li ∧ cw >>> (31 : Nat) = 1 := by
      by_cases q1 : 1 < li
      · by_cases q2 : cw >>> (31 : Nat) = 1
        · exact ⟨q1, q2⟩
        · exact absurd (by simp only [q1, q2, ite_true, ite_false]; decide) cb
      · refine absurd ?_ cb
        simp only [q1, ite_false]
        exact BitVec.zero_and
    have hge : 2 ≤ li.toNat := by have : (1 : W).toNat < li.toNat := cb.1; rw [show (1 : W).toNat = 1 from rfl] at this; omega
    have h31 : 2 ^ 31 ≤ cw.toNat := by
      have := congrArg BitVec.toNat cb.2
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 1 from rfl] at this; omega
    have hL := w3.resolve_left (by omega)
    refine wp_seqS (wp_callC hS.clk (fun hc => by
      rw [Fd_mcase hctx, ea0]
      exact case_wp (Sx := Sx) K.H K.M (h := ⟨Nat.lt_succ_of_lt hc, hS.st.pre.dec, hS.vok K⟩) ha he hS.stk (hS.rea K).head hL w2 fun cw' q => by obtain rfl := Option.some.inj (c1.symm.trans q); exact h31) ?_)
    rintro w s2 hc2 ⟨ty2, b2, I2, fs2, vs, Vs, x, a', ii', l', hm, hS2, hb2, hR2, hx, rfl, ha', he', hF⟩
    have hS3 := hS.move (Cur2 := .app (clo (absN fs2.atoms fs2.nodes a') (fs2.atoms.inst ii') l') (Vs ++ Ds)) hc2 hm (by have := hS.hb; omega) hS2 (by have := hS.hb; rw [List.length_append]; omega) (refs_append hR2 (hm.refs hwf hS.refs)) fun env henv =>
      (NM.MRed.head _ (hF env henv)).trans (NM.eqv_app_app _ _ _).red
    refine wp_pure (wp_ev (a := x) (by exact hx) (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_))
    · rw [ite_eq_right q] at he'
      exact hQ.cont ⟨ty2, b2, I2, fs2, _, _, 0, _, hS3, rfl, .node ⟨a', ii', l', ha', rfl, he', rfl⟩⟩
    · rw [ite_eq_left (Classical.not_not.mp q)] at he'
      exact ⟨_, rfl, ty2, b2, I2, fs2, _, _, a', ii', l', hS3, rfl, ha', he'⟩
  · rintro ys s2 ⟨_, rfl, ty2, b2, I2, fs2, ws2, Ds2, a', ii', l', hS2, rfl, ha', he'⟩
    have hP2 := hS2.st.pre.pre
    obtain ⟨t, rw2, t1, t2, t3, -⟩ := node_tag hP2 ha'
    refine wp_ev (a := t) (by exact t1) (wp_ite (fun c => ?_) fun _ => wp_pure (hn ⟨ty2, b2, I2, fs2, ws2, Ds2, a', ii', l', hS2, rfl, ha', he', rfl, t1⟩))
    obtain rfl : t = 4 := c
    refine wp_ev (a := b2) (by exact hP2.ss.1) (wp_ite (fun _ => ?_) fun _ => wp_pure (hn ⟨ty2, b2, I2, fs2, ws2, Ds2, a', ii', l', hS2, rfl, ha', he', rfl, t1⟩))
    refine wp_callC hS2.clk (fun hc => by
      rw [Fd_mpre hctx]
      exact pre_wp (Sx := Sx) K.H (hS2.ini K hc) ha' (hS2.rea K).head) ?_
    rintro w s3 hc3 ⟨ty3, I3, fs3, hm, hw⟩
    have hS3 := hS2.call hc3 hm
    have hwf2 := hS2.wf
    refine wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_
    · obtain ⟨rw', h2, -, -, -, -, -, h6, -⟩ := node_inv hP2 ha' t1
      obtain ⟨f, x, hd, rfl⟩ := h6 rfl
      obtain ⟨t', rw3, u1, u2, u3, -⟩ := node_tag hS3.st.pre.pre (a := a') (by rw [hm.nodes]; exact ha')
      rw [hm.nodes] at u2
      obtain rfl := h2.det u2
      exact hn ⟨ty3, b2, I3, fs3, ws2, Ds2, a', ii', l', by rw [hm.later.absN hwf2 ha', hm.later.atoms.inst ii' (he'.nin hwf2)]; exact hS3, by rw [hm.ext.N], by rw [hm.nodes]; exact ha', hm.env hwf2 he', rfl, by have := u3.1; rwa [hm.ext.N] at this⟩
    · obtain ⟨R, r1, r2⟩ := hw.resolve_left c
      exact hQ.cont ⟨ty3, b2, I3, fs3, ws2, Ds2, 1, R, hS3.red fun env henv => (Eqv.app (r2 env henv) (.refl _)).red, rfl, .ref r1⟩

theorem node_step {t q r tr n e k : W} {s1 : St σ} {p : PM σ SR} {R : List W → PM σ SR} {Q : SR → St σ → Prop} (hQ : NQ Q) (h1 : t = k → ∀ Q', NQ Q' → wp p Q' X s1) (h2 : wp (R [t, q, r, tr, base, 0, n, e]) Q X s1) :
    wp ((if t = k then p else PM.pure (.norm [t, q, r, tr, base, 0, n, e])).seqS R) Q X s1 := by
  by_cases c : t = k
  · rw [ite_eq_left c]
    exact wp_seqI (fun _ _ => False) (h1 c _ ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩) fun _ _ h => h.elim
  · rw [ite_eq_right c]; exact wp_seqS (wp_pure h2)

/-- What must hold when the loop's body goes on or breaks. -/
structure RunQ (Q : SR → St σ → Prop) : Prop where
  cont : ∀ {r tr hk n e : W} {s' : St σ}, RI tr hk n e s' → Q (.cont [r, tr, base, hk, n, e]) s'
  brk : ∀ {r tr hk n e : W} {s' : St σ}, RE r tr s' → Q (.brk [r, tr, base, hk, n, e]) s'

/-- **A node**, behind its application case. -/
theorem nodeR1_wp (K : RC) {t q r tr n e : W} {s1 : St σ} (h : NI t q tr n e s1) {Q : SR → St σ → Prop} (hQ' : NQ Q) : wp (nodeR1 C [t, q, r, tr, base, 0, n, e]) Q X s1 :=
  node_step hQ' (fun c Q' q => by subst c; exact nodeLam_wp K h q) (node_step hQ' (fun c Q' q => by subst c; exact nodeVar_wp K h q) (node_step hQ' (fun c Q' q => by subst c; exact nodeConst_wp K h q)
      (node_step hQ' (fun c Q' q => by subst c; exact nodeApp2_wp K h q) (node_step hQ' (fun c Q' q => by subst c; exact nodeLet_wp K h q) (node_step hQ' (fun c Q' q => by subst c; exact nodeProj_wp K h q) (nodeLast_wp K h hQ'))))))

/-- **A node.** -/
theorem runNode_wp (K : RC) {r tr n e : W} {s1 : St σ} (h : RI tr 0 n e s1) {Q : SR → St σ → Prop}
    (hQ : RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs) Q) :
    wp (runNode C [r, tr, base, 0, n, e]) Q X s1 := by
  obtain ⟨ty', b', I', fs', ws, Ds, hkn, Hd, hS, hk0, hH⟩ := h
  obtain ⟨a, ii, l, ha, rfl, he, rfl⟩ : ∃ a ii l, a < fs'.nodes.size ∧ n = I'.N a ∧ EnvM ty'.pool.ms.at_ I' fs' e ii l ∧ Hd = clo (absN fs'.atoms fs'.nodes a) (fs'.atoms.inst ii) l := by
    cases hH with
    | node h => obtain ⟨a, ii, l, h1, h2, h3, h4⟩ := h; exact ⟨a, ii, l, h1, h2, h3, h4⟩
    | ref _ => exact absurd hk0 (by decide)
    | const h => rcases h with rfl | rfl <;> exact absurd hk0 (by decide)
  obtain ⟨t, rw2, t1, t2, t3, -⟩ := node_tag hS.st.pre.pre ha
  show wp (PM.ev (fun x => ld8 C x.mem (I'.N a <<< (4 : Nat) + 12)) fun v => PM.popS (fun vs => vs.tail.tail) ((if v = 4 then nodeApp1 C [r, tr, base, 0, I'.N a, e] v else PM.pure (SR.norm [v, I'.N a <<< (4 : Nat), r, tr, base, 0, I'.N a, e])).seqS (nodeR1 C))) Q X s1
  refine wp_ev (a := t) (by exact t1) (wp_popS ?_)
  have hQ' : NQ (popQ (fun vs => vs.tail.tail) Q) := ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
  have hN : NI t (I'.N a <<< (4 : Nat)) tr (I'.N a) e s1 := ⟨ty', b', I', fs', ws, Ds, a, ii, l, hS, rfl, ha, he, rfl, t1⟩
  by_cases c : t = 4
  · subst c
    rw [ite_eq_left rfl]
    exact wp_seqS (nodeApp1_wp K hN ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => nodeR1_wp K h hQ')
  · rw [ite_eq_right c]
    exact wp_seqS (wp_pure (nodeR1_wp K hN hQ'))

/-- **The kinds of the values** that the machine goes on from. -/
theorem val_kind {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ t, ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧
    (t = 8 → ∃ n f fr, ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N n) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f) ∧ n < fs.nodes.size ∧ fs.frames[f]? = some fr ∧
      FEqv fs (absV fs v) (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst fr.inst) (absF fs f).slots)) := by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = rr at hr
  obtain ⟨ht, hrng⟩ := h.vtag hv.1 hr
  refine ⟨_, ht, fun e => ?_⟩
  cases rr with
  | lam n f =>
    obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
    obtain ⟨⟨e', tt, bb, q1, q2⟩, fr, q3, -⟩ := h.wf.rows v _ hr
    have hN : absN fs.atoms fs.nodes n = .lam (absN fs.atoms fs.nodes tt) (absN fs.atoms fs.nodes bb) := by
      rw [NM.L2.absN_eq (h.wf.nodes.kids n e' q1) q1, q2]; rfl
    refine ⟨n, f, fr, r1, r2, (Array.getElem?_eq_some_iff.mp q1).1, q3, fun env _ => ?_⟩
    have : absV fs v = .lam (absN fs.atoms fs.nodes tt) (absN fs.atoms fs.nodes bb) (fs.atoms.inst fr.inst) (absF fs f).slots := by
      rw [h.wf.absV_eq hr]; simp only [NM.L2.absRow, hN, NM.L2.absEnv_of q3, NM.L2.absF_of q3]
    rw [this, hN]; exact lam_clo _ _ _ _
  | lit k x =>
    have h1 := hrng.2.1
    have e := congrArg BitVec.toNat e
    rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (8 : W).toNat = 8 from rfl] at e; omega
  | none => exact hrng.elim
  | _ => simp only [tagW] at e; exact absurd e (by decide)

/-- A value whose head is a constant is the constant applied to its arguments. -/
theorem val_spine {fs : State} (hwf : fs.WF) {v hd c ls : Nat} (hv : VOK fs v) (hh : NM.L2.headArgs2 fs v = (hd, argsD fs v)) (hc : fs.vals[hd]? = some (.const c ls)) :
    FEqv fs (absV fs v) (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) ((argsD fs v).map (absV fs))) := by
  have h1 : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = rr at h1
  have hc' : absV fs hd = .const (fs.atoms.name c) (fs.atoms.lvls ls) := hwf.absV_eq hc
  unfold NM.L2.headArgs2 at hh
  rw [NM.L2.rowD_of h1] at hh
  have other : v = hd → argsD fs v = [] → FEqv fs (absV fs v) (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) ((argsD fs v).map (absV fs))) := fun q e env _ => by
    rw [e, q, hc']; exact NM.eqv_nil_app _
  cases rr with
  | app a as =>
    injection hh with q1 q2; subst q1
    have e : absV fs v = .app (absV fs a) ((argsD fs v).map (absV fs)) := by rw [hwf.absV_eq h1]; unfold argsD; rw [h1]; rfl
    exact fun env _ => by rw [e, hc']; exact .refl _
  | _ => exact other (by injection hh) (by unfold argsD; rw [h1])

/-- The words of a source stay when the stack is written. -/
theorem MSrcW.keep {σm : MSt} {m : W → W} {p : W} {as : List W} (h : MSrcW C σm m p as) (hn : as.length < 2 ^ 31) : ∀ m' : W → W, (∀ c, ¬ AreaT c → c ≠ GSS → m' c = m c) → ∀ (j : Nat) (w : W), as[j]? = some w → ld32 C m' (p + nw j <<< (2 : Nat)) = some w := by
  intro m' hm' j w hj
  obtain ⟨u1, u2, u3⟩ := h _ _ hj
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have ea : p + nw j <<< (2 : Nat) = p + nw (4 * j) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat (by omega), show (nw (4 * j) : W).toNat = 4 * j % 2 ^ 64 from BitVec.toNat_ofNat _ _]; omega
  rw [ea, ← u1]
  have h8 := Memo.align8_toNat (p + nw (4 * j))
  have g0 := GSS_nat
  have eB : SSBn = 143881404416 := rfl
  refine Memo.ld32_congr u2 (hm' _ (fun c => ?_) (ne_of_toNat ?_))
  · unfold AreaT at c
    rcases u3 with u3 | ⟨i, e, o1, o2, o3⟩ <;> omega
  · rcases u3 with u3 | ⟨i, e, o1, o2, o3⟩ <;> omega

/-- **More arguments**, from where they lie. -/
theorem RSt.pushs (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) {a : W} {σm : MSt} {vs : List W} {Vs : List Val} (hs : MSrcW C σm s'.mem a vs) (hn : vs.length < 2 ^ 31) (hR : RefsM ty'.pool.ms.at_ I' fs' vs Vs) (hF : Fact fs' Cur Cur2) :
    wp (Nm.l_m_push C a (nw vs.length)) (fun _ s2 => s2.clock ≤ N → ∃ b2, RS ty' b2 I' fs' s2 (vs ++ ws) (Vs ++ Ds) Cur2 tr) X s'.dec := by
  refine (mpush_wp (Sx := Sx) (v0 := v0) (s := s'.dec) K.H h.st.pre.dec h.stk (hs.keep hn) (by omega) fun w hw => ?_).imp ?_ fun _ _ _ x => x
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    exact (h.st.pre.pre.ref32 (hR.2 j w _ hj (List.getElem?_eq_getElem (by rw [← hR.1]; exact hjl)))).1
  · rintro _ s2 ⟨b2, u1, u2, -, -, u5⟩ hc
    exact ⟨b2, h.move hc u5 (by have := h.hb; omega) u2 (by have := h.hb; rw [List.length_append]; omega) (refs_append hR h.refs) hF⟩

/-- The arguments of a value, where they lie. -/
theorem val_src {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (hP : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) (hne : argsD fs v ≠ []) :
    ∃ y, ld32 C s.mem (I.V v <<< (5 : Nat)) = some y ∧ (argsD fs v).length < 2 ^ 31 ∧ MSrcW C ty.pool.ms.at_ s.mem (y <<< (2 : Nat)) ((argsD fs v).map I.V) ∧
      RefsM ty.pool.ms.at_ I fs ((argsD fs v).map I.V) ((argsD fs v).map (absV fs)) := by
  have hrr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = rr at hrr
  by_cases c : ∃ a as, rr = .app a as
  · obtain ⟨a, as, rfl⟩ := c
    have ea : argsD fs v = as := by unfold argsD; rw [hrr]
    have hAs := args_ok hP.wf hv.2
    obtain ⟨w, w', z1, -, -, z4, z5, z6⟩ := hP.args hv.1 hrr
    refine ⟨w, z1, by rw [ea]; omega, fun j x hj => ?_, by rw [List.length_map, List.length_map], fun j w V q q' => ?_⟩
    · rw [ea] at hj
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_map] at hjl
      have ea : (w <<< (2 : Nat) + nw (4 * j)).toNat = (w <<< (2 : Nat)).toNat + 4 * j := by rw [BitVec.toNat_add, nw_toNat (by omega)]; omega
      have al := z4.al
      exact ⟨z4.rd j x hj, by omega, .inl (by omega)⟩
    · rw [List.getElem?_map] at q q'
      obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.mp q
      rw [x1] at q'; obtain rfl := Option.some.inj q'
      exact .val (hAs x (List.mem_of_getElem? x1)) rfl
  · refine absurd ?_ hne
    unfold argsD; rw [hrr]
    cases rr <;> first | rfl | exact absurd ⟨_, _, rfl⟩ c

/-- **A reference**, evaluated: what applies goes on with its head, its own arguments on the stack. -/
theorem refRest_wp (K : RC) {r tr n e : W} {s1 : St σ} (h : RI tr 1 n e s1) {Q : SR → St σ → Prop}
    (hQ : RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs) Q) :
    wp (refRest C [r, tr, base, 1, n, e]) Q X s1 := by
  obtain ⟨ty', b', I', fs', ws, Ds, hkn, V, hS, hk0, hH⟩ := h
  have hr : RefM ty'.pool.ms.at_ I' fs' n V := by
    cases hH with
    | node h => exact absurd hk0 (by decide)
    | ref h => exact h
    | const h => rcases h with rfl | rfl <;> exact absurd hk0 (by decide)
  clear hH hk0
  dsimp only [refRest]
  refine wp_seqS (wp_callC hS.clk (fun hc => by rw [Fd_mforce hctx]; exact K.M.force v0 ty' b' s1.dec I' fs' n V (hS.ini K hc) hr (hS.rea K).head) ?_)
  rintro r s3 hc3 ⟨ty3, I3, fs3, hm3, R, hR, hF⟩
  have hS3 := (hS.call hc3 hm3).red (Cur2 := .app R Ds) fun env henv => .head _ (hF env henv)
  clear hS hr hF hm3 hc3
  have hP3 := hS3.st.pre.pre
  refine wp_pure (wp_ev (a := b') (by exact hP3.ss.1) (wp_seqI (fun ys s2 => s2 = s3 ∧ ys = [r, tr, base, 1, n, e]) (wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
  · obtain rfl : b' = base := c
    have hws : ws = [] := List.eq_nil_of_length_eq_zero (by have := hS3.hb; omega)
    subst hws
    obtain rfl : Ds = [] := List.eq_nil_of_length_eq_zero hS3.refs.1.symm
    have hS4 := hS3.red (Cur2 := R) (FEqv.fact fun env _ => NM.eqv_app_nil _)
    exact wp_pure (hQ.brk ⟨ty3, I3, fs3, R, hS4.clk, hS4.st, hR, hS4.fact, hS4.trl⟩)
  rintro ys s2 ⟨rfl, rfl⟩
  refine wp_ite (fun cl => ?_) fun _ => wp_throw (hP3.evc.hX _ _)
  have cl := is_lit.mp cl
  refine wp_seqI (fun ys s3 => s3 = s2 ∧ ys = [r, tr, base, 1, n, e] ∧ 2 ^ 30 ≤ r.toNat) (wp_ite (fun c => ?_) fun c => wp_pure ⟨rfl, rfl, ?_⟩) ?_
  · -- a value
    have c : r.toNat < 2 ^ 28 := c
    obtain ⟨v, hv, rfl, rfl⟩ : ∃ v, VOK fs3 v ∧ r = I3.V v ∧ R = absV fs3 v := by
      cases hR with
      | lit h1 h2 => omega
      | cell hi hx hs => rw [hx, cref_toNat (by omega)] at c; omega
      | val hv hx => exact ⟨_, hv, hx, rfl⟩
    obtain ⟨t, t1, t2⟩ := val_kind hP3 hv
    refine wp_ev (a := t) (by exact t1) (wp_seqI (fun ys s3 => s3 = s2 ∧ ys = [I3.V v, tr, base, 1, n, e]) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
    · obtain ⟨nd, f, fr, r1, r2, r3, r4, r5⟩ := t2 q
      exact wp_ev (a := I3.N nd) (by exact r1) (wp_ev (a := I3.F f) (by exact r2) (wp_pure (hQ.cont ⟨ty3, b', I3, fs3, ws, Ds, 0, _, hS3.red fun env henv => .head _ (r5.fact env henv), rfl, .node ⟨nd, fr.inst, _, r3, rfl, .frame r4 rfl, rfl⟩⟩)))
    rintro ys s3 ⟨rfl, rfl⟩
    obtain ⟨hd, t', hh, hhd, -⟩ := hP3.headArgs hv
    refine wp_callC hS3.clk (fun _ => head_of_wp (s := s3.dec) hP3.dec hv) ?_
    rintro x s4 hc4 ⟨rfl, rfl⟩
    rw [hh]
    have hS4 := hS3.same (s2 := s3.dec) rfl rfl (Nat.sub_le _ _)
    obtain ⟨u, u1, u2⟩ := hS4.st.pre.pre.tagR hhd
    refine wp_ev (a := u) (by exact u1) (wp_popS (wp_seqI (fun ys s4 => s4 = s3.dec ∧ u = 6 ∧ ys = [I3.V hd, I3.V v, tr, base, 1, n, e]) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, Classical.not_not.mp q, rfl⟩) ?_))
    · refine wp_seqS (wp_callC hS4.clk (fun hc => by
        rw [Fd_mgeneral hctx]
        exact general_wp (Sx := Sx) K.H K.wg K.M (hS4.ini K hc) hv (.refl _ _) hS4.stk hS4.hb K.bt hS4.refs (hS4.rea K)) fun y s5 hc5 hw => wp_pure (wp_pure (hQ.brk (hS4.fin hc5 hw))))
    rintro ys s4 ⟨rfl, q, rfl⟩
    obtain ⟨c, ls, g1, hc, hls, hls', r1, r2⟩ := u2 q
    refine wp_callC hS4.clk (fun _ => nargs_of_wp (s := s3.dec.dec) hS4.st.pre.pre.dec hv) ?_
    rintro w s5 hc5 ⟨rfl, rfl, hl⟩
    have hS5 := (hS4.same (s2 := s3.dec.dec) rfl rfl (Nat.sub_le _ _)).red (Cur2 := .app (.const (fs3.atoms.name c) (fs3.atoms.lvls ls)) ((argsD fs3 v).map (absV fs3) ++ Ds)) fun env henv =>
      (NM.MRed.head _ ((val_spine hS4.wf hv hh g1).fact env henv)).trans (NM.eqv_app_app _ _ _).red
    refine wp_popS (wp_seqI (fun ys s6 => ys = [BitVec.ofNat 64 (argsD fs3 v).length, I3.V hd, I3.V v, tr, base, 1, n, e] ∧ ∃ b6, RS ty3 b6 I3 fs3 s6 ((argsD fs3 v).map I3.V ++ ws) ((argsD fs3 v).map (absV fs3) ++ Ds)
      (.app (.const (fs3.atoms.name c) (fs3.atoms.lvls ls)) ((argsD fs3 v).map (absV fs3) ++ Ds)) tr) (wp_ite (fun q => wp_pure ⟨rfl, b', ?_⟩) fun q => ?_) ?_)
    · have : argsD fs3 v = [] := List.eq_nil_of_length_eq_zero (nw_inj (by omega) (by decide) q)
      rw [this] at hS5 ⊢; exact hS5
    · have hne : argsD fs3 v ≠ [] := fun c => q (by rw [c]; rfl)
      obtain ⟨y, y1, y2, y3, y4⟩ := val_src hS5.st.pre.pre hv hne
      have hpp := hS5.pushs (Cur2 := .app (.const (fs3.atoms.name c) (fs3.atoms.lvls ls)) ((argsD fs3 v).map (absV fs3) ++ Ds)) K y3 (by rw [List.length_map]; exact y2) y4 (.refl _ _)
      rw [List.length_map] at hpp
      refine wp_ev (a := y) (by exact y1) (wp_callC hS5.clk (fun _ => hpp) ?_)
      rintro _ s6 hc6 hw
      exact wp_pure ⟨rfl, hw hc6⟩
    rintro ys s6 ⟨rfl, b6, hS6⟩
    obtain ⟨r1', r2', -⟩ := hS6.st.pre.pre.vrow hhd.1 g1 rfl
    exact wp_ev (a := nw c) (by exact r1') (wp_ev (a := nw ls) (by exact r2') (wp_pure (hQ.cont ⟨ty3, b6, I3, fs3, _, _, 2, _, hS6, rfl, .const (.inl rfl) hc hls' hls⟩)))
  · cases hR with
    | lit h1 h2 => omega
    | cell hi hx hs => rw [hx, cref_toNat (by omega)]; omega
    | val hv hx => exact absurd (show r.toNat < 2 ^ 28 by have := (hP3.v28 hv).2; rw [← hx] at this; exact this) c
  rintro ys s3 ⟨rfl, rfl, h30⟩
  obtain ⟨i, z, hi, ew, hσ⟩ := ref_cell hR hP3 (is_cell.mpr ⟨h30, cl⟩)
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS3.st.pre.open K.H.ma
  have hS4 := hS3.call hS3.clk (hS3.st.pre.pin (Sx := Sx) (v0 := v0) (s' := s3) K.H.env K.H.ma hle hW hmp rfl rfl)
  obtain ⟨hob, -, -, hzz⟩ := hW.at (hle _ _ hσ)
  have hzz : i + z ≤ mp := hzz
  have hhi := hW.hi
  have em : (265214230528 : W) + (r &&& 1073741823) <<< (3 : Nat) = MA i 0 := by rw [ew]; exact madr hi
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [em, MA4 hi, MA8 hi, MA16 hi, MA20 hi]
  rcases hob with ⟨-, ⟨k, x, y, rr, nd, ii, l, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩⟩ | ⟨c, ls, rr, as, Es, v1, v2, v3, v4, v5, v6, hc, hls, hls', hz, hRE, v7, -⟩
  · have hk2 : k ≠ 2 := by
      rintro rfl
      rcases v9 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q | q | q, -⟩ <;> exact absurd q (by decide)
    subst v6 v8
    refine wp_ev (a := I3.N nd) (by exact v2) (wp_ev (a := y) (by exact v3) (wp_ev (a := k) (by exact v1) (wp_popS (wp_seqS (wp_ite (fun q => absurd q hk2) fun _ => wp_pure (wp_pure (hQ.cont ?_)))))))
    exact ⟨_, b', I3, fs3, ws, Ds, 0, _, hS4, rfl, .node ⟨nd, ii, l, v5, rfl, v7, rfl⟩⟩
  · subst v7
    obtain ⟨as', a1, a2⟩ := (SrcP.cell (ty := ty3.mpin ⟨σm, true⟩) (I := I3) (fs := fs3) hi rfl (hle _ _ hσ)).words hS4.st.pre.pre (fun _ _ h => h) hW
    have hla : as'.length = as.length := a1.1.trans hRE.1.symm
    have hpp := hS4.pushs (Cur2 := .app (.const (fs3.atoms.name c) (fs3.atoms.lvls ls)) (Es ++ Ds)) K a2 (by rw [hla]; omega) a1 fun env _ => (NM.eqv_app_app _ _ _).red
    rw [hla] at hpp
    refine wp_ev (a := nw c) (by exact v2) (wp_ev (a := nw ls) (by exact v3) (wp_ev (a := 2) (by exact v1) (wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q)))))
    refine wp_ev (a := nw as.length) (by exact v5) (wp_seqS (wp_callC hS4.clk (fun _ => hpp) ?_))
    rintro _ s6 hc6 hw
    obtain ⟨b6, hS6⟩ := hw hc6
    exact wp_pure (wp_pure (wp_pure (hQ.cont ⟨_, b6, I3, fs3, _, _, 2, _, hS6, rfl, .const (.inl rfl) hc hls hls'⟩)))

/-- **A reference**: a constant's value is entered at once. -/
theorem runRef_wp (K : RC) {r tr n e : W} {s1 : St σ} (h : RI tr 1 n e s1) {Q : SR → St σ → Prop}
    (hQ : RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs) Q) :
    wp (runRef C [r, tr, base, 1, n, e]) Q X s1 := by
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, hkn, V, hS, hk0, hH⟩ := h
  have hr : RefM ty'.pool.ms.at_ I' fs' n V := by
    cases hH with
    | node h => exact absurd hk0 (by decide)
    | ref h => exact h
    | const h => rcases h with rfl | rfl <;> exact absurd hk0 (by decide)
  clear hH hk0
  dsimp only [runRef]
  refine wp_seqI (fun ys s2 => s2 = s1 ∧ ys = [r, tr, base, 1, n, e]) (wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · have hP := hS.st.pre.pre
    have c : n.toNat < 2 ^ 28 := c
    cases hr with
    | lit h1 h2 => omega
    | cell hi hx hs => rw [hx, cref_toNat (by omega)] at c; omega
    | @val v hv hx =>
      subst hx
      obtain ⟨u, u1, u2⟩ := hP.tagR hv
      refine wp_ev (a := u) (by exact u1) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
      obtain ⟨c, ls, g1, hc, hls, hls', r1, r2⟩ := u2 q
      refine wp_ev (a := nw ls) (by exact r2) (wp_ev (a := nw c) (by exact r1) (wp_pure ?_))
      have ev : absV fs' v = .const (fs'.atoms.name c) (fs'.atoms.lvls ls) := hS.wf.absV_eq g1
      rw [ev] at hS
      exact hQ.cont ⟨ty', b', I', fs', ws, Ds, 2, _, hS, rfl, .const (.inl rfl) hc hls' hls⟩
  rintro ys s2 ⟨rfl, rfl⟩
  exact refRest_wp K h0 hQ
end
end ConPanqueque.Lift.Stores
