import ConPanqueque.Lift.Trial.LitCfg
import ConPanqueque.Lift.Trial.PiDom

/-!
# Trial: an operation on numbers in the engine

**`nat_big_op_eng`**: the operation `op` on two numbers is `natRes2` of `natOpResult`; `nat_bool_ok_eng`: the constants of `Bool` are stored.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K internV rowD mkNatM mkNatK rawNat2 natRes2 bools2)

variable {σ : Type}

/-! ### The model's side -/

theorem or_ite {p q : Prop} [Decidable p] [Decidable q] : ((if p then (1 : W) else 0) ||| (if q then 1 else 0)) = 0 ↔ ¬ p ∧ ¬ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The result of operation `op`. -/
theorem natOpR {op : Nat} {N : Name} (h : opNs[op]? = some N) (a b : Nat) : natOpResult N a b =
    if op = 4 ∨ op = 5 then some (.const (if binF op a b = 0 then boolFalseName else boolTrueName) []) else some (.lit (.natVal (binF op a b))) := by
  have ho : op < 14 := (List.getElem?_eq_some_iff.mp h).1
  have hs : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := Option.some.inj h <;>
    unfold natOpResult <;> simp (decide := true) only [ite_true, ite_false, binF]
  · by_cases q : a = b <;> simp [q]
  · by_cases q : a ≤ b <;> simp [q]
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun z => some (Expr.lit (Literal.natVal z))) (Nat.shiftLeft_eq a b)
  · exact congrArg (fun z => some (Expr.lit (Literal.natVal z))) (Nat.shiftRight_eq_div_pow a b)

/-- What an operation leaves: the value of its result. -/
def OpP (fs : NM.L2.State) (N : Name) (a b : Nat) (z : W) : Nat → NM.L2.State → IdMap → Prop := fun v fs' I' =>
  Runs (fun _ => natRes2 litOps (natOpResult N a b)) fs (some v) fs' ∧ VOK fs' v ∧ z = I'.V v

theorem runs_mk {fs fs' : NM.L2.State} {n v : Nat} (h : mkNatM litOps n fs = .ok (v, fs')) : Runs (fun _ => mkNatK litOps n) fs (some v) fs' :=
  (runs_lift (m := fun _ => mkNatM litOps n) (K0 := 0) fun _ _ => h).bind (.pure _ _)

theorem MkP.op {fs fs' : NM.L2.State} {I' : IdMap} {op : Nat} {N : Name} {a b v : Nat} {z : W} (hN : opNs[op]? = some N) (ho : ¬ (op = 4 ∨ op = 5))
    (h : MkP fs (binF op a b) z v fs' I') : OpP fs N a b z v fs' I' := by
  refine ⟨?_, h.2⟩
  rw [natOpR hN, ite_eq_right ho]
  exact runs_mk h.1

/-- The two constants of `Bool`. -/
theorem runs_bool {fs fs' : NM.L2.State} {p : Prop} [Decidable p] {v : Nat} (h1 : fs.atoms.name fs.cfg.boolTrue = boolTrueName) (h2 : fs.atoms.name fs.cfg.boolFalse = boolFalseName)
    (hb : bools2 fs = true) (h : internV (.const (if p then fs.cfg.boolFalse else fs.cfg.boolTrue) 0) fs = .ok (v, fs')) :
    Runs (fun _ => natRes2 litOps (some (.const (if p then boolFalseName else boolTrueName) []))) fs (some v) fs' := by
  unfold bools2 at hb
  obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.mp hb
  have b1 := of_decide_eq_true b1
  have b2 := of_decide_eq_true b2
  unfold natRes2
  refine (Runs.read _ _).bind ?_
  rw [h1, h2]
  have hne : boolFalseName ≠ boolTrueName := by decide
  by_cases q : p
  · simp only [q, ite_true] at h ⊢
    rw [ite_eq_right hne]
    refine (Runs.read _ _).bind ?_
    rw [ite_eq_right b2]
    exact (runs_lift (m := fun _ => internV (.const fs.cfg.boolFalse 0)) (K0 := 0) fun _ _ => h).bind (.pure _ _)
  · simp only [q, ite_false, ite_true] at h ⊢
    refine (Runs.read _ _).bind ?_
    rw [ite_eq_right b1]
    exact (runs_lift (m := fun _ => internV (.const fs.cfg.boolTrue 0)) (K0 := 0) fun _ _ => h).bind (.pure _ _)

/-! ### In memory -/

section
variable {C : Ctx} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} {n : Nat} {s s1 s2 : St σ} {w : W}

theorem NPost.pre (h : NPost C N off L keep n s1 w s2) (h1 : SameF s.ffi s1.ffi) (h2 : ∀ q, ¬ SOwn q → s1.mem q = s.mem q) : NPost C N off L keep n s w s2 :=
  ⟨h1.trans h.1, fun q a b => (h.2.1 q a b).trans (h2 q b), h.2.2⟩

theorem NPost.post (hC : Region.Dom C) (h : NPost C N off L keep n s w s1) (h1 : SameF s1.ffi s2.ffi) (h2 : ∀ q, ¬ SOwn q → s2.mem q = s1.mem q) : NPost C N off L keep n s w s2 := by
  obtain ⟨a, b, N', off', L', c, d, e⟩ := h
  exact ⟨a.trans h1, fun q q1 q2 => (h2 q q2).trans (b q q1 q2), N', off', L', c, d.frame hC fun q hq => h2 q fun c => c.out hq, e⟩

/-- The call that reads the counter writes its cell. -/
theorem instr_wp {X : MlS → W → St σ → Prop} (hC : Region.Dom C) (hf : RetOk s.ffi instrName) {vs : List W} {Q : SR → St σ → Prop}
    (h : ∀ s', SameF s.ffi s'.ffi → (∀ q, ¬ SOwn q → s'.mem q = s.mem q) → (∀ j n, j < 2 → RawAt C s.mem j n → RawAt C s'.mem j n) → Q (.norm vs) s') :
    wp (PM.ffi C (nm [105, 110, 115, 116, 114]) 0 0 68719478128 8 (PM.pure (SR.norm vs))) Q X s := by
  have e : (68719478128 : W).toNat = 68719478128 := rfl
  have e8 : (8 : W).toNat = 8 := rfl
  refine wp_call_half (name := instrName) hf ⟨by omega, fun x x1 x2 => ?_⟩ fun m' f' q1 q2 _ => wp_pure (h _ q1 (fun q hq => q2 q fun x x1 x2 e' => hq ?_) fun j n hj hr => hr.frame hj fun q hq => q2 q fun x x1 x2 e' => ?_)
  · have := align8_toNat x
    exact hC.glob _ (by omega) (by omega) (by omega)
  · have := align8_toNat x
    rw [← e']; unfold SOwn; omega
  · have := align8_toNat x
    rw [← e'] at hq; omega
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- A small answer changes no literal. -/
theorem EPre.numS (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    ∃ N off L keep, BigC C s.mem N off L keep ∧ (∀ w n, NumL fs.atoms w n → NRep N L w n) ∧
      (∀ n w s', NPost C N off L keep n s w s' →
        wp (Nm.l_mk_num C w) (fun y s2 => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (MkP fs n y) s2) X s') ∧
      ∀ n w s', n < 2 ^ 32 → NPost C N off L keep n s w s' → ∃ ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I fs := by
  obtain ⟨N, off, L, keep, h1, h2, h3⟩ := EPre.num hV h
  refine ⟨N, off, L, keep, h1, fun w n ⟨k, x, q1, q2, q3⟩ => ?_, fun n w s' hp => ?_, fun n w s' hn hp => ?_⟩
  · rcases h2 k x n q2 q3 with ⟨rfl, rfl, -, q⟩ | ⟨rfl, -, q⟩ <;> rcases q1 with ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ <;> first | exact q | omega
  · obtain ⟨k, x, a', ty', g1, g2, g3⟩ := h3 n w s' hp
    refine (mk_num_eng hV g3.pre g2 (litOps_ok.mkNat _ _ _ _ _ g1).2.1).imp ?_ fun _ _ _ q => q
    intro y s2 hr
    refine ERes.after g3 (hr.imp ?_)
    rintro v fs' I' ⟨r1, r2, -, r4⟩
    refine ⟨?_, r2, r4⟩
    show (match litOps.mkNat fs.atoms n with | .ok ((k, x), a') => internV (.lit k x) { fs with atoms := a' } | .error e => .error e) = _
    rw [g1]; exact r1
  · obtain ⟨k, x, a', ty', g1, g2, g3⟩ := h3 n w s' hp
    obtain ⟨N0, off0, L0, nb, P, F, B, e, c1, c2, c3⟩ := h.rep.2.2
    have q : litOps.mkNat fs.atoms n = .ok ((2, n), fs.atoms) :=
      putLit_old' (fun k x k' x' z1 z2 z3 => c3.inj c1 c2 z1 z2 z3) ((c3.nat n).mpr hn) (c3.natV n hn)
    rw [q] at g1
    obtain rfl : fs.atoms = a' := (Prod.mk.inj (Except.ok.inj g1)).2
    exact ⟨ty', g3⟩

/-- The kind byte of a constant. -/
theorem ck_wp {α : Type} (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c : Nat} (hc : c < 2 ^ 27) {k : W → PM σ α}
    {Q : α → St σ → Prop} (hk : ∀ z, (z = 0 ↔ (fs.ct c).kind = 0) → wp (k z) Q X s) :
    wp (PM.ev (fun s => ld32 C s.mem (98784247808 + nw c <<< (2 : Nat))) fun v => PM.ev (fun s => ld8 C s.mem (94489280512 + v <<< (7 : Nat))) k) Q X s := by
  obtain ⟨w, w1, w2, w3, -⟩ := hK.row _ _ _ _ _ c h hc
  exact wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact w2) (hk _
    ⟨fun e => nw_inj (by omega) (by decide) e, fun e => by rw [e]; rfl⟩))

/-- **`nat_bool_ok`**. -/
theorem nat_bool_ok_eng (hG : CfgIn C T) (hK : CtRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    wp (Nm.l_nat_bool_ok C) (fun x s' => s' = s ∧ (x = 0 ↔ bools2 fs = false)) X s := by
  obtain ⟨⟨t1, t2⟩, -, t3⟩ := (hG h.tab).tru
  obtain ⟨⟨f1, f2⟩, -, f3⟩ := (hG h.tab).fls
  have nz : ∀ {c : Nat}, 0 < c → c < 2 ^ 27 → nw c ≠ 0 := fun h1 h2 e => by have := nw_inj (b := 0) (by omega) (by decide) e; omega
  dsimp only [Nm.l_nat_bool_ok, Nm.s_nat_bool_ok]
  refine wp_ev (a := nw fs.cfg.boolTrue) (by exact t1) (wp_ite (fun q => absurd q (nz t3 t2)) fun _ => ck_wp hK h t2 fun z hz => ?_)
  refine wp_ite (fun q => wp_pure ⟨rfl, fun _ => ?_, fun _ => rfl⟩) fun q => ?_
  · unfold bools2; rw [hz.mp q]; rfl
  refine wp_ev (a := nw fs.cfg.boolFalse) (by exact f1) (wp_ite (fun q => absurd q (nz f3 f2)) fun _ => ck_wp hK h f2 fun z' hz' => ?_)
  refine wp_ite (fun q => wp_pure ⟨rfl, fun _ => ?_, fun _ => rfl⟩) fun q' => wp_pure ⟨rfl, fun e => absurd e (by decide), fun e => ?_⟩
  · unfold bools2; rw [hz'.mp q]; simp
  · unfold bools2 at e
    have e1 : (fs.ct fs.cfg.boolTrue).kind ≠ 0 := fun c => q (hz.mpr c)
    have e2 : (fs.ct fs.cfg.boolFalse).kind ≠ 0 := fun c => q' (hz'.mpr c)
    rw [decide_eq_true e1, decide_eq_true e2] at e; exact nomatch e

/-- `mk_const` of a constant of `Bool`. -/
theorem bool_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {op : Nat} {N : Name} (hN : opNs[op]? = some N)
    (ho : op = 4 ∨ op = 5) (hb : bools2 fs = true) {a b' : Nat} (p : Prop) [Decidable p] (hp : p ↔ binF op a b' = 0) {q : W} (hq : ld64 C s.mem q = some (nw (if p then fs.cfg.boolFalse else fs.cfg.boolTrue))) :
    wp (PM.ev (fun s => ld64 C s.mem q) fun y => (Nm.l_mk_const C y 0).call (fun w => PM.pure (SR.retv w)) PM.throw)
      (retQ fun z s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (OpP fs N a b' z) s') X s := by
  obtain ⟨⟨t1, t2⟩, t4, t3⟩ := (hG h.tab).tru
  obtain ⟨⟨f1, f2⟩, f4, f3⟩ := (hG h.tab).fls
  refine wp_ev (a := nw (if p then fs.cfg.boolFalse else fs.cfg.boolTrue)) (by exact hq) (wp_call ((mk_const_eng (s := s.dec) (ls := 0) hV h.dec (by split <;> assumption) h.wf.atoms.nls (by decide)).imp ?_
    fun _ _ _ x => wp_throw x))
  intro y s' hr
  refine wp_pure (hr.imp ?_)
  rintro v fs' I' ⟨r1, r2, -, r4⟩
  refine ⟨?_, r2, r4⟩
  rw [natOpR hN, ite_eq_left ho]
  have := runs_bool (p := p) t4 f4 hb r1
  simp only [hp] at this
  exact this

theorem Fd_bg_binop {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 98, 105, 110, 111, 112]) [a, b, c] = Nm.l_bg_binop C a b c := by
  unfold Fd; rw [Nm.F_bg_binop h]; rfl

/-- An operand: a number, or, for a linear operation, one of the scratch slots. -/
def OpW (C : Ctx) (m : W → W) (a : NM.L2.Atoms) (op : Nat) (x : W) (n : Nat) : Prop :=
  NumL a x n ∨ (LinOp op ∧ ∃ j, j < 2 ∧ x = 1099511627776 ||| nw j ∧ RawAt C m j n)

/-- **`nat_big_op`**, with operands in scratch slots. -/
theorem nat_big_op_engW (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {op : Nat} {N : Name}
    (hN : opNs[op]? = some N) {x y : W} {a b' : Nat} (hx : OpW C s.mem fs.atoms op x a) (hy : OpW C s.mem fs.atoms op y b') (hb : op = 4 ∨ op = 5 → bools2 fs = true) :
    wp (Nm.l_nat_big_op C (nw op) x y) (fun z s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (OpP fs N a b' z) s') X s := by
  have ho : op < 14 := (List.getElem?_eq_some_iff.mp hN).1
  obtain ⟨hf, hR⟩ : DropOk s.ffi relName ∧ Ref X := by obtain ⟨cells, hp, -⟩ := h.far; exact ⟨hp.evm.hint, hp.evc.hX 20⟩
  have hI := (hG h.tab).instr
  obtain ⟨N0, off, L, keep, h1, h2, h3, h4⟩ := EPre.numS hV h
  have eo : ∀ {k : Nat}, k < 14 → (nw op = nw k ↔ op = k) := fun hk => ⟨fun e => nw_inj (by omega) (by omega) e, fun e => by rw [e]⟩
  have hC := hD.reg
  dsimp only [Nm.l_nat_big_op, Nm.s_nat_big_op]
  refine wp_retS (wp_seqI (fun vs s1 => vs = [nw op, x, y] ∧ SameF s.ffi s1.ffi ∧ (∀ q, ¬ SOwn q → s1.mem q = s.mem q) ∧ ∀ j n, j < 2 → RawAt C s.mem j n → RawAt C s1.mem j n) (instr_wp hC hI fun s1 a1 a2 a3 => ⟨rfl, a1, a2, a3⟩) ?_)
  rintro _ s1 ⟨rfl, a1, a2, a3⟩
  have hd0 : C.dom 68719478128 = true := hC.glob _ (by decide) (by decide) (by decide)
  have hB1 : BigC C s1.mem N0 off L keep := h1.frame hC fun q hq => a2 q fun c => c.out hq
  refine wp_ev (a := s1.mem 68719478128) (by show ld64 C _ _ = _; rw [ld64, hd0]; rfl) (wp_popS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [98, 103, 95, 98, 105, 110, 111, 112]) [nw op, x, y]) _ _) _ _ _
  rw [Fd_bg_binop hctx]
  have hbin : wp (Nm.l_bg_binop C (nw op) x y) (NPost C N0 off L keep (binF op a b') s1.dec) X s1.dec := by
    by_cases lo : LinOp op
    · have go : ∀ {x : W} {n : Nat}, OpW C s.mem fs.atoms op x n → ORep C s1.dec.mem N0 L True x n := fun h => by
        rcases h with h | ⟨-, j, hj, e, h⟩
        · exact .inl (h2 _ _ h)
        · exact .inr ⟨trivial, j, hj, e, a3 j _ hj h⟩
      exact lin_wp (s := s1.dec) hctx hC hB hS hX hR hB1 (hf.same a1) lo (go hx) (go hy)
    · exact bg_binop_wp (s := s1.dec) hctx hC hB hS hX hR hB1 (hf.same a1) ho (h2 _ _ (hx.resolve_right fun q => lo q.1)) (h2 _ _ (hy.resolve_right fun q => lo q.1))
  refine (wp_call (hbin.imp ?_
    fun _ _ _ q => wp_throw q))
  intro w s2 hp
  have hp : NPost C N0 off L keep (binF op a b') s w s2 := NPost.pre hp a1 a2
  generalize s1.mem 68719478128 = t0
  refine wp_popS (wp_seqI (fun vs s3 => vs = [w, t0, nw op, x, y] ∧ NPost C N0 off L keep (binF op a b') s w s3)
    (instr_wp (s := s2) hC (hI.same hp.1) fun s3 a1 a2 _ => ⟨rfl, NPost.post hC hp a1 a2⟩) ?_)
  rintro _ s3 ⟨rfl, hp3⟩
  have d1 : C.dom 68719478112 = true := hC.glob _ (by decide) (by decide) (by decide)
  have d2 : C.dom 68719478104 = true := hC.glob _ (by decide) (by decide) (by decide)
  have ld : ∀ {m : W → W} {p : W}, C.dom p = true → ld64 C m p = some (m p) := fun e => by rw [ld64, e]; rfl
  refine wp_ev (a := _) (by exact ld d1) (wp_ev (a := _) (by exact ld hd0) (wp_upd (m := upd1 s3.mem 68719478112 _) (by show st64 C _ _ _ = _; rw [st64_upd1, ite_eq_left d1])
    (wp_ev (a := _) (by exact ld d2) (wp_upd (m := upd1 _ 68719478104 _) (by show st64 C _ _ _ = _; rw [st64_upd1, ite_eq_left d2]) ?_))))
  generalize hs4 : ({ s3 with mem := _ } : St σ) = s4
  have hp4 : NPost C N0 off L keep (binF op a b') s w s4 := by
    refine NPost.post hC hp3 (by rw [← hs4]; exact .refl _) fun q hq => ?_
    rw [← hs4]
    show upd1 (upd1 s3.mem _ _) _ _ q = _
    rw [upd1, ite_eq_right, upd1, ite_eq_right]
    · rintro rfl; exact hq (by unfold SOwn; decide)
    · rintro rfl; exact hq (by unfold SOwn; decide)
  show wp (if ((if nw op = nw 4 then (1 : W) else 0) ||| if nw op = nw 5 then 1 else 0) = 0 then _ else _) _ _ _
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q := or_ite.mp q
    rw [eo (by decide), eo (by decide)] at q
    refine wp_call ((h3 _ w s4.dec hp4).imp (fun z s' hr => wp_pure (hr.imp fun _ _ _ r => r.op hN (by omega))) fun _ _ _ q => wp_throw q)
  · have h45 : op = 4 ∨ op = 5 := Decidable.byContradiction fun c => q (or_ite.mpr ⟨fun e => c (.inl ((eo (by decide)).mp e)), fun e => c (.inr ((eo (by decide)).mp e))⟩)
    have hsm : binF op a b' < 2 := by
      rcases h45 with e | e <;> rw [e]
      · show (if a = b' then 1 else 0) < 2
        split <;> decide
      · show (if a ≤ b' then 1 else 0) < 2
        split <;> decide
    obtain ⟨ty', hst⟩ := h4 _ w s4 (by omega) hp4
    obtain ⟨-, -, N', off', L', -, hB', hw⟩ := hp4
    have hw : w = nw (binF op a b') := by
      rcases hw with ⟨-, e⟩ | ⟨i, i0, i1, -, e⟩
      · exact e
      · have := hB'.val_ge i0 i1; omega
    have hb2 := hb h45
    obtain ⟨⟨t1, -⟩, -⟩ := (hG hst.pre.tab).tru
    obtain ⟨⟨f1, -⟩, -⟩ := (hG hst.pre.tab).fls
    show wp (if w = 0 then _ else _) _ _ _
    have hw0 : w = 0 ↔ binF op a b' = 0 := by rw [hw]; exact ⟨fun e => nw_inj (by omega) (by decide) e, fun e => by rw [e]; rfl⟩
    refine wp_ite (fun q => ?_) fun q => ?_
    · refine (bool_eng (ty := ty') hV hG hst.pre hN h45 hb2 (a := a) (b' := b') (w = 0) hw0 (by rw [ite_eq_left q]; exact f1)).imp ?_ fun _ _ _ q => q
      rintro (_ | _ | _ | z) s' hr
      · exact hr
      · exact hr
      · exact hr
      · exact ERes.after hst hr
    · refine (bool_eng (ty := ty') hV hG hst.pre hN h45 hb2 (a := a) (b' := b') (w = 0) hw0 (by rw [ite_eq_right q]; exact t1)).imp ?_ fun _ _ _ q => q
      rintro (_ | _ | _ | z) s' hr
      · exact hr
      · exact hr
      · exact hr
      · exact ERes.after hst hr

/-- **`nat_big_op`**. -/
theorem nat_big_op_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {op : Nat} {N : Name}
    (hN : opNs[op]? = some N) {x y : W} {a b' : Nat} (hx : NumL fs.atoms x a) (hy : NumL fs.atoms y b') (hb : op = 4 ∨ op = 5 → bools2 fs = true) :
    wp (Nm.l_nat_big_op C (nw op) x y) (fun z s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (OpP fs N a b' z) s') X s :=
  nat_big_op_engW hV hG hB hS h hN (.inl hx) (.inl hy) hb
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.nat_big_op_eng
#print axioms ConPanqueque.Lift.Lit.nat_bool_ok_eng
