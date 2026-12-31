import ConPanqueque.Lift.Trial.QrInst

/-!
# Trial: the record of a constant of the quotient

**`pq_record_wp`**.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK CtOK' absN Bnd NR kindOf RowOf sortOf)

variable {σ : Type}

/-- The words that the installing of a constant writes. -/
def InW (q : W) : Prop := q.toNat = 68719476848 ∨ q.toNat = 68719477984 ∨ (94489280512 ≤ q.toNat ∧ q.toNat < 99321118720)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- **What a record of the quotient leaves.** -/
def QrPost (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (cmp : LvlCmp) (nnm : Nat) (env : Env) (_S : SPar) (nn : Nat) (b : W) (s : St σ) (I : IdMap) (fs g : State) (l : List (Nat × Nat)) (c0 : Lsp)
    (k : Nat) (cv : ConstantVal) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ QuW q → ¬ InW q → s'.mem q = s.mem q) ∧ ∃ env', Semantics.DeclQuotRun env (qkd k) cv env' ∧
    ∃ slot' B' S' Lp' Rl' nn' ty' I' fs', nn ≤ nn' ∧ (∀ n, n < nn → I'.N n = I.N n) ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ n, n < nn → absN fs'.atoms fs'.nodes n = absN fs.atoms fs.nodes n) ∧
      PinC C s'.mem fs'.atoms fs'.nodes I' nn' nnm S'.nm ∧ FInv hctx hA hX slot' cmp B' nnm env' S' Lp' Rl' nn' ty' b s' I' fs' g l c0

theorem pinA_out {q : W} (h : PinA q) : ¬ QuW q ∧ ¬ InW q := by
  unfold PinA at h
  constructor
  · rintro (⟨x, -⟩ | x | x | x | x)
    · unfold NW at x; omega
    · have := x.num'; omega
    · omega
    · omega
    · omega
  · unfold InW; omega

theorem quot_fin {k : Nat} {cv : ConstantVal} {s1 s3 : St σ} {B1 n1 : Nat} {S1 : SPar} {I1 : IdMap} {fs1 : State} {Rl' : Nat → W} {ty1 : Gh} {slot1 : Nat → Nat → Nat} {env' : Env}
    (G : GrR s B S nn I fs s1 B1 S1 n1 I1 fs1) (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) (f3 : SameF s1.ffi s3.ffi) (hm : ∀ q, ¬ QuW q → ¬ InW q → s3.mem q = s1.mem q)
    (run : Semantics.DeclQuotRun env (qkd k) cv env')
    (hi : ∃ S' Lp' fs', FInv hctx hA hX slot1 cmp B1 nnm env' S' Lp' Rl' n1 ty1 b s3 I1 fs' g l c0 ∧ fs'.nodes = fs1.nodes ∧ fs'.atoms.name = fs1.atoms.name ∧ (∀ p ps, S1 p ps → S' p ps) ∧
      ∀ n, n < n1 → absN fs'.atoms fs1.nodes n = absN fs1.atoms fs1.nodes n) : QrPost hctx hA hX cmp nnm env S nn b s I fs g l c0 k cv s3 := by
  obtain ⟨S', Lp', fs', h1, h2, h3, h4, h5⟩ := hi
  have ab : ∀ n, n < nn → absN fs'.atoms fs'.nodes n = absN fs.atoms fs.nodes n := fun n hn => by rw [h2]; exact (h5 n (Nat.lt_of_lt_of_le hn G.le)).trans (G.ab n hn)
  refine ⟨G.ffi.trans f3, fun q a c => (hm q a c).trans (G.mem q a), env', run, slot1, B1, S', Lp', Rl', n1, ty1, I1, fs', G.le, G.id, h3.trans G.name, ab,
    hP.grow (fun q hq => (hm q (pinA_out hq).1 (pinA_out hq).2).trans (G.mem q (pinA_out hq).1)) (h3.trans G.name) G.le ab G.id fun p ps q => h4 p ps (by rw [G.nml]; exact q), h1⟩

/-- What the tests of a record of the quotient have shown. -/
structure QTst (env : Env) (k : Nat) (cv : ConstantVal) (lf : Bool) : Prop where
  form : lf = true → k = 0 ∨ k = 4
  nd : cv.levelParams.Nodup
  pin : AtPin (quotPinOf lf (qkd k)).toConstantVal cv
  preds : quotPredsOk env.find? (qkd k) = true
  stored : k = 4 → quotStoredLifted env.find? = lf

theorem and_ne {a c : W} (h : a &&& c ≠ 0) : a ≠ 0 ∧ c ≠ 0 := ⟨fun e => h (by rw [e]; exact BitVec.zero_and), fun e => h (by rw [e]; exact BitVec.and_zero)⟩

set_option maxRecDepth 8000 in
/-- **The tests**: what is left of the program after them. -/
theorem pq_tests (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) {k c tn : Nat} (hk : k ≤ 4) (hc : c < nnm)
    (ht : tn < nn) {lpp : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm)
    {cv : ConstantVal} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) {Q : W → St σ → Prop}
    (hK : ∀ s' lf hit lw, Still s s' → QTst env k cv lf → wp (
        ((if nw k = 0 then
            ((Nm.l_fe_inst C (nw c) 4 0 (I.N tn) 0 lpp (nw xs.length)).call (fun _ => PM.pure (SR.norm [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length])) PM.throw).seqS fun x =>
              (Nm.l_c_row C (x.getD 3 0)).call (fun w => PM.upd (fun x => st32 C x (w + 28) 0) (PM.upd (fun x => st32 C x (w + 32) 0) (PM.upd (fun x => st32 C x (w + 64) 0) (PM.upd (fun x => st32 C x (w + 68) 0) (PM.pure (SR.retv 0)))))) PM.throw
          else PM.pure (SR.norm [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length])).seqS fun x =>
        (if x.getD 2 0 = 1 then
            ((Nm.l_fe_inst C (x.getD 3 0) 5 0 (x.getD 4 0) 0 (x.getD 5 0) (x.getD 6 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
              (Nm.l_c_row C (x.getD 3 0)).call (fun w => PM.upd (fun x => st32 C x (w + 36) 2) (PM.upd (fun x => st32 C x (w + 40) 1)
                (PM.ev (fun x => ld64 C x.mem 68719483624) fun v => PM.upd (fun x => st32 C x (w + 44) v) (PM.pure (SR.retv 0))))) PM.throw
          else PM.pure (SR.norm x)).seqS fun x =>
        (if x.getD 2 0 < 4 then
            PM.ev (fun s => ld32 C s.mem (x.getD 5 0)) fun y =>
              (Fd C Nm.prog (nm [102, 101, 95, 113, 117, 111, 116, 95, 114, 117, 108, 101]) [4 - x.getD 2 0, y]).call (fun w =>
                PM.popS List.tail (((Nm.l_fe_inst C (x.getD 3 0) 6 0 (x.getD 4 0) 0 (x.getD 5 0) (x.getD 6 0)).call (fun _ => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x =>
                  (Nm.l_c_row C (x.getD 4 0)).call (fun w => PM.upd (fun x_1 => st32 C x_1 (w + 48) (7 - x.getD 3 0)) (PM.upd (fun x_1 => st32 C x_1 (w + 52) (7 - x.getD 3 0))
                    (PM.upd (fun x_1 => st32 C x_1 (w + 72) (x.getD 0 0)) (PM.upd (fun x => st32 C x (w + 76) 1) (PM.pure (SR.retv 0)))))) PM.throw)) PM.throw
          else PM.pure (SR.norm x)).seqS fun x =>
        ((Nm.l_fe_inst C (x.getD 3 0) 1 0 (x.getD 4 0) 0 (x.getD 5 0) (x.getD 6 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun _ => PM.pure (SR.retv 0)))
        (popQ (fun vs => vs.tail.tail) (retQ Q)) X s') :
    wp (Nm.l_pq_record C (nw k) (nw c) (I.N tn) lpp (nw xs.length)) Q X s := by
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have px := h.px hP
  have pq := h.pq
  have hR : PqRec C s.mem fs.atoms fs.nodes nn cv c tn lpp xs := ⟨hcn, hL.ids, fun x hx => by have := hxs' x hx; omega, ht, hcv⟩
  dsimp only [Nm.l_pq_record, Nm.s_pq_record]
  refine wp_retS (wp_seqI (fun vs s' => vs = [nw k, nw c, I.N tn, lpp, nw xs.length] ∧ Still s s' ∧ (xs.map nw).Nodup) ?_ ?_)
  · refine wp_call ((nodup_wp (s := s.dec) hL.ids hL.len).imp (fun w s1 ⟨a1, a2, a3⟩ => ?_) fun _ _ _ x => wp_throw x)
    exact wp_ite (fun _ => wp_ite (fun _ => wp_throw (hE _ _)) fun _ => wp_throw (hE _ _)) fun w0 => wp_pure ⟨rfl, ⟨a1, a2⟩, a3 w0⟩
  rintro vs s1 ⟨rfl, ⟨m1, f1⟩, nd⟩
  nrm
  have hnd : cv.levelParams.Nodup := by
    rw [hcv]
    show (xs.map fs.atoms.name).Nodup
    have n1 : xs.Nodup := List.Pairwise.of_map nw (fun a b (e : nw a ≠ nw b) (e' : a = b) => e (by rw [e'])) nd
    exact List.Pairwise.map _ (fun a b (e : a ≠ b) (e' : fs.atoms.name a = fs.atoms.name b) => e (h.inj.name _ _ e')) n1
  rw [Fd_pq_lifted hctx]
  refine wp_call ((lifted_wp hctx px pq hk hR (s1 := s1.dec) m1).imp (fun lw s2 ⟨m2, f2, hl⟩ => wp_popS ?_) fun _ _ _ x => wp_throw x)
  have m2 : s2.mem = s.mem := Eq.trans m2 m1
  have f2 : s2.ffi = s.ffi := Eq.trans f2 f1
  refine wp_seqI (fun vs s' => ∃ hit, vs = [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ Still s s' ∧ (hit ≠ 0 → AtPin (quotPinOf (decide (lw ≠ 0)) (qkd k)).toConstantVal cv)) ?_ ?_
  · refine wp_ite (fun w0 => ?_) fun w0 => wp_pure ⟨lw, rfl, ⟨m2, f2⟩, fun _ => ?_⟩
    · rw [Fd_pq_hit_at hctx]
      obtain ⟨p1, p2, p3⟩ := qPin_mem k (by omega)
      refine wp_call ((hit_at_wp hctx px pq (k := 0 + nw k) (by rw [show 0 + nw k = nw k from BitVec.zero_add _]; exact p1) p2 p3 hR (s1 := s2.dec) m2).imp (fun w s3 ⟨m3, f3, h3⟩ => wp_pure ⟨w, rfl, ⟨Eq.trans m3 m2, Eq.trans f3 f2⟩, fun x => ?_⟩) fun _ _ _ x => wp_throw x)
      rw [show decide (lw ≠ 0) = false from decide_eq_false fun x => x w0]
      have := h3 x
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> exact h3 x
    · rw [show decide (lw ≠ 0) = true from decide_eq_true w0]
      rcases hl w0 with ⟨rfl, x⟩ | ⟨rfl, x⟩ <;> exact x
  rintro vs s3 ⟨hit, rfl, ⟨m3, f3⟩, h3⟩
  nrm
  refine wp_ite (fun _ => wp_ite (fun _ => wp_throw (hE _ _)) fun _ => wp_throw (hE _ _)) fun t0 => ?_
  have h3 := h3 t0
  have ex : ∀ {n : Name} {r : W}, r = (if (env.find? n).isSome then 1 else 0) → r ≠ 0 → (env.find? n).isSome = true := fun {n r} e r0 => by
    cases x : (env.find? n).isSome with
    | true => rfl
    | false => rw [x] at e; exact absurd e r0
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  refine wp_seqI (fun vs s' => vs = [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ Still s s' ∧ quotPredsOk env.find? (qkd k) = true) ?_ ?_
  · refine wp_call ((has_wp px (a := 68719477992) (n := eqName) (by simp [pinCells]) (s1 := s3.dec) m3).imp (fun he s4 ⟨m4, f4, h4⟩ => wp_popS ?_) fun _ _ _ x => wp_throw x)
    have m4 : s4.mem = s.mem := Eq.trans m4 m3
    have f4 : s4.ffi = s.ffi := Eq.trans f4 f3
    refine wp_call ((has_wp px (a := 68719483624) (n := quotName) (by simp [pinCells]) (s1 := s4.dec) m4).imp (fun hq s5 ⟨m5, f5, h5⟩ => wp_popS ?_) fun _ _ _ x => wp_throw x)
    have m5 : s5.mem = s.mem := Eq.trans m5 m4
    have f5 : s5.ffi = s.ffi := Eq.trans f5 f4
    refine wp_call ((has_wp px (a := 68719483632) (n := quotMkName) (by simp [pinCells]) (s1 := s5.dec) m5).imp (fun hm s6 ⟨m6, f6, h6⟩ => wp_popS ?_) fun _ _ _ x => wp_throw x)
    have m6 : s6.mem = s.mem := Eq.trans m6 m5
    have f6 : s6.ffi = s.ffi := Eq.trans f6 f5
    have h4 := ex h4
    have h5 := ex h5
    have h6 := ex h6
    refine wp_seqI (fun vs s' => (∃ z, vs = [z, hm, hq, he, hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ (z ≠ 0 → quotPredsOk env.find? (qkd k) = true)) ∧ s' = s6)
      (wp_ite (fun q => wp_pure ⟨⟨_, rfl, fun x => ?_⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl, fun x => absurd rfl x⟩, rfl⟩) ?_
    · obtain rfl : k = 0 := nw_inj (by omega) (by decide) q
      exact h4 x
    rintro vs s6 ⟨⟨z, rfl, hz⟩, rfl⟩
    nrm
    refine wp_seqI (fun vs s' => (∃ z, vs = [z, hm, hq, he, hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ (z ≠ 0 → quotPredsOk env.find? (qkd k) = true)) ∧ s' = s6)
      (wp_ite (fun q => wp_pure ⟨⟨_, rfl, fun x => ?_⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl, hz⟩, rfl⟩) ?_
    · obtain rfl : k = 1 := nw_inj (by omega) (by decide) q
      exact h5 x
    clear hz
    rintro vs s6 ⟨⟨z, rfl, hz⟩, rfl⟩
    nrm
    refine wp_seqI (fun vs s' => (∃ z, vs = [z, hm, hq, he, hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ (z ≠ 0 → quotPredsOk env.find? (qkd k) = true)) ∧ s' = s6)
      (wp_ite (fun q => wp_pure ⟨⟨_, rfl, fun x => ?_⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl, hz⟩, rfl⟩) ?_
    · obtain rfl : k = 2 := nw_inj (by omega) (by decide) q
      obtain ⟨x1, x2⟩ := and_ne x
      obtain ⟨x1, x3⟩ := and_ne x1
      show (_ && _ && _) = true
      rw [h4 x1, h5 x3, h6 x2]; rfl
    clear hz
    rintro vs s6 ⟨⟨z, rfl, hz⟩, rfl⟩
    nrm
    refine wp_seqI (fun vs s' => (∃ z, vs = [z, hm, hq, he, hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ (z ≠ 0 → quotPredsOk env.find? (qkd k) = true)) ∧ s' = s6)
      (wp_ite (fun q => wp_pure ⟨⟨_, rfl, fun x => ?_⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl, hz⟩, rfl⟩) ?_
    · obtain rfl : k = 3 := nw_inj (by omega) (by decide) q
      obtain ⟨x1, x2⟩ := and_ne x
      show (_ && _) = true
      rw [h5 x1, h6 x2]; rfl
    clear hz
    rintro vs s6 ⟨⟨z, rfl, hz⟩, rfl⟩
    nrm
    refine wp_seqI (fun vs s' => (∃ z, vs = [z, hm, hq, he, hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ (z ≠ 0 → quotPredsOk env.find? (qkd k) = true)) ∧ s' = s6)
      (wp_ite (fun q => wp_pure ⟨⟨_, rfl, fun x => ?_⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl, hz⟩, rfl⟩) ?_
    · obtain rfl : k = 4 := nw_inj (by omega) (by decide) q
      obtain ⟨x1, x2⟩ := and_ne x
      obtain ⟨x1, x3⟩ := and_ne x1
      show (_ && _ && _) = true
      rw [h4 x1, h5 x3, h6 x2]; rfl
    clear hz
    rintro vs s6 ⟨⟨z, rfl, hz⟩, rfl⟩
    nrm
    exact wp_ite (fun _ => wp_throw (hE _ _)) fun z0 => wp_pure ⟨rfl, ⟨m6, f6⟩, hz z0⟩
  rintro vs s4 ⟨rfl, ⟨m4, f4⟩, h4⟩
  nrm
  refine wp_seqI (fun vs s' => vs = [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ Still s s' ∧ (k = 4 → quotStoredLifted env.find? = decide (lw ≠ 0))) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, ⟨m4, f4⟩, fun e => absurd (by rw [e]; rfl) q⟩
    rw [Fd_pq_stored hctx]
    refine wp_call ((stored_lifted_wp hctx hE px pq (s1 := s4.dec) m4).imp (fun w s5 ⟨m5, f5, h5⟩ => wp_ite (fun _ => wp_throw (hE _ _)) fun x => wp_pure ⟨rfl, ⟨Eq.trans m5 m4, Eq.trans f5 f4⟩, fun _ => ?_⟩) fun _ _ _ x => wp_throw x)
    rw [← Classical.byContradiction x]; exact h5.is
  rintro vs s5 ⟨rfl, st, h5⟩
  nrm
  exact hK s5 (decide (lw ≠ 0)) hit lw st ⟨fun x => (hl (of_decide_eq_true x)).imp And.left And.left, hnd, h3, h4, h5⟩

/-! ### The installs -/

theorem FInv.fresh (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c i pl k n tn : Nat} {fl vw kw : W} {xs : List Nat} {m1 : W → W} {a' : Atoms} (hc : c < 2 ^ 27)
    (hq : InstQ C S fs I s.mem c kw fl vw tn xs i pl k n a' m1) : env.find? (fs.atoms.name c) = none := by
  have hct := h.pre.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, hcls⟩, -⟩, -⟩ := hct
  have hkd : (fs.ct c).kind = 0 := Decidable.byContradiction fun hk => by
    obtain ⟨w, y, w1, w2, w3, -⟩ := hcls.c c hc hk
    obtain ⟨w', w1', q⟩ := hct c hc
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
    have e : nw w.toNat = w := by simp [nw]
    have z := hq.rowE w.toNat (by rw [e]; exact w1) (Nat.pos_of_ne_zero fun q => w2 (BitVec.eq_of_toNat_eq q)) w3
    unfold rowA at z; rw [e] at z
    have := nw_inj (a := (fs.ct c).kind) (b := 0) (by have := q.kind.2; omega) (by decide) (Option.some.inj (q.kind.1.symm.trans z))
    exact hk this
  rw [h.ct.kind c] at hkd
  cases e : env.find? (fs.atoms.name c) with
  | none => rfl
  | some ci => rw [e] at hkd; cases ci <;> exact absurd hkd (by simp [kindOf])

theorem FInv.still (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (e : Still s s') : FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c0 :=
  h.step (by rw [e.2]; exact .refl _) (by rw [e.1]; exact fun _ _ _ _ => .inl rfl) (by rw [e.1]; exact h.fr)

theorem GrR.still (e : Still s s') : GrR s B S nn I fs s' B { S with fe := s'.mem } nn I fs :=
  ⟨by rw [e.2]; exact .refl _, Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun q _ => congrFun e.1 q⟩

/-- **`fe_inst`** at the invariant, and `c_row` after it. -/
theorem FInv.inst1 (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {c tn kd : Nat} {lpp : W} {xs : List Nat} (hcn : c < 2 ^ 27) (hkd : kd < 256) (ht : tn < nn)
    (args : ArgsAt C s.mem lpp (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 27) (hlen : xs.length < 2 ^ 28) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 136365211648) {s1 : St σ} (e1 : Still s s1) :
    wp (Nm.l_fe_inst C (nw c) (nw kd) 0 (I.N tn) 0 lpp (nw xs.length)) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ QuW q → ¬ InW q → s'.mem q = s.mem q) ∧
      (∀ q : W, 104152956928 ≤ q.toNat → q.toNat < 105226698752 → s'.mem q = s.mem q) ∧ env.find? (fs.atoms.name c) = none ∧ ∃ i pl k n a', InstQ C S fs I s.mem c (nw kd) 0 0 tn xs i pl k n a' s'.mem ∧
        ∀ s0, s0.mem = s'.mem → wp (Nm.l_c_row C (nw c)) (fun x s2 => s2.mem = s'.mem ∧ s2.ffi = s0.ffi ∧ x = rowA i) X s0) X s1 := by
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hB := h.bB
  obtain ⟨m1, f1⟩ := e1
  refine (fe_inst_wp (c := c) (kd := nw kd) (fl := 0) (vl := 0) (s := s1) (S := S) hA hA.domL hX (hE 14) (by rw [m1]; exact hp.evm.lvl) (by rw [m1]; exact hp.evm.nod) (fun n q => by have := h.hi n q; omega) h.pre.wf (by rw [f1]; exact h.drop) h.room
    (by rw [m1]; exact h.cin) hcn (by rw [nw_toNat (by omega)]; exact hkd) (by decide) (by decide) ht (by rw [m1]; exact args) (fun x hx => by have := hxs x hx; omega) hlen (by omega) (by omega)).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨f2, i, pl, k, n, a', hq⟩
  rw [m1] at hq
  have nl : ∀ {q : W}, LlOwn q → AtA q := fun x => .inl (.inr (.inl x.ls))
  have ib := hq.lt
  refine ⟨by rw [← f1]; exact f2, fun q x y => ?_, fun q q1 q2 => ?_, h.fresh hcn hq, i, pl, k, n, a', hq, fun s0 e0 => ?_⟩
  · have x2 : ¬ LlOwn q := fun z => x (.inr (.inl (nl z)))
    unfold InW at y
    exact hq.out q (by omega) (by omega) (by omega) x2 (by omega)
  · exact hq.out q (by omega) (by omega) (by omega) (fun x => by have := (nl x).num'; omega) (by omega)
  · refine (c_row_wp hctx (w := nw i) (by rw [e0]; exact hq.own) fun e => ?_).imp (fun x s2 ⟨a1, a2, a3⟩ => ⟨a1.trans e0, a2, a3⟩) fun _ _ _ x => x
    have := congrArg BitVec.toNat e
    rw [nw_toNat (by omega)] at this
    have := hq.pos
    simp at *; omega

theorem args_of {m m' : W → W} {lpp : W} {xs : List Nat} (h : LpA C m lpp (nw xs.length) (xs.map nw)) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 136365211648) (e : ∀ q, ¬ QuW q → m' q = m q) : ArgsAt C m' lpp (xs.map nw) := by
  refine ⟨h.al, by rw [List.length_map]; omega, fun j x hj => ?_⟩
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.length_map] at hj'
  have e1 : slot4 lpp j = ad4 lpp j := by unfold slot4 ad4 nw; bv_omega
  have e2 := ad4_toNat (p := lpp) (i := j) (by omega)
  have e3 := align8_toNat (ad4 lpp j)
  have := h.al
  rw [e1, ld32_congr (by omega) (e _ fun x => ?_), h.ids.2 j (by rw [List.length_map]; exact hj'), ← hj, List.getElem?_eq_getElem (by rw [List.length_map]; exact hj')]
  rcases x with ⟨x, -⟩ | x | x | x | x
  · unfold NW at x; omega
  · have := x.num'; omega
  · omega
  · omega
  · omega

set_option maxRecDepth 8000 in
/-- **`pq_record`.** -/
theorem pq_record_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) {k c tn : Nat} (hk : k ≤ 4) (hc : c < nnm) (c00 : c ≠ 0)
    (ht : tn < nn) {lpp : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 136365211648)
    {cv : ConstantVal} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) :
    wp (Nm.l_pq_record C (nw k) (nw c) (I.N tn) lpp (nw xs.length)) (fun _ s' => QrPost hctx hA hX cmp nnm env S nn b s I fs g l c0 k cv s') X s := by
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  refine pq_tests hE h hP hk hc ht hL hxs hcv fun s1 lf hit lw st T => ?_
  obtain ⟨T1, T2, T3, T4, T5⟩ := T
  obtain ⟨Q1, Q2, Q3, Q4⟩ := q_ci hk T1 T3
  have hlen : xs.length < 2 ^ 28 := by
    have nd := nameNodup_of T2
    rw [hcv] at nd
    have := nodup_len nd hxs
    have := h.nam.bd
    omega
  have h1 := h.still st
  have G1 : GrR s B S nn I fs s1 B { S with fe := s1.mem } nn I fs := .still st
  have a1 := args_of hL p1 p2 G1.mem
  have nmc : fs.atoms.name c = cv.name := by rw [hcv]
  have run : env.find? cv.name = none → Semantics.DeclQuotRun env (qkd k) cv (env.consC ((quotPinOf lf (qkd k)).atLps cv.levelParams)) := q_run hk T1 T2 T3 T4 T5
  have hwf : ∀ {e'}, Semantics.DeclQuotRun env (qkd k) cv e' → EnvWF e' := fun r => Semantics.declRun_envWF h.ct.wf (NM.DeclFacts.quot r).run
  have hty : NR fs tn cv.type := by rw [hcv]; exact ⟨by rw [h.sz]; exact ht, rfl⟩
  have hlps : cv.levelParams = xs.map fs.atoms.name := by rw [hcv]
  rcases Q4 with ⟨rfl, Q⟩ | ⟨rfl, Q⟩ | ⟨k23, rhs, Q, qb⟩ | ⟨rfl, Q⟩ <;> rw [Q] at run
  · -- `Quot`
    refine wp_seqS (wp_ite (fun _ => wp_seqS ?_) fun q => absurd rfl q)
    refine wp_call ((h1.inst1 (kd := 4) hE hcn (by decide) ht a1 hxs' hlen p1 p2 (s1 := s1.dec) ⟨rfl, rfl⟩).imp (fun _ s2 ⟨f2, o2, _, fr, i, pl, k, n, a', hq, hc⟩ => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x)
    nrm
    refine wp_call ((hc s2.dec rfl).imp (fun w s3 ⟨m3, f3, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
    subst e3
    have iB := hq.lt
    have r0 := rowA_nat iB
    have R0 : RowWr C s2.mem s3.mem (rowA i) 128 [] := by rw [m3]; exact .start
    obtain ⟨m4, w4, R4⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 28 0 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m4) w4 ?_
    obtain ⟨m5, w5, R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 32 0 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m5) w5 ?_
    obtain ⟨m6, w6, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 64 0 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m6) w6 ?_
    obtain ⟨m7, w7, R7⟩ := R6.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 68 0 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m7) w7 (wp_pure ?_)
    have fr' : env.find? cv.name = none := by rw [← nmc]; exact fr
    have f3' : SameF s1.ffi s3.ffi := by rw [f3]; exact f2
    refine quot_fin (slot1 := slot) (ty1 := ty) G1 hP (s3 := { s3 with mem := m7 }) (Rl' := updN Rl c 0) f3' (fun q x y => (R7.out q (by unfold InW at y; omega)).trans (o2 q x y)) (run fr') ?_
    exact h1.instK (s' := { s3 with mem := m7 }) (ci := .indInfo cv {}) (r := 0) (E := { kind := 4, lps := xs.map fs.atoms.name, nlps := xs.length, ty := tn, arity := k, res := sortOf fs n }) f3' hcn c00 hq rfl R7 (by simp) rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => nomatch e)
      (by decide) ⟨fun _ => rfl, fun _ => by decide⟩ ⟨fun e => absurd (show (4 : Nat) = 5 from e) (by decide), fun _ => ⟨⟨fun _ => rfl, fun _ => by decide⟩, ⟨fun _ => rfl, fun _ => by decide⟩, (R7.rd (28, 0) (by simp)).1, (R7.rd (32, 0) (by simp)).1, (by decide : 0 + 0 < 2 ^ 32), 0, (R7.rd (64, 0) (by simp)).1, (R7.rd (68, 0) (by simp)).1, show 0 + 0 < 2 ^ 28 by decide, fun k j e => nomatch e⟩, fun e => absurd (show (4 : Nat) = 6 from e) (by decide)⟩
      ⟨fun _ off e1 e2 => by rw [nw_inj (a := off) (b := 0) (by omega) (by decide) (Option.some.inj (e1.symm.trans (R7.rd (64, 0) (by simp)).1))]; exact Nat.le_refl _, fun e => absurd rfl e, fun e => absurd (show (4 : Nat) = 6 from e) (by decide)⟩
      hlen nmc fr' Q2 (hwf (run fr')) ht hty hlps (fun _ _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e) (fun _ _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) fun e => absurd (show (4 : Nat) = 6 from e) (by decide)
  · -- `Quot.mk`
    refine wp_seqI (fun vs s' => vs = [hit, lw, nw 1, nw c, I.N tn, lpp, nw xs.length] ∧ s' = s1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s1 ⟨rfl, rfl⟩
    nrm
    refine wp_seqS (wp_seqS ?_)
    refine wp_call ((h1.inst1 (kd := 5) hE hcn (by decide) ht a1 hxs' hlen p1 p2 (s1 := s1.dec) ⟨rfl, rfl⟩).imp (fun _ s2 ⟨f2, o2, _, fr, i, pl, k, n, a', hq, hc⟩ => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x)
    nrm
    refine wp_call ((hc s2.dec rfl).imp (fun w s3 ⟨m3, f3, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
    subst e3
    have iB := hq.lt
    have r0 := rowA_nat iB
    have R0 : RowWr C s2.mem s3.mem (rowA i) 128 [] := by rw [m3]; exact .start
    obtain ⟨m4, w4, R4⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 36 2 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m4) w4 ?_
    obtain ⟨m5, w5, R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 40 1 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m5) w5 ?_
    obtain ⟨qi, qi1, qi2, qi3⟩ := hP.cell 68719483624 quotName (by simp [pinCells])
    have q27 : qi < 2 ^ 27 := Nat.lt_of_lt_of_le qi1 h.nam.bd
    have pa : PinA 68719483624 := pinCells_at _ (show ((68719483624 : W), quotName) ∈ pinCells by simp [pinCells])
    obtain ⟨pa1, pa2⟩ := pinA_out pa
    have e5 : m5 68719483624 = s.mem 68719483624 := (R5.out _ (by rw [show (68719483624 : W).toNat = 68719483624 from rfl]; omega)).trans ((o2 _ pa1 pa2).trans (congrFun st.1 _))
    refine wp_ev (a := nw qi) ((ld64_congr' e5).trans qi2) ?_
    obtain ⟨m6, w6, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 44 (nw qi) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
    refine wp_upd (m := m6) w6 (wp_pure ?_)
    have fr' : env.find? cv.name = none := by rw [← nmc]; exact fr
    have f3' : SameF s1.ffi s3.ffi := by rw [f3]; exact f2
    refine quot_fin (slot1 := slot) (ty1 := ty) G1 hP (s3 := { s3 with mem := m6 }) (Rl' := updN Rl c 0) f3' (fun q x y => (R6.out q (by unfold InW at y; omega)).trans (o2 q x y)) (run fr') ?_
    exact h1.instK (s' := { s3 with mem := m6 }) (ci := .ctorInfo cv 2 1 quotName) (r := 0) (E := { kind := 5, lps := xs.map fs.atoms.name, nlps := xs.length, ty := tn, arity := k, res := sortOf fs n, cnp := 2, cnf := 1, induct := qi }) f3' hcn c00 hq rfl R6 (by simp)
      rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => nomatch e)
      (by decide) ⟨fun _ => rfl, fun _ => by decide⟩ ⟨fun _ => ⟨(by decide : 2 < 2 ^ 32), (by decide : 1 < 2 ^ 32), q27, (R6.rd (36, 2) (by simp)).1, (R6.rd (40, 1) (by simp)).1, (R6.rd (44, nw qi) (by simp)).1⟩, fun e => absurd (show (5 : Nat) = 4 from e) (by decide), fun e => absurd (show (5 : Nat) = 6 from e) (by decide)⟩
      ⟨fun e => absurd (show (5 : Nat) = 4 from e) (by decide), fun e => absurd rfl e, fun e => absurd (show (5 : Nat) = 6 from e) (by decide)⟩
      hlen nmc fr' Q2 (hwf (run fr')) ht hty hlps (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl, qi3⟩) (fun _ _ _ _ _ e => nomatch e) (fun _ _ e => nomatch e) fun e => absurd (show (5 : Nat) = 6 from e) (by decide)
  · -- the two recursors
    have k0 : (nw k : W) ≠ 0 := by rcases k23 with rfl | rfl <;> decide
    have k1 : (nw k : W) ≠ 1 := by rcases k23 with rfl | rfl <;> decide
    have k4 : (nw k : W) < 4 := by rcases k23 with rfl | rfl <;> decide
    have k5 : (4 : W) - nw k = nw (4 - k) := by rcases k23 with rfl | rfl <;> rfl
    have k6 : (7 : W) - nw k = nw (7 - k) := by rcases k23 with rfl | rfl <;> rfl
    have k7 : 7 - k < 2 ^ 32 := by omega
    refine wp_seqI (fun vs s' => vs = [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ s' = s1) (wp_ite (fun q => absurd q k0) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s1 ⟨rfl, rfl⟩
    nrm
    refine wp_seqI (fun vs s' => vs = [hit, lw, nw k, nw c, I.N tn, lpp, nw xs.length] ∧ s' = s1) (wp_ite (fun q => absurd q k1) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s1 ⟨rfl, rfl⟩
    nrm
    refine wp_seqS (wp_ite (fun _ => ?_) fun q => absurd k4 q)
    obtain ⟨x0, xr, ex⟩ : ∃ x0 xr, xs = x0 :: xr := by
      cases xs with
      | nil => exact absurd hlps Q3
      | cons a l => exact ⟨a, l, rfl⟩
    have w0 : ld32 C s1.mem lpp = some (nw x0) := by
      have := a1.rd 0 (nw x0) (by rw [ex]; rfl)
      rwa [slot4_zero] at this
    refine wp_ev (a := nw x0) w0 ?_
    rw [Fd_quot_rule hctx, k5]
    obtain ⟨qi, qi1, qi2, qi3⟩ := hP.cell 68719483632 quotMkName (by simp [pinCells])
    refine wp_call (((h1.still (s' := s1.dec) ⟨rfl, rfl⟩).quot_rule_wp hE qi1 ((ld64_congr' (congrFun st.1 _)).trans qi2) (f := 4 - k) (u := x0) (by omega) (hxs x0 (by rw [ex]; exact List.mem_cons_self ..))).imp (fun w s2 h2 => wp_popS ?_) fun _ _ _ x => wp_throw x)
    obtain ⟨slot2, B2, S2, n2, ty2, I2, fs2, r0, bn, ls, i2, g2, rfl, r25, rc, RR, bt, l1, l2⟩ := h2
    have G2 : GrR s B S nn I fs s2 B2 S2 n2 I2 fs2 := G1.trans ⟨g2.ffi, g2.bl, g2.le, g2.nml, g2.id, g2.name, g2.ab, g2.mem⟩
    have ht2 : tn < n2 := Nat.lt_of_lt_of_le ht G2.le
    rw [← G2.id tn ht]
    refine wp_seqS ?_
    refine wp_call ((i2.inst1 (kd := 6) hE hcn (by decide) ht2 (args_of hL p1 p2 G2.mem) hxs' hlen p1 p2 (s1 := s2.dec) ⟨rfl, rfl⟩).imp (fun _ s3 ⟨f3, o3, u3, fr, i, pl, kk, n, a', hq, hc⟩ => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x)
    nrm
    refine wp_call ((hc s3.dec rfl).imp (fun w s4 ⟨m4, f4, e4⟩ => ?_) fun _ _ _ x => wp_throw x)
    subst e4
    rw [k6]
    have iB := hq.lt
    have r0' := rowA_nat iB
    have R0 : RowWr C s3.mem s4.mem (rowA i) 128 [] := by rw [m4]; exact .start
    obtain ⟨m5, w5, R5⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 48 (nw (7 - k)) (by decide) (by decide) (by rw [nw_toNat k7]; exact k7) (by simp)
    refine wp_upd (m := m5) w5 ?_
    obtain ⟨m6, w6, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 52 (nw (7 - k)) (by decide) (by decide) (by rw [nw_toNat k7]; exact k7) (by simp)
    refine wp_upd (m := m6) w6 ?_
    obtain ⟨m7, w7, R7⟩ := R6.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 72 (nw r0) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
    refine wp_upd (m := m7) w7 ?_
    obtain ⟨m8, w8, R8⟩ := R7.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 76 1 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m8) w8 (wp_pure ?_)
    have nmc2 : fs2.atoms.name c = cv.name := by rw [G2.name]; exact nmc
    have fr' : env.find? cv.name = none := by rw [← nmc2]; exact fr
    have f4' : SameF s2.ffi s4.ffi := by rw [f4]; exact f3
    have hty2 : NR fs2 tn cv.type := ⟨by rw [i2.sz]; exact ht2, (G2.ab tn ht).trans hty.2⟩
    have hlps2 : cv.levelParams = xs.map fs2.atoms.name := by rw [G2.name]; exact hlps
    have r0n : (nw r0).toNat = r0 := nw_toNat (by omega)
    have RR' : RuleRow C m8 I2 n2 (nw r0) { ctor := qi, nfields := 1, body := bn, fire := 2, lvls := ls } := Front.RuleRow.keep RR (by omega) (show (2 : Nat) ≠ 1 by decide) fun q q1 q2 => (R8.out q (by omega)).trans (u3 q q1 q2)
    have hd : cv.levelParams.headD .anonymous = fs.atoms.name x0 := by rw [hlps, ex]; rfl
    refine quot_fin (slot1 := slot2) (ty1 := ty2) G2 hP (s3 := { s4 with mem := m8 }) (Rl' := updN Rl c (nw r0)) f4' (fun q x y => (R8.out q (by unfold InW at y; omega)).trans (o3 q x y)) (run fr') ?_
    exact i2.instK (s' := { s4 with mem := m8 }) (ci := .recInfo cv (7 - k) (7 - k) false [⟨quotMkName, 1, .levels [.param (cv.levelParams.headD .anonymous)], rhs⟩]) (r := nw r0)
      (E := { kind := 6, lps := xs.map fs2.atoms.name, nlps := xs.length, ty := tn, arity := kk, res := sortOf fs2 n, mi := 7 - k, rp := 7 - k, rules := [{ ctor := qi, nfields := 1, body := bn, fire := 2, lvls := ls }] }) f4' hcn c00 hq rfl R8 (by simp)
      rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => nomatch e) (by decide) ⟨fun _ => rfl, fun _ => by decide⟩
      ⟨fun e => absurd (show (6 : Nat) = 5 from e) (by decide), fun e => absurd (show (6 : Nat) = 4 from e) (by decide), fun _ => ⟨k7, Nat.le_refl _, by rw [r0n]; exact r25, (R8.rd (48, nw (7 - k)) (by simp)).1, (R8.rd (52, nw (7 - k)) (by simp)).1,
        (R8.rd (72, nw r0) (by simp)).1, (R8.rd (76, 1) (by simp)).1, fun j re hj => by
          cases j with
          | zero => obtain rfl := Option.some.inj hj; exact ⟨by rw [show ∀ x : W, x + BitVec.ofNat 64 0 = x from fun x => BitVec.add_zero x]; exact RR', fun _ => l1⟩
          | succ j => exact nomatch hj⟩⟩
      ⟨fun e => absurd (show (6 : Nat) = 4 from e) (by decide), fun e => absurd rfl e, fun _ j re hj hf => by
          cases j with
          | zero => obtain rfl := Option.some.inj hj; exact absurd (show (2 : Nat) = 1 from hf) (by decide)
          | succ j => exact nomatch hj⟩
      hlen nmc2 fr' Q2 (hwf (run fr')) ht2 hty2 hlps2 (fun _ _ _ _ e => nomatch e)
      (fun _ _ _ _ _ e => by
        cases e
        exact ⟨rfl, rfl, rfl, ⟨by show fs2.atoms.name qi = _; rw [G2.name]; exact qi3, rfl, by rw [i2.sz]; exact RR.bodyLt, bt.trans qb.symm, rfl, l1, by show fs2.atoms.lvls ls = _; rw [l2, hd]⟩, trivial⟩)
      (fun _ _ e => nomatch e) fun _ => ⟨r0 + 1, rc, Nat.le_of_lt r25, by rw [r0n]; exact Nat.le_refl _⟩
  · -- `Quot.sound`
    refine wp_seqI (fun vs s' => vs = [hit, lw, nw 4, nw c, I.N tn, lpp, nw xs.length] ∧ s' = s1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s1 ⟨rfl, rfl⟩
    nrm
    skp
    skp
    refine wp_seqS ?_
    refine wp_call ((h1.inst1 (kd := 1) hE hcn (by decide) ht a1 hxs' hlen p1 p2 (s1 := s1.dec) ⟨rfl, rfl⟩).imp (fun _ s2 ⟨f2, o2, _, fr, i, pl, k, n, a', hq, hc⟩ => wp_pure (show wp _ _ _ _ from wp_pure ?_)) fun _ _ _ x => wp_throw x)
    have fr' : env.find? cv.name = none := by rw [← nmc]; exact fr
    refine quot_fin (slot1 := slot) (ty1 := ty) G1 hP (s3 := s2) (Rl' := updN Rl c 0) f2 o2 (run fr') ?_
    exact h1.instK (s' := s2) (ci := .axiomInfo cv) (r := 0) (E := { kind := 1, lps := xs.map fs.atoms.name, nlps := xs.length, ty := tn, arity := k, res := sortOf fs n }) f2 hcn c00 hq rfl .start (by simp) rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => nomatch e)
      (by decide) ⟨fun _ => rfl, fun _ => by decide⟩ ⟨fun e => absurd (show (1 : Nat) = 5 from e) (by decide), fun e => absurd (show (1 : Nat) = 4 from e) (by decide), fun e => absurd (show (1 : Nat) = 6 from e) (by decide)⟩
      ⟨fun e => absurd (show (1 : Nat) = 4 from e) (by decide), fun e => absurd rfl e, fun e => absurd (show (1 : Nat) = 6 from e) (by decide)⟩
      hlen nmc fr' Q2 (hwf (run fr')) ht hty hlps (fun _ _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e) (fun _ _ e => nomatch e) fun e => absurd (show (1 : Nat) = 6 from e) (by decide)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pq_tests
#print axioms ConPanqueque.Lift.Front.quot_fin
#print axioms ConPanqueque.Lift.Front.pq_record_wp
