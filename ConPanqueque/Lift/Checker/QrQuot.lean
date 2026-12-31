import ConPanqueque.Lift.Checker.QrRec
import ConPanqueque.Lift.Checker.Rk3Rec

/-!
# the third phase, the records of the quotient

**`rec3_quot`**, **`rec3_sound`**: the second reading of a constant of the quotient, and of `Quot.sound`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend
open NM.L2 (State Bnd Rec2 Ty2 Run2 Snap absN LvlCmp)

variable {σ : Type}

theorem Fd_pq_record {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [112, 113, 95, 114, 101, 99, 111, 114, 100]) [a, b, c, d, e] = Nm.l_pq_record C a b c d e := by
  unfold Fd; rw [Nm.F_pq_record h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- **`pk_axiom`** at a constant of the quotient. -/
theorem pk_axiom_quot (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) {k c tn : Nat} (hk : k ≤ 4) (hc : c < nnm) (c00 : c ≠ 0)
    (ht : tn < nn) {lpp : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 136365211648)
    {cv : ConstantVal} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (h4 : k = 4 → cv.name = quotSoundName) :
    wp (Nm.l_pk_axiom C (nw c) (I.N tn) lpp (nw xs.length) (nw k)) (fun _ s' => QrPost hctx hA hX cmp nnm env S nn b s I fs g l c0 k cv s') X s := by
  have main := pq_record_wp (s := s.dec) (k := k) (tn := tn) (c := c) hE (h.still (s' := s.dec) ⟨rfl, rfl⟩) hP hk hc c00 ht hL hxs p1 p2 hcv
  have main : wp (Nm.l_pq_record C (nw k) (nw c) (I.N tn) lpp (nw xs.length)) (fun _ s' => QrPost hctx hA hX cmp nnm env S nn b s I fs g l c0 k cv s') X s.dec := main
  dsimp only [Nm.l_pk_axiom, Nm.s_pk_axiom]
  refine wp_retS ?_
  by_cases k4 : k = 4
  · subst k4
    refine wp_seqI (fun vs s' => vs = [nw c, I.N tn, lpp, nw xs.length, 4] ∧ s' = s) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s ⟨rfl, rfl⟩
    nrm
    obtain ⟨iq, iq1, iq2, iq3⟩ := hP.cell 300647710768 quotSoundName (by simp [pinCells])
    refine wp_ev iq2 (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd ?_ q))
    · rw [Fd_pq_record hctx]
      exact wp_seqS (wp_call (main.imp (fun _ s1 h1 => wp_pure (show wp _ _ _ _ from wp_pure h1)) fun _ _ _ x => wp_throw x))
    · have e : fs.atoms.name c = quotSoundName := by rw [← h4 rfl, hcv]
      rw [h.inj.name _ _ (e.trans iq3.symm)]
  · have : k < 4 := by omega
    refine wp_seqS (wp_ite (fun _ => ?_) fun q => absurd (by rw [BitVec.lt_def, nw_toNat (by omega)]; exact this) q)
    rw [Fd_pq_record hctx]
    exact wp_seqS (wp_call (main.imp (fun _ s1 h1 => wp_pure (show wp _ _ _ _ from wp_pure h1)) fun _ _ _ x => wp_throw x))
end

theorem kp3_q {q : W} (h : Kp3 q) : ¬ QuW q ∧ ¬ InW q := by
  unfold Kp3 at h
  constructor
  · rintro (⟨x, y⟩ | x | x | x | x)
    · unfold NW at x; unfold NoNd at y; omega
    · have := x.num'; omega
    · omega
    · omega
    · omega
  · unfold InW; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration}
  {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Tr : Env → State → State → Expr → List Snap → Prop} {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {pins : List NatOpPinSet}

/-- **The checker of a quotient record**, after the reading. -/
theorem quot3 (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) {cv : CVRec} (hd : cvD d = some cv) (he : dcEs d = [cv.type]) {q : Nat} (hq : q ≤ 4) {c0 tyw : W} {vs : List W} {s1 : St σ}
    (hlen : cv.levelParams.length < 16777216) (dn : DcN C s.dec cv c0 vs) (xp : XpB s.mem k (k + (dcEs d).length) cv.type tyw) (ar : ArgsAt C s1.mem 133143986176 vs) (f1 : s1.ffi = s.ffi) (o1 : ∀ q, ¬ (RcS q ∨ D3 q) → s1.mem q = s.mem q)
    (hD : ∀ c, cvOfF st.name st.level st.expr cv = .ok c → (∀ env', Semantics.DeclQuotRun env (qkd q) c env' → NM.DeclFacts env D env') ∧ NM.L2.Grd env D ∧ (q = 4 → c.name = quotSoundName)) :
    wp (Nm.l_pk_axiom C c0 tyw 133143986176 (nw cv.levelParams.length) (nw q)) (fun _ s' => ∃ env' g', Stp Rr Qr Tr pins env g D env' g' ∧ Iv3 R env' g' s' ∧ SameF s.ffi s'.ffi ∧ ∀ q, Kp3 q → s'.mem q = s.mem q) X s1 := by
  have nm := hw.nms cv hd
  obtain ⟨c, c1, rfl, c3⟩ := (nm _ (List.mem_cons_self ..)).2 _ dn.nm
  obtain ⟨xs, rfl, x2, x3⟩ := tabl_ids dn.ps fun u hu w e _ => (nm u (List.mem_cons_of_mem _ hu)).2 w e
  obtain ⟨tn, t1, rfl, t3⟩ := hw.node h.n32 (by rw [he]; exact List.mem_cons_self ..) xp
  have h1 : Iv3 R env g s1 := h.scr (by rw [f1]; exact .refl _) fun q hq => o1 q fun x => hq (x.elim .inl fun x => .inr (.inl x))
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b1, I, fs, l0, c0, i1, i2, i3, i4, i5, io, ix, i6⟩ := h1
  have ln : cv.levelParams.length = xs.length := by have := dn.ps.len; rw [List.length_map] at this; exact this.symm
  have ab : absN fs.atoms fs.nodes tn = R.ab tn := i4 tn t1
  have e0 : cvOfF st.name st.level st.expr cv = .ok ⟨R.f c, xs.map R.f, R.ab tn⟩ := by unfold cvOfF; rw [c3, t3, x3]; rfl
  obtain ⟨d1, dg, d2⟩ := hD _ e0
  rw [ln, ← i2 tn t1]
  refine (pk_axiom_quot (hctx := R.hctx) (hA := R.hA) (hX := R.hE 11) R.hE i6 i5 hq c1 (fun q => dn.ne (by rw [q]; rfl)) (Nat.lt_of_lt_of_le t1 i1) (lpa_scr2 ar (by omega)) x2 (by decide) (by rw [show (133143986176 : W).toNat = 133143986176 from rfl]; omega)
    (cv := ⟨R.f c, xs.map R.f, R.ab tn⟩) (by rw [i3, ab]) d2).imp (fun _ s' h' => ?_) fun _ _ _ x => x
  obtain ⟨f', k', env', run, slot', B', S', Lp', Rl', nn', ty', I', fs', j1, j2, j3, j4, j5, j6⟩ := h'
  refine ⟨env', g, ⟨_, .facts (d1 env' run) dg⟩, ⟨slot', B', Rl', nn', S', Lp', ty', b1, I', fs', l0, c0, Nat.le_trans i1 j1, fun n hn => (j2 n (Nat.lt_of_lt_of_le hn i1)).trans (i2 n hn), j3.trans i3,
    fun n hn => (j4 n (Nat.lt_of_lt_of_le hn i1)).trans (i4 n hn), j5, ?_, ?_, j6⟩, by rw [← f1]; exact f', fun q hq => ?_⟩
  · obtain ⟨-, -, -, q4, rfl⟩ := run
    have q5 : env.find? (quotAt (qkd q) ⟨R.f c, xs.map R.f, R.ab tn⟩).name = none := by simpa using q4
    refine io.keep R.hA (io.of.cons i6.ct.wf q5 ?_ ?_) (fun q hq => k' q ?_ ?_)
    rotate_left 2
    · rintro (⟨x, y⟩ | x | x | x | x)
      · unfold NW at x; omega
      · have := x.num'; omega
      · omega
      · omega
      · omega
    · unfold InW; omega
    all_goals (rw [quotAt_name]; generalize qkd q = u; cases u <;> decide)
  · obtain ⟨-, -, -, q4, rfl⟩ := run
    have q5 : env.find? (quotAt (qkd q) ⟨R.f c, xs.map R.f, R.ab tn⟩).name = none := by simpa using q4
    refine (ix.cons q5 fun cv caps e => ?_).keep R.hA fun q hq => k' q ?_ ?_
    · revert e; unfold quotAt; generalize quotLifted _ _ = v; generalize qkd q = u
      cases v <;> cases u <;> intro e <;> first | (cases e; done) | (cases e; exact ⟨rfl, fun v q => nomatch (show Name.str .anonymous "Quot" = .num .anonymous v from q)⟩)
    · unfold ExW at hq
      rintro (⟨x, y⟩ | x | x | x | x)
      · unfold NW at x; omega
      · have := x.num'; omega
      · omega
      · omega
      · omega
    · unfold ExW at hq; unfold InW; omega
  obtain ⟨u1, u2⟩ := kp3_q hq
  refine (k' q u1 u2).trans (o1 q ?_)
  rintro (x | x)
  · have := x.num; unfold Kp3 at hq; omega
  · unfold Kp3 at hq; unfold D3 at x; omega

theorem bindM {α β : Type} {m : Except String α} {f : α → Except String β} {b : β} (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error x => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-- Only an axiom's record gives an axiom. -/
theorem declOf_only {c : ConstantVal} (h : declOf st.lk d = .ok (.inl (.axiomDecl c))) : ∃ cv, d = .ax cv false := by
  have h : declOfF st.name st.level st.expr d = .ok (.inl (.axiomDecl c)) := h
  unfold declOfF at h
  cases d with
  | ax cv u =>
    cases u with
    | false => exact ⟨cv, rfl⟩
    | true => obtain ⟨_, _, h⟩ := bindM h; exact nomatch Except.ok.inj h
  | defn cv v hh y =>
    dsimp only at h
    obtain ⟨_, _, h⟩ := bindM h
    split at h
    · obtain ⟨_, _, h⟩ := bindM h; exact nomatch Except.ok.inj h
    · exact nomatch Except.ok.inj h
  | thm cv v => obtain ⟨_, _, h⟩ := bindM h; obtain ⟨_, _, h⟩ := bindM h; exact nomatch Except.ok.inj h
  | opaq cv v u =>
    dsimp only at h
    obtain ⟨_, _, h⟩ := bindM h
    split at h
    · exact nomatch Except.ok.inj h
    · obtain ⟨_, _, h⟩ := bindM h; exact nomatch Except.ok.inj h
  | quot cv y =>
    dsimp only at h
    obtain ⟨_, _, h⟩ := bindM h
    split at h <;> first | exact nomatch Except.ok.inj h | exact nomatch h
  | ind tys cts rcs =>
    dsimp only at h
    obtain ⟨a, _, h⟩ := bindM h
    split at h
    · exact nomatch Except.ok.inj h
    · obtain ⟨b, hb, h⟩ := bindM h
      have h := Sum.inl.inj (Except.ok.inj h)
      subst h
      unfold indBlockOfF at hb
      repeat (obtain ⟨_, _, hb⟩ := bindM hb)
      exact nomatch Except.ok.inj hb

/-- **The second reading of a quotient record, and of `Quot.sound`.** -/
theorem rec3_quot (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) {kd : W} (hd : (∃ c, D = .axiomDecl c ∧ c.name = quotSoundName) ∨ ∃ cv y, d = .quot cv y) :
    wp (Nm.l_fe_rread C (nw a) kd) (fun _ s' => ∃ env' g', Stp Rr Qr Tr pins env g D env' g' ∧ Iv3 R env' g' s' ∧ SameF s.ffi s'.ffi ∧ ∀ q, Kp3 q → s'.mem q = s.mem q) X s := by
  have hd : (∃ c cv, D = .axiomDecl c ∧ c.name = quotSoundName ∧ d = .ax cv false) ∨ ∃ cv y, d = .quot cv y := hd.imp (fun ⟨c, e, n⟩ => by
    subst e; obtain ⟨cv, e⟩ := declOf_only hw.dc; exact ⟨c, cv, rfl, n, e⟩) id
  have ni : ∀ tys cts rcs, d ≠ .ind tys cts rcs := fun tys cts rcs e => by
    rcases hd with ⟨_, _, _, _, x⟩ | ⟨_, _, x⟩ <;> rw [e] at x <;> exact nomatch x
  refine rread3_wp R.hctx (hw.rcC R.hE) R.hE h0 hw.ln (fun _ => Rw3.no_ind (s := s.dec) hw h0 ni) (fun cv v s' e _ _ => ?_) (fun cv v hh y r f s' e _ _ _ => ?_) (fun cv v u s' e _ _ => ?_) (fun cv c0 ws tyw s1 e hlen dn xp ar f1 o1 => ?_) fun cv y u c0 ws tyw s1 e hk hlen dn xp ar f1 o1 => ?_
  · rcases hd with ⟨_, _, _, _, x⟩ | ⟨_, _, x⟩ <;> rw [e] at x <;> exact nomatch x
  · rcases hd with ⟨_, _, _, _, x⟩ | ⟨_, _, x⟩ <;> rw [e] at x <;> exact nomatch x
  · rcases hd with ⟨_, _, _, _, x⟩ | ⟨_, _, x⟩ <;> rw [e] at x <;> exact nomatch x
  · subst e
    refine quot3 h hw rfl rfl (q := 4) (by decide) hlen dn xp ar f1 o1 fun c hc => ?_
    have e := declOf_ax hw.dc hc
    rcases hd with ⟨c', _, e', hn, _⟩ | ⟨_, _, x⟩
    · obtain rfl : c = c' := by rw [e] at e'; exact Declaration.axiomDecl.inj e'
      rw [e]; exact ⟨fun _ q => .quotSound hn q, by intro _ _ x; rcases x with x | ⟨_, x⟩ | x <;> exact (nomatch x), fun _ => hn⟩
    · exact nomatch x
  · subst e
    have dq : ∀ {k' c}, ((y = "type" ∧ k' = QuotKind.type) ∨ (y = "ctor" ∧ k' = .ctor) ∨ (y = "lift" ∧ k' = .lift) ∨ (y = "ind" ∧ k' = .ind)) → cvOfF st.name st.level st.expr cv = .ok c → D = .quotDecl k' c := fun {k' c} hy hc => by
      have h1 : declOfF st.name st.level st.expr (.quot cv y) = .ok (.inl D) := hw.dc
      have : declOfF st.name st.level st.expr (.quot cv y) = .ok (.inl (.quotDecl k' c)) := by
        unfold declOfF; (try dsimp only); rw [hc]
        rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [h1] at this
      exact Sum.inl.inj (Except.ok.inj this)
    obtain ⟨q, q4, rfl, qy⟩ : ∃ q : Nat, q < 4 ∧ u = nw q ∧ ((y = "type" ∧ qkd q = QuotKind.type) ∨ (y = "ctor" ∧ qkd q = .ctor) ∨ (y = "lift" ∧ qkd q = .lift) ∨ (y = "ind" ∧ qkd q = .ind)) := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, by decide, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, by decide, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨2, by decide, rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨3, by decide, rfl, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
    refine quot3 h hw rfl rfl (q := q) (by omega) hlen dn xp ar f1 o1 fun c hc => ?_
    rw [dq qy hc]
    exact ⟨fun _ q => .quot q, by intro _ _ x; rcases x with x | ⟨_, x⟩ | x <;> exact (nomatch x), fun e => absurd e (by omega)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_axiom_quot
#print axioms ConPanqueque.Lift.Front.rec3_quot
