import ConPanqueque.Lift.Checker.RecInst
import ConPanqueque.Lift.Checker.XeSort
import ConPanqueque.Lift.Checker.PkNames
import ConPanqueque.Lift.Checker.NmTry
import ConPanqueque.NM.Sh.Res

/-!
# the check of a record

What `pk_value` does before it installs the constant, at a name with or without a gate.  **`first_rec_wp`** (`pk_first`): if the core on shared terms settles the record, the tests on the record hold also;
**`rest_rec_wp`**: where it does not, con-leche's tests and the engine on values.  Both lead to the same (**`checked_wp`**).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (thmC defnC)
open NM (envWF_thm envWF_defn envWF_axiom hintRank)
open NM.Sh (Settled)
open NM.L2 (numNm fresh_num State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK kindOf Bnd NR PlainC Carry EnvLe hintReg Rec2 recStart Snap)

variable {σ : Type}

/-- The header but for the name. -/
structure HdN (env : Env) (cv : ConstantVal) : Prop where
  fresh : env.find? cv.name = none
  closed : cv.type.looseBVarsBounded 0 = true
  nofvar : cv.type.hasFvar = false
  lps : cv.type.allLevelParamsDefined cv.levelParams = true
  resolve : cv.type.constsResolve env = true

/-- It is the header of the same record at another name. -/
theorem HdN.num {env : Env} {cv : ConstantVal} (h : HdN env cv) : ∃ k, NM.HeaderG env ⟨numNm k, cv.levelParams, cv.type⟩ := by
  obtain ⟨k, hk⟩ := fresh_num env
  exact ⟨k, hk, h.closed, h.nofvar, h.lps, h.resolve, litShapeAt_of_reservedRec rfl, rfl⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The driver's clock. -/
theorem instrT_wp (hA : DomAll C) {s : St σ} (hf : RetOk s.ffi instrName) {vs : List W} {Q : SR → St σ → Prop}
    (h : ∀ s', SameF s.ffi s'.ffi → (∀ q, q ≠ 68719483448 → s'.mem q = s.mem q) → Q (.norm vs) s') :
    wp (PM.ffi C (nm [105, 110, 115, 116, 114]) 0 0 68719483448 8 (PM.pure (SR.norm vs))) Q X s := by
  have e : (68719483448 : W).toNat = 68719483448 := rfl
  have e8 : (8 : W).toNat = 8 := rfl
  refine wp_call_half (name := instrName) hf ⟨by omega, fun x x1 x2 => ?_⟩ fun m' f' q1 q2 _ => wp_pure (h _ q1 fun q hq => q2 q fun x x1 x2 e' => hq ?_)
  · have := align8_toNat x
    exact hA.reg.glob _ (by omega) (by omega) (by omega)
  · have := align8_toNat x
    rw [← e']; exact BitVec.eq_of_toNat_eq (by omega)

theorem FrS.scr (hD : DomAll C) {A : Atoms} {B : Nat} {env : Env} {m m' : W → W} (hB : B ≤ 4026531840) (hF : FrS C m A B env) (hm : ∀ q, ¬ Scr q → m' q = m q) : FrS C m' A B env := by
  have sn : ∀ {q}, Scr q → _ := fun x => Scr.num x
  refine hF.same hD hB (fun q hq => hm q fun x => ?_) (hF.dep.kinds.congr fun q h1 h2 => hm q fun x => by have := sn x; omega) (fun _ x => x) rfl rfl rfl
  have := sn x
  rcases hq with y | y | y | y | y
  · omega
  · omega
  · omega
  · omega
  · rcases y with y | y
    · have := rwOwn_num y; omega
    · have := pnOwn_num y; omega

/-- The tests do not write the reader's words. -/
theorem ChkStep.prs {m m' : W → W} (h : ChkStep m m') {q : W} (hq : Prs q) : m' q = m q := by
  rcases h q (fun x => by have := x.num; unfold Prs at hq; omega) (fun x => by
      rcases x with x | x
      · have := rwOwn_num x; unfold Prs at hq; omega
      · have := pnOwn_num x; unfold Prs at hq; omega) with e | ⟨a, b, -⟩
  · exact e
  · unfold Prs at hq; omega

/-- What the check of a record may write in the front end's memory. -/
def ChgP (q : W) : Prop := Chg q ∧ ¬ Prs q

theorem ChgP.num {q : W} (h : ChgP q) : q.toNat = 68719483224 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478160 ∨
    (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨
    (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) ∨ q.toNat = 300647743488 ∨ q.toNat = 68719483448 ∨ q.toNat = 68719483544 ∨
    (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 32 ∧ q.toNat % 16 = 8) ∨ (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) := by
  have a := h.1.num
  have b := h.2
  unfold Prs at b
  omega

/-- Where the tests have led from the state `s`. -/
structure Kst (C : Ctx) (A : Atoms) (B : Nat) (env : Env) (s s' : St σ) : Prop where
  sf : SameF s.ffi s'.ffi
  st : PStep s.mem s'.mem
  fr : FrS C s'.mem A B env
  pr : ∀ q, Prs q → s'.mem q = s.mem q

section
variable {A : Atoms} {B : Nat} {env : Env} {s s1 s2 : St σ}

theorem Kst.chk (h : Kst C A B env s s1) (h1 : SameF s1.ffi s2.ffi) (h2 : ChkStep s1.mem s2.mem) (h3 : FrS C s2.mem A B env) : Kst C A B env s s2 := by
  exact ⟨h.sf.trans h1, h.st.trans h2.p, h3, fun q hq => (h2.prs hq).trans (h.pr q hq)⟩

theorem Kst.cell (hA : DomAll C) (hB : B ≤ 4026531840) (h : Kst C A B env s s1) (h1 : SameF s1.ffi s2.ffi) {p : W} (hp : p = 68719483448 ∨ p = 68719483544)
    (h2 : ∀ q, q ≠ p → s2.mem q = s1.mem q) : Kst C A B env s s2 := by
  have e : ∀ q, ¬ Scr q → s2.mem q = s1.mem q := fun q hq => h2 q fun x => hq (by rw [x]; exact .inr (hp.imp id .inl))
  exact ⟨h.sf.trans h1, h.st.trans (.scr e), h.fr.scr hA hB e, fun q hq => (h2 q (by rintro rfl; unfold Prs at hq; revert hq; rcases hp with rfl | rfl <;> decide)).trans (h.pr q hq)⟩
end

section
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- The terms and the table after a step that only drops numbers which no node has. -/
theorem FInv.after (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {fs' : State} (hx : (cutN fs.atoms S.keep).Ext fs'.atoms) (e1 : fs'.nodes = fs.nodes)
    (e2 : fs'.ct = fs.ct) (e3 : fs'.cfg = fs.cfg) : CtOK env fs' ∧ ∀ n, n < nn → NR fs' n (absN fs.atoms fs.nodes n) := by
  have hw := h.pre.wf
  have okc : NodesOK (cutN fs.atoms S.keep) fs.nodes := nodesOK_cut hw.nodes h.lt
  constructor
  · have q := CtOK'.cut h.ct S.keep
    have hI := regState_inv hw h.inj h.lt
    have := CtOK.mono (env := env) (s := regState fs S.keep) q hI.wf (hI.wf.setAtoms hx).1
    unfold CtOK at this ⊢
    rw [e1, e2, e3]; exact this
  · intro n hn
    obtain ⟨cells, hp0, -⟩ := h.pre.far
    have hs : n < fs.nodes.size := by rw [hp0.evm.nod.sz]; exact hn
    unfold NR; rw [e1]
    exact ⟨hs, (NM.L2.absN_ext okc hx (fun _ _ q => q) n _ (Array.getElem?_eq_getElem hs)).trans (absN_cut _ _ _ _)⟩

/-- Ids whose names are all different are no more than there are ids. -/
theorem nodup_len {f : Nat → Name} {xs : List Nat} (h : Name.nodup (xs.map f) = true) {n : Nat} (hx : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  have nd : xs.Nodup := by
    clear hx
    induction xs with
    | nil => exact .nil
    | cons a l ih =>
      simp only [List.map_cons, Name.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨fun q => ?_, ih h.2⟩
      have := h.1
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this (List.mem_map_of_mem q)
  have := List.Nodup.length_le_of_subset nd (l₂ := List.range n) fun x q => List.mem_range.mpr (hx x q)
  rwa [List.length_range] at this

/-- **What the tests on a record say.** -/
structure RecOk (env : Env) (n : Name) (ps : List Name) (T V : Expr) : Prop where
  fresh : env.find? n = none
  nodup : ps.Nodup
  ty : TermOk env T ps
  vl : TermOk env V ps

theorem RecOk.hdn {n : Name} {ps : List Name} {T V : Expr} (h : RecOk env n ps T V) : HdN env ⟨n, ps, T⟩ :=
  ⟨h.fresh, Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq h.ty.1), h.ty.2.1, h.ty.2.2.1, h.ty.2.2.2⟩

/-- **Where the check of a record has led**: the driver's invariant, at a state of the model of which `P` holds. -/
def Led (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat)
    (I : IdMap) (fs : State) (P : State → State → List (Nat × Nat) → Prop) (s s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, AreaG q → ¬ ChgP q → s'.mem q = s.mem q) ∧ ∃ S' ty' b' I' fs' g' l' c',
    FInv hctx hA hX slot cmp B nnm env S' Lp Rl nn ty' b' s' I' fs' g' l' c' ∧ I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ S'.nm = S.nm ∧ (∀ n, n < nn → NR fs' n (absN fs.atoms fs.nodes n)) ∧ P fs' g' l'

section
variable {s1 s2 : St σ} {I1 : IdMap} {fs1 : State} {S1 : SPar} {P P' : State → State → List (Nat × Nat) → Prop}

theorem Led.trans (h1 : SameF s.ffi s1.ffi) (h2 : ∀ q, AreaG q → ¬ ChgP q → s1.mem q = s.mem q) (h3 : I1.N = I.N) (h4 : fs1.nodes = fs.nodes) (h5 : fs1.atoms.name = fs.atoms.name) (h6 : S1.nm = S.nm)
    (h7 : ∀ n, n < nn → NR fs1 n (absN fs.atoms fs.nodes n)) (h : Led hctx hA hX slot cmp B nnm env S1 Lp Rl nn I1 fs1 P s1 s2) (hP : ∀ x y z, P x y z → P' x y z) : Led hctx hA hX slot cmp B nnm env S Lp Rl nn I fs P' s s2 := by
  obtain ⟨a1, a2, S', ty', b', I', fs', g', l', c', b1, b2, b3, b4, b5, b6, b7⟩ := h
  exact ⟨h1.trans a1, fun q x y => (a2 q x y).trans (h2 q x y), S', ty', b', I', fs', g', l', c', b1, b2.trans h3, b3.trans h4, b4.trans h5, b5.trans h6, fun n hn => by have := b6 n hn; rw [(h7 n hn).2] at this; exact this, hP _ _ _ b7⟩

theorem FInv.nr (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) : ∀ n, n < nn → NR fs n (absN fs.atoms fs.nodes n) := fun n hn => by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  exact ⟨by rw [hp0.evm.nod.sz]; exact hn, rfl⟩

/-- After tests. -/
theorem FInv.led (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {R : Prop} (t : TstP C fs.atoms B env s R s1) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s1.mem } Lp Rl nn ty b s1 I fs g l c0 ∧ ∀ q, AreaG q → ¬ ChgP q → s1.mem q = s.mem q := by
  refine ⟨h.step t.1 t.2.1.p t.2.2.1, fun q _ q2 => ?_⟩
  by_cases hq : Prs q
  · exact t.2.1.prs hq
  · exact t.2.1.p.same fun x => q2 ⟨x, hq⟩

/-- After a part of the check. -/
theorem Aft.led {Q : State → Prop} (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (a : Aft hctx hA hX slot cmp B nnm env S Lp Rl nn I fs Q s s1) (hc : ∀ x, Q x → ∃ t, Carry env x t) :
    Led hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' g' l' => g' = fs' ∧ l' = [] ∧ Q fs') s s1 := by
  obtain ⟨a1, a14, f, fs', I', ty', b', c', ck, a8, a9, a10, a11, a12, a13⟩ := a
  exact ⟨a1, fun q x _ => a14 q x, _, ty', b', I', fs', fs', [], c', a13 (hc _ ck), a12, a9, a8.name, rfl, (h.after a8 a9 a10 a11).2, rfl, rfl, ck⟩

/-- The list of the level parameters stays. -/
theorem LpA.led {lpp n : W} {L : List W} (hL : LpA C s.mem lpp n L) (h : ∀ q, AreaG q → ¬ ChgP q → s1.mem q = s.mem q) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * L.length ≤ 138512695296) : LpA C s1.mem lpp n L := by
  refine ⟨⟨hL.ids.1, fun i hi => ?_⟩, hL.len, hL.al, hL.lo, hL.hi⟩
  have e := ad4_toNat (p := lpp) (i := i) (by have := hL.ids.1; omega)
  have := hL.al
  exact (ld32_congr (by omega) (h _ (by unfold AreaG; rw [align8_toNat]; omega) fun x => by have := x.num; rw [align8_toNat] at this; omega)).trans (hL.ids.2 i hi)

/-- The terms of the nodes. -/
theorem FInv.den1 (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) : ∀ n, n < nn → Den C s.mem fs.atoms B (I.N n) (absN fs.atoms fs.nodes n) := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  exact den_of_rep hA hp0.evm.nod h.pre.wf.nodes (fun n q => ⟨by have := h.hi n q; have := h.bN; omega, h.hi n q⟩) h.mono

theorem flags_or {v w : W} (h : (v ||| w) &&& 4 = 0) : v &&& 4 = 0 ∧ w &&& 4 = 0 := by
  have e : ∀ i, ((v &&& 4) ||| (w &&& 4)).getLsbD i = (0 : W).getLsbD i := fun i => by
    rw [← h]; simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.and_or_distrib_right]
  exact BitVec.or_eq_zero_iff.1 (BitVec.eq_of_getLsbD_eq fun i _ => e i)

theorem LpA.nms {xs : List Nat} (hxs : ∀ x ∈ xs, x < 2 ^ 27) (A : Atoms) : nms A (xs.map nw) = xs.map A.name := by
  unfold Front.nms; rw [List.map_map]
  exact List.map_congr_left fun x hx => by show A.name (nw x).toNat = _; rw [nw_toNat (by have := hxs x hx; omega)]
end

set_option maxRecDepth 8000 in
/-- **`pk_first`**: other than 0, and the record passes the tests and is settled. -/
theorem first_rec_wp (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) (hE : ∀ v s, X (nm [69, 114, 114]) v s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (ht : tn < nn) (hv : vn < nn) {lpp ek : W} {xs : List Nat}
    (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) :
    wp (Nm.l_pk_first C (nw c) (I.N tn) (I.N vn) ek lpp (nw xs.length)) (fun w s' => (w ≠ 0 → RecOk env (fs.atoms.name c) (xs.map fs.atoms.name) (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) ∧
        Settled env (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (ek = 3))) ∧
      Led hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' g' l' => Skp env g g' ∧ (w ≠ 0 → g' = fs' ∧ l' = [])) s s') X s := by
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have enm := LpA.nms hxs' fs.atoms
  have hlp : ∀ w ∈ xs.map nw, w.toNat < nnm := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    rw [nw_toNat (by have := hxs' x hx; omega)]; exact hxs x hx
  have hd := h.den1 tn ht; have he := h.den1 vn hv
  have hF := h.fr
  have idle : ∀ {s' : St σ} {R : Prop}, TstP C fs.atoms B env s R s' → (((0 : W) ≠ 0 → RecOk env (fs.atoms.name c) (xs.map fs.atoms.name) (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) ∧
        Settled env (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (ek = 3))) ∧
      Led hctx hA hX slot cmp B nnm env S Lp Rl nn I fs (fun fs' g' l' => Skp env g g' ∧ ((0 : W) ≠ 0 → g' = fs' ∧ l' = [])) s s') := fun t => by
    obtain ⟨h1, m1⟩ := h.led t
    exact ⟨fun x => absurd rfl x, t.1, m1, _, ty, b, I, fs, g, l, c0, h1, rfl, rfl, rfl, rfl, h.nr, .refl, fun x => absurd rfl x⟩
  have t0 : TstP C fs.atoms B env s True s := ⟨.refl _, .refl _, hF, trivial⟩
  obtain ⟨w0, k, k1, k2, k3, -⟩ := hF.dep.kinds c hcn
  dsimp only [Nm.l_pk_first, Nm.s_pk_first]
  refine wp_ev k1 (wp_ev k2 (wp_ite (fun q => ?_) fun _ => wp_pure (idle t0)))
  have fresh : env.find? (fs.atoms.name c) = none := by
    cases e : env.find? (fs.atoms.name c) with
    | none => rfl
    | some ci => exact absurd q (k3.2 (by rw [e]; rfl))
  refine wp_retS (wp_call ((nodup_wp (s := s.dec) hL.ids hL.len).imp (fun w s1 ⟨a1, a2, a3⟩ => ?_) fun _ _ _ x => wp_throw x))
  have h1 : TstP C fs.atoms B env s (w ≠ 0 → (xs.map fs.atoms.name).Nodup) s1 := ⟨by rw [a2]; exact .refl _, by rw [a1]; exact .refl _, by rw [a1]; exact hF, fun q => by rw [← enm]; exact nms_nodup h.nam.inj hlp (a3 q)⟩
  refine wp_ite (fun _ => wp_pure (idle h1)) fun q1 => wp_popS (wp_seqS ?_)
  refine wp_call ((loose_tst hctx hA hX (s := s1.dec) (h.drop.same h1.1) h1.2.2.1 ((Den.chk hA h1.2.1).2 hd)).imp (fun w s2 h2 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x)
  have h2' : TstP C fs.atoms B env s _ s2 := h1.trans h2 And.intro
  nrm
  refine wp_ite (fun q2 => ?_) fun _ => wp_pure (idle h2')
  refine wp_seqS (wp_call ((loose_tst hctx hA hX (s := s2.dec) (h.drop.same h2'.1) h2'.2.2.1 ((Den.chk hA h2'.2.1).2 he)).imp (fun w s3 h3 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  have h3' : TstP C fs.atoms B env s _ s3 := h2'.trans h3 And.intro
  nrm
  refine wp_ite (fun q3 => ?_) fun _ => wp_pure (idle h3')
  have hd3 := (Den.chk hA h3'.2.1).2 hd; have he3 := (Den.chk hA h3'.2.1).2 he
  obtain ⟨_, _, _, _, r, -⟩ := hd3.view
  obtain ⟨-, r13, -⟩ := row_rd (C := C) s3.mem r.hi r.al (dom_w1 hA r.lo r.hi r.al).1
  obtain ⟨_, _, _, _, r', -⟩ := he3.view
  obtain ⟨-, r13', -⟩ := row_rd (C := C) s3.mem r'.hi r'.al (dom_w1 hA r'.lo r'.hi r'.al).1
  refine wp_ev r13 (wp_ev r13' (wp_ite (fun q4 => ?_) fun _ => wp_pure (idle h3')))
  have g3 := (h3'.2.2.1.fv _ _ hd3 _ r13).1 (flags_or q4).1
  have g4 := (h3'.2.2.1.fv _ _ he3 _ r13').1 (flags_or q4).2
  refine wp_seqS (wp_call ((within_tst (s := s3.dec) h3'.2.2.1 hd3 (hL.chk h3'.2.1).ids hL.len).imp (fun w s4 h4 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  have h4' : TstP C fs.atoms B env s _ s4 := h3'.trans h4 And.intro
  nrm
  refine wp_ite (fun _ => wp_pure (idle h4')) fun q5 => ?_
  refine wp_seqS (wp_call ((within_tst (s := s4.dec) h4'.2.2.1 ((Den.chk hA h4'.2.1).2 he) (hL.chk h4'.2.1).ids hL.len).imp (fun w s5 h5 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  have h5' : TstP C fs.atoms B env s _ s5 := h4'.trans h5 And.intro
  nrm
  refine wp_ite (fun _ => wp_pure (idle h5')) fun q6 => ?_
  obtain ⟨H, m5⟩ := h.led h5'
  unfold Fd
  rw [Nm.F_nm_first hctx]
  refine wp_call ((first_wp (s := s5.dec) { H with pre := H.pre.dec } hz hE ht hv g3 g4 (kd := ek)).imp (fun w s6 a => wp_pure ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨hw, a⟩ := a
  have L := Aft.led (s := s5.dec) { H with pre := H.pre.dec } a fun x y => y.car h.car
  refine ⟨fun x => ?_, L.trans (s1 := s5.dec) h5'.1 m5 rfl rfl rfl rfl h.nr fun x y z u => ⟨by rw [u.1]; exact u.2.2, fun _ => ⟨u.1, u.2.1⟩⟩⟩
  have S0 := hw x
  obtain ⟨e1, e2⟩ := S0.res h.ct.wf g3 g4
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := h5'.2.2.2
  exact ⟨⟨fresh, f1 q1, ⟨f2 q2, g3, by rw [← enm]; exact f4 q5, e1⟩, ⟨f3 q3, g4, by rw [← enm]; exact f5 q6, e2⟩⟩, S0⟩

set_option maxRecDepth 8000 in
/-- **The tests and the engine on values.** -/
theorem rest_rec_wp (hcmp : cmp.OK) (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) (hE : ∀ v s, X (nm [69, 114, 114]) v s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (ht : tn < nn) (hv : vn < nn) {al lpp ek kd rk fl w : W} {xs : List Nat}
    (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296) {Q : SR → St σ → Prop}
    (hQ : ∀ (w' : W) s', RecOk env (fs.atoms.name c) (xs.map fs.atoms.name) (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) → Led hctx hA hX slot cmp B nnm env S Lp Rl nn I fs
      (fun fs' g' l' => g' = fs' ∧ l' = [] ∧ Chk0 slot cmp env g fs' tn vn (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (ek = 3))) s s' → Q (.norm [w, ek, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl]) s') :
    wp (((Fd C Nm.prog (nm [112, 107, 95, 99, 111, 110, 115, 116, 95, 115, 121, 110]) [nw c, I.N tn, lpp, nw xs.length]).call (fun _ => PM.pure (SR.norm [w, ek, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl])) PM.throw).seqS fun x =>
      (Fd C Nm.prog (nm [112, 107, 95, 116, 101, 114, 109, 95, 115, 121, 110]) [x.getD 6 0, x.getD 8 0, x.getD 9 0]).call (fun w => PM.popS List.tail
        ((if w = 0 then PM.pure (SR.norm (w :: x))
          else (Fd C Nm.prog (nm [120, 101, 95, 115, 111, 114, 116, 95, 111, 102]) [x.getD 5 0]).call (fun w_1 => PM.popS List.tail
            ((if x.getD 7 0 = 3 then (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [w_1, 0]).call (fun w_2 => if w_2 = 0 then PM.throw (nm [69, 114, 114]) 13 else PM.pure (SR.norm (w_1 :: w :: x))) PM.throw
              else PM.pure (SR.norm (w_1 :: w :: x))).seqS fun x => PM.throw (nm [69, 114, 114]) (x.getD 1 0))) PM.throw).seqS fun x =>
          (Fd C Nm.prog (nm [110, 109, 95, 99, 104, 101, 99, 107, 48]) [12, x.getD 6 0, x.getD 7 0, x.getD 2 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw)) PM.throw) Q X s := by
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have ec : (nw c).toNat = c := nw_toNat (by omega)
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have enm := LpA.nms hxs' fs.atoms
  have hlp : ∀ w ∈ xs.map nw, w.toNat < nnm := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    rw [nw_toNat (by have := hxs' x hx; omega)]; exact hxs x hx
  have hK := h.litK
  have hd := h.den1 tn ht; have he := h.den1 vn hv
  unfold Fd
  rw [Nm.F_pk_const_syn hctx]
  refine wp_seqS (wp_call ((const_syn_wp hctx hA hK hE (s := s.dec) (Lp := xs.map nw) (nn := nnm) (c := nw c) h.drop h.fr hd hL h.nam (by rw [ec]; exact hc) hlp).imp (fun _ s1 h1 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  have h1 : TstP C fs.atoms B env s _ s1 := h1
  nrm
  rw [Nm.F_pk_term_syn hctx]
  refine wp_call ((term_syn_wp hctx hA hK hX (s := s1.dec) (Lp := xs.map nw) (h.drop.same h1.1) h1.2.2.1 ((Den.chk hA h1.2.1).2 he) (hL.chk h1.2.1)).imp (fun w' s2 h2 => ?_) fun _ _ _ x => wp_throw x)
  have h2' : TstP C fs.atoms B env s _ s2 := h1.trans h2 And.intro
  obtain ⟨H, m2⟩ := h.led h2'
  have g1 := h2'.2.2.2.1
  rw [ec] at g1
  refine wp_popS (wp_seqI (fun vs s' => vs = [w', w, ek, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s2 ∧ w' = 0) (wp_ite (fun q0 => wp_pure ⟨rfl, rfl, q0⟩) fun _ => ?_) ?_)
  · -- the value is bad
    refine wp_call ((sort_zero_wp hcmp (hE 1) hX (s := s2.dec) { H with pre := H.pre.dec } ht g1.2.2.2.1).imp (fun w1 s' q => ?_) fun _ _ _ x => wp_throw x)
    exact wp_popS (wp_seqI (fun _ _ => True) (wp_ite (fun _ => wp_call (q.imp (fun _ _ _ => wp_ite (fun _ => wp_throw (hE _ _)) fun _ => wp_pure trivial) fun _ _ _ x => wp_throw x)) fun _ => wp_pure trivial) fun _ _ _ => wp_throw (hE _ _))
  rintro vs s2 ⟨rfl, rfl, w0⟩
  nrm
  have R : RecOk env (fs.atoms.name c) (xs.map fs.atoms.name) (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) := by
    have e1 := g1.2; have e2 := h2'.2.2.2.2 w0
    rw [enm] at e1 e2
    exact ⟨g1.1, e1.1, e1.2, e2⟩
  obtain ⟨k0, hg0⟩ := R.hdn.num
  have gv : NM.ValueGuards env ⟨numNm k0, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩ (absN fs.atoms fs.nodes vn) := ⟨Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq R.vl.1), R.vl.2.1, R.vl.2.2.1, R.vl.2.2.2⟩
  rw [Nm.F_nm_check0 hctx]
  refine wp_call ((check0_wp (s := s2.dec) (c0 := 12) (kd := ek) { H with pre := H.pre.dec } hcmp hz hE ht hv).imp (fun _ s3 a => wp_pure ?_) fun _ _ _ x => wp_throw x)
  have L := Aft.led (s := s2.dec) { H with pre := H.pre.dec } a fun x y => Chk0.car (cv := ⟨numNm k0, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) y hcmp hg0 gv h.car
  exact hQ 0 _ R (L.trans (s1 := s2.dec) h2'.1 m2 rfl rfl rfl rfl h.nr fun x y z u => u)

set_option maxRecDepth 8000 in
/-- **The check of a record**, whoever does it. -/
theorem checked_wp (hcmp : cmp.OK) (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) (hE : ∀ v s, X (nm [69, 114, 114]) v s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (ht : tn < nn) (hv : vn < nn) {al lpp ek kd rk fl : W} {xs : List Nat}
    (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296) {Q : SR → St σ → Prop} {K : List W → PM σ SR}
    (hQ : ∀ (w : W) s', RecOk env (fs.atoms.name c) (xs.map fs.atoms.name) (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) → Led hctx hA hX slot cmp B nnm env S Lp Rl nn I fs
      (fun fs' g' l' => g' = fs' ∧ l' = [] ∧ Chk slot cmp env g fs' tn vn (absN fs.atoms fs.nodes tn) (absN fs.atoms fs.nodes vn) (decide (ek = 3))) s s' → wp (K [w, ek, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl]) (popQ List.tail Q) X s') :
    wp ((Fd C Nm.prog (nm [112, 107, 95, 102, 105, 114, 115, 116]) [nw c, I.N tn, I.N vn, ek, lpp, nw xs.length]).call (fun w => PM.popS List.tail
      ((if w = 0 then ((Fd C Nm.prog (nm [112, 107, 95, 99, 111, 110, 115, 116, 95, 115, 121, 110]) [nw c, I.N tn, lpp, nw xs.length]).call (fun _ => PM.pure (SR.norm [w, ek, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl])) PM.throw).seqS fun x =>
          (Fd C Nm.prog (nm [112, 107, 95, 116, 101, 114, 109, 95, 115, 121, 110]) [x.getD 6 0, x.getD 8 0, x.getD 9 0]).call (fun w => PM.popS List.tail
            ((if w = 0 then PM.pure (SR.norm (w :: x))
              else (Fd C Nm.prog (nm [120, 101, 95, 115, 111, 114, 116, 95, 111, 102]) [x.getD 5 0]).call (fun w_1 => PM.popS List.tail
                ((if x.getD 7 0 = 3 then (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [w_1, 0]).call (fun w_2 => if w_2 = 0 then PM.throw (nm [69, 114, 114]) 13 else PM.pure (SR.norm (w_1 :: w :: x))) PM.throw
                  else PM.pure (SR.norm (w_1 :: w :: x))).seqS fun x => PM.throw (nm [69, 114, 114]) (x.getD 1 0))) PM.throw).seqS fun x =>
              (Fd C Nm.prog (nm [110, 109, 95, 99, 104, 101, 99, 107, 48]) [12, x.getD 6 0, x.getD 7 0, x.getD 2 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw)) PM.throw
        else PM.pure (SR.norm [w, ek, ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl])).seqS K)) PM.throw) Q X s := by
  refine wp_call ((show wp (Fd C Nm.prog (nm [112, 107, 95, 102, 105, 114, 115, 116]) [nw c, I.N tn, I.N vn, ek, lpp, nw xs.length]) _ X s.dec by
    unfold Fd; rw [Nm.F_pk_first hctx]; exact first_rec_wp (s := s.dec) hz hE { h with pre := h.pre.dec } hc ht hv hL hxs).imp (fun w s1 a => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨a1, L⟩ := a
  have L0 := L
  obtain ⟨b1, b2, S', ty', b', I', fs', g', l', c', H, b3, b4, b5, b6, b7, b8, b9⟩ := L
  refine wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_))
  · have R := rest_rec_wp (al := al) (ek := ek) (kd := kd) (rk := rk) (fl := fl) (w := w) (Q := fun r s' => seqQ K (popQ List.tail Q) X r s') hcmp hz hE H hc ht hv (hL.led b2 p1 (by rw [List.length_map]; exact p2)) hxs p1 p2 (fun w' s' r1 r2 => by
      rw [b5, (b7 tn ht).2, (b7 vn hv).2] at r1
      rw [(b7 tn ht).2, (b7 vn hv).2] at r2
      rw [b3]
      exact hQ w s' r1 (r2.trans b1 b2 b3 b4 b5 b6 b7 fun x y z u => ⟨u.1, u.2.1, .inl ⟨g', b8, u.2.2⟩⟩))
    rw [b3] at R
    exact R
  · obtain ⟨r1, r2⟩ := a1 q
    obtain ⟨e1, e2⟩ := b9 q
    exact hQ w s1 r1 ⟨b1, b2, S', ty', b', I', fs', g', l', c', H, b3, b4, b5, b6, b7, e1, e2, .inr ⟨by rw [← e1]; exact b8, r2⟩⟩
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.checked_wp
