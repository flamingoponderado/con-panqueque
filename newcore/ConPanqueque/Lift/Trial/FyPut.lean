import ConPanqueque.Lift.Trial.FySubj

/-!
# Trial: a type is stored

**`tyf_put_wp`**: the end of `infer` at the full grade: the type goes to the frame's cell or to the memo table, and a type stored meanwhile stays.
**`vtyf_put_wp`**, **`vtyf_clos_wp`**: the end of `infer_val_full_x`, at a value and at a closure row.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR cellA)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State VOK VRec T2 Pend2 TKey Tabs setT nodeRow SigOK)

variable {σ : Type}

/-- The trimmed frame is unique. -/
theorem TrimAt.uniq {fs : State} (hwf : fs.WF) {n f0 f f' : Nat} (h : TrimAt fs n f0 f) (h' : TrimAt fs n f0 f') : f = f' := by
  have q := (h.frFor hwf).symm.trans (h'.frFor hwf)
  exact (Prod.mk.inj (Except.ok.inj q)).1

/-- The pending entries when the type of `k` is about to be stored. -/
def PendE (fs : State) (k : TKey) (p : T2 × Pend2) (e : List Ent) : Prop :=
  (NM.assoc k fs.c.t.tyf = none ∧ (e = [(k, p)] ∨ (e = [] ∧ p.2 = none))) ∨ ((∃ q, NM.assoc k fs.c.t.tyf = some q) ∧ e = [])

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {e : List Ent} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- A type's word is a word of 32 bits, not 0. -/
theorem EPre.tyw32 {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {t : T2} (ht : TyR I fs t) : (tyW I t).toNat < 2 ^ 32 ∧ tyW I t ≠ 0 := by
  cases t with
  | val v => exact ⟨h.vlt ht, h.V_ne ht⟩
  | lamTy n f => exact ⟨h.tlt ht.1, ht.1⟩

/-- The origins once the type is stored. -/
theorem EPre.orgPut (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {k : TKey} {p : T2 × Pend2} (hent : EntOK I fs (k, p)) (hk : NM.assoc k fs.c.t.tyf = none)
    (he : e = [(k, p)] ∨ (e = [] ∧ p.2 = none)) {m' : W → W} (hm : ∀ q, FyOwn q → m' q = s.mem q) : OrgRep C m' I ((k, p) :: fs.c.t.tyf) := by
  have hR := hT.get h.tab
  have ho := hR.org.keep hD hR.kok (IdExt.refl _ _) hm
  rcases he with rfl | ⟨rfl, h2⟩
  · exact ho
  · obtain ⟨t, p2⟩ := p
    obtain rfl : p2 = none := h2
    exact OrgRep.none ho (EPre.fk_inj hT h) hR.kok hent.key hk

/-- The model enters an entry that is there again. -/
theorem EPre.fydup (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T []) nn ty b s I fs) {k : TKey} {q : T2 × Pend2} (hk : NM.assoc k fs.c.t.tyf = some q)
    {s' : St σ} (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) : EStep (lvlSvc hctx hD hX slot S) (T []) nn ty b s.mem s.ffi I fs ty s' I (setT (addTf k q) fs) := by
  obtain ⟨cells, hp, hF⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  refine h.fyw hV hT ((k, q) :: fs.c.t.tyf) hp hF (by rw [e2]; exact SameF.refl _) hM (by rw [e1]; exact hM) (fun a _ _ => by rw [e1]) ⟨rfl, rfl⟩ rfl (fun _ _ _ => rfl) ?_
  rw [e1]; exact (hT.get h.tab).dup hk

/-- **The end of `infer`**: `x` are the locals. -/
theorem tyf_put_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {n f : Nat} {p : T2 × Pend2}
    (hent : EntOK I fs (.node n f, p)) (he : PendE fs (.node n f) p e) {x : List W} (x0 : x.getD 0 0 = tyW I p.1) (x1 : x.getD 1 0 = pair (I.F f) (I.N n)) (x2 : x.getD 2 0 = I.F f) (x5 : x.getD 5 0 = I.N n)
    {Q : SR → St σ → Prop}
    (h1 : ∀ s' ty', NM.assoc (.node n f) fs.c.t.tyf = none → EStep (lvlSvc hctx hD hX slot S) (T []) nn ty b s.mem s.ffi I fs ty' s' I (setT (addTf (.node n f) p) fs) → Q (.norm x) s')
    (h2 : ∀ s' ty' q, NM.assoc (.node n f) fs.c.t.tyf = some q → EStep (lvlSvc hctx hD hX slot S) (T []) nn ty b s.mem s.ffi I fs ty' s' I (setT (addTf (.node n f) q) fs) → Q (.retv (tyW I q.1)) s') :
    wp ((Nm.l_tyt_get C (x.getD 1 0)).call (fun w =>
        if w = 0 then
          PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 <<< (3 : Nat) + 24)) fun v =>
            PM.popS (fun vs => vs.tail.tail.tail)
              ((if v = 0 then PM.upd (fun x_1 => st32 C x_1 (x.getD 2 0 <<< (3 : Nat) + 24) (x.getD 5 0)) (PM.pure (SR.norm (x.getD 5 0 :: x.getD 2 0 <<< (3 : Nat) :: w :: x)))
                else PM.pure (SR.norm (v :: x.getD 2 0 <<< (3 : Nat) :: w :: x))).seqS
                fun x => if x.getD 0 0 = x.getD 8 0 then PM.upd (fun x_1 => st32 C x_1 (x.getD 1 0 + 32) (x.getD 3 0)) (PM.pure (SR.norm x))
                  else (Nm.l_memo_put C (x.getD 4 0) 12 (x.getD 3 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw)
        else PM.pure (SR.retv w)) PM.throw) Q X s := by
  have hR := hT.get h.tab
  have hn := hent.key.1
  have hf := hent.key.2
  obtain ⟨htl, -⟩ := h.tyw32 hent.ty
  rw [x1]
  refine wp_call ((tyt_get_ty (s := s.dec) h.dec hn hf).imp ?_ fun _ _ _ q => wp_throw q)
  rintro w s1 ⟨e1, e2, rfl⟩
  have e1 : s1.mem = s.mem := e1
  have e2 : s1.ffi = s.ffi := e2
  rw [hR.node n f hn hf]
  cases ha : NM.assoc (TKey.node n f) fs.c.t.tyf with
  | some q =>
    obtain rfl : e = [] := by rcases he with ⟨c, -⟩ | ⟨-, c⟩; · rw [ha] at c; cases c
                              · exact c
    exact wp_ite (fun c => absurd c (h.tyw32 (hR.kok _ (NM.assoc_mem ha)).ty).2) fun _ => wp_pure (h2 s1 ty q ha (h.fydup hV hT ha e1 e2))
  | none =>
  have he' : e = [(.node n f, p)] ∨ (e = [] ∧ p.2 = none) := by
    rcases he with ⟨-, c⟩ | ⟨⟨q, c⟩, -⟩
    · exact c
    · rw [ha] at c; cases c
  refine wp_ite (fun _ => ?_) fun c => absurd rfl c
  obtain ⟨cells, hp, hF⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  have hnn : n < nn := by rw [← hp.evm.nod.sz]; exact hn
  obtain ⟨g, -, -, hc⟩ := hM.memo
  obtain ⟨mn, me, mt, c⟩ := hc f hf
  have fin : ∀ s' : St σ, SameF s.ffi s'.ffi → Mach C s'.mem I Sv F cells nn fs (ty.putT f n (tyW I p.1)) → (∀ a, ¬ AreaS a → s'.mem a = s.mem a) →
      EStep (lvlSvc hctx hD hX slot S) (T []) nn ty b s.mem s.ffi I fs (ty.putT f n (tyW I p.1)) s' I (setT (addTf (.node n f) p) fs) := fun s' q1 q2 q3 =>
    h.fyw hV hT ((.node n f, p) :: fs.c.t.tyf) hp hF q1 hM q2 (fun a a1 _ => q3 a a1) ⟨rfl, rfl⟩ rfl (fun _ _ _ => rfl)
      (hR.putN (g' := ty.putT f n (tyW I p.1)) (fun _ => rfl) rfl (.inl ha) hent (h.orgPut hT hent ha he' fun q hq => q3 q fun c => hq.sep.1 (.inl c)))
  refine wp_ev (a := mn) (by show ld32 C s1.mem _ = _; rw [e1, x2]; exact c.r1) (wp_popS ?_)
  by_cases c0 : mn = 0
  · obtain ⟨m1, m2, u1, u2, hM2, hm2⟩ := ownT_mach hM hf hnn htl c.r1 (.inl c0)
    refine wp_seqM (fun vs s2 => vs = I.N n :: I.F f <<< (3 : Nat) :: 0 :: x ∧ s2 = { s1 with mem := m1 }) (wp_ite (fun _ => wp_upd (m := m1) (by rw [e1, x2, x5]; exact u1) (wp_pure ⟨by rw [x2, x5]; rfl, rfl⟩)) fun q => absurd c0 q) ?_
    rintro vs s2 ⟨rfl, rfl⟩
    refine wp_ite (fun _ => wp_upd (m := m2) (by show st32 C m1 (I.F f <<< (3 : Nat) + 32) (x.getD 0 0) = _; rw [x0]; exact u2) (wp_pure (h1 _ _ ha (fin _ (by rw [← e2]; exact SameF.refl _) hM2 hm2)))) fun q => absurd x5.symm q
  · refine wp_seqM (fun vs s2 => vs = mn :: I.F f <<< (3 : Nat) :: 0 :: x ∧ s2 = s1) (wp_ite (fun q => absurd q c0) fun _ => wp_pure ⟨by rw [x2]; rfl, rfl⟩) ?_
    rintro vs s2 ⟨rfl, rfl⟩
    by_cases c1 : mn = I.N n
    · obtain ⟨m2, u2, hM2, hm2⟩ := sameT_mach hM hf hnn htl (c1 ▸ c.r1)
      refine wp_ite (fun _ => wp_upd (m := m2) (by show st32 C s2.mem (I.F f <<< (3 : Nat) + 32) (x.getD 0 0) = _; rw [x0, e1]; exact u2) (wp_pure (h1 _ _ ha (fin _ (by rw [← e2]; exact SameF.refl _) hM2 hm2)))) fun q => absurd (c1.trans x5.symm) q
    · refine wp_ite (fun q => absurd (Eq.trans q x5) c1) fun _ => ?_
      show wp (PM.call (Nm.l_memo_put C (x.getD 1 0) 12 (x.getD 0 0)) _ _) _ _ _
      rw [x0, x1]
      refine wp_call ((memo_putT_mach (s := s2.dec) (fun s => h.evc.hX _ s) (by rw [show s2.dec.mem = s.mem from e1]; exact hM) (by rw [show s2.dec.ffi = s.ffi from e2]; exact hp.evm.hint.hint) hf hnn htl
        (by rw [show s2.dec.mem = s.mem from e1]; exact c.r1) c0 c1).imp ?_ fun _ _ _ q => wp_throw q)
      rintro _ s3 ⟨-, q1, q2, q3⟩
      have q1 : SameF s2.ffi s3.ffi := q1
      have q3 : ∀ a, ¬ AreaS a → s3.mem a = s2.mem a := q3
      exact wp_pure (h1 _ _ ha (fin s3 (by rw [← e2]; exact q1) q2 fun a a1 => by rw [q3 a a1, e1]))

/-- The word `VTYF(v)` is written. -/
theorem EPre.vtyfW (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {v : Nat} (hv : VOK fs v) {w : W} (hw : w.toNat < 2 ^ 32) (l e' : List Ent)
    (hR : ∀ m', (∀ q, FyOwn q → m' q = s.mem q) → FyRep C (ty.put 5 v w) m' I (setT (setTf l) fs) e') :
    ∃ m', st32 C s.mem (312995741696 + I.V v <<< (2 : Nat)) w = some m' ∧ ∀ s' : St σ, s'.mem = m' → s'.ffi = s.ffi →
      EStep (lvlSvc hctx hD hX slot S) (T e') nn ty b s.mem s.ffi I fs (ty.put 5 v w) s' I (setT (setTf l) fs) := by
  obtain ⟨cells, hp, hF⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  obtain ⟨m', u1, u2, u3⟩ := hM.putCol (c := 5) (by decide) hv.1 hv.2 hw
  have hS : AreaS (align8 (colA 5 (I.V v))) := by
    obtain ⟨-, a2, a3, a4⟩ := hM.st.aux hv.1 hv.2
    have ea : (colA 5 (I.V v)).toNat = 312995741696 + 4 * (I.V v).toNat := by
      show (TYB + I.V v <<< (2 : Nat)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show TYB.toNat = 312995741696 from rfl]; omega
    have := align8_toNat (colA 5 (I.V v))
    refine .inl ?_
    unfold WV; omega
  refine ⟨m', u1, fun s' e1 e2 => h.fyw hV hT l hp hF (by rw [e2]; exact SameF.refl _) hM (by rw [e1]; exact u2) (fun a a1 _ => by rw [e1]; exact u3 a fun c => a1 (c ▸ hS)) ⟨rfl, rfl⟩ rfl
    (fun c u hc => Gh.put_ne _ _ _ _ hc) (by rw [e1]; exact hR m' fun q hq => u3 q fun c => hq.sep.1 (.inl (c ▸ hS)))⟩

/-- **The end of `infer_val_full_x`** at a row that is no closure. -/
theorem vtyf_put_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {v : Nat} {p : T2 × Pend2}
    (hent : EntOK I fs (.val v, p)) (he : PendE fs (.val v) p e) {a w : W} (ha' : a = I.V v) (hw : w = tyW I p.1) {Q : SR → St σ → Prop}
    (hQ : ∀ s' ty', EStep (lvlSvc hctx hD hX slot S) (T []) nn ty b s.mem s.ffi I fs ty' s' I (setT (addTf (.val v) ((NM.assoc (.val v) fs.c.t.tyf).getD p)) fs) →
      Q (.retv (tyW I ((NM.assoc (.val v) fs.c.t.tyf).getD p).1)) s') :
    wp (PM.ev (fun x_1 => ld32 C x_1.mem (312995741696 + a <<< (2 : Nat))) fun u =>
      if u = 0 then PM.upd (fun x_1 => st32 C x_1 (312995741696 + a <<< (2 : Nat)) w) (PM.pure (SR.retv w)) else PM.pure (SR.retv u)) Q X s := by
  subst ha' hw
  have hR := hT.get h.tab
  have hv := hent.key.1
  have hr := Array.getElem?_eq_getElem hv.2
  have hcl := hent.key.2 _ hr
  obtain ⟨htl, -⟩ := h.tyw32 hent.ty
  refine wp_ev (a := ty.col 5 v) (by exact h.vtyf hv) ?_
  rw [hR.plain v _ hv.1 hr hcl]
  cases ha : NM.assoc (TKey.val v) fs.c.t.tyf with
  | some q =>
    obtain rfl : e = [] := by rcases he with ⟨c, -⟩ | ⟨-, c⟩; · rw [ha] at c; cases c
                              · exact c
    rw [ha] at hQ
    exact wp_ite (fun c => absurd c (h.tyw32 (hR.kok _ (NM.assoc_mem ha)).ty).2) fun _ => wp_pure (hQ s ty (h.fydup hV hT ha rfl rfl))
  | none =>
    have he' : e = [(.val v, p)] ∨ (e = [] ∧ p.2 = none) := by
      rcases he with ⟨-, c⟩ | ⟨⟨q, c⟩, -⟩
      · exact c
      · rw [ha] at c; cases c
    rw [ha] at hQ
    refine wp_ite (fun _ => ?_) fun c => absurd rfl c
    obtain ⟨m', u1, u2⟩ := h.vtyfW hV hT hv htl ((.val v, p) :: fs.c.t.tyf) [] fun m' hm => hR.putV hv hr hcl (.inl ha) hent (h.orgPut hT hent ha he' hm)
    exact wp_upd (m := m') (by exact u1) (wp_pure (hQ _ _ (u2 _ rfl rfl)))

/-- **The end of `infer_val_full_x`** at a closure row, whose type is its node's. -/
theorem vtyf_clos_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {v n f0 f : Nat} {r : VRec} {p : T2 × Pend2}
    (hv : VOK fs v) (hr : fs.vals[v]? = some r) (hc : closOf r = some (n, f0)) (ht : TrimAt fs n f0 f) (hk : NM.assoc (.node n f) fs.c.t.tyf = some p) {a w : W} (ha' : a = I.V v) (hw : w = tyW I p.1)
    {Q : SR → St σ → Prop} (hQ : ∀ s' ty', EStep (lvlSvc hctx hD hX slot S) (T e) nn ty b s.mem s.ffi I fs ty' s' I fs → Q (.retv (tyW I p.1)) s') :
    wp (PM.ev (fun x_1 => ld32 C x_1.mem (312995741696 + a <<< (2 : Nat))) fun u =>
      if u = 0 then PM.upd (fun x_1 => st32 C x_1 (312995741696 + a <<< (2 : Nat)) w) (PM.pure (SR.retv w)) else PM.pure (SR.retv u)) Q X s := by
  subst ha' hw
  have hR := hT.get h.tab
  obtain ⟨htl, -⟩ := h.tyw32 (hR.kok _ (List.mem_append_right _ (NM.assoc_mem hk))).ty
  refine wp_ev (a := ty.col 5 v) (by exact h.vtyf hv) (wp_ite (fun _ => ?_) fun c => ?_)
  · obtain ⟨m', u1, u2⟩ := h.vtyfW hV hT hv htl fs.c.t.tyf e fun m' hm => hR.putC hD hv hr hc ht hk hm
    exact wp_upd (m := m') (by exact u1) (wp_pure (hQ _ _ (u2 _ rfl rfl)))
  · obtain ⟨f', p', t1, t2, t3⟩ := hR.clos v r n f0 hr hc c
    obtain rfl := ht.uniq h.wf t1
    obtain rfl := Option.some.inj (hk.symm.trans t2)
    rw [t3]; exact wp_pure (hQ s ty (.refl h))

/-- **The start of `infer_val_full_x`** at a closure row: a type that is there is the node's. -/
theorem EPre.vtyfC (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {v n f0 : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (hc : closOf r = some (n, f0)) (h0 : ty.col 5 v ≠ 0) :
    ∃ f p, TrimAt fs n f0 f ∧ NM.assoc (.node n f) fs.c.t.tyf = some p ∧ ty.col 5 v = tyW I p.1 := (hT.get h.tab).clos v r n f0 hr hc h0
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.tyf_put_wp
#print axioms ConPanqueque.Lift.Stores.vtyf_put_wp
#print axioms ConPanqueque.Lift.Stores.vtyf_clos_wp
