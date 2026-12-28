import ConPanqueque.Lift.Trial.WhFull

/-!
# Trial: the memo column of `whnf`

The same as for `whnf_core` (`Col.lean`), for the column `VW` and the table `w`: it speaks about the values that are not weak-head normal by their tag.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The row of a value that `whnf` reduces. -/
def WedV (fs : NM.L2.State) (x : Nat) : Prop := VOK fs x ∧ NM.L2.whnfK (rowD fs x).kind = false

/-- **The table `w` gets the entry `r` for the ids of `Q`**; its cells are written already. -/
theorem EPre.toW (hV : EnvN L) (h : EPre L T nn ty b s I fs) {m' : W → W} {ty' : Gh} {Q : List Nat} {r : Nat} {l : List (Nat × Nat)}
    (hQ : ∀ x ∈ Q, WedV fs x ∧ VOK fs r ∧ (NM.L2.FixW fs r ∨ r ∈ Q) ∧ (NM.assoc x fs.c.t.w = none ∨ NM.assoc x fs.c.t.w = some r))
    (hl : ∀ k, NM.assoc k l = if k ∈ Q then some r else NM.assoc k fs.c.t.w) (hl2 : ∀ p ∈ l, VOK fs p.1 ∧ VOK fs p.2)
    (hM : ∀ S F cells, Mach C s.mem I S F cells nn fs ty → Mach C m' I S F cells nn fs ty') (hm : ∀ a, ¬ MemoA a → m' a = s.mem a)
    (hf : m' GFUEL = s.mem GFUEL) (gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool) (gt : ty'.ty = ty.ty)
    (gc : ∀ c v, ty'.col c v = if c = 2 ∧ v ∈ Q then I.V r else ty.col c v) (gl : ty'.lcol = ty.lcol := by rfl) :
    EStep L T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I (NM.L2.setT (fun t => { t with w := l }) fs) := by
  have hCo := h.cols
  have mono : ∀ (k x : Nat), NM.assoc k fs.c.t.w = some x → NM.assoc k l = some x := fun k x q => by
    rw [hl]
    split
    · rename_i hk
      rcases (hQ k hk).2.2.2 with e | e
      · rw [e] at q; exact nomatch q
      · rw [← q, e]
    · exact q
  have fx : ∀ x, NM.L2.FixW fs x → NM.L2.FixW (NM.L2.setT (fun t => { t with w := l }) fs) x := fun x q => q.imp id (mono x x)
  refine h.tabs hV (fun t => { t with w := l }) hM hm gh ⟨gt, fun c v _ _ c1 _ => ?_, fun v rr _ _ _ => ?_, fun v rr h1 h2 => ?_⟩ rfl (fun _ _ q => q) mono
    { hCo with
      zero := fun c v hv => ?_, wcc := fun v rr v0 h1 h2 => ?_, w := fun v rr v0 h1 h2 => ?_, red := fun v h1 => ?_, unf := fun v h1 => ?_
      dom := fun v n f h1 => by rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.dom v n f h1
      ldom := fun n f => by rw [gl]; exact hCo.ldom n f
      rw := hl2
      fixC := fun k x hx => (hCo.fixC k x hx).imp id id
      fixW := fun k x hx => ?_
      burn := by
        have q := hCo.burn
        rw [ld64] at q ⊢
        rw [hf]; exact q }
  · rw [gc, ite_eq_right fun q => c1 q.1]
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]
  · rw [gc, ite_eq_right fun q => ?_]
    have := (hQ v q.2).1.2
    rw [NM.L2.rowD_of h1, h2] at this; exact nomatch this
  · rw [gc, ite_eq_right fun q => ?_]
    · exact hCo.zero c v hv
    · exact absurd (hQ v q.2).1.1.2 (Nat.not_lt.mpr hv)
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.wcc v rr v0 h1 h2
  · show _ = optW I.V (NM.assoc v l)
    rw [gc, hl]
    by_cases q : v ∈ Q
    · rw [ite_eq_left ⟨rfl, q⟩, ite_eq_left q]; rfl
    · rw [ite_eq_right fun c => q c.2, ite_eq_right q]; exact hCo.w v rr v0 h1 h2
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.red v h1
  · rw [gc, ite_eq_right fun q => absurd q.1 (by decide)]; exact hCo.unf v h1
  · have hx : NM.assoc k l = some x := hx
    rw [hl] at hx
    by_cases q : k ∈ Q
    · rw [ite_eq_left q] at hx
      obtain rfl := Option.some.inj hx
      rcases (hQ k q).2.2.1 with e | e
      · exact fx _ e
      · exact .inr (by show NM.assoc _ l = _; rw [hl, ite_eq_left e])
    · rw [ite_eq_right q] at hx; exact fx _ (hCo.fixW k x hx)

/-- **One memo cell of `whnf`**: what is read there, and what the two good cases do. -/
theorem EPre.cellW (hV : EnvN L) (h : EPre L T nn ty b s I fs) {x : Nat} (hx : WedV fs x) :
    ∃ o, ld32 C s.mem (I.V x <<< (5 : Nat) + 28) = some o ∧ o = optW I.V (NM.assoc x fs.c.t.w) ∧ (o = 0 → NM.assoc x fs.c.t.w = none) ∧
      ∀ r, VOK fs r → (NM.L2.FixW fs r ∨ r = x) →
        (o = I.V r → NM.assoc x fs.c.t.w = some r ∧
          EStep L T nn ty b s.mem s.ffi I fs ty s I (NM.L2.setT (fun t => { t with w := (x, r) :: t.w }) fs)) ∧
        (o = 0 → ∃ m', st32 C s.mem (I.V x <<< (5 : Nat) + 28) (I.V r) = some m' ∧
          EStep L T nn ty b s.mem s.ffi I fs (ty.put 2 x (I.V r)) { s with mem := m' } I (NM.L2.setT (fun t => { t with w := (x, r) :: t.w }) fs)) := by
  obtain ⟨⟨x0, x1⟩, xk⟩ := hx
  have hrow : fs.vals[x]? = some (fs.vals[x]'x1) := Array.getElem?_eq_getElem x1
  rw [NM.L2.rowD_of hrow] at xk
  obtain ⟨cells, hp, hT⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  have hVn : ∀ r, VOK fs r → I.V r ≠ 0 ∧ (I.V r).toNat < 2 ^ 32 := fun r hr => by
    have q := hMa.st.vf.ids.V_lo r hr.1 hr.2
    exact ⟨fun e => by rw [e, show (0 : W).toNat = 0 from rfl] at q; omega, hMa.V_lt hr.1 hr.2⟩
  have ho := h.cols.w x _ x0 hrow xk
  have hl : ∀ (r k : Nat), NM.assoc k ((x, r) :: fs.c.t.w) = if k ∈ [x] then some r else NM.assoc k fs.c.t.w := fun r k => by
    rw [NM.assoc]
    by_cases q : x = k
    · rw [ite_eq_left (by simpa using q), ite_eq_left (by simp [q])]
    · rw [ite_eq_right (by simpa using q), ite_eq_right (by simpa using fun e : k = x => q e.symm)]
  have hl2 : ∀ r, VOK fs r → ∀ p ∈ (x, r) :: fs.c.t.w, VOK fs p.1 ∧ VOK fs p.2 := fun r hr p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨x0, x1⟩, hr⟩
    · exact h.cols.rw p hp
  refine ⟨ty.col 2 x, hMa.col.rd x x0 x1 2, ho, fun e => ?_, fun r hr hfx => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [ho] at e
    cases q : NM.assoc x fs.c.t.w with
    | none => rfl
    | some r => rw [q] at e; exact absurd e (hVn r (h.cols.rw _ (assoc_in q)).2).1
  · have ha : NM.assoc x fs.c.t.w = some r := by
      rw [ho] at e
      cases q : NM.assoc x fs.c.t.w with
      | none => rw [q] at e; exact absurd e.symm (hVn r hr).1
      | some r' =>
        rw [q] at e
        have hr' : VOK fs r' := (h.cols.rw _ (assoc_in q)).2
        rw [hMa.st.vf.ids.V_inj hr'.1 hr'.2 hr.1 hr.2 e]
    refine ⟨ha, h.toW hV (Q := [x]) (r := r) (fun y hy => ?_) (hl r) (hl2 r hr) (fun _ _ _ q => q) (fun _ _ => rfl) rfl ⟨rfl, rfl⟩ rfl fun c v => ?_⟩
    · obtain rfl := List.mem_singleton.mp hy
      exact ⟨⟨⟨x0, x1⟩, by rw [NM.L2.rowD_of hrow]; exact xk⟩, hr, hfx.imp id fun q => by simp [q], .inr ha⟩
    · split
      · rename_i q
        obtain ⟨rfl, q⟩ := q
        obtain rfl := List.mem_singleton.mp q
        exact e
      · rfl
  · have hn : NM.assoc x fs.c.t.w = none := by
      rw [ho] at e
      cases q : NM.assoc x fs.c.t.w with
      | none => rfl
      | some r => rw [q] at e; exact absurd e (hVn r (h.cols.rw _ (assoc_in q)).2).1
    obtain ⟨m', e1, -, e3⟩ := hMa.putCol (c := 2) (by decide) x0 x1 (hVn r hr).2
    obtain ⟨-, a2, a3, a4⟩ := hMa.st.aux x0 x1
    obtain ⟨-, -, r2, -⟩ := rowW_addr (i := I.V x) (by omega)
    have r2 : (colA 2 (I.V x)).toNat = _ := r2
    have r3 := align8_toNat (colA 2 (I.V x))
    have hne : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => e3 a fun q => ha (.inl (by rw [q]; omega))
    refine ⟨m', e1, h.toW hV (Q := [x]) (r := r) (fun y hy => ?_) (hl r) (hl2 r hr) (fun S F cells q => ?_) hne
      (e3 _ (ne_of_toNat (by have : GFUEL.toNat = 68719477800 := rfl; omega))) ⟨rfl, rfl⟩ rfl fun c v => ?_⟩
    · obtain rfl := List.mem_singleton.mp hy
      exact ⟨⟨⟨x0, x1⟩, by rw [NM.L2.rowD_of hrow]; exact xk⟩, hr, hfx.imp id fun q => by simp [q], .inl hn⟩
    · obtain ⟨m2, f1, f2, -⟩ := q.putCol (c := 2) (by decide) x0 x1 (hVn r hr).2
      obtain rfl := Option.some.inj (f1.symm.trans e1)
      exact f2
    · show (if c = 2 ∧ v = x then _ else _) = _
      simp only [List.mem_singleton]

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.cellW
