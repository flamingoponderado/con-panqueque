import ConPanqueque.Lift.Checker.BasBlk

/-!
# a saved block, read outside of the main loop

At the start the four saved blocks of the basis text are read once more, with the text's own tables.  **`row_ind_wp`**: the arrays then hold con-leche's constants of the record.  **`blk_pin`**: for a record that `bas_blk` speaks of, they are the pinned block's.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConPanqueque.Lift.EvalJ
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {F : W → Prop} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {D : RdB} {s0 x s1 : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W} {st : StateD} {g : W → Name} {npd : Nat} {kss : List (List Nat)} {T : Tbs}

/-- **The block that has been checked is the pinned one.** -/
theorem blk_pin (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (M : MnK C s.mem Ex st.name st.expr g pi so rn) (hT : Cov st T) {p : List ConstantInfo} (e : bkA T (.ind D.tys D.cts D.rcs) p = true) :
    (blkC st.name st.expr D.tys (ordR st.name D hv.bnd) D.rcs).map noCaps = p.map noCaps := by
  obtain ⟨t, cts, rcs, e1, H⟩ := bkA_ok hT e
  obtain ⟨a1, a2, a3⟩ := DeclRec.ind.inj e1
  have l1 : D.tys.length = 1 := by rw [a1]; rfl
  have t0 : D.tys[0] = t := by simp only [a1]; rfl
  have V := hv.vi
  obtain ⟨ks, hks⟩ : ∃ ks, kss = [ks] := by
    have := hv.len
    match kss, this with
    | [ks], _ => exact ⟨ks, rfl⟩
    | [], h => rw [l1] at h; cases h
    | _ :: _ :: _, h => rw [l1] at h; cases h
  subst hks
  obtain ⟨b1, b2⟩ := V.dn 0 (Nat.succ_pos _) (by omega)
  have b1 : ks.length = D.tys[0].ctors.length := b1
  have ok : ordK [ks] = ks.map (·, 0) := by simp [ordK]
  have ol : (ordR st.name D hv.bnd).length = ks.length := by unfold ordR; rw [List.length_pmap, ok, List.length_map]
  have H' := H ks (by rw [b1, t0]) (fun j h1 h2 => by
    obtain ⟨p1, p2, p3, -⟩ := (b2 j h1).ex
    have p2 : ks[j] < D.cts.length := p2
    have := M.same p3
    simp only [t0] at this
    refine ⟨by rw [← a2]; exact p2, this.trans ?_⟩
    simp only [← a2]; rfl) (ordR st.name D hv.bnd) ol fun j h1 h2 => by
      have oj : (ordK [ks])[j]'(by rw [ok, List.length_map]; exact h2) = (ks[j], 0) := by simp only [ok, List.getElem_map]
      have key : ∀ (q : Nat × Nat) (_ : q = (ks[j], 0)) (h : q.1 < D.cts.length ∧ q.2 < D.tys.length), (D.tys[q.2]'h.2) = t ∧ cts[ks[j]]? = some (D.cts[q.1]'h.1) := by
        rintro _ rfl h
        exact ⟨t0, by rw [← a2]; exact List.getElem?_eq_getElem h.1⟩
      simp only [ordR, List.getElem_pmap]
      obtain ⟨k1, k2⟩ := key _ oj (hv.bnd _ (List.getElem_mem _))
      exact ⟨by rw [k1], k2⟩
  rw [← a3, ← a1] at H'
  exact H'
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {s : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {NE NL : Nat} {lt : IdTable Level} {st : StateD}

/-- The words that the reader of a block writes. -/
def BkW (q : W) : Prop := RcS q ∨ IdW q

/-- **An expression, looked up in the text's own table.** -/
theorem exPlain_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {a : Nat} (ha : a < 100000000000000) (hn : (s.mem 68719483136).toNat ≤ 1000000000) (hm : s.mem 68719479168 = 0) {Q : W → St σ → Prop}
    (hK : ∀ w, a < (s.mem 68719483136).toNat → ld32 C s.mem (108447924224 + nw a <<< (2 : Nat)) = some w → w ≠ 0 → Q w s) : wp (Nm.l_fe_expr_of C (nw a)) Q X s := by
  dsimp only [Nm.l_fe_expr_of, Nm.s_fe_expr_of]
  refine wp_ev (glb hA s.mem 68719479168 (by decide) (by decide) (by decide)) ?_
  rw [hm]
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine wp_ev (glb hA s.mem 68719483136 (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun c1 => ?_)
  · refine wp_ev (glb hA s.mem 68719483496 (by decide) (by decide) (by decide)) ?_
    opn; exact bad_call hA hP _
  have la : a < (s.mem 68719483136).toNat := by rw [BitVec.le_def, nw64 (k := a) (by omega)] at c1; exact Nat.not_le.mp c1
  obtain ⟨w, hw⟩ := tab_ex hA s.mem 108447924224 (by decide) (show a < 1000000000 by omega)
  refine wp_ev hw (wp_ite (fun _ => ?_) fun w0 => ?_)
  · refine wp_ev (glb hA s.mem 68719483496 (by decide) (by decide) (by decide)) ?_
    opn; exact bad_call hA hP _
  opn
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  exact wp_pure (wp_pure (hK w la hw w0))

/-- What the reader of a block is given, outside of the main loop. -/
theorem row_ibK (hX : ∀ v s, X (nm [69, 114, 114]) v s) (h : Bs R S s slot B P nn ty I fs NE NL st.exprs lt) (cnt : s.mem 68719483144 = nw S.N) (hN : S.N ≤ 268435456) (hm : s.mem 68719479168 = 0)
    {a : Nat} {l : List UInt8} (a1 : 313264177152 ≤ a) (a2 : a + l.length + 80 ≤ 335007449088) (z : Bt s.mem (nw a) (l.length + 1) = 0) :
    IbK C X BkW (nw a) (l.length + 65) (l.length + 1) s (ExD C s.mem fs.atoms B st.expr) (fun _ _ => True) (fun _ => False) := by
  have an : (nw a).toNat = a := nw64 (by omega)
  have num : ∀ q, BkW q → q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) := fun q c => by
    rcases c with c | c
    · have := c.num; omega
    · unfold IdW at c; omega
  have hA := R.hA
  have bd := h.inv.nam.bd
  have lim := h.ex.lim
  refine ⟨⟨hA, hX 15, hX 11, hX 17, ⟨by rw [an]; omega, fun j hj => ?_⟩, fun q hq c => ?_, by omega, z, .inl (.inl rfl)⟩, fun q c => .inl c, fun q c => .inr c, by rw [cnt, nw64 (by omega)]; exact hN, fun q c => ?_, fun u w hu => ?_, fun q c => c.elim, fun _ _ _ _ _ _ => trivial, fun es s1 i Q _ hf hi hK => ?_⟩
  · have e := off_nat (p := nw a) (k := j) (by omega)
    have := align8_toNat (nw a + nw j)
    exact hA _ (by omega) (by omega) (by omega)
  · have := num q c; unfold InR at hq; omega
  · have := num q c; omega
  · have lu := hu.lt
    rw [cnt, nw64 (by omega)] at lu
    obtain ⟨b1, b2⟩ := h.ix u (by omega)
    obtain rfl : w = _ := Option.some.inj (hu.rd.symm.trans b1)
    rw [nw64 (by omega)]; omega
  · have e1 : s1.mem 68719483136 = s.mem 68719483136 := hf.same _ fun c => absurd (num _ c) (by decide)
    refine exPlain_wp hA (hX 15) hi (by rw [e1, h.ex.cnt, nw64 (by omega)]; exact lim) ((hf.same _ fun c => absurd (num _ c) (by decide)).trans hm) fun w b1 b2 w0 => ?_
    rw [e1, h.ex.cnt, nw64 (by omega)] at b1
    have e := xiA_nat (i := i) (by omega); have al := align8_toNat (xiA i)
    have b2 : ld32 C s1.mem (xiA i) = some w := b2
    obtain ⟨-, t, d1, d2, -⟩ := h.ex.at (by omega) ((ld32_congr (by omega) (hf.same _ fun c => by have := num _ c; omega)).symm.trans b2) w0
    have b3 : st.expr i = .ok t := by unfold StateD.expr; rw [d1]; rfl
    obtain ⟨_, _, _, _, r, -⟩ := d2.view
    exact hK w s1 ⟨_, d2, b3⟩ r.hi trivial rfl fun _ _ => rfl

set_option maxRecDepth 8000 in
/-- **A saved record is read as a block.** -/
theorem row_ind_wp {T : Tbs} (hX : ∀ v s, X (nm [69, 114, 114]) v s) (h : Bs R S s slot B P nn ty I fs NE NL st.exprs lt) (cnt : s.mem 68719483144 = nw S.N) (hN : S.N ≤ 268435456) (hi : IdN st.names S.N S.ix R.f) (hm : s.mem 68719479168 = 0)
    (ph : s.mem 68719478344 = 1) (nt : (s.mem 68719478392).toNat ≤ 134217728) (hT : Cov st T) {a : Nat} {l : List UInt8} (a1 : 313264177152 ≤ a) (a2 : a + l.length + 80 ≤ 335007449088) (z : Bt s.mem (nw a) (l.length + 1) = 0) {d : DeclRec} (hl : LnAt s.mem (nw a) l (.decl d))
    {p : List ConstantInfo} (hp : bkA T d p = true) {Q : W → St σ → Prop}
    (hK : ∀ r s' ts cs rs N, s'.ffi = s.ffi → (∀ q, ¬ (BkW q ∨ RcN q) → s'.mem q = s.mem q) → (s'.mem 68719478392).toNat ≤ 134217728 → SrcBlk C R.f S.nn s'.mem fs.atoms B ts cs rs N → (ts ++ cs ++ rs).map noCaps = p.map noCaps → Q r s') :
    wp (Nm.l_fe_r_ind C (nw a)) Q X s := by
  have K := row_ibK hX h cnt hN hm a1 a2 z
  obtain ⟨AN, e, hM⟩ := h.tab
  have bd := h.inv.nam.bd
  have N : NmK C s.mem S.nn S.K AN e R.f st.name := ⟨hM.rows, h.nd, h.inj, fun u w hu => by
    have lu := hu.lt
    rw [cnt, nw64 (by omega)] at lu
    obtain ⟨b1, b2⟩ := h.ix u (by omega)
    have b3 := Option.some.inj (hu.rd.symm.trans b1)
    exact ⟨_, b3, b2, by unfold StateD.name; rw [hi.get? lu fun c => hu.nz (by rw [b3, c]; rfl)]; rfl⟩⟩
  have num : ∀ q, BkW q → q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) := fun q c => by
    rcases c with c | c
    · have := c.num; omega
    · unfold IdW at c; omega
  have V := vdK_of (X := X) (F := BkW) (A := fs.atoms) (B := B) (ex := st.expr) R.hA (hX 14) N fun q c => by
    have := num q c
    refine ⟨fun d => ?_, by omega⟩
    rcases d with d | d | d | d
    · omega
    · omega
    · have := ownN d; omega
    · omega
  refine r_ind_wp K trivial fun ln cts rcs tys nrl pc s2 hl' hi2 => ?_
  obtain ⟨rfl, ed⟩ := lnAt_uniq hl hl'
  obtain rfl := (LineRec.decl.inj ed).symm
  rw [Fd_ind_decl R.hctx]
  have hi3 := hi2.same K (s2 := s2.dec) rfl rfl
  have s1c : s2.mem 68719478392 = s.mem 68719478392 := hi2.ff.same _ fun c => absurd (num _ c) (by decide)
  refine ind_decl1_wp K V hi3 rfl ((hi2.ff.same _ fun c => absurd (num _ c) (by decide)).trans ph) (by show (s2.mem _).toNat ≤ _; rw [s1c]; exact nt) fun npd s1 kss y w hv hw => ?_
  have M := mnK_of (A := fs.atoms) (B := B) (ex := st.expr) N
  have o1 : ∀ q, ¬ BkW q → y.mem q = s.mem q := fun q hq => (hv.vi.vs.out q fun c => hq (.inr c.id)).trans (hi2.ff.same q hq)
  have rn : ∀ q, RcN q → ¬ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) ∧ ¬ SrcW q := fun q c => by
    unfold SrcW
    rcases c with c | c | c
    · rw [c]; decide
    · rw [c]; decide
    · omega
  obtain ⟨ts, cs, rs, e1, sb⟩ := blk_src (nm := st.name) (ex := st.expr) (f := R.f) (nnm := S.nn) (B := B) (A := fs.atoms) (m := w.mem) hv (hi3.same K (s2 := s2.dec.dec) rfl rfl) rfl (fun q hq => hw.out q fun c => (rn q c).2 hq)
    ⟨fun u w hu => by obtain ⟨c, c1, c2, c3⟩ := N.nm u w hu; exact ⟨c, c2, c1, c3⟩, fun i w' ⟨t, t1, t2⟩ => by
      unfold ge; rw [t2]
      exact Nd.den_mem (fun q q1 q2 => (hw.out q fun c => (rn q c).1 ⟨q1, q2⟩).trans (o1 q fun c => by have := num q c; omega)) t1⟩
  refine hK _ w ts cs rs _ (hw.ffi.trans (hv.vi.vs.ffi.trans hi2.ff.ffi)) (fun q hq => (hw.out q fun c => hq (.inr c)).trans (o1 q fun c => hq (.inl c))) hw.nb sb ?_
  rw [e1]
  exact blk_pin hv M hT hp
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.row_ind_wp
