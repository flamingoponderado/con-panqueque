import ConPanqueque.Lift.Trial.CoreStep

/-!
# Trial: the projection step (`reduce_proj_core`)

At a constructor application the field is read from the spine; the table of constants is a contract (`CtRd`), and so is the function at a
literal subject (`ProjLitAt`: a string or a byte array is unfolded there).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD Sub CEnt)

variable {σ : Type}

/-- The words of the row of constant `c` that weak-head reduction reads. -/
def CtRow (C : Ctx) (m : W → W) (c : Nat) (e : CEnt) : Prop :=
  ∃ w, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧
    ld8 C m (94489280512 + w <<< (7 : Nat)) = some (nw e.kind) ∧ e.kind < 256 ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 20) = some (nw e.arity) ∧ e.arity < 2 ^ 32 ∧
    (∃ fl, ld8 C m (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 16 = 0 ↔ e.tbl = none)) ∧
    ∀ tc np nf nl, e.tbl = some (tc, np, nf, nl) → tc < 2 ^ 27 ∧ np < 2 ^ 32 ∧ nf < 2 ^ 32 ∧ nl < 2 ^ 32 ∧
      ld32 C m (94489280512 + w <<< (7 : Nat) + 80) = some (nw tc) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 84) = some (nw np) ∧
      ld32 C m (94489280512 + w <<< (7 : Nat) + 88) = some (nw nf) ∧
      ∃ lw, ld32 C m (94489280512 + w <<< (7 : Nat) + 92) = some lw ∧ ld32 C m (91268055040 + lw <<< (4 : Nat) + 4) = some (nw nl)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **The table of constants**, for every name id there can be, and the lengths of the level lists. -/
structure CtRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop where
  row : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → CtRow C s.mem c (fs.ct c)
  len : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (ls : Nat), EPre L T nn ty b s I fs → ls < fs.atoms.nls →
    ld32 C s.mem (91268055040 + nw ls <<< (4 : Nat) + 4) = some (nw (fs.atoms.lvls ls).length) ∧ (fs.atoms.lvls ls).length < 2 ^ 32

theorem CtRd.kind (h : CtRd L T nn) : KindRd L T nn := fun ty b s I fs v c ls hp hv => by
  have h0 : 0 < v := Nat.pos_of_ne_zero fun e => by
    rw [e, hp.wf.v0] at hv; exact nomatch hv
  obtain ⟨w, w1, w2, w3, -⟩ := h.row ty b s I fs c hp (hp.vtag h0 hv).2.1
  exact ⟨w, w1, w2, w3⟩

/-- `reduce_proj_core` at a literal. -/
def ProjLitAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sb : Nat → Sub) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (sn j c k x : Nat), EPre L T nn ty b s I fs → VOK fs c → fs.vals[c]? = some (.lit k x) →
    sn < 2 ^ 27 → j < 2 ^ 32 →
    wp (Nm.l_reduce_proj_core C (nw sn) (nw j) (I.V c)) (OptRes L T nn ty b s I fs fun i => (Sb i.1).projLit sn j c) X s

/-- The spine of a row. -/
theorem EPre.vspine (h : EPre L T nn ty b s I fs) {v : Nat} (h0 : 0 < v) {hd : Nat} {as : List Nat} (hv : fs.vals[v]? = some (.app hd as)) :
    as.length < 2 ^ 16 ∧ (∃ w, ld32 C s.mem (I.V v <<< (5 : Nat) + 20) = some w ∧ w >>> (16 : Nat) = nw as.length) ∧
      ∃ p, ld32 C s.mem (I.V v <<< (5 : Nat)) = some p ∧ p.toNat < 2 ^ 32 ∧
        ∀ (j : Nat) x, as[j]? = some x → ld32 C s.mem (slot4 (p <<< (2 : Nat)) j) = some (I.V x) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := hM.st.vf.ids.V_lo v h0 hl
  have hrow := hM.st.val.rows (I.V v) (by omega) (hM.st.vf.lt v h0 hl)
  rw [hM.st.vf.row v _ h0 hv] at hrow
  obtain ⟨p, a1, a2, a3, a4, -, -, a7, a8, a9⟩ := hrow
  rw [List.length_map] at a2 a7 a8
  refine ⟨a7, a8, p, a3, ?_, fun j x hx => a9.1 j _ (by rw [List.getElem?_map, hx]; rfl)⟩
  refine ld32_lt (by have := rowV_toNat (i := I.V v) (by have := hM.st.vf.ids.V_hi v h0 hl; omega); omega) a3

theorem opt_none (h : EPre L T nn ty b s I fs) {k : Nat × Nat → K (Option Nat)} (hR : Runs k fs none fs) : OptRes L T nn ty b s I fs k 0 s :=
  ⟨none, fs, I, ty, ⟨hR, (fun _ e => nomatch e), rfl⟩, EStep.refl h⟩

theorem nw_ne {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a = nw b ↔ a = b := ⟨nw_inj ha hb, fun e => by rw [e]⟩

/-- **`reduce_proj_core`** is the model's `proj2`. -/
theorem proj_wp (hCt : CtRd L T nn) (hLit : ProjLitAt L T Sb nn) : ProjAt L T Sb nn := by
  intro ty b s I fs sn j c h hc hsn hj
  have hr : fs.vals[c]? = some (fs.vals[c]'hc.2) := Array.getElem?_eq_getElem hc.2
  generalize fs.vals[c]'hc.2 = rr at hr
  obtain ⟨ht, hrng⟩ := h.vtag hc.1 hr
  have hrok := h.wf.rows c _ hr
  have hD : rowD fs c = rr := NM.L2.rowD_of hr
  by_cases hk : rr.kind = 2
  · obtain ⟨k, x, rfl⟩ : ∃ k x, rr = .lit k x := by
      cases rr <;> first | exact ⟨_, _, rfl⟩ | exact absurd hk (by simp [VRec.kind])
    refine (hLit ty b s I fs sn j c k x h hc hr hsn hj).imp ?_ fun _ _ _ x => x
    rintro y s' ⟨o, fs', I', ty', ⟨q1, q2⟩, q3⟩
    refine ⟨o, fs', I', ty', ⟨?_, q2⟩, q3⟩
    exact Runs.eq (Runs.bind (g := fun i kd => if kd = 2 then (Sb i.1).projLit sn j c else K.read (fun s => NM.L2.projCtor2 s sn j c))
      (Runs.read (fun s => (rowD s c).kind) fs) (q1.eq fun i => by rw [hD, ite_eq_left hk])) fun i => rfl
  -- the model reads the field
  have fin : ∀ {o : Option Nat}, NM.L2.projCtor2 fs sn j c = o → Runs (fun i => NM.L2.proj2 (Sb i.1) sn j c) fs o fs := fun e =>
    Runs.eq (Runs.bind (g := fun i kd => if kd = 2 then (Sb i.1).projLit sn j c else K.read (fun s => NM.L2.projCtor2 s sn j c))
      (Runs.read (fun s => (rowD s c).kind) fs) ((Runs.read (fun s => NM.L2.projCtor2 s sn j c) fs).eq fun i => by rw [hD, ite_eq_right hk])) (fun i => rfl) |> fun q => e ▸ q
  have t4 : tagW rr ≠ 4 ∧ tagW rr ≠ 5 := by
    cases rr with
    | lit => exact absurd rfl hk
    | none => exact hrng.elim
    | _ => simp only [tagW]; decide
  dsimp only [Nm.l_reduce_proj_core, Nm.s_reduce_proj_core]
  refine wp_ev (a := tagW rr) (by exact ht) (wp_retS ?_)
  refine wp_seqI (fun ws s' => s' = s ∧ ws = [tagW rr, nw sn, nw j, I.V c]) (wp_ite (fun q => absurd q t4.1) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  rintro ws s' ⟨rfl, rfl⟩
  refine wp_seqI (fun ws s1 => s1 = s' ∧ ws = [tagW rr, nw sn, nw j, I.V c]) (wp_ite (fun q => absurd q t4.2) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  rintro ws s1 ⟨rfl, rfl⟩
  refine wp_popS (wp_seqI (fun ws s' => s' = s1 ∧ ∃ hd as, ws = [nw as.length, I.V hd, tagW rr, nw sn, nw j, I.V c] ∧ NM.L2.headArgs2 fs c = (hd, as) ∧ VOK fs hd ∧
    as.length < 2 ^ 16 ∧ (∀ x ∈ as, VOK fs x) ∧ (as ≠ [] → ∃ p, ld32 C s1.mem (I.V c <<< (5 : Nat)) = some p ∧ p.toNat < 2 ^ 32 ∧
        ∀ (j : Nat) x, as[j]? = some x → ld32 C s1.mem (slot4 (p <<< (2 : Nat)) j) = some (I.V x))) ?_ ?_)
  · refine wp_ite (fun t11 => ?_) fun t11 => wp_ite (fun t6 => wp_pure ?_) fun t6 => wp_pure ?_
    · have t11 : tagW rr = 11 := t11
      obtain ⟨hd, as, rfl⟩ : ∃ hd as, rr = .app hd as := by
        cases rr with
        | app hd as => exact ⟨hd, as, rfl⟩
        | none => exact hrng.elim
        | lit => exact absurd rfl hk
        | _ => simp only [tagW] at t11; exact absurd t11 (by decide)
      obtain ⟨p1, ⟨w, p2, p3⟩, p4⟩ := h.vspine hc.1 hr
      refine wp_ev (a := I.V hd) (by exact h.vhead hc.1 hr) (wp_ev (a := w) (by exact p2) (wp_pure ⟨rfl, hd, as, by rw [p3], ?_, hrng.1, p1, hrng.2, fun _ => p4⟩))
      unfold NM.L2.headArgs2; rw [hD]
    · refine opt_none h (fin ?_)
      have : (NM.L2.headArgs2 fs c) = (c, []) := by
        unfold NM.L2.headArgs2; rw [hD]
        cases rr <;> first | rfl | exact absurd rfl t11
      unfold NM.L2.projCtor2
      rw [this]
      show NM.L2.projRow fs sn j [] (rowD fs c) = none
      rw [hD]
      cases rr <;> first | rfl | exact absurd rfl t6
    · refine ⟨rfl, c, [], rfl, ?_, hc, by decide, (fun _ q => nomatch q), fun q => absurd rfl q⟩
      unfold NM.L2.headArgs2; rw [hD]
      cases rr <;> first | rfl | exact absurd rfl t11
  rintro ws s' ⟨rfl, hd, as, rfl, hH, hdV, hlen, has, hsp⟩
  have hrh : fs.vals[hd]? = some (fs.vals[hd]'hdV.2) := Array.getElem?_eq_getElem hdV.2
  generalize fs.vals[hd]'hdV.2 = rh at hrh
  obtain ⟨th, hrngh⟩ := h.vtag hdV.1 hrh
  have hrokh := h.wf.rows hd _ hrh
  have hM : NM.L2.projCtor2 fs sn j c = NM.L2.projRow fs sn j as rh := by
    unfold NM.L2.projCtor2; rw [hH, NM.L2.rowD_of hrh]
  rw [hM] at fin
  refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun t6 => wp_pure (opt_none h (fin ?_))) fun t6 => ?_)
  · cases rh <;> first | rfl | exact absurd rfl t6
  obtain ⟨k, ls, rfl⟩ : ∃ k ls, rh = .const k ls := by
    have t6 := Decidable.byContradiction t6
    cases rh with
    | const c ls => exact ⟨c, ls, rfl⟩
    | lit k x =>
      have h1 := hrngh.2.1
      have t6 := congrArg BitVec.toNat t6
      rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at t6; omega
    | none => exact hrngh.elim
    | _ => simp only [tagW] at t6; exact absurd t6 (by decide)
  obtain ⟨r1, r2, -⟩ := h.vrow hdV.1 hrh rfl
  obtain ⟨w, w1, -, -, -, -, ⟨fl, w6, w7⟩, w8⟩ := hCt.row ty b s' I fs sn h hsn
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact w6) (wp_ite (fun q => wp_pure (opt_none h (fin ?_))) fun q => ?_))
  · simp only [NM.L2.projRow, w7.mp q]
  cases htb : (fs.ct sn).tbl with
  | none => exact absurd (w7.mpr htb) q
  | some tb =>
  obtain ⟨tc, np, nf, nl⟩ := tb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, lw, b8, b9⟩ := w8 tc np nf nl htb
  obtain ⟨l1, l2⟩ := hCt.len ty b s' I fs ls h hrokh
  obtain ⟨u, u1, u2, u3, u4, u5, -⟩ := hCt.row ty b s' I fs tc h b1
  have no : ¬ (k = tc ∧ j < nf ∧ as.length = np + nf ∧ (fs.atoms.lvls ls).length = nl ∧ (fs.ct tc).kind = 5 ∧ as.length ≤ (fs.ct tc).arity) →
      Runs (fun i => NM.L2.proj2 (Sb i.1) sn j c) fs none fs := fun q => fin (by simp only [NM.L2.projRow, htb]; exact ite_eq_right q)
  have e1 := nw_toNat b2
  have e2 := nw_toNat b3
  have e3 := nw_toNat hj
  have e4 : (nw as.length).toNat = as.length := nw_toNat (by omega)
  have hk27 := hrngh.1
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw tc) (by exact b5) (wp_ev (a := nw k) (by exact r1) (wp_ite (fun q => wp_pure (opt_none h (no ?_))) fun q1 => ?_)))
  · exact fun z => q (by rw [z.1])
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw np) (by exact b6) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw nf) (by exact b7)
    (wp_ite (fun q => wp_pure (opt_none h (no ?_))) fun q2 => ?_))))
  · have q : (nw nf).toNat ≤ (nw j).toNat := q
    exact fun z => by omega
  have q2 : ¬ (nw nf).toNat ≤ (nw j).toNat := q2
  have e5 : (nw np + nw nf).toNat = np + nf := by rw [BitVec.toNat_add]; omega
  refine wp_ite (fun q => wp_pure (opt_none h (no ?_))) fun q3 => ?_
  · exact fun z => q (BitVec.eq_of_toNat_eq (by show (nw as.length).toNat = _; omega))
  have q3 : as.length = np + nf := by
    have := congrArg BitVec.toNat (Decidable.byContradiction q3 : nw as.length = nw np + nw nf)
    omega
  refine wp_ev (a := nw ls) (by exact r2) (wp_ev (a := w) (by exact w1) (wp_ev (a := lw) (by exact b8) (wp_popS ?_)))
  refine wp_seqI (Q := popQ _ _) (fun vs s1 => vs = lw :: nw ls :: nw nf :: nw np :: nw tc :: [nw as.length, I.V hd, tagW rr, nw sn, nw j, I.V c] ∧ s1 = s' ∧ (fs.atoms.lvls ls).length = nl) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => ?_
    · refine wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact l1) (wp_ev (a := nw nl) (by exact b9) (wp_ite (fun q => wp_pure (opt_none h (no ?_))) fun q4 => wp_pure ⟨rfl, rfl, nw_inj l2 b4 (Decidable.byContradiction q4)⟩))
      exact fun z => q (by rw [z.2.2.2.1])
    · have q : nw ls = lw := Decidable.byContradiction q
      rw [← q] at b9
      exact wp_pure ⟨by rw [← q], rfl, nw_inj l2 b4 (Option.some.inj (l1.symm.trans b9))⟩
  rintro _ s1 ⟨rfl, rfl, q4⟩
  refine wp_ev (a := u) (by exact u1) (wp_ev (a := nw (fs.ct tc).kind) (by exact u2) (wp_ite (fun q => wp_pure (opt_none h (no ?_))) fun q5 => ?_))
  · exact fun z => q (by rw [z.2.2.2.2.1]; rfl)
  have e6 := nw_toNat u5
  refine wp_ev (a := u) (by exact u1) (wp_ev (a := nw (fs.ct tc).arity) (by exact u4) (wp_ite (fun q => wp_pure (opt_none h (no ?_))) fun q6 => ?_))
  · have q : (nw (fs.ct tc).arity).toNat < (nw as.length).toNat := q
    exact fun z => by omega
  have q6 : ¬ (nw (fs.ct tc).arity).toNat < (nw as.length).toNat := q6
  have hjl : np + j < as.length := by omega
  obtain ⟨p, p1, p2, p3⟩ := hsp fun e => by rw [e] at hjl; exact absurd hjl (Nat.not_lt_zero _)
  have hx : as[np + j]? = some (as[np + j]'hjl) := List.getElem?_eq_getElem hjl
  generalize as[np + j]'hjl = x at hx
  have ea : (p + nw np + nw j) <<< (2 : Nat) = slot4 (p <<< (2 : Nat)) (np + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [slot4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ofNat, e1, e3]
    omega
  refine wp_ev (a := p) (by exact p1) (wp_ev (a := I.V x) ?_ (wp_pure ⟨some x, fs, I, ty, ⟨fin ?_, ?_, rfl⟩, EStep.refl h⟩))
  · show ld32 C s1.mem ((p + nw np + nw j) <<< (2 : Nat)) = _
    rw [ea]; exact p3 _ _ hx
  · simp only [NM.L2.projRow, htb]
    rw [ite_eq_left ⟨nw_inj (by omega) (by omega) (Decidable.byContradiction q1), by omega, q3, q4,
      nw_inj (by omega) (by decide) (Decidable.byContradiction q5), by omega⟩, hx]
  · exact fun r e => Option.some.inj e ▸ has x (List.mem_of_getElem? hx)

/-- The recursion of `whnf_core` with projections proved. -/
theorem core_knot2 (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) (hCt : CtRd L T nn) (hLit : ProjLitAt L T Sb nn)
    (hI : ∀ N, WhAt L T Sx nn N → IotaAt L T Sx Sb nn N) (N : Nat) : CoreAt L T Sx nn N ∧ WhAt L T Sx nn N :=
  core_knot hctx hops hV hE hSx hCt.kind (proj_wp hCt hLit) hI N

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.proj_wp
#print axioms ConPanqueque.Lift.Stores.core_knot2
