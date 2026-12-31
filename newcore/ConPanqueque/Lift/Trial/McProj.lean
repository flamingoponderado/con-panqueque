import ConPanqueque.Lift.Trial.McAdd
import ConPanqueque.Lift.Trial.McMemo

/-!
# Trial: `m_projr`, `m_proj`

A projection of a reference: the field of a constructor cell, or what `reduce_proj_core` gives for the value.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2 bools2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}

/-- **The field of a constructor**, in every environment that fits. -/
theorem proj_fact {fs : State} {sn tc np nf nl j ls : Nat} {Ds : List Val} {x : Val} (htb : (fs.ct sn).tbl = some (tc, np, nf, nl)) (hj : j < nf) (hn : Ds.length = np + nf) (hl : (fs.atoms.lvls ls).length = nl)
    (h5 : (fs.ct tc).kind = 5) (ha : Ds.length ≤ (fs.ct tc).arity) (hx : Ds[np + j]? = some x) : Fact fs (.proj (fs.atoms.name sn) j (.app (.const (fs.atoms.name tc) (fs.atoms.lvls ls)) Ds)) x := by
  rintro env ⟨t, hle, -, hct⟩
  have e1 : t.ct sn = fs.ct sn := hle.ct sn (.inr (by rw [htb]; exact Option.some_ne_none _))
  have e2 : t.ct tc = fs.ct tc := hle.ct tc (.inl (by rw [h5]; decide))
  refine .projRed ?_
  have hs : NM.projStep env (fs.atoms.name sn) j (.app (.const (fs.atoms.name tc) (fs.atoms.lvls ls)) Ds) = some x := by
    have ht := hct.tbl sn
    have hk := hct.kind tc
    rw [hle.atoms.name] at ht hk
    rw [e1, htb] at ht
    rw [e2, h5] at hk
    unfold NM.projStep ConLeche.Env.findProj?
    dsimp only [Val.headArgs]
    cases hft : env.findTable? (fs.atoms.name sn) with
    | none => rw [hft] at ht; exact ht.elim
    | some T =>
      rw [hft] at ht
      obtain ⟨h1, rfl, rfl, rfl⟩ := ht
      dsimp only
      simp only [hj, ↓reduceIte, true_and]
      obtain ⟨cv, np', nf', ind, hfd⟩ := NM.L2.kindOf_eq_five.mp hk.symm
      have hc := (hct.ctor tc cv np' nf' ind (by rw [hle.atoms.name]; exact hfd)).2.2 Ds.length
      rw [e2] at hc
      show (match env.find? T.ctor with
        | some (.ctorInfo cvC _ _ _) => if fs.atoms.name tc = T.ctor ∧ j < T.numFields ∧ Ds.length = T.numParams + T.numFields ∧ (fs.atoms.lvls ls).length = T.levelParams.length ∧
            (ConLeche.Expr.peelPis Ds.length cvC.type).isSome = true then Ds[T.numParams + j]? else none
        | _ => none) = some x
      rw [← h1, hfd]
      dsimp only
      rw [ite_eq_left ⟨rfl, hj, hn, hl, hc.mp ha⟩]; exact hx
  unfold NM.projRed; rw [hs]

/-- The same for a value. -/
theorem proj_fact2 {fs : State} (hwf : fs.WF) {sn j c x : Nat} (hc : VOK fs c) (h : NM.L2.projCtor2 fs sn j c = some x) : Fact fs (.proj (fs.atoms.name sn) j (absV fs c)) (absV fs x) := by
  have hr : fs.vals[c]? = some (fs.vals[c]'hc.2) := Array.getElem?_eq_getElem hc.2
  generalize fs.vals[c]'hc.2 = r at hr
  unfold NM.L2.projCtor2 NM.L2.headArgs2 at h
  rw [NM.L2.rowD_of hr] at h
  have key : ∀ {k ls : Nat} {as : List Nat}, NM.L2.projRow fs sn j as (.const k ls) = some x → Fact fs (.proj (fs.atoms.name sn) j (.app (.const (fs.atoms.name k) (fs.atoms.lvls ls)) (as.map (absV fs)))) (absV fs x) := fun {k ls as} h => by
    unfold NM.L2.projRow at h
    cases htb : (fs.ct sn).tbl with
    | none => rw [htb] at h; exact nomatch h
    | some q =>
      obtain ⟨tc, np, nf, nl⟩ := q
      rw [htb] at h
      dsimp only at h
      split at h
      · rename_i q
        obtain ⟨rfl, q2, q3, q4, q5, q6⟩ := q
        exact proj_fact htb q2 (by rw [List.length_map]; exact q3) q4 q5 (by rw [List.length_map]; exact q6) (by rw [List.getElem?_map, h]; rfl)
      · exact nomatch h
  cases r with
  | app hd as =>
    dsimp only at h
    obtain ⟨o1, o2, o3⟩ := show _ ∧ _ ∧ _ from ⟨hwf.absV_eq hr, hwf.rows c _ hr, trivial⟩
    rw [o1]
    have hd0 : hd < fs.vals.size := Nat.lt_of_not_le fun q => by
      rw [show rowD fs hd = .none by unfold rowD; rw [Array.getElem?_eq_none q]; rfl] at h; exact nomatch h
    have hrh : fs.vals[hd]? = some (fs.vals[hd]'hd0) := Array.getElem?_eq_getElem hd0
    generalize fs.vals[hd]'hd0 = rh at hrh
    rw [NM.L2.rowD_of hrh] at h
    cases rh with
    | const k ls =>
      have := key h
      show Fact fs (.proj _ j (.app (absV fs hd) (as.map (absV fs)))) _
      rw [hwf.absV_eq hrh]; exact this
    | _ => exact nomatch h
  | const k ls =>
    dsimp only at h
    rw [NM.L2.rowD_of hr] at h
    unfold NM.L2.projRow at h
    split at h
    · split at h
      · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  | _ => dsimp only at h; rw [NM.L2.rowD_of hr] at h; exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **`reduce_proj_core`** at a value that is no string and no byte array. -/
theorem projcore_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {sn j c : Nat} (hc : VOK fs c) (hsn : sn < 2 ^ 27) (hj : j < 2 ^ 32) {rr : VRec} (hr : fs.vals[c]? = some rr)
    (t4 : tagW rr ≠ 4 ∧ tagW rr ≠ 5) :
    wp (Nm.l_reduce_proj_core C (nw sn) (nw j) (I.V c)) (fun y s' => s' = s ∧ ((y = 0 ∧ NM.L2.projCtor2 fs sn j c = none) ∨ ∃ x, NM.L2.projCtor2 fs sn j c = some x ∧ VOK fs x ∧ y = I.V x)) X s := by
  obtain ⟨ht, hrng⟩ := h.vtag hc.1 hr
  have hrok := h.wf.rows c _ hr
  have hD : rowD fs c = rr := NM.L2.rowD_of hr
  have cn : NM.L2.projCtor2 fs sn j c = none → (fun y s' => s' = s ∧ ((y = 0 ∧ NM.L2.projCtor2 fs sn j c = none) ∨ ∃ x, NM.L2.projCtor2 fs sn j c = some x ∧ VOK fs x ∧ y = I.V x)) (0 : W) s := fun e => ⟨rfl, .inl ⟨rfl, e⟩⟩
  have hk : (tagW rr = 11 ∨ tagW rr = 6) → rr.kind ≠ 2 := fun e q => by
    obtain ⟨k, x, rfl⟩ : ∃ k x, rr = .lit k x := by cases rr <;> first | exact ⟨_, _, rfl⟩ | exact absurd q (by simp [VRec.kind])
    have h1 := hrng.2.1
    have e : (tagW (.lit k x)).toNat = 11 ∨ (tagW (.lit k x)).toNat = 6 := e.imp (congrArg BitVec.toNat) (congrArg BitVec.toNat)
    rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega)] at e
    omega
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
        | lit k x => exact absurd rfl (hk (.inl t11))
        | _ => simp only [tagW] at t11; exact absurd t11 (by decide)
      obtain ⟨p1, ⟨w, p2, p3⟩, p4⟩ := h.vspine hc.1 hr
      refine wp_ev (a := I.V hd) (by exact h.vhead hc.1 hr) (wp_ev (a := w) (by exact p2) (wp_pure ⟨rfl, hd, as, by rw [p3], ?_, hrng.1, p1, hrng.2, fun _ => p4⟩))
      unfold NM.L2.headArgs2; rw [hD]
    · refine cn ?_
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
  refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun t6 => wp_pure (cn ?_)) fun t6 => ?_)
  · rw [hM]; cases rh <;> first | rfl | exact absurd rfl t6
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
  obtain ⟨w, w1, -, -, -, -, ⟨fl, w6, w7⟩, w8⟩ := H.ct.rd.row ty b s' I fs sn h hsn
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact w6) (wp_ite (fun q => wp_pure (cn ?_)) fun q => ?_))
  · rw [hM]; simp only [NM.L2.projRow, w7.mp q]
  cases htb : (fs.ct sn).tbl with
  | none => exact absurd (w7.mpr htb) q
  | some tb =>
  obtain ⟨tc, np, nf, nl⟩ := tb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, lw, b8, b9⟩ := w8 tc np nf nl htb
  obtain ⟨l1, l2⟩ := H.ct.rd.len ty b s' I fs ls h hrokh
  obtain ⟨u, u1, u2, u3, u4, u5, -⟩ := H.ct.rd.row ty b s' I fs tc h b1
  have no : ¬ (k = tc ∧ j < nf ∧ as.length = np + nf ∧ (fs.atoms.lvls ls).length = nl ∧ (fs.ct tc).kind = 5 ∧ as.length ≤ (fs.ct tc).arity) →
      NM.L2.projCtor2 fs sn j c = none := fun q => hM.trans (by simp only [NM.L2.projRow, htb]; exact ite_eq_right q)
  have e1 := nw_toNat b2
  have e2 := nw_toNat b3
  have e3 := nw_toNat hj
  have e4 : (nw as.length).toNat = as.length := nw_toNat (by omega)
  have hk27 := hrngh.1
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw tc) (by exact b5) (wp_ev (a := nw k) (by exact r1) (wp_ite (fun q => wp_pure (cn (no ?_))) fun q1 => ?_)))
  · exact fun z => q (by rw [z.1])
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw np) (by exact b6) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw nf) (by exact b7)
    (wp_ite (fun q => wp_pure (cn (no ?_))) fun q2 => ?_))))
  · have q : (nw nf).toNat ≤ (nw j).toNat := q
    exact fun z => by omega
  have q2 : ¬ (nw nf).toNat ≤ (nw j).toNat := q2
  have e5 : (nw np + nw nf).toNat = np + nf := by rw [BitVec.toNat_add]; omega
  refine wp_ite (fun q => wp_pure (cn (no ?_))) fun q3 => ?_
  · exact fun z => q (BitVec.eq_of_toNat_eq (by show (nw as.length).toNat = _; omega))
  have q3 : as.length = np + nf := by
    have := congrArg BitVec.toNat (Decidable.byContradiction q3 : nw as.length = nw np + nw nf)
    omega
  refine wp_ev (a := nw ls) (by exact r2) (wp_ev (a := w) (by exact w1) (wp_ev (a := lw) (by exact b8) (wp_popS ?_)))
  refine wp_seqI (Q := popQ _ _) (fun vs s1 => vs = lw :: nw ls :: nw nf :: nw np :: nw tc :: [nw as.length, I.V hd, tagW rr, nw sn, nw j, I.V c] ∧ s1 = s' ∧ (fs.atoms.lvls ls).length = nl) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => ?_
    · refine wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact l1) (wp_ev (a := nw nl) (by exact b9) (wp_ite (fun q => wp_pure (cn (no ?_))) fun q4 => wp_pure ⟨rfl, rfl, nw_inj l2 b4 (Decidable.byContradiction q4)⟩))
      exact fun z => q (by rw [z.2.2.2.1])
    · have q : nw ls = lw := Decidable.byContradiction q
      rw [← q] at b9
      exact wp_pure ⟨by rw [← q], rfl, nw_inj l2 b4 (Option.some.inj (l1.symm.trans b9))⟩
  rintro _ s1 ⟨rfl, rfl, q4⟩
  refine wp_ev (a := u) (by exact u1) (wp_ev (a := nw (fs.ct tc).kind) (by exact u2) (wp_ite (fun q => wp_pure (cn (no ?_))) fun q5 => ?_))
  · exact fun z => q (by rw [z.2.2.2.2.1]; rfl)
  have e6 := nw_toNat u5
  refine wp_ev (a := u) (by exact u1) (wp_ev (a := nw (fs.ct tc).arity) (by exact u4) (wp_ite (fun q => wp_pure (cn (no ?_))) fun q6 => ?_))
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
  refine wp_ev (a := p) (by exact p1) (wp_ev (a := I.V x) ?_ (wp_pure ⟨rfl, .inr ⟨x, hM.trans ?_, has x (List.mem_of_getElem? hx), rfl⟩⟩))
  · show ld32 C s1.mem ((p + nw np + nw j) <<< (2 : Nat)) = _
    rw [ea]; exact p3 _ _ hx
  · simp only [NM.L2.projRow, htb]
    rw [ite_eq_left ⟨nw_inj (by omega) (by omega) (Decidable.byContradiction q1), by omega, q3, q4,
      nw_inj (by omega) (by decide) (Decidable.byContradiction q5), by omega⟩, hx]


/-- What `m_projr` leaves: a reference to the field, or 0 with the stuck projection. -/
def ProjR (C : Ctx) (S : Name) (j : Nat) (A : Val) (m : W → W) (w : W) (σm : MSt) (I : IdMap) (fs : State) : Prop :=
  (w ≠ 0 ∧ RedR (.proj S j A) w σm I fs) ∨ (w = 0 ∧ ∃ v sn c, VOK fs v ∧ ld64 C m MXc = some (I.V v) ∧ fs.vals[v]? = some (.proj sn j c) ∧ VOK fs c ∧ Fact fs (.proj S j A) (absV fs v))

/-- **`m_projr`.** -/
theorem projr_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (hW : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs)
    {sn j : Nat} {r : W} {A : Val} (hsn : sn < 2 ^ 27) (hj : j < 2 ^ 32) (hr : RefM ty.pool.ms.at_ I fs r A) (hrea : Rea v0 fs (.proj (fs.atoms.name sn) j A)) :
    wp (Nm.l_m_projr C (nw sn) (nw j) r) (fun w s' => MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ProjR C (fs.atoms.name sn) j A s'.mem) w s') X s := by
  have hN := Nat.le_of_lt h.clk
  have hwf := h.wf
  unfold Nm.l_m_projr
  show wp (Nm.s_m_projr C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_projr]
  refine wp_retS ?_
  rw [Fd_mforce hctx]
  refine wp_callC hN (fun hc => M.force v0 _ b s.dec I fs r A (h.dec hc) hr hrea.sub) fun y s1 hc1 hw => ?_
  obtain ⟨ty1, I1, fs1, hm1, R, hR, hF⟩ := hw
  have hwf1 := hm1.pre.pre.wf
  have eN : fs1.atoms.name = fs.atoms.name := hm1.later.atoms.name
  have hFp : Fact fs1 (.proj (fs.atoms.name sn) j A) (.proj (fs.atoms.name sn) j R) := fun env q => .proj _ _ (hF env q)
  have hreaR := (hm1.rea hwf h.v0 hrea).fact hFp
  refine wp_popS (wp_seqI (fun ys s2 => s2 = s1 ∧ ys = [y, nw sn, nw j, r]) ?_ ?_)
  · -- a constructor cell
    have nx : (fun ys s2 => s2 = s1 ∧ ys = [y, nw sn, nw j, r]) [y, nw sn, nw j, r] s1 := ⟨rfl, rfl⟩
    refine wp_ite (fun q => ?_) fun _ => wp_pure nx
    obtain ⟨σm, mp, ep, sh, hle, hW1, hmp⟩ := hm1.pre.open H.ma
    have hR1 : RefM σm I1 fs1 y R := hR.mono hle (fun _ _ => rfl) (.refl _) hwf1
    have q := is_cell.mp q
    obtain ⟨i, z, hi, rfl, hσ⟩ : ∃ i z, i < 2 ^ 29 ∧ y = cref i ∧ σm i = some ⟨.cell R, z⟩ := by
      cases hR1 with
      | lit h1 h2 => omega
      | val hv hx => have := (hm1.pre.pre.v28 hv).2; rw [← hx] at this; omega
      | cell hi hx hs => exact ⟨_, _, hi, hx, hs⟩
    obtain ⟨hob, r1, r2, r3⟩ := hW1.at hσ
    have hhi := hW1.hi
    have r3 : i + z ≤ mp := r3
    rw [madr hi]
    rcases hob with ⟨-, hcl⟩ | ⟨c, ls, r0, as, Ds, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl, -⟩
    · obtain ⟨k, k0, k1⟩ : ∃ k, ld32 C s1.mem (MA i 0) = some k ∧ k ≠ 2 := by
        obtain ⟨k, _, k0, -, k1⟩ := hcl.kinds
        exact ⟨k, k0, by rcases k1 with ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl | rfl | rfl, -⟩ <;> decide⟩
      exact wp_ev (by exact k0) (wp_ite (fun q => absurd q k1) fun _ => wp_pure nx)
    refine wp_ev (by exact a0) (wp_ite (fun _ => ?_) fun _ => wp_pure nx)
    obtain ⟨w, w1, -, -, -, -, ⟨fl, w6, w7⟩, w8⟩ := H.ct.rd.row ty1 b s1 I1 fs1 sn hm1.pre.pre hsn
    refine wp_ev (a := nw c) (by show ld32 C s1.mem (MA i 0 + 4) = _; rw [MA4 hi]; exact a1) (wp_ev (by exact w1) (wp_ev (by exact w6) (wp_ite (fun _ => wp_pure nx) fun q1 => ?_)))
    cases htb : (fs1.ct sn).tbl with
    | none => exact absurd (w7.mpr htb) q1
    | some tb =>
    obtain ⟨tc, np, nf, nl⟩ := tb
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, lw, b8, b9⟩ := w8 tc np nf nl htb
    refine wp_ev (by exact w1) (wp_ev (by exact b5) (wp_ite (fun q2 => ?_) fun _ => wp_pure nx))
    obtain rfl : c = tc := nw_inj (by omega) (by omega) q2
    obtain ⟨u, u1, u2, u3, u4, u5, -⟩ := H.ct.rd.row ty1 b s1 I1 fs1 c hm1.pre.pre a6
    refine wp_ev (by exact u1) (wp_ev (by exact u2) (wp_ite (fun q3 => ?_) fun _ => wp_pure nx))
    have q3 : (fs1.ct c).kind = 5 := nw_inj (by omega) (by decide) q3
    have hal : as.length < 2 ^ 31 := by omega
    refine wp_ev (by exact w1) (wp_ev (by exact b6) (wp_ev (by exact w1) (wp_ev (by exact b7) (wp_ev (a := nw as.length) (by show ld32 C s1.mem (MA i 0 + 16) = _; rw [MA16 hi]; exact a4) (wp_ite (fun q4 => ?_) fun _ => wp_pure nx)))))
    have e1 := nw_toNat b2
    have e2 := nw_toNat b3
    have q4 : as.length = np + nf := by
      have := congrArg BitVec.toNat q4
      rw [nw_toNat (by omega), BitVec.toNat_add, e1, e2] at this; omega
    refine wp_ite (fun q5 => ?_) fun _ => wp_pure nx
    have q5 : j < nf := by rw [BitVec.lt_def, nw_toNat hj, e2] at q5; exact q5
    refine wp_ev (by exact u1) (wp_ev (by exact u4) (wp_ite (fun q6 => ?_) fun _ => wp_pure nx))
    have q6 : as.length ≤ (fs1.ct c).arity := by
      have q6 : (nw np + nw nf).toNat ≤ (nw (fs1.ct c).arity).toNat := q6
      rw [BitVec.toNat_add, e1, e2, nw_toNat u5] at q6; omega
    obtain ⟨l1, l2⟩ := H.ct.rd.len ty1 b s1 I1 fs1 ls hm1.pre.pre a7
    refine wp_ev (a := nw ls) (by show ld32 C s1.mem (MA i 0 + 8) = _; rw [MA8 hi]; exact a2) (wp_ev (by exact l1) (wp_ev (by exact w1) (wp_ev (by exact b8) (wp_ev (by exact b9) (wp_ite (fun q7 => ?_) fun _ => wp_pure nx)))))
    have q7 : (fs1.atoms.lvls ls).length = nl := nw_inj l2 b4 q7
    have hlt : np + j < as.length := by omega
    have hx : as[np + j]? = some as[np + j] := List.getElem?_eq_getElem hlt
    have hDl : as.length = Ds.length := a10.1
    have hD : Ds[np + j]? = some Ds[np + j] := List.getElem?_eq_getElem (by omega)
    refine wp_ev (a := as[np + j]) (by
      show ld32 C s1.mem (MA i 0 + 20 + (nw np + nw j) <<< (2 : Nat)) = _
      rw [MA20 hi, show nw np + nw j = nw (np + j) from (BitVec.ofNat_add _ _).symm, MA_idx (by omega)]; exact a5 _ _ hx) (wp_pure ?_)
    have hpn := hm1.pre.pin (Sx := Sx) (v0 := v0) (s' := s1) H.env H.ma hle hW1 hmp rfl rfl
    have hrx := a10.2 _ _ _ hx hD
    refine ⟨_, I1, fs1, hm1.trans hpn (Nat.le_refl _), .inl ⟨(hpn.pre.pre.ref32 hrx).2, _, hrx, hFp.trans ?_⟩⟩
    rw [← eN]
    exact proj_fact htb q5 (by omega) q7 q3 (by omega) hD
  rintro ys s2 ⟨rfl, rfl⟩
  -- the value
  rw [Fd_mrb hctx]
  refine wp_callC hc1 (fun hc => M.rb v0 _ b s2.dec I1 fs1 y R (hm1.dc.ini h.v0 hc) hR hreaR.sub) fun w s3 hc3 hw => ?_
  obtain ⟨ty3, I3, fs3, hm3, c, hc, rfl, hce⟩ := hw
  have hm13 := hm1.dc.trans hm3 (Nat.le_refl _)
  have eN3 : fs3.atoms.name = fs.atoms.name := hm13.later.atoms.name
  have hwf3 := hm3.pre.pre.wf
  have hFc : Fact fs3 (.proj (fs.atoms.name sn) j A) (.proj (fs3.atoms.name sn) j (absV fs3 c)) := by
    rw [eN3]
    exact (hFp.later hm3.later hwf1).trans fun env q => .proj _ _ (hce env q).red
  have hr3 : fs3.vals[c]? = some (fs3.vals[c]'hc.2) := Array.getElem?_eq_getElem hc.2
  generalize fs3.vals[c]'hc.2 = rr at hr3
  obtain ⟨t1, -⟩ := hm3.pre.pre.vtag hc.1 hr3
  refine wp_ev (by exact t1) (wp_popS (wp_seqI (fun ys s4 => s4 = s3 ∧ ys = [tagW rr, I3.V c, y, nw sn, nw j, r] ∧ tagW rr ≠ 4 ∧ tagW rr ≠ 5) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨rfl, rfl, ?_⟩) fun _ => ?_
    · constructor <;> intro e <;> rw [e] at q <;> exact absurd q (by decide)
    -- a string or a byte array: the general evaluation
    refine wp_callC hc3 (fun _ => proj_eng H.env hm3.dc.pre.pre hsn hj hc) fun x s4 hc4 hw => ?_
    obtain ⟨v, fs4, I4, ty4, ⟨h1, h2, rfl⟩, h4⟩ := hw
    obtain ⟨-, -, ev⟩ := NM.L2.projG hwf3 hm3.pre.pre.cok hc h1
    have hm4 := hm13.dc.trans (MStep.eng (Sx := Sx) (v0 := v0) hm3.dc.pre h4 (.move (Mv.intern (r := .proj sn j c) hwf3 hm3.pre.pre.cok hc rfl (by intro q; exact nomatch q) h1))) (Nat.le_refl _)
    have hF4 : Fact fs4 (.proj (fs.atoms.name sn) j A) (absV fs4 v) := by rw [ev, ← Later.absV (.of_le h4.le) hwf3 hc.2, show fs3.atoms.name = fs4.atoms.name from (Later.of_le h4.le).atoms.name.symm] at *; exact hFc.later (.of_le h4.le) hwf3
    rw [Fd_whnfg hctx]
    refine wp_popS (wp_seqS ?_)
    refine wp_callC hc4 (fun hc => whnfg_step (Sx := Sx) (hm4.dc.ini h.v0 hc) hW h2 ((hm4.rea hwf h.v0 hrea).fact hF4)) fun w s5 _ hw => ?_
    obtain ⟨ty5, I5, fs5, hm5, x, hx, rfl, hxf⟩ := hw
    refine wp_pure (wp_pure ⟨ty5, I5, fs5, hm4.dc.trans hm5 (Nat.le_refl _), .inl ⟨(hm5.pre.pre.ref32 (.val (σ := ty5.pool.ms.at_) hx rfl)).2, _, .val hx rfl, (hF4.later hm5.later hm4.pre.pre.wf).trans hxf⟩⟩)
  rintro ys s4 ⟨rfl, rfl, t45⟩
  refine wp_call ((projcore_wp H hm3.dc.pre.pre hc hsn hj hr3 t45).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s5 ⟨rfl, hx⟩
  refine wp_ite (fun q => ?_) fun q => wp_pure ?_
  · -- the stuck projection
    subst q
    refine wp_popS (wp_seqS (wp_call ((proj_eng H.env hm3.dc.dc.pre.pre hsn hj hc).imp ?_ fun _ _ _ x => wp_throw x)))
    rintro x s5 ⟨v, fs5, I5, ty5, ⟨h1, h2, rfl⟩, h4⟩
    obtain ⟨-, -, ev⟩ := NM.L2.projG hwf3 hm3.pre.pre.cok hc h1
    have hm4 := hm13.dc.dc.trans (MStep.eng (Sx := Sx) (v0 := v0) hm3.dc.dc.pre h4 (.move (Mv.intern (r := .proj sn j c) hwf3 hm3.pre.pre.cok hc rfl (by intro q; exact nomatch q) h1))) (Nat.le_refl _)
    obtain ⟨dX, kX⟩ := MPre.mx (Sx := Sx) (v0 := v0) H hm4.pre (I5.V v)
    refine wp_pure (wp_st64 dX (wp_pure ?_))
    obtain ⟨k1, ty6, k2⟩ := kX { s5 with mem := upd1 s5.mem MXc (I5.V v) } rfl rfl
    have hrw := (NM.L2.internV_spec hwf3 (r := .proj sn j c) hc (by intro q; exact nomatch q) h1).2.2.1
    refine ⟨ty6, I5, fs5, hm4.trans k2 (Nat.le_refl _), .inr ⟨rfl, v, sn, c, h2, k1, hrw, (Later.of_le h4.le).vok hc, ?_⟩⟩
    · rw [ev]; exact hFc.later (.of_le h4.le) hwf3
  · rcases hx with ⟨h0, -⟩ | ⟨x, h1, h2, rfl⟩
    · exact absurd h0 q
    · exact ⟨ty3, I3, fs3, hm13.dc, .inl ⟨q, _, .val h2 rfl, hFc.trans (proj_fact2 hwf3 hc h1)⟩⟩

/-- **`m_proj`**: a projection node under an environment. -/
theorem proj_node_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (hW : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs)
    {a sn j x ii : Nat} {l : List Val} {e : W} (ha : a < fs.nodes.size) (hri : RowIs fs.nodes a (.proj sn j x))
    (he : EnvM ty.pool.ms.at_ I fs e ii l) (hrea : Rea v0 fs (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)) :
    wp (Nm.l_m_proj C (I.N a) e) (fun w s' => MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ProjR C (fs.atoms.name sn) j (clo (absN fs.atoms fs.nodes x) (fs.atoms.inst ii) l) s'.mem) w s') X s := by
  have hN := Nat.le_of_lt h.clk
  have hwf := h.wf
  -- the row of the node, in every state
  have row : ∀ {ty' : Gh} {b' : W} {s' : St σ} {I' : IdMap} {fs' : State}, fs'.nodes = fs.nodes → EPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs' →
      NRow C s'.mem I' nn (I'.N a) (.proj sn j x) ∧ absN fs'.atoms fs'.nodes a = .proj (fs'.atoms.name sn) j (absN fs'.atoms fs'.nodes x) ∧ x < a := fun {ty' b' s' I' fs'} e q => by
    obtain ⟨r, h1, h2, h3, -, e1, h4, h5⟩ := q.nodeR (a := a) (by rw [e]; exact ha)
    obtain ⟨e2, h6, h7⟩ := hri
    rw [e, h6] at h4
    obtain rfl := Option.some.inj h4
    rw [h7] at h5; subst h5
    exact ⟨h1, h2, h3 x (List.mem_singleton.mpr rfl)⟩
  obtain ⟨⟨-, w1, w2, w3, hsn, hj, -⟩, hab, hx⟩ := row rfl h.pre.pre
  rw [hab] at hrea
  have hrp : Rea v0 fs (.proj (fs.atoms.name sn) j (clo (absN fs.atoms fs.nodes x) (fs.atoms.inst ii) l)) := hrea.feqv fun _ _ => NM.clo_proj _ _ _ _ _
  unfold Nm.l_m_proj
  show wp (Nm.s_m_proj C _ _).1 _ _ _
  dsimp only [Nm.s_m_proj]
  refine wp_ev (by exact w2) (wp_retS ?_)
  rw [Fd_mref hctx]
  refine wp_callC hN (fun hc => m_ref_wp (Sx := Sx) H (h.dec hc) (Nat.lt_trans hx ha) he hrp.sub) fun w s1 hc1 hw => ?_
  obtain ⟨ty1, I1, fs1, hm1, R, hR, hF⟩ := hw
  obtain ⟨⟨-, u1, -, u3, -, -, -⟩, -, -⟩ := row hm1.nodes hm1.pre.pre
  have eN : I1.N a = I.N a := by rw [hm1.ext.N]
  rw [eN] at u1 u3
  have eS : fs1.atoms.name = fs.atoms.name := hm1.later.atoms.name
  refine wp_ev (by exact u1) (wp_ev (by exact u3) (wp_popS ?_))
  show wp ((Fd C Nm.prog _ [nw sn, nw j, w]).call _ _) _ _ _
  rw [show Fd (σ := σ) C Nm.prog (nm [109, 95, 112, 114, 111, 106, 114]) [nw sn, nw j, w] = Nm.l_m_projr C (nw sn) (nw j) w from by unfold Fd; rw [Nm.F_m_projr hctx]; rfl]
  have hFp : FEqv fs1 (.proj (fs.atoms.name sn) j (clo (absN fs.atoms fs.nodes x) (fs.atoms.inst ii) l)) (.proj (fs.atoms.name sn) j R) := fun env q => NM.Eqv.proj (hF env q)
  refine wp_callC hc1 (fun hc => projr_wp H hW M (hm1.dc.ini h.v0 hc) hsn hj hR (by rw [eS]; exact (hm1.rea hwf h.v0 hrp).feqv hFp)) fun w2 s2 _ hw => wp_pure ?_
  obtain ⟨ty2, I2, fs2, hm2, hw⟩ := hw
  rw [eS] at hw
  have hFl := (hFp.later hm2.later).fact
  refine ⟨ty2, I2, fs2, hm1.dc.trans hm2 (Nat.le_refl _), hw.imp (fun ⟨a1, R', a2, a3⟩ => ⟨a1, R', a2, hFl.trans a3⟩) fun ⟨a1, v, sn', c, a2, a3, a4, a5, a6⟩ => ⟨a1, v, sn', c, a2, a3, a4, a5, hFl.trans a6⟩⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.projcore_wp
#print axioms ConPanqueque.Lift.Stores.proj_fact2
#print axioms ConPanqueque.Lift.Stores.proj_node_wp
