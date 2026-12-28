import ConPanqueque.Lift.Trial.FastTy

/-!
# Trial: `proj_class`

**`projcls_wp`**: the class of a projection from the type of the field, read from the table of the structure.  Nothing is written.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State M NRec VRec NEnt FRec nodeRow sortOf stripPi stripApp projTC2 bodyTC2 famTC2)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **The table of a structure**: the types of its fields, in the pool. -/
def BodRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 →
    ∃ w fl, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 16 = 0 ↔ (fs.ct c).tbl = none) ∧
      ∀ tc np nf nl, (fs.ct c).tbl = some (tc, np, nf, nl) → nf < 2 ^ 32 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 88) = some (nw nf) ∧
        ∃ off, ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 96) = some (nw (fs.ct c).bodies.length) ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 100) = some (nw off) ∧
          off + (fs.ct c).bodies.length < 2 ^ 28 ∧
          ∀ (k : Nat) bn, (fs.ct c).bodies[k]? = some bn → ld32 C s.mem (103079215104 + nw (off + k) <<< (2 : Nat)) = some (I.N bn) ∧ bn < nn

theorem EPre.N_ne (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : I.N n ≠ 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact hM.idr.N_ne n hn

set_option maxHeartbeats 4000000 in
/-- **`proj_class`** is `projTC2`. -/
theorem projcls_wp (hctx : CtxOK C Nm.prog Nm.exns) (hcmp : cmp.OK) (hNv : NeverAt L) (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hB : BodRd L T nn)
    (h : EPre L T nn ty b s I fs) {S i : Nat} (hS : S < 2 ^ 27) (hi : i < 2 ^ 32) :
    wp (Fd C Nm.prog (nm [112, 114, 111, 106, 95, 99, 108, 97, 115, 115]) [nw S, nw i])
      (fun x s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ x = tri (projTC2 cmp fs S i)) X s := by
  unfold Fd; rw [Nm.F_proj_class hctx]
  show wp (Nm.l_proj_class C (nw S) (nw i)) _ _ _
  dsimp only [Nm.l_proj_class, Nm.s_proj_class]
  obtain ⟨w, fl, w1, w2, w3, w4⟩ := hB ty b s I fs S h hS
  have now : ∀ {o : Option Bool} {s' : St σ}, projTC2 cmp fs S i = o → s'.mem = s.mem → s'.ffi = s.ffi → s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ tri o = tri (projTC2 cmp fs S i) :=
    fun q m f => ⟨m, f, by rw [q]⟩
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact w2) (wp_ite (fun q => wp_pure (now (o := none) ?_ rfl rfl)) fun q => ?_))
  · unfold NM.L2.projTC2; rw [w3.mp q]
  obtain ⟨⟨tc, np, nf, nl⟩, ht⟩ : ∃ q, (fs.ct S).tbl = some q := by
    cases z : (fs.ct S).tbl with
    | none => exact absurd (w3.mpr z) q
    | some q => exact ⟨q, rfl⟩
  clear q w3 w2
  obtain ⟨n1, n2, off, n3, n4, n5, n6⟩ := w4 _ _ _ _ ht
  have le : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → (nw x ≤ nw y ↔ x ≤ y) := fun hx hy => by
    show (nw _).toNat ≤ (nw _).toNat ↔ _; rw [nw_toNat hx, nw_toNat hy]
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw nf) (by exact n2) (wp_ite (fun q => wp_pure (now (o := none) ?_ rfl rfl)) fun q => ?_))
  · have q := (le n1 hi).mp q
    unfold NM.L2.projTC2; rw [ht]; dsimp only; rw [ite_eq_right (Nat.not_lt.mpr q)]
  have k1 : i < nf := Nat.lt_of_not_le fun e => q ((le n1 hi).mpr e)
  clear q
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct S).bodies.length) (by exact n3) (wp_ite (fun q => wp_pure (now (o := none) ?_ rfl rfl)) fun q => ?_))
  · have q := (le (by omega) hi).mp q
    unfold NM.L2.projTC2; rw [ht]; dsimp only; rw [ite_eq_left k1, List.getElem?_eq_none q]
  have k2 : i < (fs.ct S).bodies.length := Nat.lt_of_not_le fun e => q ((le (by omega) hi).mpr e)
  clear q
  have hbn : (fs.ct S).bodies[i]? = some ((fs.ct S).bodies[i]'k2) := List.getElem?_eq_getElem k2
  generalize (fs.ct S).bodies[i]'k2 = bn at hbn
  obtain ⟨b1, b3⟩ := n6 i bn hbn
  have e0 : projTC2 cmp fs S i = bodyTC2 cmp fs (stripPi fs (bn + 1) bn 0).1 := by
    unfold NM.L2.projTC2; rw [ht]; dsimp only; rw [ite_eq_left k1, hbn]
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw off) (by exact n4) (wp_ev (a := I.N bn) (by show ld32 C s.mem (103079215104 + (nw off + nw i) <<< (2 : Nat)) = _; rw [nw_add]; exact b1)
    (wp_ite (fun q => absurd q (h.N_ne b3)) fun _ => ?_)))
  refine wp_retS (wp_seqS (strip_pi_wp h b3 (fun N _ => [N, nw S, nw i]) (fun _ _ _ => rfl) (fun _ _ => rfl) (d := 0) fun s1 r d m1 f1 c1 hstrip hr _ => ?_))
  rw [hstrip] at e0
  dsimp only at e0
  have hrn : r < nn := Nat.lt_of_le_of_lt hr b3
  obtain ⟨en, g0, g1, g2⟩ := sort_node h hrn
  refine wp_ev (a := nw (tagN en.row)) (by show ld8 C s1.mem _ = _; rw [m1]; exact g1) ?_
  rcases g2 with ⟨g3, g4⟩ | ⟨u, g3, g4, -⟩
  case inr =>
    exact wp_ite (fun _ => wp_pure (now (o := some false) (e0.trans (by unfold NM.L2.bodyTC2; rw [g4])) m1 f1)) fun q => absurd g3 q
  refine wp_ite (fun q => absurd q g3) fun _ => ?_
  have h1 : EPre L T nn ty b s1 I fs := h.at m1 f1
  refine wp_popS (wp_seqS (strip_app_wp h1 hrn (fun N D => [D, N, nw S, nw i]) (fun _ _ _ => rfl) (fun _ _ => rfl) (d := 0) fun s2 hd n m2 f2 c2 happ hhd hn => ?_))
  have e0 : projTC2 cmp fs S i = (match nodeRow fs hd with | some (.const c _) => famTC2 cmp fs c n | _ => none) := by
    rw [e0]; unfold NM.L2.bodyTC2; rw [g4]; dsimp only; rw [happ]; rfl
  have m2 := m2.trans m1; have f2 := f2.trans f1
  have hdn : hd < nn := Nat.lt_of_le_of_lt hhd hrn
  have hnn := h.nsz.2
  have hn : n < 2 ^ 32 := by omega
  have h2 : EPre L T nn ty b s2 I fs := h.at m2 f2
  obtain ⟨eh, -, hr1, hw, -, -⟩ := h2.node hdn
  obtain ⟨u1, u2, u3⟩ := hw.tg
  rw [hr1] at e0
  refine wp_ev (a := nw (tagN eh.row)) (by exact u1) (wp_seqI (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ projTC2 cmp fs S i = none) (wp_ite (fun q => ?_) fun q => ?_)
    fun _ s' ⟨m, f, q⟩ => wp_pure (now (o := none) q m f))
  case refine_2 =>
    refine wp_pure ⟨m2, f2, ?_⟩
    rw [e0]
    cases z : eh.row with
    | const c ls => rw [z] at q; exact absurd rfl q
    | _ => rfl
  obtain ⟨c, ls, er⟩ : ∃ c ls, eh.row = .const c ls := by
    have q := (nw_lit u2 (by decide)).mp (show nw (tagN eh.row) = nw 3 from q)
    cases z : eh.row with
    | const c ls => exact ⟨c, ls, rfl⟩
    | lit k x => rw [z] at q; have := u3 k x z; simp only [tagN] at q; omega
    | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
  rw [er] at hw e0
  dsimp only at e0
  have hc := hw.2.2.2.1
  obtain ⟨w', x1, x2, x3, x4, x5, -⟩ := hCt.row ty b s2 I fs c h2 hc
  refine wp_ev (a := nw c) (by exact hw.2.1) (wp_ev (a := w') (by exact x1) (wp_ev (a := nw (fs.ct c).kind) (by exact x2) (wp_ite (fun q => ?_) fun q => ?_)))
  case refine_2 =>
    have k0 : (fs.ct c).kind = 0 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
    exact wp_pure ⟨m2, f2, by rw [e0]; unfold NM.L2.famTC2; rw [ite_eq_left k0]⟩
  have k0 : (fs.ct c).kind ≠ 0 := fun e => q (by rw [e]; rfl)
  clear q
  obtain ⟨w'', p, v1, -, -, -, -, v6, v7, -⟩ := hG ty b s2 I fs c h2 hc k0
  obtain rfl : w' = w'' := Option.some.inj (x1.symm.trans v1)
  refine wp_ev (a := w') (by exact x1) (wp_ev (a := nw (fs.ct c).arity) (by exact x4) (wp_ite (fun q => ?_) fun q => ?_))
  case refine_2 =>
    exact wp_pure ⟨m2, f2, by rw [e0]; unfold NM.L2.famTC2; rw [ite_eq_right k0, ite_eq_right fun e => q (by show nw n = _; rw [e])]⟩
  have k3 : n = (fs.ct c).arity := nw_inj hn x5 q
  have e0 : projTC2 cmp fs S i = (match (fs.ct c).res with | some rs => if cmp.never fs.atoms rs then some false else none | none => none) := by
    rw [e0]; unfold NM.L2.famTC2; rw [ite_eq_right k0, ite_eq_left k3]; rfl
  refine wp_ev (a := w') (by exact x1) ?_
  cases z : (fs.ct c).res with
  | none => exact wp_ev (a := 4294967295) (by exact v6 z) (wp_ite (fun q => absurd rfl q) fun _ => wp_pure ⟨m2, f2, by rw [e0, z]⟩)
  | some rs =>
    obtain ⟨r1, r2, r3⟩ := v7 rs z
    rw [z] at e0
    dsimp only at e0
    refine wp_ev (a := nw rs) (by exact r1) (wp_ite (fun _ => ?_) fun q => absurd (nw_inj (b := 4294967295) (by omega) (by decide) (Decidable.byContradiction q)) (by omega))
    refine wp_popS (wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => hNv s2.dec fs.atoms rs h2.lrep r3) ?_)
    rintro x s3 - ⟨m3, f3, q3⟩
    have hz : cmp.never fs.atoms rs = (fs.atoms.lvl rs).isNeverZero := hcmp.never _ _ r3
    refine wp_ite (fun q => wp_pure ⟨m3.trans m2, f3.trans f2, ?_⟩) fun q => wp_pure (now (o := some false) ?_ (m3.trans m2) (f3.trans f2))
    · rw [e0, hz, q3.mp q]; rfl
    · have : (fs.atoms.lvl rs).isNeverZero = true := by
        cases z : (fs.atoms.lvl rs).isNeverZero with
        | true => rfl
        | false => exact absurd (q3.mpr z) q
      rw [e0, hz, this]; rfl
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.projcls_wp
