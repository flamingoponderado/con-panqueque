import ConPanqueque.Lift.Trial.FastRd

/-!
# Trial: `type_class_node` and `applied_type_class`

**`atcAt`**: the readers of the class of a type, closed by induction on the clock.  A type node is read in a frame or (for the type of a
constant) without one: `frW`, `slR`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State M NRec VRec NEnt FRec nodeRow rowD frLookup peelN sortOf peelSort stripPi stripApp domAt mbind atomM
  zcl2 headTC2 varTC2 leafTC2 typeNode2 typeLeaf2 headLeaf2 atc2 isAppN resAt finst rowD_of VOK)

variable {σ : Type}

theorem tagW_app {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 11) : ∃ hd as, r = .app hd as := by
  cases r with
  | app hd as => exact ⟨hd, as, rfl⟩
  | lit k x =>
    have h1 := h.1; have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 11 from q)
    rw [nw_toNat (by omega), show (11 : W).toNat = 11 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

theorem tagW_var {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 7) : ∃ l vt, r = .var l vt := by
  cases r with
  | var l vt => exact ⟨l, vt, rfl⟩
  | lit k x =>
    have h1 := h.1; have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 7 from q)
    rw [nw_toNat (by omega), show (7 : W).toNat = 7 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

theorem tagW_thunk {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 13) : ∃ nd f, r = .thunk nd f := by
  cases r with
  | thunk nd f => exact ⟨nd, f, rfl⟩
  | lit k x =>
    have h1 := h.1; have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 13 from q)
    rw [nw_toNat (by omega), show (13 : W).toNat = 13 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

theorem tagW_lam {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 8) : ∃ nd f, r = .lam nd f := by
  cases r with
  | lam nd f => exact ⟨nd, f, rfl⟩
  | lit k x =>
    have h1 := h.1; have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 8 from q)
    rw [nw_toNat (by omega), show (8 : W).toNat = 8 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

theorem tagW_proj {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 12) : ∃ S i v, r = .proj S i v := by
  cases r with
  | proj S i v => exact ⟨S, i, v, rfl⟩
  | lit k x =>
    have h1 := h.1; have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 12 from q)
    rw [nw_toNat (by omega), show (12 : W).toNat = 12 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

/-- The class of a head applied to `m` arguments. -/
def headR (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (m : Nat) : VRec → M (Option Bool)
  | .const c ls => headTC2 ops io cmp c ls m
  | .var _ ty => varTC2 ops cmp ty m
  | _ => fun s => .ok (none, s)

/-- The word of a frame that may be missing. -/
def frW (I : IdMap) : Option Nat → W
  | none => 0
  | some f => I.F f

/-- The reader at the slots of such a frame. -/
def slR (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat) : Option Nat → Nat → Nat → M (Option Bool)
  | none, _, _ => fun s1 => .ok (none, s1)
  | some f, j, m => fun s1 => if frLookup s1 f j = 0 then .ok (none, s1) else atc2 ops io cmp k (frLookup s1 f j) m s1

/-- The frame is there, and its slots are below `v`. -/
def FrB (fs : State) (v : Nat) (o : Option Nat) : Prop := ∀ f, o = some f → ∃ fr, fs.frames[f]? = some fr ∧ ∀ x ∈ fr.slots, x < v

theorem ArOK.up {fs fs' : State} (h : ArOK fs) (hu : UpS fs fs') : ArOK fs' := fun c h1 h2 n h3 => by
  rw [hu.le.ct] at h2 h3 ⊢; rw [hu.peelN]; exact h c h1 h2 n h3

theorem frLookup_mem {fs : State} {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (j : Nat) : frLookup fs f j = 0 ∨ frLookup fs f j ∈ fr.slots := by
  unfold NM.L2.frLookup; rw [NM.L2.kidsF_of hf]
  cases h : fr.slots[j]? with
  | none => exact .inl rfl
  | some x => exact .inr (List.mem_of_getElem? h)

theorem domAt_zero {fs : State} {n dm : Nat} (h : domAt fs 0 n = some dm) : ∃ b, nodeRow fs n = some (.pi dm b) := by
  rw [domAt] at h
  split at h
  · rename_i a b e; injection h with h; exact ⟨b, by rw [← h]; exact e⟩
  · exact nomatch h

theorem domAt_succ {fs : State} {k n dm : Nat} (h : domAt fs (k + 1) n = some dm) : ∃ a b, nodeRow fs n = some (.pi a b) ∧ domAt fs k b = some dm := by
  rw [domAt] at h
  split at h
  · rename_i a b e; exact ⟨a, b, e, h⟩
  · exact nomatch h

/-- The binders that were passed have their domains. -/
theorem stripPi_dom {fs : State} : ∀ K n c r d, stripPi fs K n c = (r, d) → ∀ k, k + c < d → ∃ dm, domAt fs k n = some dm
  | 0, n, c, r, d, h, k, hk => by obtain ⟨-, rfl⟩ := Prod.mk.inj h; omega
  | K + 1, n, c, r, d, h, k, hk => by
    rw [stripPi] at h
    split at h
    · rename_i a b e
      cases k with
      | zero => exact ⟨a, by rw [domAt, e]⟩
      | succ k => rw [domAt, e]; exact stripPi_dom K b (c + 1) r d h k (by omega)
    · obtain ⟨-, rfl⟩ := Prod.mk.inj h; omega

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

variable (io cmp L T nn) in
def AtcAt (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v n : Nat), s.clock < N → EPre L T nn ty b s I fs → ArOK fs → VOK fs v → n ≤ 2 ^ 32 →
    wp (Fd C Nm.prog (nm [97, 112, 112, 108, 105, 101, 100, 95, 116, 121, 112, 101, 95, 99, 108, 97, 115, 115]) [I.V v, nw n])
      (CRes L T nn ty b s I fs fun r fs' => ∀ k, v < k → atc2 ops io cmp k v n fs = .ok (r, fs')) X s

variable (io cmp L T nn) in
def TcnAt (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (t i v : Nat) (o : Option Nat), s.clock < N → EPre L T nn ty b s I fs → ArOK fs → t < nn → i < fs.atoms.nin →
    FrB fs v o →
    wp (Fd C Nm.prog (nm [116, 121, 112, 101, 95, 99, 108, 97, 115, 115, 95, 110, 111, 100, 101]) [I.N t, I.N t, nw i, frW I o])
      (CRes L T nn ty b s I fs fun r fs' => ∀ k, v ≤ k → typeNode2 ops io cmp (slR ops io cmp k o) t i fs = .ok (r, fs')) X s

theorem nw_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a < nw b ↔ a < b := by
  show (nw a).toNat < (nw b).toNat ↔ _; rw [nw_toNat ha, nw_toNat hb]

theorem EPre.v0 (h : EPre L T nn ty b s I fs) : I.V 0 = 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact hM.v0

theorem EPre.V_eq0 (h : EPre L T nn ty b s I fs) {x : Nat} (hx : x < fs.vals.size) (e : I.V x = 0) : x = 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  refine Decidable.byContradiction fun q => ?_
  have := hM.st.vf.ids.V_lo x (Nat.pos_of_ne_zero q) hx
  rw [e] at this; have e : (0 : W).toNat = 0 := rfl; omega

theorem EPre.F_ne (h : EPre L T nn ty b s I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) : I.F f ≠ 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨-, i1, i2, i3⟩ := hM.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  intro e; rw [e] at i1 i2; have : (0 : W).toNat = 0 := rfl; omega

/-- `fr_lookup` in the engine. -/
theorem lookup_eng (h : EPre L T nn ty b s I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (i : W) :
    wp (Nm.l_fr_lookup C (I.F f) i) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = I.V (frLookup fs f i.toNat)) X s := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact fr_lookup_wp hM hp.evm.far hf i

theorem Fhead (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hIn : InstAt L io IP)
    (h : EPre L T nn ty b s I fs) (hAr : ArOK fs) {c ls n : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hn : n < 2 ^ 33) :
    wp (Fd C Nm.prog (nm [104, 101, 97, 100, 95, 116, 121, 112, 101, 95, 99, 108, 97, 115, 115]) [nw c, nw ls, nw n])
      (CRes L T nn ty b s I fs fun r fs' => headTC2 ops io cmp c ls n fs = .ok (r, fs')) X s := by
  unfold Fd; rw [Nm.F_head_type_class hctx]; exact head_wp hops hio hV hZ hCt hG hIn h hAr hc hls hn

theorem Fvar (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (h : EPre L T nn ty b s I fs) {v n : Nat} (hv : VOK fs v) (hn : n < 2 ^ 33) :
    wp (Fd C Nm.prog (nm [118, 97, 114, 95, 97, 112, 112, 108, 105, 101, 100, 95, 99, 108, 97, 115, 115]) [I.V v, nw n])
      (CRes L T nn ty b s I fs fun r fs' => varTC2 ops cmp v n fs = .ok (r, fs')) X s := by
  unfold Fd; rw [Nm.F_var_applied_class hctx]; exact var_wp hops hV hZ h hv hn

set_option maxHeartbeats 4000000 in
theorem tcn_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hIn : InstAt L io IP)
    {N : Nat} (hA : AtcAt io cmp L T nn N) : TcnAt io cmp L T nn (N + 1) := by
  intro ty b s I fs t i v o hlt h hAr ht hi hfr
  have hN : s.clock ≤ N := Nat.le_of_lt_succ hlt
  unfold Fd; rw [Nm.F_type_class_node hctx]
  show wp (Nm.l_type_class_node C (I.N t) (I.N t) (nw i) (frW I o)) _ _ _
  dsimp only [Nm.l_type_class_node, Nm.s_type_class_node]
  refine wp_retS (wp_seqS (strip_pi_wp h ht (fun N D => [D, I.N t, N, nw i, frW I o]) (fun _ _ _ => rfl) (fun _ _ => rfl) (d := 0) fun s1 r d m1 f1 c1 hstrip hr _ => ?_))
  have hrn : r < nn := Nat.lt_of_le_of_lt hr ht
  obtain ⟨en, g0, g1, g2⟩ := sort_node h hrn
  have leaf0 : ∀ {l : NM.L2.TLeaf2}, typeLeaf2 fs t = l → (∀ j m, l ≠ .slot j m) → ∀ k, typeNode2 ops io cmp (slR ops io cmp k o) t i fs = leafTC2 ops io cmp i l fs := by
    intro l e hne k
    unfold typeNode2; rw [e]
    cases l with
    | slot j m => exact absurd rfl (hne j m)
    | _ => rfl
  refine wp_ev (a := nw (tagN en.row)) (by show ld8 C s1.mem _ = _; rw [m1]; exact g1) ?_
  rcases g2 with ⟨g3, g4⟩ | ⟨u, g3, g4, -⟩
  case inr =>
    refine wp_ite (fun _ => wp_pure (CRes.now (r := some false) h (fun k _ => ?_) m1 f1)) fun q => absurd g3 q
    rw [leaf0 (l := .never) (by unfold typeLeaf2; rw [hstrip]; dsimp only; rw [g4]) (fun _ _ e => nomatch e)]; rfl
  refine wp_ite (fun q => absurd q g3) fun _ => ?_
  have tl : typeLeaf2 fs t = headLeaf2 fs t d r := by unfold typeLeaf2; rw [hstrip]; dsimp only; rw [g4]
  clear g0 g1 g3
  have h1 : EPre L T nn ty b s1 I fs := h.at m1 f1
  refine wp_popS (wp_seqS (strip_app_wp h1 hrn (fun N D => [N, D, nw d, I.N t, I.N r, nw i, frW I o]) (fun _ _ _ => rfl) (fun _ _ => rfl) (d := 0) fun s2 hd' m m2 f2 c2 happ hhd hm => ?_))
  have m2 := m2.trans m1; have f2 := f2.trans f1
  have hdn : hd' < nn := Nat.lt_of_le_of_lt hhd hrn
  have hnn := h.nsz.2
  have hm : m ≤ 2 ^ 32 := by omega
  have h2 : EPre L T nn ty b s2 I fs := h.at m2 f2
  have hN2 : s2.clock ≤ N := by omega
  obtain ⟨eh, -, hr1, hw, -, ha⟩ := h.node hdn
  obtain ⟨u1, u2, u3⟩ := hw.tg
  have hl : headLeaf2 fs t d r = match some eh.row with
      | some (.const c ls) => .const c ls m
      | some (.bvar i) => if i < d then (match domAt fs (d - 1 - i) t with | some dm => .bound dm m | none => .unk) else .slot (i - d) m
      | _ => .unk := by
    unfold headLeaf2; rw [happ]; dsimp only; rw [hr1]
    all_goals (cases eh.row <;> rfl)
  rw [← m2] at u1 hw
  refine wp_ev (a := nw (tagN eh.row)) (by exact u1) (wp_popS (wp_seqI (fun vs s' => s2 = s' ∧ vs = [nw (tagN eh.row), I.N hd', nw m, nw d, I.N t, I.N r, nw i, frW I o] ∧
    ∀ c ls, eh.row ≠ .const c ls) ?_ ?_))
  · -- a constant
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun c ls e => q (by rw [e]; rfl)⟩
    obtain ⟨c, ls, er⟩ : ∃ c ls, eh.row = .const c ls := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN eh.row) = nw 3 from q)
      cases z : eh.row with
      | const c ls => exact ⟨c, ls, rfl⟩
      | lit k x => rw [z] at q; have := u3 k x z; simp only [tagN] at q; omega
      | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
    rw [er] at hw ha hl
    refine wp_ev (a := nw ls) (by exact hw.2.2.1) (wp_callC (N := N) hN2 (fun _ => lsinst_eng hops hV h2.dec ha hi) ?_)
    rintro _ s3 hc3 ⟨l', a1, ty1, y1, rfl, y2, y3, y4, y5⟩
    have y5 : EStep L T nn ty b s2.mem s2.ffi I fs ty1 s3 I { fs with atoms := a1 } := y5
    obtain ⟨e3, -, q1, q2, -⟩ := y5.pre.node hdn
    have q3 : e3.row = .const c ls := by
      have : nodeRow fs hd' = some e3.row := q1
      rw [hr1, er] at this; exact (Option.some.inj this).symm
    rw [q3] at q2
    refine wp_ev (a := nw c) (by exact q2.2.1) (wp_popS (wp_callC (N := s3.clock) (Nat.le_refl _) (fun _ =>
      Fhead hctx hops hio hV hZ hCt hG hIn y5.pre.dec (hAr.up (UpS.atoms y3)) q2.2.2.2.1 y4 (Nat.lt_of_le_of_lt hm (by decide))) ?_))
    intro w s4 _ q
    refine wp_pure ?_
    have q := ERes.after (s1 := s3.dec) (show EStep L T nn ty b s.mem s.ffi I fs ty1 s3.dec I _ by rw [m2, f2] at y5; exact y5.at rfl rfl) q
    refine q.imp fun r fs' _ ⟨q4, q5⟩ => ⟨fun k _ => ?_, q5⟩
    rw [leaf0 (tl.trans hl) (fun _ _ e => nomatch e)]
    exact (mbind_eq (atomM_eq y1)).trans q4
  rintro _ _ ⟨rfl, rfl, hnc⟩
  refine wp_seqI (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∀ k, typeNode2 ops io cmp (slR ops io cmp k o) t i fs = .ok (none, fs)) (wp_ite (fun q => ?_) fun q => ?_)
    fun _ _ ⟨m1, f1, q⟩ => wp_pure (CRes.now (r := none) h (fun k _ => q k) m1 f1)
  case refine_2 =>
    refine wp_pure ⟨m2, f2, fun k => ?_⟩
    have e : typeLeaf2 fs t = .unk := by
      rw [tl, hl]
      cases z : eh.row with
      | const c ls => exact absurd z (hnc c ls)
      | bvar j => rw [z] at q; exact absurd rfl q
      | _ => rfl
    rw [leaf0 e (fun _ _ e => nomatch e)]; rfl
  obtain ⟨j, er⟩ : ∃ j, eh.row = .bvar j := by
    have q := (nw_lit u2 (by decide)).mp (show nw (tagN eh.row) = nw 1 from q)
    cases z : eh.row with
    | bvar j => exact ⟨j, rfl⟩
    | lit k x => rw [z] at q; have := u3 k x z; simp only [tagN] at q; omega
    | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
  clear q u1 u2 u3 hnc
  rw [er] at hw hl ⊢
  dsimp only at hl
  have hj := hw.2.2
  have hd : d < 2 ^ 32 := by omega
  refine wp_ev (a := nw j) (by exact hw.2.1) (wp_popS (wp_seqI (fun vs s' => s2 = s' ∧ d ≤ j ∧ vs = [nw j, nw (tagN (.bvar j)), I.N hd', nw m, nw d, I.N t, I.N r, nw i, frW I o]) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, Nat.le_of_not_lt fun e => q ((nw_lt hj hd).mpr e), rfl⟩
    have q : j < d := (nw_lt hj hd).mp q
    rw [ite_eq_left q] at hl
    obtain ⟨dm, hdm⟩ := stripPi_dom _ _ _ _ _ hstrip (d - 1 - j) (by omega)
    rw [hdm] at hl
    dsimp only at hl
    have e1 : nw d - 1 - nw j = nw (d - 1 - j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
    refine wp_popS (wp_seqI (fun vs s' => s'.mem = s2.mem ∧ s'.ffi = s2.ffi ∧ ∃ rr b', nodeRow fs rr = some (.pi dm b') ∧ rr < nn ∧
      vs = [0, I.N rr, nw j, nw (tagN (.bvar j)), I.N hd', nw m, nw d, I.N t, I.N r, nw i, frW I o]) ?_ ?_)
    · refine wp_while (fun vs s' => s'.mem = s2.mem ∧ s'.ffi = s2.ffi ∧ ∃ k rr, k < d ∧ domAt fs k rr = some dm ∧ rr < nn ∧
        vs = [nw k, I.N rr, nw j, nw (tagN (.bvar j)), I.N hd', nw m, nw d, I.N t, I.N r, nw i, frW I o]) ?_ ⟨rfl, rfl, _, t, by omega, hdm, ht, by
          show [nw d - 1 - nw j, _, _, _, _, _, _, _, _, _, _] = _; rw [e1]; rfl⟩
      rintro _ s4 ⟨m4, f4, k, rr, hk, hk2, hrr, rfl⟩
      refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
      · obtain rfl : k = 0 := nwi (by omega) (by decide) q
        obtain ⟨b', hb'⟩ := domAt_zero hk2
        exact ⟨m4, f4, rr, b', hb', hrr, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
        have : k ≠ 0 := fun e => q (by rw [e]; rfl)
        omega⟩
      obtain ⟨a, b', z1, z2⟩ := domAt_succ hk2
      obtain ⟨en', -, z3, z4, -, -⟩ := h2.node hrr
      rw [z1] at z3
      rw [← Option.some.inj z3] at z4
      refine wp_ev (a := I.N b') (by show ld32 C s4.mem _ = _; rw [m4]; exact z4.2.2.1) (wp_pure ⟨m4, f4, k, b', by omega, z2, z4.2.2.2.2, ?_⟩)
      show [nw (k + 1) - 1, _, _, _, _, _, _, _, _, _, _] = _
      rw [nw_pred (by omega)]
    rintro _ s4 ⟨m4, f4, rr, b', z1, hrr, rfl⟩
    have h4 : EPre L T nn ty b s4 I fs := h2.at m4 f4
    obtain ⟨en', -, z3, z4, -, -⟩ := h4.node hrr
    rw [z1] at z3
    rw [← Option.some.inj z3] at z4
    have e0 : ∀ k, typeNode2 ops io cmp (slR ops io cmp k o) t i fs = (match peelSort fs m dm with | some u => zcl2 ops cmp u i fs | none => .ok (none, fs)) := fun k => by
      rw [leaf0 (tl.trans hl) (fun _ _ e => nomatch e)]; rfl
    refine wp_ev (a := I.N dm) (by exact z4.2.1) (wp_popS (wp_seqI (fun vs s' => s'.mem = s4.mem ∧ s'.ffi = s4.ffi ∧ ∃ t', peelN fs m dm = some t' ∧ t' < nn ∧
      vs = [I.N t', 0, I.N rr, nw j, nw (tagN (.bvar j)), I.N hd', 0, nw d, I.N t, I.N r, nw i, frW I o]) ?_ ?_))
    · refine peelPi_wp h4 z4.2.2.2.1 (Nat.lt_of_le_of_lt hm (by decide)) (fun N D => [N, 0, I.N rr, nw j, nw (tagN (.bvar j)), I.N hd', D, nw d, I.N t, I.N r, nw i, frW I o]) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun s' t' m1 f1 _ e ht => ⟨m1, f1, t', e, ht, rfl⟩) fun s' m1 f1 _ e =>
          CRes.now (r := none) h (fun k _ => (e0 k).trans (by unfold NM.L2.peelSort; rw [e])) (m1.trans (m4.trans m2)) (f1.trans (f4.trans f2))
    rintro _ s5 ⟨m5, f5, t', hp, ht', rfl⟩
    have h5 : EPre L T nn ty b s5 I fs := h4.at m5 f5
    obtain ⟨en5, -, g1, g2⟩ := sort_node h5 ht'
    have ep : peelSort fs m dm = sortOf fs t' := by unfold NM.L2.peelSort; rw [hp]
    have m5 := m5.trans (m4.trans m2); have f5 := f5.trans (f4.trans f2)
    refine wp_ev (a := nw (tagN en5.row)) (by exact g1) ?_
    rcases g2 with ⟨g3, g4⟩ | ⟨u, g3, g4, g5, g6⟩
    · exact wp_ite (fun _ => wp_pure (CRes.now (r := none) h (fun k _ => (e0 k).trans (by rw [ep, g4])) m5 f5)) fun q => absurd g3 q
    refine wp_ite (fun q => absurd g3 q) fun _ => wp_ev (a := nw u) (by exact g5) ?_
    refine zcl_wp hops hV hZ h5 g6 hi (P := fun r fs' => ∀ k, v ≤ k → typeNode2 ops io cmp (slR ops io cmp k o) t i fs = .ok (r, fs')) (fun r fs' q k _ => ?_) fun x s' q => ?_
    · rw [e0, ep, g4]; exact q
    · unfold CRes at q; rw [m5, f5] at q; exact q
  rintro _ _ ⟨rfl, hdj, rfl⟩
  rw [ite_eq_right (Nat.not_lt.mpr hdj)] at hl
  have e0 : ∀ k, typeNode2 ops io cmp (slR ops io cmp k o) t i fs = slR ops io cmp k o (j - d) m fs := fun k => by
    unfold typeNode2; rw [tl.trans hl]
  cases o with
  | none =>
    exact wp_ite (fun _ => wp_pure ⟨m2, f2, fun k => e0 k⟩) fun q => absurd rfl q
  | some f =>
    obtain ⟨fr, hf, hsl⟩ := hfr f rfl
    refine wp_ite (fun q => absurd q (h.F_ne hf)) fun _ => ?_
    refine wp_callC (N := N) hN2 (fun _ => lookup_eng h2.dec hf _) ?_
    rintro _ s4 hc4 ⟨m4, f4, rfl⟩
    have e1 : (nw j - nw d).toNat = j - d := by
      simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [show (([nw j, nw (tagN (.bvar j)), I.N hd', nw m, nw d, I.N t, I.N r, nw i, frW I (some f)] : List W).getD 0 0 -
      ([nw j, nw (tagN (.bvar j)), I.N hd', nw m, nw d, I.N t, I.N r, nw i, frW I (some f)] : List W).getD 4 0).toNat = j - d from e1]
    have h4 : EPre L T nn ty b s4 I fs := h2.at m4 f4
    have hlt := NM.L2.frLookup_lt h.wf hf (j - d)
    refine wp_ite (fun q => wp_pure (CRes.now (r := none) h (fun k _ => ?_) (m4.trans m2) (f4.trans f2))) fun q => ?_
    · have q : frLookup fs f (j - d) = 0 := h.V_eq0 hlt q
      rw [e0]; unfold slR; dsimp only; rw [ite_eq_left q]
    have q0 : frLookup fs f (j - d) ≠ 0 := fun e => q (by rw [e]; exact h.v0)
    have hx := hsl _ ((frLookup_mem hf (j - d)).resolve_left q0)
    refine wp_popS (wp_callC (N := N) hc4 (fun hc => hA _ _ _ _ _ _ _ hc h4.dec hAr ⟨Nat.pos_of_ne_zero q0, hlt⟩ hm) ?_)
    intro w s5 _ q
    refine wp_pure ?_
    unfold CRes at q
    rw [show s4.dec.mem = s.mem from m4.trans m2, show s4.dec.ffi = s.ffi from f4.trans f2] at q
    refine q.imp fun r fs' _ ⟨q4, q5⟩ => ⟨fun k hk => ?_, q5⟩
    rw [e0]; unfold slR; dsimp only; rw [ite_eq_right q0]; exact q4 k (Nat.lt_of_lt_of_le hx hk)

theorem nw_add (a b : Nat) : nw a + nw b = nw (a + b) := (BitVec.ofNat_add _ _).symm

set_option maxHeartbeats 4000000 in
theorem atc_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hIn : InstAt L io IP)
    {N : Nat} (hA : TcnAt io cmp L T nn N) : AtcAt io cmp L T nn (N + 1) := by
  intro ty b s I fs v n hlt h hAr hv hn
  have hN : s.clock ≤ N := Nat.le_of_lt_succ hlt
  unfold Fd; rw [Nm.F_applied_type_class hctx]
  show wp (Nm.l_applied_type_class C (I.V v) (nw n)) _ _ _
  dsimp only [Nm.l_applied_type_class, Nm.s_applied_type_class]
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨t1, t2⟩ := h.vtag hv.1 hr
  have hok := h.wf.rows v r hr
  have hD := rowD_of hr
  have hn3 : n < 2 ^ 33 := Nat.lt_of_le_of_lt hn (by decide)
  -- the answers at a call and at a return
  have now : ∀ {o : Option Bool}, (∀ k, atc2 ops io cmp (k + 1) v n fs = .ok (o, fs)) →
      CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → atc2 ops io cmp k v n fs = .ok (r, fs')) (tri o) s := fun q =>
    CRes.now h (fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact q k) rfl rfl
  have ret : ∀ {m : M (Option Bool)}, (∀ k, atc2 ops io cmp (k + 1) v n fs = m fs) → ∀ x s', CRes L T nn ty b s.dec I fs (fun r fs' => m fs = .ok (r, fs')) x s' →
      CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → atc2 ops io cmp k v n fs = .ok (r, fs')) x s' := fun q x s' q2 =>
    q2.imp fun r fs' _ ⟨q3, q4⟩ => ⟨fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact (q k).trans q3, q4⟩
  have node : ∀ (nd f : Nat), (r = .pi nd f ∨ r = .thunk nd f) → (∀ k, atc2 ops io cmp (k + 1) v n fs = typeNode2 ops io cmp (slR ops io cmp k (some f)) nd (finst fs f) fs) →
      ∃ i, ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N nd) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f) ∧ ld32 C s.mem (I.F f <<< (3 : Nat)) = some i ∧
      ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → s1.clock < N →
        wp (Fd C Nm.prog (nm [116, 121, 112, 101, 95, 99, 108, 97, 115, 115, 95, 110, 111, 100, 101]) [I.N nd, I.N nd, i, I.F f])
          (CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → atc2 ops io cmp k v n fs = .ok (r, fs'))) X s1 := by
    intro nd f e q
    obtain ⟨r1, r2⟩ : ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N nd) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f) := by
      rcases e with rfl | rfl <;> exact ⟨(h.vrow hv.1 hr rfl).1, (h.vrow hv.1 hr rfl).2.1⟩
    obtain ⟨hnd, fr, hf, hsl⟩ : nd < nn ∧ ∃ fr, fs.frames[f]? = some fr ∧ ∀ x ∈ fr.slots, x < v := by
      rcases e with rfl | rfl
      · obtain ⟨-, fr, hf, hsl⟩ := hok; exact ⟨t2.1, fr, hf, hsl⟩
      · obtain ⟨-, fr, hf, hsl⟩ := hok; exact ⟨t2.1, fr, hf, hsl⟩
    obtain ⟨cells, hq, -⟩ := h.far
    refine ⟨nw fr.inst, r1, r2, (hq.evm.inst hf).1, fun s1 m1 f1 c1 => ?_⟩
    refine (hA ty b s1 I fs nd fr.inst v (some f) c1 (h.at m1 f1) hAr hnd (h.wf.frames f fr hf).1 (fun f' e => ?_)).imp (fun x s' q2 => ?_) fun _ _ _ x => x
    · obtain rfl := Option.some.inj e; exact ⟨fr, hf, hsl⟩
    · unfold CRes at q2; rw [m1, f1] at q2
      refine q2.imp fun r fs' _ ⟨q3, q4⟩ => ⟨fun k hk => ?_, q4⟩
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [q, NM.L2.finst_of hf]; exact q3 k (by omega)
  refine wp_ev (a := tagW r) (by exact t1) (wp_ite (fun q => ?_) fun q6 => ?_)
  · obtain ⟨c, ls, rfl⟩ := tagW_const t2 q
    obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
    refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw ls) (by exact r2) (wp_retS (wp_callC (N := N) hN (fun _ =>
      Fhead hctx hops hio hV hZ hCt hG hIn h.dec hAr t2.1 hok hn3) fun w s' _ q => wp_pure (ret (fun k => ?_) w s' q))))
    rw [atc2]; dsimp only; rw [hD]
  refine wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = [tagW r, I.V v, nw n] ∧ ∀ hd as, r ≠ .app hd as) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun hd as e => q (by rw [e]; rfl)⟩
    obtain ⟨hd, as, rfl⟩ := tagW_app t2 q
    obtain ⟨⟨hhd, -⟩, -, -⟩ := id hok
    have hhd : VOK fs hd := ⟨hhd.1, Nat.lt_trans hhd.2 hv.2⟩
    obtain ⟨len, ⟨w, w1, w2⟩, -⟩ := h.vspine hv.1 hr
    have hr' : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
    generalize fs.vals[hd]'hhd.2 = rh at hr'
    obtain ⟨u1, u2⟩ := h.vtag hhd.1 hr'
    have hok' := h.wf.rows hd rh hr'
    have hD' := rowD_of hr'
    have hn4 : n + as.length < 2 ^ 33 := by omega
    have e : ∀ k, atc2 ops io cmp (k + 1) v n fs = headR ops io cmp (n + as.length) rh fs := fun k => by rw [atc2]; dsimp only; rw [hD]; dsimp only; rw [hD']; cases rh <;> rfl
    refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_ev (a := tagW rh) (by exact u1) (wp_ite (fun q => ?_) fun q1 => wp_ite (fun q => ?_) fun q2 => wp_pure (now (o := none) fun k => ?_)))
    · obtain ⟨c, ls, rfl⟩ := tagW_const u2 q
      obtain ⟨r1, r2, -⟩ := h.vrow hhd.1 hr' rfl
      refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw ls) (by exact r2) (wp_ev (a := w) (by exact w1) (wp_popS (wp_callC (N := N) hN (fun _ => ?_)
        fun w s' _ q => wp_pure (ret e w s' q)))))
      rw [w2, nw_add]
      exact Fhead hctx hops hio hV hZ hCt hG hIn h.dec hAr u2.1 hok' hn4
    · obtain ⟨l, vt, rfl⟩ := tagW_var u2 q
      obtain ⟨r1, r2, -⟩ := h.vrow hhd.1 hr' rfl
      refine wp_ev (a := I.V vt) (by exact r2) (wp_ev (a := w) (by exact w1) (wp_popS (wp_callC (N := N) hN (fun _ => ?_)
        fun w s' _ q => wp_pure (ret e w s' q))))
      rw [w2, nw_add]
      exact Fvar hctx hops hV hZ h.dec u2.2 hn4
    · rw [e]
      cases rh with
      | const c ls => exact absurd rfl q1
      | var l vt => exact absurd rfl q2
      | _ => rfl
  rintro _ _ ⟨rfl, rfl, hna⟩
  refine wp_ite (fun q => ?_) fun q7 => ?_
  · obtain ⟨l, vt, rfl⟩ := tagW_var t2 q
    obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
    refine wp_ev (a := I.V vt) (by exact r2) (wp_callC (N := N) hN (fun _ => Fvar hctx hops hV hZ h.dec t2.2 hn3) fun w s' _ q => wp_pure (ret (fun k => ?_) w s' q))
    rw [atc2]; dsimp only; rw [hD]
  refine wp_ite (fun q => ?_) fun q0 => wp_pure (now (o := none) fun k => ?_)
  case refine_2 =>
    have n0 : n ≠ 0 := fun e => q0 (by rw [e]; rfl)
    rw [atc2]; dsimp only; rw [hD]
    cases r with
    | const c ls => exact absurd rfl q6
    | var l vt => exact absurd rfl q7
    | app hd as => exact absurd rfl (hna hd as)
    | sort l => dsimp only; rw [ite_eq_right n0]
    | pi nd f => dsimp only; rw [ite_eq_right n0]
    | thunk nd f => dsimp only; rw [ite_eq_right fun e => n0 e.1]
    | _ => rfl
  have q0 : n = 0 := nwi (by omega) (by decide) q
  subst q0
  refine wp_ite (fun q => wp_pure (now (o := some false) fun k => ?_)) fun q1 => wp_ite (fun q => ?_) fun q9 => ?_
  · obtain ⟨l, rfl⟩ := tagW_sort t2 q
    rw [atc2]; dsimp only; rw [hD]; rfl
  · obtain ⟨nd, f, rfl⟩ := tagW_pi t2 q
    obtain ⟨i, r1, r2, r3, r4⟩ := node nd f (.inl rfl) fun k => by rw [atc2]; dsimp only; rw [hD]; rfl
    exact wp_ev (a := I.N nd) (by exact r1) (wp_ev (a := I.N nd) (by exact r1) (wp_ev (a := I.F f) (by exact r2) (wp_ev (a := i) (by exact r3) (wp_ev (a := I.F f) (by exact r2)
      (wp_callC (N := N) hN (fun hc => r4 s.dec rfl rfl hc) fun w s' _ q => wp_pure q)))))
  refine wp_seqI (fun _ s' => s = s' ∧ ∀ k, atc2 ops io cmp (k + 1) v 0 fs = .ok (none, fs)) (wp_ite (fun q => ?_) fun q13 => wp_pure ⟨rfl, fun k => ?_⟩) fun _ s' ⟨e, q⟩ => by
    subst e; exact wp_pure (now (o := none) q)
  · obtain ⟨nd, f, rfl⟩ := tagW_thunk t2 q
    have hnd := t2.1
    have r1 := (h.vrow hv.1 hr rfl).1
    obtain ⟨en, -, g0, g1, -⟩ := h.node hnd
    obtain ⟨g2, g3, g4⟩ := g1.tg
    refine wp_ev (a := I.N nd) (by exact r1) (wp_ev (a := nw (tagN en.row)) (by exact g2) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, fun k => ?_⟩))
    · have q := (nw_lit g3 (by decide)).mp (show nw (tagN en.row) = nw 4 from q)
      have ea : isAppN fs nd = true := by
        unfold NM.L2.isAppN; rw [g0]
        cases z : en.row with
        | app a b c => rfl
        | lit k x => rw [z] at q; have := g4 k x z; simp only [tagN] at q; omega
        | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
      obtain ⟨i, r1, r2, r3, r4⟩ := node nd f (.inr rfl) fun k => by rw [atc2]; dsimp only; rw [hD]; dsimp only; rw [ite_eq_left ⟨rfl, ea⟩]; rfl
      exact wp_ev (a := I.N nd) (by exact r1) (wp_ev (a := I.N nd) (by exact r1) (wp_ev (a := I.F f) (by exact r2) (wp_ev (a := i) (by exact r3) (wp_ev (a := I.F f) (by exact r2)
        (wp_callC (N := N) hN (fun hc => r4 s.dec rfl rfl hc) fun w s' _ q => wp_pure q)))))
    · have ea : isAppN fs nd ≠ true := by
        unfold NM.L2.isAppN; rw [g0]
        cases z : en.row with
        | app a b c => rw [z] at q; exact absurd rfl q
        | _ => exact Bool.false_ne_true
      rw [atc2]; dsimp only; rw [hD]; dsimp only; rw [ite_eq_right fun e => ea e.2]
  · rw [atc2]; dsimp only; rw [hD]
    cases r with
    | const c ls => exact absurd rfl q6
    | var l vt => exact absurd rfl q7
    | app hd as => exact absurd rfl (hna hd as)
    | sort l => exact absurd rfl q1
    | pi nd f => exact absurd rfl q9
    | thunk nd f => exact absurd rfl q13
    | _ => rfl

/-- **The two readers of the class of a type**, at every clock. -/
theorem atcAt (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hIn : InstAt L io IP) :
    ∀ N, AtcAt io cmp L T nn N ∧ TcnAt io cmp L T nn N
  | 0 => ⟨fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => have ih := atcAt hctx hops hio hV hZ hCt hG hIn N; ⟨atc_wp hctx hops hio hV hZ hCt hG hIn ih.2, tcn_wp hctx hops hio hV hZ hCt hG hIn ih.1⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.atcAt
