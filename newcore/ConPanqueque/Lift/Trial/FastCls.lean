import ConPanqueque.Lift.Trial.FastPrj

/-!
# Trial: `const_class`, `term_class_node`, `fast_class`

**`ClsIn`**: the two caches of classes (two bits in the flags of a value, one byte in the row of a constant), as a contract.  **`fastAt`**: the
three readers of terms, closed by induction on the clock.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State M NRec VRec NEnt FRec nodeRow rowD frLookup mbind atomM constTC2 typeNode2 projTC2 termLeaf2 termNode2 mleafTC2
  fast2 atc2 finst rowD_of VOK)

variable {σ : Type}

/-- The class of a value is `r` from now on. -/
def VCls (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (s : State) (v : Nat) (r : Option Bool) : Prop :=
  ∀ t, UpS s t → HC t.atoms → ∀ k, v < k → fast2 ops io cmp k v t = .ok (r, t)

/-- The class of a constant without parameters is `r` from now on. -/
def CCls (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (s : State) (c : Nat) (r : Option Bool) : Prop :=
  ∀ t, UpS s t → HC t.atoms → ∀ ls, ls < t.atoms.nls → t.atoms.lvls ls = [] → constTC2 ops io cmp c ls t = .ok (r, t)

/-- **The caches of classes**, as the readers use them. -/
structure ClsIn {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (io : InstOps) (cmp : LvlCmp) : Prop where
  getV : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), EPre L T nn ty b s I fs → VOK fs v →
    ∃ fl, ld8 C s.mem (I.V v <<< (5 : Nat) + 21) = some fl ∧ (fl &&& 3 = 0 ∨ ∃ r, fl &&& 3 = tri r ∧ VCls ops io cmp fs v r)
  putV : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat) (r : Option Bool) (fl : W), EPre L T nn ty b s I fs → VOK fs v →
    ld8 C s.mem (I.V v <<< (5 : Nat) + 21) = some fl → VCls ops io cmp fs v r →
    ∃ m' ty', st8 C s.mem (I.V v <<< (5 : Nat) + 21) (fl ||| tri r) = some m' ∧ EStep L T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I fs
  getC : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (c : Nat) (w : W), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind ≠ 0 →
    ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w →
    w ≠ 0 ∧ ∃ y, ld8 C s.mem (94489280512 + w <<< (7 : Nat) + 2) = some y ∧ (y = 0 ∨ ∃ r, y - 1 = tri r ∧ CCls ops io cmp fs c r)
  putC : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (c : Nat) (w : W) (r : Option Bool), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind ≠ 0 →
    ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w → CCls ops io cmp fs c r →
    ∃ m' ty', st8 C s.mem (94489280512 + w <<< (7 : Nat) + 2) (tri r + 1) = some m' ∧ EStep L T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I fs

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- What the stores of the level service hold is hash-consed. -/
def HcAt (L : LvlSvc σ C ops X) : Prop := ∀ (m : W → W) (a : Atoms), L.Rep m a → HC a

/-- The ids of a state of the engine are in range. -/
theorem EPre.vd (h : EPre L T nn ty b s I fs) (hG : GenRd L T nn IP) : Vd fs := by
  have hnn := h.nsz.1
  refine ⟨h.wf, fun n e c ls he e2 => ?_, fun v c ls hv => ?_, fun c hc hk rs e => ?_⟩
  · have := h.nrow he; rw [e2] at this; exact this.2.2.2.1
  · by_cases v0 : v = 0
    · subst v0; rw [h.wf.v0] at hv; exact nomatch hv
    · exact (h.vtag (Nat.pos_of_ne_zero v0) hv).2.1
  · obtain ⟨w, p, -, -, -, -, -, -, q, -⟩ := hG ty b s I fs c h hc hk
    exact (q rs e).2.2

theorem c_row_wp (_hctx : CtxOK C Nm.prog Nm.exns) {c w : W} (hw : ld32 C s.mem (98784247808 + c <<< (2 : Nat)) = some w) (h0 : w ≠ 0) :
    wp (Nm.l_c_row C c) (fun x s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ x = 94489280512 + w <<< (7 : Nat)) X s := by
  dsimp only [Nm.l_c_row, Nm.s_c_row]
  exact wp_ev (a := w) (by exact hw) (wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = [w, c]) (wp_ite (fun q => absurd q h0) fun _ => wp_pure ⟨rfl, rfl, rfl⟩)
    fun vs s' ⟨m, f, e⟩ => by subst e; exact wp_pure ⟨m, f, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- **`const_class`** is `constTC2`. -/
theorem const_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hV : EnvN L) (hH : HcAt L) (hZ : ZclAt L cmp) (hCt : CtRd L T nn)
    (hG : GenRd L T nn IP) (hIn : InstAt L io IP) (hC : ClsIn L T nn io cmp) (h : EPre L T nn ty b s I fs) (hAr : ArOK fs) {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) :
    wp (Fd C Nm.prog (nm [99, 111, 110, 115, 116, 95, 99, 108, 97, 115, 115]) [nw c, nw ls]) (CRes L T nn ty b s I fs fun r fs' => constTC2 ops io cmp c ls fs = .ok (r, fs')) X s := by
  unfold Fd; rw [Nm.F_const_class hctx]
  show wp (Nm.l_const_class C (nw c) (nw ls)) _ _ _
  dsimp only [Nm.l_const_class, Nm.s_const_class]
  obtain ⟨w, w1, w2, w3, -⟩ := hCt.row ty b s I fs c h hc
  obtain ⟨n1, n2⟩ := hCt.len ty b s I fs ls h hls
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact w2) (wp_ite (fun q => wp_pure (CRes.now (r := none) h ?_ rfl rfl)) fun q => ?_))
  · unfold NM.L2.constTC2; rw [ite_eq_left (nw_inj (by omega) (by decide) q)]
  have k0 : (fs.ct c).kind ≠ 0 := fun e => q (by rw [e]; rfl)
  clear q
  obtain ⟨w', p, v1, v2, v3, v4, v5, -, -, v8, v9⟩ := hG ty b s I fs c h hc k0
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans v1)
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).nlps) (by exact v2) (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact n1)
    (wp_ite (fun q => wp_pure (CRes.now (r := none) h ?_ rfl rfl)) fun q => ?_)))
  · unfold NM.L2.constTC2; rw [ite_eq_right k0, ite_eq_right fun e => q (by rw [e])]
  have k1 : (fs.atoms.lvls ls).length = (fs.ct c).nlps := nw_inj n2 v3 (Decidable.byContradiction q)
  clear q
  refine wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = [nw (fs.ct c).nlps, nw c, nw ls]) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    have q : (fs.ct c).nlps = 0 := nw_inj v3 (by decide) q
    obtain ⟨-, y, y1, y2⟩ := hC.getC ty b s I fs c w h hc k0 w1
    refine wp_ev (a := w) (by exact w1) (wp_ev (a := y) (by exact y1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q0 => wp_pure ?_))
    obtain ⟨r, y3, y4⟩ := y2.resolve_left q0
    show CRes L T nn ty b s I fs _ (y - 1) s
    rw [y3]
    exact CRes.now h (y4 fs (.refl fs) (hH _ _ h.lrep) ls hls (List.eq_nil_of_length_eq_zero (k1.trans q))) rfl rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact v4) ?_)
  refine wp_callC (N := s.clock) (Nat.le_refl _) (fun _ => inst_eng hio hV hIn h.dec hls (v5 ls hls)) ?_
  rintro _ s1 - ⟨i, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
  have z5 : EStep L T nn ty b s.mem s.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
  have hx : fs.atoms.Ext a1 := z5.le.atoms
  obtain ⟨w', p', g1, -, -, -, -, -, -, g8, -⟩ := hG ty1 b s1 I1 _ c z5.pre hc k0
  have e0 : constTC2 ops io cmp c ls fs = typeNode2 ops io cmp (slR ops io cmp 0 none) (fs.ct c).ty i { fs with atoms := a1 } := by
    unfold NM.L2.constTC2; rw [ite_eq_right k0, ite_eq_left k1]; exact mbind_eq (atomM_eq z3)
  refine wp_ev (a := w') (by exact g1) (wp_ev (a := I1.N (fs.ct c).ty) (by exact g8) (wp_ev (a := w') (by exact g1) (wp_ev (a := I1.N (fs.ct c).ty) (by exact g8) (wp_popS ?_))))
  refine wp_callC (N := s1.clock) (Nat.le_refl _) (fun _ => (atcAt hctx hops hio hV hZ hCt hG hIn (s1.dec.clock + 1)).2 ty1 b s1.dec I1 _ (fs.ct c).ty i 0 none (Nat.lt_succ_self _) z5.pre.dec
    (hAr.up (UpS.atoms hx)) v9 z2 fun f e => nomatch e) ?_
  rintro x s2 - ⟨r, fs2, I2, ty2, ⟨q1, rfl⟩, q3⟩
  have q1 := e0.trans (q1 0 (Nat.le_refl _))
  have q3 : EStep L T nn ty b s.mem s.ffi I1 fs ty2 s2 I2 fs2 := z5.trans (q3 : EStep L T nn ty1 b s1.mem s1.ffi I1 _ ty2 s2 I2 fs2)
  refine wp_popS (wp_seqI (fun vs s' => vs.getD 0 0 = tri r ∧ CRes L T nn ty b s I1 fs (fun r fs' => constTC2 ops io cmp c ls fs = .ok (r, fs')) (tri r) s') ?_
    fun vs s' ⟨e, q⟩ => wp_pure (by show CRes L T nn ty b s I1 fs _ (vs.getD 0 0) s'; rw [e]; exact q))
  refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, r, fs2, I2, ty2, ⟨q1, rfl⟩, q3⟩
  have q : (fs.ct c).nlps = 0 := nw_inj v3 (by decide) q
  have ec : fs2.ct = fs.ct := q3.le.ct
  have k2 : (fs2.ct c).kind ≠ 0 := by rw [ec]; exact k0
  obtain ⟨w2, -, o1, -⟩ := hG ty2 b s2 I2 fs2 c q3.pre hc k2
  obtain ⟨o2, -⟩ := hC.getC ty2 b s2 I2 fs2 c w2 q3.pre hc k2 o1
  refine wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => c_row_wp hctx (s := s2.dec) o1 o2) ?_
  rintro _ s3 - ⟨m3, f3, rfl⟩
  have q4 : EStep L T nn ty b s.mem s.ffi I1 fs ty2 s3 I2 fs2 := q3.at m3 f3
  obtain ⟨m', ty3, x1, x2⟩ := hC.putC ty2 b s3 I2 fs2 c w2 r q4.pre hc k2 (by rw [m3]; exact o1) (by
    obtain ⟨-, st⟩ := constTC2_stb hops hio ho hcmp (h.vd hG) (c := c) hls r fs2 q1
    intro t ht hH2 ls2 hl2 e2
    obtain rfl : ls = ls2 := hH2.lvls _ _ (Nat.lt_of_lt_of_le hls (Nat.le_trans q3.le.atoms.nls ht.le.atoms.nls)) hl2 (by
      rw [e2, ht.le.atoms.lvls ls (Nat.lt_of_lt_of_le hls q3.le.atoms.nls), q3.le.atoms.lvls ls hls]; exact List.eq_nil_of_length_eq_zero (k1.trans q))
    exact st t ht hH2)
  exact wp_upd (m := m') (by exact x1) (wp_pure ⟨rfl, r, fs2, I2, ty3, ⟨q1, rfl⟩, q4.trans x2⟩)

variable (io cmp L T nn) in
def FstAt (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → ArOK fs → VOK fs v →
    wp (Fd C Nm.prog (nm [102, 97, 115, 116, 95, 99, 108, 97, 115, 115]) [I.V v])
      (CRes L T nn ty b s I fs fun r fs' => ∀ k, v < k → fast2 ops io cmp k v fs = .ok (r, fs')) X s

variable (io cmp L T nn) in
def TrmAt (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (nd f v : Nat) (fr : FRec), s.clock < N → EPre L T nn ty b s I fs → ArOK fs → nd < nn → fs.frames[f]? = some fr →
    (∀ x ∈ fr.slots, x < v) →
    wp (Fd C Nm.prog (nm [116, 101, 114, 109, 95, 99, 108, 97, 115, 115, 95, 110, 111, 100, 101]) [I.N nd, I.F f])
      (CRes L T nn ty b s I fs fun r fs' => ∀ k, v ≤ k → termNode2 ops io cmp (fast2 ops io cmp k) nd f fs = .ok (r, fs')) X s

set_option maxHeartbeats 4000000 in
theorem trm_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hV : EnvN L) (hH : HcAt L) (hZ : ZclAt L cmp) (hNv : NeverAt L)
    (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hB : BodRd L T nn) (hIn : InstAt L io IP) (hC : ClsIn L T nn io cmp) {N : Nat} (hF : FstAt io cmp L T nn N) : TrmAt io cmp L T nn (N + 1) := by
  intro ty b s I fs nd f v fr hlt h hAr hnd hf hsl
  have hN : s.clock ≤ N := Nat.le_of_lt_succ hlt
  unfold Fd; rw [Nm.F_term_class_node hctx]
  show wp (Nm.l_term_class_node C (I.N nd) (I.F f)) _ _ _
  dsimp only [Nm.l_term_class_node, Nm.s_term_class_node]
  have leaf0 : ∀ {l : NM.L2.MLeaf2}, termLeaf2 fs (nd + 1) nd 0 = l → (∀ j, l ≠ .slot j) → ∀ k, termNode2 ops io cmp (fast2 ops io cmp k) nd f fs = mleafTC2 ops io cmp (finst fs f) l fs := by
    intro l e hne k
    unfold NM.L2.termNode2; rw [e]
    cases l with
    | slot j => exact absurd rfl (hne j)
    | _ => rfl
  have hnn := h.nsz.2
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ k n d, vs = [nw d, I.N n, I.F f] ∧ n < k ∧ n + d ≤ nd ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧
    termLeaf2 fs k n d = termLeaf2 fs (nd + 1) nd 0) ?_ ⟨nd + 1, nd, 0, rfl, Nat.lt_succ_self _, Nat.le_refl _, rfl, rfl, Nat.le_refl _, rfl⟩))
  rintro _ s1 ⟨k, n, d, rfl, hk, hsum, m1, f1, c1, e⟩
  refine ⟨1, rfl, fun q => absurd (show (1 : W) = 0 from q) (by decide), fun _ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : EPre L T nn ty b s1.dec I fs := h.at m1 f1
  have c1 : s1.dec.clock ≤ s.clock := Nat.le_trans (Nat.sub_le _ _) c1
  have hn : n < nn := by omega
  have hd : d < 2 ^ 32 := by omega
  obtain ⟨en, -, hr, hw, hkid, ha⟩ := h1.node hn
  obtain ⟨u1, u2, u3⟩ := hw.tg
  have m1 : s1.dec.mem = s.mem := m1
  have f1 : s1.dec.ffi = s.ffi := f1
  generalize s1.dec = s2 at *
  rw [termLeaf2, hr] at e
  refine wp_ev (a := nw (tagN en.row)) (by exact u1) ?_
  generalize en.row = r at *
  have ne : ∀ {a : Nat}, a < 13 → nw (tagN r) ≠ nw a → tagN r ≠ a := fun ha q e => q (by rw [e])
  have next : ∀ {n' d' : Nat} {s' : St σ}, n' < n → d' ≤ d + 1 → s'.mem = s2.mem → s'.ffi = s2.ffi → s'.clock ≤ s2.clock → termLeaf2 fs k n' d' = termLeaf2 fs (nd + 1) nd 0 →
      ∃ k n d, [nw d', I.N n', I.F f] = [nw d, I.N n, I.F f] ∧ n < k ∧ n + d ≤ nd ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧ termLeaf2 fs k n d = termLeaf2 fs (nd + 1) nd 0 :=
    fun h1 h2 h3 h4 h5 h6 => ⟨k, _, _, rfl, by omega, by omega, h3.trans m1, h4.trans f1, Nat.le_trans h5 c1, h6⟩
  refine wp_ite (fun q => ?_) fun q4 => wp_ite (fun q => ?_) fun q5 => wp_ite (fun q => ?_) fun q7 => ?_
  · obtain ⟨a, b', c, rfl⟩ : ∃ a b c, r = .app a b c := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN r) = nw 4 from q)
      cases r with
      | app a b c => exact ⟨a, b, c, rfl⟩
      | lit k x => have := u3 k x rfl; simp only [tagN] at q; omega
      | _ => exact absurd q (by simp only [tagN]; decide)
    exact wp_ev (a := I.N a) (by exact hw.2.1) (wp_pure (next (hkid a (by simp [NM.L2.NRec.kids])) (Nat.le_succ _) rfl rfl (Nat.le_refl _) e))
  · obtain ⟨a, b', rfl⟩ : ∃ a b, r = .lam a b := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN r) = nw 5 from q)
      cases r with
      | lam a b => exact ⟨a, b, rfl⟩
      | lit k x => have := u3 k x rfl; simp only [tagN] at q; omega
      | _ => exact absurd q (by simp only [tagN]; decide)
    refine wp_ev (a := I.N b') (by exact hw.2.2.1) (wp_pure ?_)
    show ∃ k n d', [nw d + nw 1, I.N b', I.F f] = _ ∧ _
    rw [nw_add]
    exact next (hkid b' (by simp [NM.L2.NRec.kids])) (Nat.le_refl _) rfl rfl (Nat.le_refl _) e
  · obtain ⟨a, b', c, rfl⟩ : ∃ a b c, r = .letE a b c := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN r) = nw 7 from q)
      cases r with
      | letE a b c => exact ⟨a, b, c, rfl⟩
      | lit k x => have := u3 k x rfl; simp only [tagN] at q; omega
      | _ => exact absurd q (by simp only [tagN]; decide)
    refine wp_ev (a := I.N c) (by exact hw.2.2.2.1) (wp_pure ?_)
    show ∃ k n d', [nw d + nw 1, I.N c, I.F f] = _ ∧ _
    rw [nw_add]
    exact next (hkid c (by simp [NM.L2.NRec.kids])) (Nat.le_refl _) rfl rfl (Nat.le_refl _) e
  -- the leaves
  obtain ⟨cells, hq, -⟩ := h1.far
  obtain ⟨i1, -⟩ := hq.evm.inst hf
  have hfi := (h.wf.frames f fr hf).1
  refine wp_popS (wp_seqI (fun vs s' => s2 = s' ∧ vs = [nw (tagN r), nw d, I.N n, I.F f] ∧ ∀ c ls, r ≠ .const c ls) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun c ls e => q (by rw [e]; rfl)⟩
    obtain ⟨c, ls, rfl⟩ : ∃ c ls, r = .const c ls := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN r) = nw 3 from q)
      cases r with
      | const c ls => exact ⟨c, ls, rfl⟩
      | lit k x => have := u3 k x rfl; simp only [tagN] at q; omega
      | _ => exact absurd q (by simp only [tagN]; decide)
    refine wp_ev (a := nw ls) (by exact hw.2.2.1) (wp_ev (a := nw fr.inst) (by exact i1) (wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => lsinst_eng hops hV h1.dec ha hfi) ?_))
    rintro _ s3 - ⟨l', a1, ty1, y1, rfl, y2, y3, y4, y5⟩
    have y5 : EStep L T nn ty b s2.mem s2.ffi I fs ty1 s3 I { fs with atoms := a1 } := y5
    obtain ⟨e3, -, q1, q2, -⟩ := y5.pre.node hn
    have q3 : e3.row = .const c ls := by
      have : nodeRow fs n = some e3.row := q1
      rw [hr] at this; exact (Option.some.inj this).symm
    rw [q3] at q2
    refine wp_ev (a := nw c) (by exact q2.2.1) (wp_popS (wp_callC (N := s3.clock) (Nat.le_refl _) (fun _ =>
      const_wp hctx hops hio ho hcmp hV hH hZ hCt hG hIn hC y5.pre.dec (hAr.up (UpS.atoms y3)) q2.2.2.2.1 y4) ?_))
    intro w s4 _ q
    refine wp_pure ?_
    have q := ERes.after (s1 := s3.dec) (show EStep L T nn ty b s.mem s.ffi I fs ty1 s3.dec I _ by rw [m1, f1] at y5; exact y5.at rfl rfl) q
    refine q.imp fun r fs' _ ⟨q4, q5⟩ => ⟨fun k _ => ?_, q5⟩
    rw [leaf0 e.symm (fun _ e => nomatch e), NM.L2.finst_of hf]
    exact (mbind_eq (atomM_eq y1)).trans q4
  rintro _ _ ⟨rfl, rfl, hnc⟩
  refine wp_seqI (fun vs s' => s2 = s' ∧ vs = [nw (tagN r), nw d, I.N n, I.F f] ∧ ∀ j, r ≠ .bvar j) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun j e => q (by rw [e]; rfl)⟩
    obtain ⟨j, rfl⟩ : ∃ j, r = .bvar j := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN r) = nw 1 from q)
      cases r with
      | bvar j => exact ⟨j, rfl⟩
      | lit k x => have := u3 k x rfl; simp only [tagN] at q; omega
      | _ => exact absurd q (by simp only [tagN]; decide)
    have hj := hw.2.2
    dsimp only at e
    refine wp_ev (a := nw j) (by exact hw.2.1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
    · have q : j < d := (nw_lt hj hd).mp q
      rw [ite_eq_left q] at e
      exact CRes.now (r := none) h (fun k _ => by rw [leaf0 e.symm (fun _ e => nomatch e)]; rfl) m1 f1
    have q : ¬ j < d := fun e => q ((nw_lt hj hd).mpr e)
    rw [ite_eq_right q] at e
    refine wp_ev (a := nw j) (by exact hw.2.1) (wp_callC (N := N) (Nat.le_trans c1 hN) (fun _ => lookup_eng h1.dec hf _) ?_)
    rintro _ s4 hc4 ⟨m4, f4, rfl⟩
    have e1 : (nw j - nw d).toNat = j - d := by
      simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [show (nw j - ([nw (tagN (.bvar j)), nw d, I.N n, I.F f] : List W).getD 1 0).toNat = j - d from e1]
    have e0 : ∀ k, termNode2 ops io cmp (fast2 ops io cmp k) nd f fs = if frLookup fs f (j - d) = 0 then .ok (none, fs) else fast2 ops io cmp k (frLookup fs f (j - d)) fs := fun k => by
      unfold NM.L2.termNode2; rw [← e]
    have h4 : EPre L T nn ty b s4 I fs := h1.at m4 f4
    have hlt := NM.L2.frLookup_lt h.wf hf (j - d)
    refine wp_ite (fun q => wp_pure (CRes.now (r := none) h (fun k _ => ?_) (m4.trans m1) (f4.trans f1))) fun q => ?_
    · have q : frLookup fs f (j - d) = 0 := h.V_eq0 hlt q
      rw [e0, ite_eq_left q]
    have q0 : frLookup fs f (j - d) ≠ 0 := fun e => q (by rw [e]; exact h.v0)
    have hx := hsl _ ((frLookup_mem hf (j - d)).resolve_left q0)
    refine wp_popS (wp_callC (N := N) hc4 (fun hc => hF _ _ _ _ _ _ hc h4.dec hAr ⟨Nat.pos_of_ne_zero q0, hlt⟩) ?_)
    intro w s5 _ q
    refine wp_pure ?_
    unfold CRes at q
    rw [show s4.dec.mem = s.mem from m4.trans m1, show s4.dec.ffi = s.ffi from f4.trans f1] at q
    refine q.imp fun r fs' _ ⟨q4, q5⟩ => ⟨fun k hk => ?_, q5⟩
    rw [e0, ite_eq_right q0]; exact q4 k (Nat.lt_of_lt_of_le hx hk)
  rintro _ _ ⟨rfl, rfl, hnb⟩
  refine wp_ite (fun q => ?_) fun q12 => wp_pure ?_
  · obtain ⟨S, i, a, rfl⟩ : ∃ S i a, r = .proj S i a := by
      have q := (nw_lit u2 (by decide)).mp (show nw (tagN r) = nw 12 from q)
      cases r with
      | proj a b c => exact ⟨a, b, c, rfl⟩
      | lit k x => have := u3 k x rfl; simp only [tagN] at q; omega
      | _ => exact absurd q (by simp only [tagN]; decide)
    refine wp_ev (a := nw S) (by exact hw.2.1) (wp_ev (a := nw i) (by exact hw.2.2.2.1) (wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ =>
      projcls_wp hctx hcmp hNv hCt hG hB h1.dec hw.2.2.2.2.1 hw.2.2.2.2.2.1) ?_))
    rintro _ s3 - ⟨m3, f3, rfl⟩
    exact wp_pure (CRes.now h (fun k _ => by rw [leaf0 e.symm (fun _ e => nomatch e)]; rfl) (m3.trans m1) (f3.trans f1))
  · refine CRes.now (r := some false) h (fun k _ => ?_) m1 f1
    have e2 : NM.L2.MLeaf2.never = termLeaf2 fs (nd + 1) nd 0 := by
      cases r with
      | app a b c => exact absurd rfl q4
      | lam a b => exact absurd rfl q5
      | letE a b c => exact absurd rfl q7
      | const c ls => exact absurd rfl (hnc c ls)
      | bvar j => exact absurd rfl (hnb j)
      | proj a b c => exact absurd rfl q12
      | _ => exact e
    rw [leaf0 e2.symm (fun _ e => nomatch e)]; rfl

set_option maxHeartbeats 4000000 in
theorem fst_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hV : EnvN L) (hH : HcAt L) (hZ : ZclAt L cmp) (hNv : NeverAt L)
    (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hB : BodRd L T nn) (hIn : InstAt L io IP) (hC : ClsIn L T nn io cmp) {N : Nat} (hF : FstAt io cmp L T nn N) (hT : TrmAt io cmp L T nn N) :
    FstAt io cmp L T nn (N + 1) := by
  intro ty b s I fs v hlt h hAr hv
  have hN : s.clock ≤ N := Nat.le_of_lt_succ hlt
  unfold Fd; rw [Nm.F_fast_class hctx]
  show wp (Nm.l_fast_class C (I.V v)) _ _ _
  dsimp only [Nm.l_fast_class, Nm.s_fast_class]
  obtain ⟨fl, g1, g2⟩ := hC.getV ty b s I fs v h hv
  refine wp_ev (a := fl) (by exact g1) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  case refine_2 =>
    obtain ⟨r, g3, g4⟩ := g2.resolve_left q
    show CRes L T nn ty b s I fs _ (fl &&& 3) s
    rw [g3]; exact CRes.now h (g4 fs (.refl fs) (hH _ _ h.lrep)) rfl rfl
  clear q g2
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨t1, t2⟩ := h.vtag hv.1 hr
  have hok := h.wf.rows v r hr
  have hD := rowD_of hr
  -- the answer at a call and at a return
  have now : ∀ {o : Option Bool} {s' : St σ}, (∀ k, fast2 ops io cmp (k + 1) v fs = .ok (o, fs)) → s'.mem = s.mem → s'.ffi = s.ffi →
      CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → fast2 ops io cmp k v fs = .ok (r, fs')) (tri o) s' := fun q m f =>
    CRes.now h (fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact q k) m f
  have ret : ∀ {P : Option Bool → State → Prop}, (∀ r fs', P r fs' → ∀ k, v ≤ k → fast2 ops io cmp (k + 1) v fs = .ok (r, fs')) → ∀ x s', CRes L T nn ty b s.dec I fs P x s' →
      CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → fast2 ops io cmp k v fs = .ok (r, fs')) x s' := fun q x s' q2 =>
    q2.imp fun r fs' _ ⟨q3, q4⟩ => ⟨fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact q r fs' q3 k (by omega), q4⟩
  have node : ∀ (nd f : Nat), (r = .lam nd f ∨ r = .thunk nd f) → ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N nd) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f) ∧
      (s.dec.clock < N → wp (Fd C Nm.prog (nm [116, 101, 114, 109, 95, 99, 108, 97, 115, 115, 95, 110, 111, 100, 101]) [I.N nd, I.F f])
        (CRes L T nn ty b s.dec I fs fun r fs' => ∀ k, v ≤ k → termNode2 ops io cmp (fast2 ops io cmp k) nd f fs = .ok (r, fs')) X s.dec) ∧
      ∀ k, fast2 ops io cmp (k + 1) v fs = termNode2 ops io cmp (fast2 ops io cmp k) nd f fs := by
    intro nd f e
    refine ⟨?_, ?_, fun hc => ?_, fun k => ?_⟩
    · rcases e with rfl | rfl <;> exact (h.vrow hv.1 hr rfl).1
    · rcases e with rfl | rfl <;> exact (h.vrow hv.1 hr rfl).2.1
    · rcases e with rfl | rfl <;> (obtain ⟨-, fr, hf, hsl⟩ := hok; exact hT _ _ _ _ _ _ _ _ _ hc h.dec hAr t2.1 hf hsl)
    · rcases e with rfl | rfl <;> (rw [fast2]; dsimp only; rw [hD])
  refine wp_ev (a := tagW r) (by exact t1) (wp_retS (wp_seqI (fun vs s' => ∃ x t, vs = [x, t, fl, I.V v] ∧
    CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → fast2 ops io cmp k v fs = .ok (r, fs')) x s') ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨2, _, rfl, now (o := some false) (fun k => ?_) rfl rfl⟩) fun q5 => wp_ite (fun q => ?_) fun q6 => wp_ite (fun q => ?_) fun q11 =>
      wp_ite (fun q => ?_) fun q7 => wp_ite (fun q => ?_) fun q12 => wp_ite (fun q => ?_) fun q => wp_pure ⟨2, _, rfl, now (o := some false) (fun k => ?_) rfl rfl⟩
    · rw [fast2]; dsimp only; rw [hD]
      cases r with
      | none => rfl
      | sort l => rfl
      | lit k x => rfl
      | _ => exact absurd q (by simp only [tagW]; decide)
    · obtain ⟨c, ls, rfl⟩ := tagW_const t2 q
      obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
      refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw ls) (by exact r2) (wp_callC (N := N) hN (fun _ =>
        const_wp hctx hops hio ho hcmp hV hH hZ hCt hG hIn hC h.dec hAr t2.1 hok) fun x s' _ q => wp_pure ⟨x, _, rfl, ret (fun r fs' q k _ => ?_) x s' q⟩))
      rw [fast2]; dsimp only; rw [hD]; exact q
    · obtain ⟨hd, as, rfl⟩ := tagW_app t2 q
      obtain ⟨⟨hhd, -⟩, -, -⟩ := id hok
      refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_callC (N := N) hN (fun hc => hF _ _ _ _ _ _ hc h.dec hAr ⟨hhd.1, Nat.lt_trans hhd.2 hv.2⟩)
        fun x s' _ q => wp_pure ⟨x, _, rfl, ret (fun r fs' q k hk => ?_) x s' q⟩)
      rw [fast2]; dsimp only; rw [hD]; exact q k (Nat.lt_of_lt_of_le hhd.2 hk)
    · obtain ⟨l, vt, rfl⟩ := tagW_var t2 q
      obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
      have hvt : 0 < vt ∧ vt < v := hok
      refine wp_ev (a := I.V vt) (by exact r2) (wp_callC (N := N) hN (fun _ => (atcAt hctx hops hio hV hZ hCt hG hIn (s.dec.clock + 1)).1 _ _ _ _ _ vt 0 (Nat.lt_succ_self _) h.dec hAr
        ⟨hvt.1, Nat.lt_trans hvt.2 hv.2⟩ (Nat.zero_le _)) fun x s' _ q => wp_pure ⟨x, _, rfl, ret (fun r fs' q k hk => ?_) x s' q⟩)
      rw [fast2]; dsimp only; rw [hD]; exact q k (Nat.lt_of_lt_of_le hvt.2 hk)
    · obtain ⟨S, i, a, rfl⟩ := tagW_proj t2 q
      obtain ⟨r1, -, r3⟩ := h.vrow hv.1 hr rfl
      refine wp_ev (a := nw S) (by exact r1) (wp_ev (a := nw i) (by exact r3 rfl) (wp_callC (N := N) hN (fun _ => projcls_wp hctx hcmp hNv hCt hG hB h.dec t2.1 t2.2.1) ?_))
      rintro _ s3 - ⟨m3, f3, rfl⟩
      exact wp_pure ⟨_, _, rfl, now (fun k => by rw [fast2]; dsimp only; rw [hD]) m3 f3⟩
    · obtain ⟨nd, f, e⟩ : ∃ nd f, r = .lam nd f ∨ r = .thunk nd f := by
        cases r with
        | lam nd f => exact ⟨nd, f, .inl rfl⟩
        | thunk nd f => exact ⟨nd, f, .inr rfl⟩
        | none => exact absurd (by simp only [tagW]; decide) q5
        | sort l => exact absurd (by simp only [tagW]; decide) q5
        | lit k x =>
          refine absurd ?_ q5
          have := t2.2.1
          show (nw k).toNat ≤ (5 : W).toNat; rw [nw_toNat (by omega)]; exact this
        | const c ls => exact absurd rfl q6
        | var l vt => exact absurd rfl q7
        | app hd as => exact absurd rfl q11
        | proj a b c => exact absurd rfl q12
        | pi nd f => exact absurd (show ((if (9 : W) = 9 then (1 : W) else 0) ||| if (9 : W) = 10 then (1 : W) else 0) = 0 from q) (by decide)
      obtain ⟨r1, r2, r3, r4⟩ := node nd f e
      exact wp_ev (a := I.N nd) (by exact r1) (wp_ev (a := I.F f) (by exact r2) (wp_callC (N := N) hN r3
        fun x s' _ q => wp_pure ⟨x, _, rfl, ret (fun r fs' q k hk => (r4 k).trans (q k hk)) x s' q⟩))
    · cases r with
      | pi nd f => rw [fast2]; dsimp only; rw [hD]
      | lam nd f => exact absurd (show ((if (8 : W) = 9 then (1 : W) else 0) ||| if (8 : W) = 10 then (1 : W) else 0) = 0 by decide) q
      | thunk nd f => exact absurd (show ((if (13 : W) = 9 then (1 : W) else 0) ||| if (13 : W) = 10 then (1 : W) else 0) = 0 by decide) q
      | none => exact absurd (by simp only [tagW]; decide) q5
      | sort l => exact absurd (by simp only [tagW]; decide) q5
      | lit k x => rw [fast2]; dsimp only; rw [hD]
      | const c ls => exact absurd rfl q6
      | var l vt => exact absurd rfl q7
      | app hd as => exact absurd rfl q11
      | proj a b c => exact absurd rfl q12
  rintro _ s1 ⟨x, t, rfl, r', fs1, I1, ty1, ⟨q1, rfl⟩, q2⟩
  refine wp_seqI (fun vs s' => vs.getD 0 0 = tri r' ∧ CRes L T nn ty b s I fs (fun r fs' => ∀ k, v < k → fast2 ops io cmp k v fs = .ok (r, fs')) (tri r') s') ?_
    fun vs s' ⟨e, q⟩ => wp_pure (by show CRes L T nn ty b s I fs _ (vs.getD 0 0) s'; rw [e]; exact q)
  refine wp_ite (fun q => wp_pure ⟨rfl, r', fs1, I1, ty1, ⟨q1, rfl⟩, q2⟩) fun _ => ?_
  have hv1 : VOK fs1 v := ⟨hv.1, q2.le.vlt hv.2⟩
  have eI : I1.V v = I.V v := q2.ext.V v hv.2
  obtain ⟨fl1, o1, -⟩ := hC.getV ty1 b s1 I1 fs1 v q2.pre hv1
  obtain ⟨m', ty2, x1, x2⟩ := hC.putV ty1 b s1 I1 fs1 v r' fl1 q2.pre hv1 o1 fun t ht hH2 k hk =>
    (fast2_stb hops hio ho hcmp (h.vd hG) k v hv.2 r' fs1 (q1 k hk)).2 t ht hH2
  rw [eI] at o1 x1
  exact wp_ev (a := fl1) (by exact o1) (wp_upd (m := m') (by exact x1) (wp_pure ⟨rfl, r', fs1, I1, ty2, ⟨q1, rfl⟩, q2.trans x2⟩))

/-- **The readers of the class of a term**, at every clock. -/
theorem fstAt (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (ho : OpsStb ops io) (hcmp : cmp.OK) (hV : EnvN L) (hH : HcAt L) (hZ : ZclAt L cmp) (hNv : NeverAt L)
    (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hB : BodRd L T nn) (hIn : InstAt L io IP) (hC : ClsIn L T nn io cmp) : ∀ N, FstAt io cmp L T nn N ∧ TrmAt io cmp L T nn N
  | 0 => ⟨fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => have ih := fstAt hctx hops hio ho hcmp hV hH hZ hNv hCt hG hB hIn hC N
    ⟨fst_wp hctx hops hio ho hcmp hV hH hZ hNv hCt hG hB hIn hC ih.1 ih.2, trm_wp hctx hops hio ho hcmp hV hH hZ hNv hCt hG hB hIn hC ih.1⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.fstAt
#print axioms ConPanqueque.Lift.Stores.const_wp
