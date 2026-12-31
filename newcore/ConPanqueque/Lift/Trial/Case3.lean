import ConPanqueque.Lift.Trial.CtTab
import ConPanqueque.NM.L2.Case3

/-!
# Trial: `iota_case3`

**`lv_never_zero_wp`**: the loop is `Level.isNeverZero`.  **`case3_wp`**: `iota_case3` is the model's `case3_2`.  `former_sort_walk` is a
contract (`WalkAt`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps Atoms K LvlCmp CEnt Orc6 neverAt instFrame formerSort2 case3_2)

variable {σ : Type}

/-! ### `lv_never_zero` -/

theorem Fd_never {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [a0] = Nm.l_lv_never_zero C a0 := by
  unfold Fd; rw [Nm.F_lv_never_zero h]; rfl

/-- The tag of a level, and what it says. -/
theorem lvTag {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) {j : Nat} (hj : j < a.nl) :
    ∃ t x y, ld8 C m (LVA j + 8) = some (nw t) ∧ ld32 C m (LVA j) = some (nw x) ∧ ld32 C m (LVA j + 4) = some (nw y) ∧
      ((t = 0 ∧ a.lvl j = .zero) ∨ LvDen a j t x y (a.lvl j)) := by
  by_cases h0 : a.lvl j = .zero
  · obtain ⟨r, f, r0, h1, h2, -⟩ := h.ex
    have hc := h.cap
    have j0 : j = 0 := Nat.eq_zero_of_not_pos fun q => (h2 j q hj).nz h0
    have hr := h1 j hj
    exact ⟨(r j).t, _, _, (hr.bytes (by omega) (by rw [j0, r0]; decide)).1, hr.w0, hr.w4, .inl ⟨by rw [j0]; exact r0, h0⟩⟩
  · obtain ⟨t, x, y, h1, h2, h3, h4⟩ := h.row hj h0
    exact ⟨t, x, y, h1, h2, h3, .inr h4⟩

theorem lv_never_zero_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hctx : CtxOK C Nm.prog Nm.exns) : ∀ (N : Nat) (s : St σ) (a : Atoms) (l : Nat),
    LvRep C s.mem a → l < a.nl → s.clock < N →
      wp (Fd C Nm.prog (nm [108, 118, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [nw l])
        (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ↔ (a.lvl l).isNeverZero = false)) X s
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, s, a, l, h, hl, hc => by
    rw [Fd_never hctx]
    dsimp only [Nm.l_lv_never_zero, Nm.s_lv_never_zero]
    refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ l', vs = [nw l'] ∧ l' < a.nl ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧
      (a.lvl l').isNeverZero = (a.lvl l).isNeverZero) ?_ ⟨l, rfl, hl, rfl, rfl, Nat.le_of_lt_succ hc, rfl⟩))
    rintro _ s1 ⟨l', rfl, hl', e1, e2, e3, e4⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    have h1 : LvRep C s1.dec.mem a := by show LvRep C s1.mem a; rw [e1]; exact h
    have hc1 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) e3
    obtain ⟨t, x, y, t1, t2, t3, hd⟩ := lvTag h1 hl'
    refine wp_ev (a := nw t) (by exact t1) ?_
    rcases hd with ⟨rfl, hd⟩ | ⟨rfl, -, -, hd⟩ | ⟨rfl, hx, hy, hd⟩ | ⟨rfl, hx, hy, hd⟩ | ⟨rfl, -, -, hd⟩
    · refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ?_
      exact ⟨e1, e2, by rw [← e4, hd]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
      exact ⟨e1, e2, by rw [← e4, hd]; exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩⟩
    · refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_ev (a := nw x) (by exact t2) (wp_popS (wp_callC (N := N) hc1 (fun hlt => lv_never_zero_wp hctx N _ a x h1 (Nat.lt_trans hx hl') hlt) ?_))
      rintro w s2 hc2 ⟨g1, g2, g3⟩
      have g1 : s2.mem = s1.mem := g1
      have g2 : s2.ffi = s1.ffi := g2
      refine wp_ite (fun q => ?_) fun q => wp_pure ?_
      · refine wp_ev (a := nw y) (by show ld32 C s2.mem _ = _; rw [g1]; exact t3) (wp_pure ⟨y, rfl, Nat.lt_trans hy hl', g1.trans e1, g2.trans e2, hc2, ?_⟩)
        rw [← e4, hd, ConLeche.Level.isNeverZero, g3.mp q]; rfl
      · refine ⟨g1.trans e1, g2.trans e2, ?_⟩
        have : (a.lvl x).isNeverZero = true := by
          cases z : (a.lvl x).isNeverZero with
          | true => rfl
          | false => exact absurd (g3.mpr z) q
        rw [← e4, hd, ConLeche.Level.isNeverZero, this]
        exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩
    · refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_ev (a := nw y) (by exact t3) (wp_pure ⟨y, rfl, Nat.lt_trans hy hl', e1, e2, hc1, ?_⟩)
      rw [← e4, hd, ConLeche.Level.isNeverZero]
    · refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ?_
      exact ⟨e1, e2, by rw [← e4, hd]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-! ### `former_never_zero_at` and `iota_case3` -/

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {cmp : LvlCmp} {O : Nat × Nat → Orc6} {Wh : Nat × Nat → Nat → K Nat}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- `lv_never_zero` on the level store. -/
def NeverAt (L : LvlSvc σ C ops X) : Prop :=
  ∀ (s : St σ) (a : Atoms) (l : Nat), L.Rep s.mem a → l < a.nl →
    wp (Fd C Nm.prog (nm [108, 118, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [nw l])
      (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ↔ (a.lvl l).isNeverZero = false)) X s

/-- **The row of a family.** -/
def IndRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 4 →
    ∃ w p, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw (fs.ct c).nlps) ∧
      (fs.ct c).nlps < 2 ^ 32 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some (nw p) ∧ (∀ ls, ls < fs.atoms.nls → IP s.mem fs.atoms p (fs.ct c).lps ls) ∧
      (∃ fl, ld8 C s.mem (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 4 = 0 ↔ (fs.ct c).nz = false)) ∧
      (ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some (I.N (fs.ct c).ty) ∧ (fs.ct c).ty < nn ∧
        ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 28) = some (nw (fs.ct c).inp) ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 32) = some (nw (fs.ct c).nidx) ∧
        (fs.ct c).inp + (fs.ct c).nidx < 2 ^ 32) ∧
      ((fs.ct c).res = none → ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 24) = some 4294967295) ∧
      ∀ rs, (fs.ct c).res = some rs → ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < fs.atoms.nl

/-- The model's walk over the type of a family. -/
def walk2 (ops : AtomOps) (io : InstOps) (k : Nat) (wh2 : Nat → K Nat) (e : CEnt) (ls : Nat) : K (Option Nat) :=
  K.lift (instFrame io e.lps ls []) >>= fun fe => K.lift (NM.L2.eval ops false k e.ty fe) >>= fun t => formerSort2 ops k wh2 (e.inp + e.nidx) t

/-- `former_sort_walk`. -/
def WalkAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (io : InstOps) (Wh : Nat × Nat → Nat → K Nat) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c ls : Nat), s.clock < N → EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 4 →
    ls < fs.atoms.nls → (fs.ct c).nlps = (fs.atoms.lvls ls).length →
    wp (Fd C Nm.prog (nm [102, 111, 114, 109, 101, 114, 95, 115, 111, 114, 116, 95, 119, 97, 108, 107]) [nw c, nw ls]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun o fs' _ => Runs (fun i => walk2 ops io i.1 (Wh i) (fs.ct c) ls) fs o fs' ∧
        match o with
        | none => x = 0
        | some l => x = nw (l + 1) ∧ l < fs'.atoms.nl ∧ l < 2 ^ 32) s') X s

theorem EStep.at {m : W → W} {φ : HolFfiState σ} {s1 s' : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh}
    (h : EStep L T nn ty b m φ I fs ty1 s1 I1 fs1) (e1 : s'.mem = s1.mem) (e2 : s'.ffi = s1.ffi) : EStep L T nn ty b m φ I fs ty1 s' I1 fs1 :=
  ⟨by rw [e2]; exact h.sf, h.ext, h.nodes, h.grow, h.le, h.gh, h.pre.at e1 e2, by rw [e1]; exact h.keep⟩

theorem EPre.lrep (h : EPre L T nn ty b s I fs) : L.Rep s.mem fs.atoms := by
  obtain ⟨⟨cells, hq, -⟩, -, -⟩ := h
  exact hq.evm.lvl

/-- What `case3_2` does at a family that is not known to be never zero. -/
def resStep (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat) (wh2 : Nat → K Nat) (e : CEnt) (ls : Nat) : K Bool :=
  match e.res with
  | some rs => K.lift (neverAt ops io cmp e.lps rs ls)
  | none => walk2 ops io k wh2 e ls >>= fun r =>
    match r with
    | some l => K.read fun s => !(cmp.never s.atoms l)
    | none => pure true

theorem case3_none {c ls : Nat} {k : Nat × Nat → K Bool} (hk : (fs.ct c).kind = 4) (hl : (fs.ct c).nlps = (fs.atoms.lvls ls).length) (hz : (fs.ct c).nz = false)
    {r : Bool} {fs' : NM.L2.State} (hO : ∀ i, k i = case3_2 ops io cmp i.1 (Wh i) false c ls)
    (h : Runs (fun i => resStep ops io cmp i.1 (Wh i) (fs.ct c) ls) fs r fs') : Runs k fs r fs' := by
  have q : Runs (fun i => K.read (fun s => (s.ct c, (s.atoms.lvls ls).length)) >>= fun q =>
      if q.1.kind = 4 then if q.1.nlps = q.2 then match q.1.nz with
        | true => pure false
        | false => resStep ops io cmp i.1 (Wh i) q.1 ls else pure true else pure true) fs r fs' :=
    (Runs.read _ fs).bind (h.eq fun i => by dsimp only; rw [ite_eq_left hk, ite_eq_left hl, hz])
  refine q.eq fun i => ?_
  rw [hO, case3_2]
  rw [read_bind, read_bind]
  dsimp only
  rw [ite_eq_left hk, ite_eq_left hl, ite_eq_left hk, ite_eq_left hl, hz]
  dsimp only
  unfold resStep walk2
  cases (fs.ct c).res with
  | some rs => rfl
  | none =>
    dsimp only
    refine Eq.trans ?_ (bind_assoc' ..).symm
    exact congrFun (congrArg (K.bind _) (funext fun fe => funext fun s' => (bind_assoc' ..).symm)) fs

theorem runs_never {lps : List ConLeche.Name} {rs ls i l : Nat} {a1 a2 : Atoms} (h1 : io.instMk fs.atoms lps ls = .ok (i, a1)) (h2 : ops.linst a1 rs i = .ok (l, a2)) :
    Runs (fun _ => K.lift (neverAt ops io cmp lps rs ls)) fs (!(cmp.never a2 l)) { fs with atoms := a2 } := by
  refine (Runs.mk0 (0) [] (fun _ _ _ _ => ?_))
  show K.lift _ _ _ = _
  unfold K.lift neverAt NM.L2.mbind NM.L2.atomM
  simp only [h1, h2]

/-- **`former_never_zero_at`.** -/
theorem former_wp (_hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hcmp : cmp.OK) (hV : EnvN L) (hId : IndRd L T nn IP) (hIn : InstAt L io IP)
    (hNv : NeverAt L) {N : Nat} (hWk : WalkAt L T io Wh nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {c ls : Nat} (hc : c < 2 ^ 27)
    (hk : (fs.ct c).kind = 4) (hls : ls < fs.atoms.nls) (hl : (fs.ct c).nlps = (fs.atoms.lvls ls).length) :
    wp (Nm.l_former_never_zero_at C (nw c) (nw ls)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => resStep ops io cmp i.1 (Wh i) (fs.ct c) ls) fs r fs' ∧ (x = 0 ↔ r = true)) s') X s := by
  obtain ⟨w, p, w1, -, -, w2, hip, -, -, w3, w4⟩ := hId ty b s I fs c h hc hk
  dsimp only [Nm.l_former_never_zero_at, Nm.s_former_never_zero_at]
  have fin : ∀ {x : W} {v : Bool}, (x = 0 ↔ v = false) → (x = 0 ↔ (!v) = true) := fun {x v} q => by
    rw [q]; cases v <;> decide
  cases hres : (fs.ct c).res with
  | some rs =>
    obtain ⟨r1, r2, r3⟩ := w4 rs hres
    refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw rs) (by exact r1) (wp_retS (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd (nw_inj (b := 4294967295) (by omega) (by decide) (Decidable.byContradiction q)) (by omega)))))
    refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact w2) ?_)
    refine wp_callC (N := N) hN (fun _ => inst_eng hio hV hIn h.dec hls (hip ls hls)) ?_
    rintro _ s1 hc1 ⟨i, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
    have z5 : EStep L T nn ty b s.mem s.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => linst_eng hops hV z5.pre.dec (Nat.lt_of_lt_of_le r3 z5.le.atoms.nl) z2) ?_)
    rintro _ s2 hc2 ⟨l, a2, ty2, y1, rfl, y2, y3, y4, y5⟩
    have y5 : EStep L T nn ty1 b s1.mem s1.ffi I1 { fs with atoms := a1 } ty2 s2 I1 { fs with atoms := a2 } := y5
    refine wp_popS (wp_callC (N := N) hc2 (fun _ => hNv _ a2 l y5.pre.dec.lrep y4) ?_)
    rintro x s3 hc3 ⟨g1, g2, g3⟩
    refine wp_pure ⟨!(cmp.never a2 l), _, I1, ty2, ⟨(runs_never z3 y1).eq fun i => by unfold resStep; rw [hres], ?_⟩, (z5.trans y5).at g1 g2⟩
    rw [← hcmp.never a2 l y4] at g3
    exact fin g3
  | none =>
    refine wp_ev (a := w) (by exact w1) (wp_ev (a := 4294967295) (by exact w3 hres) (wp_retS (wp_seqS (wp_ite (fun q => absurd rfl q) fun _ => wp_pure ?_))))
    refine wp_callC (N := N) hN (fun hlt => hWk ty b s.dec I fs c ls hlt h.dec hc hk hls hl) ?_
    rintro x s1 hc1 ⟨o, fs1, I1, ty1, ⟨u1, u2⟩, u3⟩
    have u3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := u3
    cases o with
    | none =>
      have u2 : x = 0 := u2
      subst u2
      refine wp_ite (fun _ => wp_pure ⟨true, fs1, I1, ty1, ⟨(u1.bind (g := fun _ r => match r with
        | some l => K.read fun s => !(cmp.never s.atoms l)
        | none => pure true) (Runs.pure true fs1)).eq fun i => by unfold resStep; rw [hres], ⟨fun _ => rfl, fun _ => rfl⟩⟩, u3⟩) fun q => absurd rfl q
    | some l =>
      obtain ⟨rfl, u4, u5⟩ := u2
      have e1 : nw (l + 1) - 1 = nw l := by
        apply BitVec.eq_of_toNat_eq
        simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
      refine wp_ite (fun q => absurd (congrArg BitVec.toNat q) (by rw [show (0 : W).toNat = 0 from rfl]; simp only [nw, BitVec.toNat_ofNat]; omega)) fun _ => wp_popS ?_
      rw [e1]
      refine wp_callC (N := N) hc1 (fun _ => hNv _ fs1.atoms l u3.pre.dec.lrep u4) ?_
      rintro x s3 hc3 ⟨g1, g2, g3⟩
      refine wp_pure ⟨!(cmp.never fs1.atoms l), fs1, I1, ty1, ⟨(u1.bind (g := fun _ r => match r with
        | some l => K.read fun s => !(cmp.never s.atoms l)
        | none => pure true) (Runs.read (fun s => !(cmp.never s.atoms l)) fs1)).eq fun i => by unfold resStep; rw [hres], ?_⟩, u3.at g1 g2⟩
      rw [← hcmp.never fs1.atoms l u4] at g3
      exact fin g3

/-- **`iota_case3`** is the model's `case3_2`. -/
theorem case3_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hcmp : cmp.OK) (hV : EnvN L) (hCt : CtRd L T nn) (hId : IndRd L T nn IP)
    (hIn : InstAt L io IP) (hNv : NeverAt L) (hO : ∀ isk c ls fs r fs', Runs (fun i => case3_2 ops io cmp i.1 (Wh i) isk c ls) fs r fs' → Runs (fun i => (O i).case3 isk c ls) fs r fs')
    {N : Nat} (hWk : WalkAt L T io Wh nn N) : Case3At L T O nn N := by
  intro ty b s I fs k isk c ls hlt h hkk hc hls hls32
  have hN : s.clock ≤ N := Nat.le_of_lt hlt
  unfold Fd; rw [Nm.F_iota_case3 hctx]
  show wp (Nm.l_iota_case3 C k (nw c) (nw ls)) _ _ _
  dsimp only [Nm.l_iota_case3, Nm.s_iota_case3]
  -- an answer without a step
  have now : ∀ {x : W} (r : Bool), (x = 0 ↔ r = false) → (∀ i : Nat × Nat, case3_2 ops io cmp i.1 (Wh i) isk c ls fs = (pure r : K Bool) fs) →
      ERes L T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun i => (O i).case3 isk c ls) fs r fs' ∧ (x = 0 ↔ r = false)) s := fun {x} r q1 q2 =>
    ⟨r, fs, I, ty, ⟨hO _ _ _ _ _ _ ((Runs.pure r fs).eq q2), q1⟩, EStep.refl h⟩
  refine wp_ite (fun q => ?_) fun q => wp_pure ?_
  case refine_2 =>
    obtain rfl : isk = true := by
      cases isk with
      | true => rfl
      | false => exact absurd (hkk.mpr rfl) q
    exact now false ⟨fun _ => rfl, fun _ => rfl⟩ fun _ => rfl
  obtain rfl := hkk.mp q
  clear q
  obtain ⟨w, w1, w2, w3, -⟩ := hCt.row ty b s I fs c h hc
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact w2) (wp_ite (fun q => wp_pure ?_) fun q => ?_))
  · refine now true ⟨fun q => absurd q (by decide), fun q => nomatch q⟩ fun _ => ?_
    rw [case3_2, read_bind]
    exact congrFun (ite_eq_right (show ¬ (fs.ct c).kind = 4 from fun e => q (by rw [e]; rfl))) fs
  have hk : (fs.ct c).kind = 4 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  clear q
  obtain ⟨w', p, v1, v2, v3, -, -, ⟨fl, v4, v5⟩, -⟩ := hId ty b s I fs c h hc hk
  obtain ⟨n1, n2⟩ := hCt.len ty b s I fs ls h hls
  refine wp_ev (a := w') (by exact v1) (wp_ev (a := nw (fs.ct c).nlps) (by exact v2) (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact n1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)))
  · refine now true ⟨fun q => absurd q (by decide), fun q => nomatch q⟩ fun _ => ?_
    rw [case3_2, read_bind]
    dsimp only
    rw [ite_eq_left hk, ite_eq_right (show ¬ (fs.ct c).nlps = (fs.atoms.lvls ls).length from fun e => q (by rw [e]))]
  have hl : (fs.ct c).nlps = (fs.atoms.lvls ls).length := nw_inj v3 n2 (Decidable.byContradiction q)
  clear q
  refine wp_ev (a := w') (by exact v1) (wp_ev (a := fl) (by exact v4) (wp_ite (fun q => ?_) fun q => wp_pure ?_))
  case refine_2 =>
    have hz : (fs.ct c).nz = true := by
      cases z : (fs.ct c).nz with
      | true => rfl
      | false => exact absurd (v5.mpr z) q
    refine now false ⟨fun _ => rfl, fun _ => rfl⟩ fun _ => ?_
    rw [case3_2, read_bind]
    dsimp only
    rw [ite_eq_left hk, ite_eq_left hl, hz]
  have hz := v5.mp q
  refine wp_retS (wp_callC (N := N) hN (fun _ => by
    unfold Fd; rw [Nm.F_former_never_zero_at hctx]
    exact former_wp (cmp := cmp) (Wh := Wh) hctx hops hio hcmp hV hId hIn hNv hWk (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hc hk hls hl) ?_)
  rintro x s1 hc1 ⟨r, fs1, I1, ty1, ⟨u1, u2⟩, u3⟩
  have u3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := u3
  refine wp_pure ⟨r, fs1, I1, ty1, ⟨hO _ _ _ _ _ _ (case3_none hk hl hz (fun _ => rfl) u1), ?_⟩, u3⟩
  by_cases q : x = 0
  · rw [ite_eq_left q, u2.mp q]; exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩
  · rw [ite_eq_right q]
    cases r with
    | true => exact absurd (u2.mpr rfl) q
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

theorem neverAt_lvl (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat)
    (S : SPar) : NeverAt (lvlSvc hctx hD hX slot S) := fun s a l hr hl =>
  lv_never_zero_wp hctx (s.clock + 1) s a l hr.1.lv hl (Nat.lt_succ_self _)

theorem CtIn.ind (h : CtIn hctx hD hX slot S Lp Rl T nn) : IndRd (lvlSvc hctx hD hX slot S) T nn (InstP C) := fun ty b s I fs c hp hc hk => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  obtain ⟨⟨fl, t1, t1', -⟩, t2, t3, t4⟩ := q.ind hk
  exact ⟨w, Lp c, w1, q.nlps.1, q.nlps.2, q.lps.1, fun ls hls => ⟨hp.rep.2.1 _ _ q.lps.2, hls⟩, ⟨fl, t1, t1'⟩, t4, t2, t3⟩

/-- **`iota_case3`** on the level store in memory: what is left is `former_sort_walk`. -/
theorem case3At_lvl {cmp : LvlCmp} {O : Nat × Nat → Orc6} {Wh : Nat × Nat → Nat → K Nat} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s)
    (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn)
    (hO : ∀ isk c ls fs r fs', Runs (fun i => case3_2 (lvlOps slot) (lvlInst slot) cmp i.1 (Wh i) isk c ls) fs r fs' → Runs (fun i => (O i).case3 isk c ls) fs r fs')
    {N : Nat} (hWk : WalkAt (lvlSvc hctx hD hX slot S) T (lvlInst slot) Wh nn N) : Case3At (lvlSvc hctx hD hX slot S) T O nn N :=
  case3_wp hctx (lvlOps_ok slot) (lvlInst_ok slot) hcmp hV hT.rd hT.ind (instAt_lvl hctx hD hX hX1 slot S _) (neverAt_lvl hctx hD hX slot S) hO hWk
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lv_never_zero_wp
#print axioms ConPanqueque.Lift.Stores.case3_wp
#print axioms ConPanqueque.Lift.Stores.neverAt_lvl
#print axioms ConPanqueque.Lift.Stores.CtIn.ind
#print axioms ConPanqueque.Lift.Stores.case3At_lvl
