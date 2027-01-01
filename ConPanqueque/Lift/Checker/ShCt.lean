import ConPanqueque.Lift.Checker.ShSpine

/-!
# the constants

**`Cts`**: what the core asks of the old program about constants: their rows (`CnR`), the rules of a recursor (`RlR`), the names with a cell of their own.
Then the functions that read them: `sc_projf`, `sc_isctor`, `sc_num`, `sc_nn`, `sc_nbool`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- A permanent term with no variable of any kind but `k` loose ones. -/
def Pt0 (g : Gs) (n k : Nat) (e : Expr) : Prop := n < N1 ∧ g.D n = some e ∧ e.hasFvar = false ∧ e.looseBVarsBounded k = true

/-- **The row of a rule**, of a recursor with `rP` arguments in front. -/
structure RlR (p : Pm) (m : W → W) (g : Gs) (r rP : Nat) (rl : RecRule) : Prop where
  ctor : ∃ c, ld32 p.C m (104152956928 + nw r <<< (5 : Nat)) = some (nw c) ∧ c < 2 ^ 27 ∧ g.A.name c = rl.ctor
  nf : ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 4) = some (nw rl.nfields) ∧ rl.nfields < 2 ^ 32
  body : ∃ b, ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 8) = some (nw b) ∧ Pt0 g b (rP + rl.nfields) (rl.rhs.lamBody (rP + rl.nfields))
  fire : ∃ f ls o, ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 12) = some (nw f) ∧ f < 3 ∧ ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 16) = some (nw ls) ∧ ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 20) = some (nw o) ∧
    match rl.fire with
    | .plain => f = 0
    | .nested lvls pins => f = 1 ∧ ls < g.A.nls ∧ g.A.lvls ls = lvls ∧ ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 24) = some (nw pins.length) ∧ o + pins.length < 2 ^ 28 ∧ ∀ k e, pins[k]? = some e → ∃ n, ld32 p.C m (103079215104 + nw (o + k) <<< (2 : Nat)) = some (nw n) ∧ Pt0 g n rP e
    | .levels lvls => f = 2 ∧ ls < g.A.nls ∧ g.A.lvls ls = lvls

/-- **The row `w` of the constant `c`**; `r`: where its rules are. -/
structure CnR (p : Pm) (m : W → W) (g : Gs) (c w r : Nat) : Prop where
  ix : ld32 p.C m (98784247808 + nw c <<< (2 : Nat)) = some (nw w)
  lt : w < 2 ^ 25
  kd : ld8 p.C m (94489280512 + nw w <<< (7 : Nat)) = some (nw (kindOf (p.env.find? (g.A.name c))))
  fl : ∃ fl, ld8 p.C m (94489280512 + nw w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 16 ≠ 0 → ∃ t, p.env.findTable? (g.A.name c) = some t) ∧
    (∀ cv mI rP isK rules, p.env.find? (g.A.name c) = some (.recInfo cv mI rP isK rules) → (fl &&& 8 = 0 ↔ isK = false)) ∧
    ∀ cv caps, p.env.find? (g.A.name c) = some (.indInfo cv caps) → (fl &&& 4 = 0 ↔ caps.neverZero = false) ∧ (fl &&& 2 = 0 ↔ caps.eta = false)
  gen : ∀ ci, p.env.find? (g.A.name c) = some ci → ∃ q ty ar res, ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 12) = some (nw q) ∧ Lvl.NmL p.C m g.A q ci.toConstantVal.levelParams ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 16) = some (nw ci.toConstantVal.levelParams.length) ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 4) = some (nw ty) ∧ Pt0 g ty 0 ci.toConstantVal.type ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 20) = some (nw ar) ∧ ar < 2 ^ 32 ∧ (∀ n, n ≤ ar ↔ (Expr.peelPis n ci.toConstantVal.type).isSome = true) ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 24) = some (nw res) ∧ ((res = 4294967295 ∧ formerResSort ci.toConstantVal.type = none) ∨ res < g.A.nl ∧ formerResSort ci.toConstantVal.type = some (g.A.lvl res))
  dfn : ∀ cv v hint, p.env.find? (g.A.name c) = some (.defnInfo cv v hint) → ∃ n, ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 8) = some (nw n) ∧ Pt0 g n 0 v
  ctor : ∀ cv nP nF T, p.env.find? (g.A.name c) = some (.ctorInfo cv nP nF T) → nP < 2 ^ 32 ∧ nF < 2 ^ 32 ∧ ∃ t, ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 36) = some (nw nP) ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 40) = some (nw nF) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 44) = some (nw t) ∧ t < 2 ^ 27 ∧ g.A.name t = T
  recu : ∀ cv mI rP isK rules, p.env.find? (g.A.name c) = some (.recInfo cv mI rP isK rules) → mI < 2 ^ 32 ∧ rP ≤ mI ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 48) = some (nw mI) ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 52) = some (nw rP) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 72) = some (nw r) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 76) = some (nw rules.length) ∧
    r + rules.length < 2 ^ 25 ∧ ∀ j rl, rules[j]? = some rl → RlR p m g (r + j) rP rl
  tbl : ∀ t, p.env.findTable? (g.A.name c) = some t → t.numParams < 2 ^ 32 ∧ t.numFields < 2 ^ 32 ∧ ∃ tc q o, ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 80) = some (nw tc) ∧ tc < 2 ^ 27 ∧ g.A.name tc = t.ctor ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 84) = some (nw t.numParams) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 88) = some (nw t.numFields) ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 92) = some (nw q) ∧ Lvl.NmL p.C m g.A q t.levelParams ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 96) = some (nw t.numFields) ∧
    ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 100) = some (nw o) ∧ o + t.numFields < 2 ^ 28 ∧
    ∀ i, i < t.numFields → ∃ n, ld32 p.C m (103079215104 + nw (o + i) <<< (2 : Nat)) = some (nw n) ∧ Pt0 g n (t.numParams + 1) (t.bodies.getD i default)

theorem kind_lt (o : Option ConstantInfo) : kindOf o < 256 := by unfold kindOf; split <;> decide
theorem kind_ctor {o : Option ConstantInfo} (h : kindOf o = 5) : ∃ cv nP nF T, o = some (.ctorInfo cv nP nF T) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, _, rfl⟩ | (simp [kindOf] at h)
theorem kind_ind {o : Option ConstantInfo} (h : kindOf o = 4) : ∃ cv caps, o = some (.indInfo cv caps) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, rfl⟩ | (simp [kindOf] at h)
theorem kind_defn {o : Option ConstantInfo} (h : kindOf o = 2) : ∃ cv v hint, o = some (.defnInfo cv v hint) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, rfl⟩ | (simp [kindOf] at h)
theorem kind_rec {o : Option ConstantInfo} (h : kindOf o = 6) : ∃ cv mI rP isK rules, o = some (.recInfo cv mI rP isK rules) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, _, _, rfl⟩ | (simp [kindOf] at h)
theorem kind_none {o : Option ConstantInfo} (h : kindOf o ≠ 0) : ∃ ci, o = some ci := by
  cases o with
  | none => exact absurd rfl h
  | some ci => exact ⟨ci, rfl⟩
/-- The kind as the program tests it. -/
theorem kindW {o : Option ConstantInfo} {k : Nat} (hk : k < 2 ^ 64) : nw (kindOf o) = nw k ↔ kindOf o = k := nw_iff (by have := kind_lt o; omega) hk

/-- The names with a cell of their own that the core reads. -/
def prms : List (Nat × Name) := [(68719477248, natName), (68719477256, natZeroName), (68719477264, natSuccName), (68719477272, natAddName), (68719477280, natSubName), (68719477288, natMulName),
  (68719477296, natPowName), (68719477304, natBeqName), (68719477312, natBleName), (68719477320, natDivName), (68719477328, natModName), (68719477336, natGcdName), (68719477344, natLandName), (68719477352, natLorName),
  (68719477360, natXorName), (68719477368, natShiftLeftName), (68719477376, natShiftRightName), (68719477384, boolTrueName), (68719477392, boolFalseName), (68719477400, stringName), (68719477424, byteArrayName)]

/-- **What the core asks of the old program about constants.** -/
structure Cts (σ : Type) (p : Pm) : Prop where
  wf : EnvWF p.env
  row : ∃ Rl : Nat → Nat, ∀ m g, Inv p m g → ∀ c, c < 2 ^ 27 → ∃ w, CnR p m g c w (Rl c)
  /-- the list of the level parameters of a constant has one number -/
  lp : ∃ Ql : Nat → Nat, ∀ m g, Inv p m g → ∀ c w r ci, c < 2 ^ 27 → p.env.find? (g.A.name c) = some ci → CnR p m g c w r → ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 12) = some (nw (Ql c)) ∧ Ql c < 2 ^ 32
  /-- a name has one number -/
  inj : ∀ m g, Inv p m g → ∀ a b, a < 2 ^ 27 → b < 2 ^ 27 → g.A.name a = g.A.name b → a = b
  /-- the length of a list of names, and its members -/
  ln : ∀ m g, Inv p m g → ∀ q ps, Lvl.NmL p.C m g.A q ps → ∃ o, ld32 p.C m (91268055040 + nw q <<< (4 : Nat)) = some (nw o) ∧ ld32 p.C m (91268055040 + nw q <<< (4 : Nat) + 4) = some (nw ps.length) ∧ o + ps.length < 2 ^ 28 ∧
    ∀ k x, ps[k]? = some x → ∃ y, y < 2 ^ 28 ∧ g.A.name y = x ∧ ld32 p.C m (92341796864 + (nw o + nw k) <<< (2 : Nat)) = some (nw y)
  /-- the length of a list of levels -/
  ll : ∀ m g, Inv p m g → ∀ l, l < g.A.nls → ld32 p.C m (91268055040 + nw l <<< (4 : Nat) + 4) = some (nw (g.A.lvls l).length) ∧ (g.A.lvls l).length < 2 ^ 28
  pr : ∀ m g, Inv p m g → ∀ x ∈ prms, ∃ c, m (nw x.1) = nw c ∧ c < 2 ^ 27 ∧ g.A.name c = x.2
  lit : ∀ m g, Inv p m g → (m (nw 68719476792) ≠ 0 → natLitStored p.env = true) ∧ (m (nw 68719476800) ≠ 0 → byteLitStored p.env = true) ∧ (m (nw 68719476808) ≠ 0 → strLitStored p.env = true)
  /-- the first bit of the mask of a permanent term: has it the loose variable 0? -/
  m1 : ∀ m g, Inv p m g → ∀ n e, n < N1 → g.D n = some e → ∃ w, ld32 p.C m (nw n >>> (2 : Nat) + 536870912) = some w ∧ (w &&& 1 = 0 → e.hasLooseBVarB 0 = false)
  /-- `nat_bool_ok`, `str_table_ok`, `byte_table_ok` -/
  nb : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → wp (Nm.l_nat_bool_ok p.C) (Nx p s g fun _ w => w ≠ 0 → (p.env.find? boolTrueName).isSome = true ∧ (p.env.find? boolFalseName).isSome = true) X s
  st : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → wp (Nm.l_str_table_ok p.C) (Nx p s g fun _ w => w ≠ 0 → strTableOk p.env = true) X s
  bt : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → wp (Nm.l_byte_table_ok p.C) (Nx p s g fun _ w => w ≠ 0 → byteTableOk p.env = true) X s
  /-- `nat_divmod` -/
  dm : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (x y : Nat), Hyp p X → Inv p s.mem g → x < 2 ^ 32 → 0 < y → y < 2 ^ 32 →
    wp (Nm.l_nat_divmod p.C (nw x) (nw y)) (fun w s' => w = nw (x / y) ∧ s'.mem (nw 149253259296) = nw (x % y) ∧ Inv p s'.mem g ∧ Stq s.mem s'.mem g g ∧ s'.ffi = s.ffi) X s

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-! ## Rows -/

/-- **The row of a term**, as the program reads it. -/
theorem Inv.dec (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) : ∃ t a b c, Rd g.D g.A n t a b c e ∧ t < 256 ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32 ∧
    ld8 p.C m (nw n + 12) = some (nw t) ∧ ld32 p.C m (nw n) = some (nw a) ∧ ld32 p.C m (nw n + 4) = some (nw b) ∧ ld32 p.C m (nw n + 8) = some (nw c) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  have q := h.rows.Rng hn
  exact ⟨t, a, b, c, r, w.t, w.a, w.b, w.c, w.rdT hC q, w.rdA hC q, w.rdB hC q, w.rdC hC q⟩

/-- A test of the kind. -/
theorem tgt {t k : Nat} (h : t < 256) (hk : k < 2 ^ 64) : nw t = nw k ↔ t = k := nw_iff (by omega) hk

/-- **Maybe a fact about `e`**: 0, or the number of a term with it. -/
def FcO (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : Expr) (j : Expr → J) (w : W) (s' : St σ) : Prop :=
  ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ ∃ r, w = nw r ∧ Fct p.env g'.D e j r)

/-- **A fact about `e`.** -/
def Fc (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : Expr) (j : Expr → J) (w : W) (s' : St σ) : Prop :=
  ∃ g' r, w = nw r ∧ Fct p.env g'.D e j r ∧ At p R φ N s' g' ∧ Up g g'

/-- The head of a term. -/
theorem sc_hd_wp (hY : Hyp p X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    wp (Nm.l_sc_hd p.C (nw e)) (fun w s' => s' = s ∧ ∃ h, w = nw h ∧ g.D h = some E.getAppFn) X s := by
  obtain ⟨t, t1, t2, t3, -⟩ := hA.inv.tag hY.dm he
  refine wp_ev t2 (wp_ite (fun c => ?_) fun c => wp_pure ⟨rfl, e, rfl, by rw [(args_none fun q => c (by rw [t3.2 q]; rfl)).2]; exact he⟩)
  obtain ⟨F, Y, rfl⟩ := t3.1 ((tgt t1 (by decide)).1 c)
  obtain ⟨-, a, b, c', -, -, r3, -, -, d3, -⟩ := hA.inv.rdApp hY.dm he
  exact wp_ev r3 (wp_pure ⟨rfl, c', rfl, d3⟩)

theorem leaves_args : ∀ {e : Expr}, ∀ a ∈ e.getAppArgs, LeavesSub a e := by
  intro e
  induction e with
  | app f a ih _ =>
    intro b hb l hl
    rw [Expr.getAppArgs] at hb
    rw [Expr.fvarLeaves]
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ (ih b h l hl)
    · obtain rfl := List.mem_singleton.1 h; exact List.mem_append_right _ hl
  | _ => exact fun _ h => nomatch h

/-- **`sc_projf`**: the field of a constructor application. -/
theorem sc_projf_wp (hY : Hyp p X) (hT : Cts σ p) {s : St σ} {g : Gs} (hA : At p R φ N s g) {sn i c : Nat} {E : Expr} (hs : sn < 2 ^ 27) (hi : i < 2 ^ 32) (he : g.D c = some E) (h0 : NM.rng E = 0) :
    wp (Nm.l_sc_projf p.C (nw sn) (nw i) (nw c)) (FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·)) X s := by
  have hC := hY.dm
  have no : ∀ {s1 : St σ}, At p R φ N s1 g → wp (PM.pure (SR.retv 0)) (retQ (FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·))) X s1 := fun h => wp_pure ⟨g, h, Up.refl _, .inl rfl⟩
  refine wp_retS (wp_callN hA.clk (fun _ => sc_hd_wp hY hA.dec he) ?_)
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  have hA := hA.dec
  revert hA hcl; generalize s.dec = s; intro hcl hA
  obtain ⟨t, a, b, c', r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun _ => no hA) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  generalize hf : E.getAppFn = F at hh r
  cases r with | const k1 l1 =>
  obtain ⟨Rl, row⟩ := hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv sn hs
  obtain ⟨fl, f1, f2, -⟩ := hw.fl
  refine wp_ev hw.ix (wp_ev f1 (wp_ite (fun _ => no hA) fun q => ?_))
  obtain ⟨tb, htb⟩ := f2 q
  obtain ⟨np32, nf32, tc, ql, o, t80, tc27, tcn, t84, t88, t92, tq, -⟩ := hw.tbl tb htb
  refine wp_ev r2 (wp_ev hw.ix (wp_ev t80 (wp_ite (fun _ => no hA) fun q => ?_)))
  obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  obtain ⟨w', hw'⟩ := row _ _ hA.inv a k1
  refine wp_ev r2 (wp_ev hw'.ix (wp_ev hw'.kd (wp_ite (fun _ => no hA) fun q => wp_popS ?_)))
  obtain ⟨cv, nP, nF, T, hct⟩ := kind_ctor ((kindW (by decide)).1 (Classical.not_not.1 q))
  refine wp_callN hA.clk (fun _ => sc_nargs_wp hY hA.dec he) ?_
  rintro _ s1 _ ⟨rfl, n1, m1, hA1⟩
  have nol : ∀ {f}, wp (PM.pure (SR.retv 0)) (popQ f (retQ (FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·)))) X s1 := fun {f} => wp_pure ⟨g, hA1, Up.refl _, .inl rfl⟩
  have c32 := hA1.inv.rows.lt32 he
  rw [← show s1.mem = s.mem from m1] at *
  refine wp_ev hw.ix (wp_ev t84 (wp_ev hw.ix (wp_ev t88 (wp_ite (fun _ => nol) fun q => wp_ite (fun _ => nol) fun q2 => ?_))))
  have q := Classical.not_not.1 q
  rw [nw_add] at q
  have hn := (nw_iff (by omega) (by omega)).1 q
  have hi2 : i < tb.numFields := by have := mt (nw_le (a := tb.numFields) (b := i) (by omega) (by omega)).2 q2; omega
  obtain ⟨w', hw'⟩ := row _ _ hA1.inv a k1
  obtain ⟨_, _, ar, _, -, -, -, -, -, g1, g2, g3, -⟩ := hw'.gen _ hct
  refine wp_ev r2 (wp_ev hw'.ix (wp_ev g1 (wp_ite (fun _ => nol) fun q3 => ?_)))
  have har := (g3 E.getAppArgs.length).1 (by have := mt (nw_lt (a := ar) (b := E.getAppArgs.length) (by omega) (by omega)).2 q3; omega)
  obtain ⟨lo, -, ln1, ln2, -⟩ := hT.ln _ _ hA1.inv _ _ tq
  obtain ⟨ll1, ll2⟩ := hT.ll _ _ hA1.inv _ l1
  refine wp_ev r3 (wp_ev ll1 (wp_ev hw.ix (wp_ev t92 (wp_ev ln1 (wp_ite (fun _ => nol) fun q4 => ?_)))))
  have hl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q4)
  have hfp : p.env.findProj? (g.A.name sn) i = some (tb.entry i) := by unfold Env.findProj?; rw [htb]; exact if_pos hi2
  have hd : Der p.env (.rd (.proj (g.A.name sn) i E) (E.getAppArgs.getD (tb.numParams + i) (.bvar 0))) :=
    .proj (entry := tb.entry i) hfp (by rw [hf]; exact congrArg (Expr.const · _) tcn) hi2 hn hl (by rw [show (tb.entry i).ctor = tb.ctor from rfl, ← tcn]; exact hct) har
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ k c' E' ds, vs = [nw k, nw tb.numFields, nw tb.numParams, nw E.getAppArgs.length, nw h, nw sn, nw i, nw c'] ∧ g.D c' = some E' ∧ E.getAppArgs = E'.getAppArgs ++ ds ∧ ds.length + k + 1 + i = tb.numFields ∧ At p R φ N s' g) ?_
    ⟨tb.numFields - 1 - i, c, E, [], ?_, he, (List.append_nil _).symm, by rw [List.length_nil]; omega, hA1⟩))
  · rintro _ s2 ⟨k, c', E', ds, rfl, d1, d2, d3, d4⟩
    have d5 : E.getAppArgs.length = E'.getAppArgs.length + ds.length := by rw [d2, List.length_append]
    have hap : ∃ F Y, E' = .app F Y := Classical.byContradiction fun q => by rw [(args_none q).1, List.length_nil] at d5; omega
    obtain ⟨F, Y, rfl⟩ := hap
    refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
    · have q : k = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 q
      obtain ⟨-, x, y, _, -, y2, -, -, y5, -⟩ := d4.inv.rdApp hC d1
      have hy : E.getAppArgs.getD (tb.numParams + i) (.bvar 0) = Y := by
        rw [args_app] at d5
        rw [List.getD_eq_getElem?_getD, d2, Expr.getAppArgs, List.append_assoc, List.getElem?_append_right (by omega), show tb.numParams + i - F.getAppArgs.length = 0 by omega]; rfl
      rw [hy] at hd
      have ym : Y ∈ E.getAppArgs := by rw [d2, Expr.getAppArgs]; simp
      exact wp_ev y2 (wp_pure ⟨g, d4, Up.refl _, .inr ⟨y, rfl, Y, y5, hd, leaves_args _ ym, (rng_args h0).2 _ ym⟩⟩)
    · have q : k ≠ 0 := fun c => q (by rw [c]; rfl)
      obtain ⟨-, x, y, _, x2, -, -, x5, -⟩ := d4.inv.rdApp hC d1
      refine wp_ev (s := s2.dec) x2 (wp_pure ⟨k - 1, x, F, Y :: ds, ?_, x5, by rw [d2, Expr.getAppArgs, List.append_assoc]; rfl, by rw [List.length_cons]; omega, d4.dec⟩)
      show [nw k - 1, nw tb.numFields, nw tb.numParams, nw E.getAppArgs.length, nw h, nw sn, nw i, nw x] = _
      rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega)]
  · show [nw tb.numFields - 1 - nw i, _, _, _, _, _, _, _] = _
    rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega), nw_sub (by omega) (by omega)]

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_projf_wp
