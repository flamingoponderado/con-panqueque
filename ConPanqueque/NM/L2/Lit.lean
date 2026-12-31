import ConPanqueque.NM.L2.Core

/-!
# NM/L2/Lit: the literal reductions on the flat stores, and the knot closed

`lit2` is `reduce_nat` of `12_red.pk:164-257`: `Nat.succ` on a numeral, the binary operations,
`ByteArray.size` and get-as-`Nat`, written like L1's `reduceLitS` (`NM/S/Lit.lean`).

**The contract of numerals** (`LitOps`).  A numeral is a literal row `(kind, x)` whose
denotation `Atoms.lit kind x` is `natVal n`.  L2a READS the number of an operand from the
denotation (as it reads the length of a level list) and computes the operation by the
specification `natOpResult`; the only service is `mkNat m`: the row of the numeral `m`, in a
grown atom store, or a failure.  Three implementations satisfy it:

* the engine of nm-pancake eb8cb9e: `mk_small` (`m < 2^32` is the row `(V_NAT, m)`, anything
  larger is `E_DEFER`), with operands above `2^32` refused before the operation;
* verified bignum routines on digit strings: `mkNat` interns the string of `m`, the operand's
  number is the value of its string, each routine is proved against `natOpResult`;
* an FFI: the same statement, assumed.

For the last two `mkNat` ALLOCATES an id: `Atoms.litR` says which literals are in use, and
`Atoms.Ext.lit` that those keep their denotation.

`steps`, `steps_ok`, `knot_sim'`: the knot of `L2/Whnf` with every step of the flat machine;
the parameters left are `Sub` (ι, literal projections).
-/

namespace NM.L2
open ConLeche ConLeche.Rules

/-! ## The numeral service -/

/-- `mkNat a m`: the literal row of the numeral `m`. -/
structure LitOps where
  mkNat : Atoms → Nat → Except Err ((Nat × Nat) × Atoms)
  /-- the level list `[0]` (`ll_mk(b, 1, 0)` of `lit_list`, `12_red.pk`) -/
  zeroList : Atoms → Except Err (Nat × Atoms) := fun _ => .error .internal
  /-- the byte array literal of the UTF-8 bytes of the string literal `(k, x)` (`str_to_bytes`,
  `12_red.pk:386-401` at nm-pancake ab85d44: the encoding loop, `blob_mk(1, …)`) -/
  strBytes : Atoms → Nat → Nat → Except Err ((Nat × Nat) × Atoms) :=
    fun _ _ _ => .error .internal

structure LitOps.OK (lo : LitOps) : Prop where
  mkNat : ∀ (a a' : Atoms) (m k x : Nat), lo.mkNat a m = .ok ((k, x), a') →
    a.Ext a' ∧ a'.litR k x ∧ a'.lit k x = .natVal m ∧ (a.Inj → a'.Inj)
  zeroList : ∀ (a a' : Atoms) (l : Nat), lo.zeroList a = .ok (l, a') →
    a.Ext a' ∧ l < a'.nls ∧ a'.lvls l = [.zero] ∧ (a.Inj → a'.Inj)
  strBytes : ∀ (a a' : Atoms) (k x k' x' : Nat), lo.strBytes a k x = .ok ((k', x'), a') →
    a.Ext a' ∧ a'.litR k' x' ∧ (a.Inj → a'.Inj) ∧
      ∀ str, a.lit k x = .strVal str → a'.lit k' x' = .byteArrayVal str.toUTF8

/-- The value of the numeral `m` (`mk_small`). -/
def mkNatM (lo : LitOps) (m : Nat) : M Nat := fun s =>
  match lo.mkNat s.atoms m with
  | .ok ((k, x), a') => internV (.lit k x) { s with atoms := a' }
  | .error e => .error e

theorem mkNatM_spec {lo : LitOps} (hlo : lo.OK) {s s' : State} {m v : Nat} (hwf : s.WF)
    (hc : s.COK) (h : mkNatM lo m s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (s.atoms.Inj → s'.atoms.Inj) ∧ s'.c = s.c ∧ VOK s' v ∧
      absV s' v = .lit (.natVal m) := by
  unfold mkNatM at h
  split at h
  · rename_i k x a' hm
    obtain ⟨hx, hlr, hlit, hinj⟩ := hlo.mkNat _ _ _ _ _ hm
    obtain ⟨hle1, hwf1⟩ := hwf.setAtoms hx
    obtain ⟨hle2, hwf2, hrow, hpos, ha, -, -⟩ :=
      internV_spec (r := .lit k x) hwf1 hlr (fun h => nomatch h) h
    have hc2 : s'.c = s.c := internV_c (s := { s with atoms := a' }) h
    refine ⟨hle1.trans hle2, hwf2, hc.mono hwf (hle1.trans hle2) hc2, fun hj => ha ▸ hinj hj, hc2,
      ⟨hpos, lt_of_get hrow⟩, ?_⟩
    rw [hwf2.absV_eq hrow]
    show Val.lit (s'.atoms.lit k x) = _
    rw [ha]
    exact congrArg Val.lit hlit
  · exact nomatch h

theorem mkNatM_plain {lo : LitOps} {s s' : State} {m v : Nat}
    (h : mkNatM lo m s = .ok (v, s')) : Plain s s' := by
  unfold mkNatM at h
  split at h
  · rename_i k x a' _
    exact (Plain.of_vals (s := s) (s' := { s with atoms := a' }) rfl).trans (internV_plain rfl h)
  · exact nomatch h

def mkNatK (lo : LitOps) (m : Nat) : K (Option Nat) :=
  K.lift (mkNatM lo m) >>= fun v => pure (some v)

theorem internConst_spec {s s' : State} {c v : Nat} (hwf : s.WF) (hc : s.COK)
    (h : internV (.const c 0) s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ s'.atoms = s.atoms ∧ s'.c = s.c ∧ VOK s' v ∧
      absV s' v = .const (s.atoms.name c) [] := by
  obtain ⟨hle, hwf', hrow, hpos, ha, -, -⟩ :=
    internV_spec (r := .const c 0) hwf hwf.atoms.nls (fun h => nomatch h) h
  refine ⟨hle, hwf', hc.mono hwf hle (internV_c h), ha, internV_c h, ⟨hpos, lt_of_get hrow⟩, ?_⟩
  rw [absV_const hwf' hrow, ha, hwf.atoms.lvls0]

/-! ## Readers -/

/-- `nat_arg`: the number of a weak-head normal value (a numeral, or `Nat.zero`). -/
def rawNat2 (s : State) (w : Nat) : Option Nat :=
  match rowD s w with
  | .lit k x =>
    match s.atoms.lit k x with
    | .natVal n => some n
    | _ => none
  | .const c ls => if s.atoms.name c = natZeroName ∧ ls = 0 then some 0 else none
  | _ => none

theorem lvls_nil_iff {s : State} (hI : Inv s) {ls : Nat} (hls : ls < s.atoms.nls) :
    s.atoms.lvls ls = [] ↔ ls = 0 :=
  ⟨fun h => hI.inj.lvls ls 0 hls hI.wf.atoms.nls (h.trans hI.wf.atoms.lvls0.symm),
    fun h => h ▸ hI.wf.atoms.lvls0⟩

theorem rawNat?_of_kind {W : Val} (h2 : kindV W ≠ 2) (h3 : kindV W ≠ 3) : W.rawNat? = none := by
  cases W <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h3

theorem rawNat2_spec {s : State} (hI : Inv s) {w : Nat} {W : Val} (h : VR s w W) :
    rawNat2 s w = W.rawNat? := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : W = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hkd : kindV W = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  unfold rawNat2
  rw [rowD_of hr]
  cases r with
  | lit k x =>
    have hW : W = .lit (s.atoms.lit k x) := hX
    rw [hW]
    dsimp only
    cases s.atoms.lit k x <;> rfl
  | const c ls =>
    have hW : W = .const (s.atoms.name c) (s.atoms.lvls ls) := hX
    have hls : ls < s.atoms.nls := hI.wf.rows w _ hr
    rw [hW]
    dsimp only
    by_cases h0 : ls = 0
    · subst h0
      rw [hI.wf.atoms.lvls0]
      simp [Val.rawNat?]
    · have hne : s.atoms.lvls ls ≠ [] := fun h' => h0 ((lvls_nil_iff hI hls).mp h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h0 h'.2)]
      generalize s.atoms.lvls ls = L at hne
      cases L with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
  | _ => exact (rawNat?_of_kind (by rw [hkd]; simp [VRec.kind]) (by rw [hkd]; simp [VRec.kind])).symm

/-- A byte-array literal reading. -/
def rawBytes2 (s : State) (w : Nat) : Option ByteArray :=
  match rowD s w with
  | .lit k x =>
    match s.atoms.lit k x with
    | .byteArrayVal b => some b
    | _ => none
  | _ => none

theorem rawBytes?_of_kind {W : Val} (h2 : kindV W ≠ 2) : W.rawBytes? = none := by
  cases W <;> first | rfl | exact absurd rfl h2

theorem rawBytes2_spec {s : State} (hI : Inv s) {w : Nat} {W : Val} (h : VR s w W) :
    rawBytes2 s w = W.rawBytes? := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : W = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hkd : kindV W = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  unfold rawBytes2
  rw [rowD_of hr]
  cases r with
  | lit k x =>
    have hW : W = .lit (s.atoms.lit k x) := hX
    rw [hW]
    dsimp only
    cases s.atoms.lit k x <;> rfl
  | _ => exact (rawBytes?_of_kind (by rw [hkd]; simp [VRec.kind])).symm

/-! ## The shape `c a` / `c a b` with a constant without levels -/

def litHead (s : State) : VRec → Option Name
  | .const c ls => if ls = 0 then some (s.atoms.name c) else none
  | _ => none

/-- The head's name and the arguments of a spine whose head is a constant with the empty
level list (`VB(h) == 0`). -/
def litShape (s : State) (v : Nat) : Option (Name × List Nat) :=
  match rowD s v with
  | .app h args => (litHead s (rowD s h)).map (·, args)
  | _ => none

theorem litHead_of_kind {s : State} {r : VRec} (h : r.kind ≠ 3) : litHead s r = none := by
  cases r <;> first | rfl | exact absurd rfl h

theorem litShape_spec {s : State} {v : Nat} {X : Val} (hI : Inv s) (h : VR s v X) :
    (∀ N args, litShape s v = some (N, args) →
      X = .app (.const N []) (args.map (absV s)) ∧ ∀ x ∈ args, VOK s x) ∧
    (litShape s v = none → ∀ c args, X ≠ .app (.const c []) args) := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : X = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hkd : kindV X = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  have hok := hI.wf.rows v r hr
  unfold litShape
  rw [rowD_of hr]
  cases r with
  | app hd args =>
    obtain ⟨⟨hhd, hargs⟩, -, rh, hrh, -⟩ := hok
    have hXa : X = .app (absV s hd) (args.map (absV s)) := hX
    have hkh := kind_abs hI.wf hrh
    dsimp only
    rw [rowD_of hrh]
    by_cases hk3 : rh.kind = 3
    · obtain ⟨c, ls, rfl⟩ := row_const_of_kind hk3
      have hcst := absV_const hI.wf hrh
      have hls : ls < s.atoms.nls := hI.wf.rows hd _ hrh
      by_cases h0 : ls = 0
      · subst h0
        simp only [litHead, ↓reduceIte, Option.map_some]
        refine ⟨fun N args' he => ?_, fun he => nomatch he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        rw [hXa, hcst, hI.wf.atoms.lvls0]
        exact ⟨rfl, fun x hx => ⟨(hargs x hx).1, Nat.lt_trans (hargs x hx).2 h.1.2⟩⟩
      · simp only [litHead, h0, ↓reduceIte, Option.map_none]
        refine ⟨fun _ _ he => (nomatch he), fun _ c' args' he => ?_⟩
        rw [hXa, hcst] at he
        obtain ⟨h1, -⟩ := Val.app.inj he
        obtain ⟨-, h2⟩ := Val.const.inj h1
        exact h0 ((lvls_nil_iff hI hls).mp h2)
    · rw [litHead_of_kind hk3]
      refine ⟨fun _ _ he => (nomatch he), fun _ c' args' he => ?_⟩
      rw [hXa] at he
      obtain ⟨h1, -⟩ := Val.app.inj he
      rw [h1] at hkh
      exact hk3 hkh.symm
  | _ =>
    refine ⟨fun _ _ he => (nomatch he), fun _ c' args' he => ?_⟩
    rw [he] at hkd
    simp [VRec.kind, kindV] at hkd

/-! ## The reductions -/

/-- The value of an operation's result (`natResult`): a numeral, or a stored `Bool`
constructor. -/
def natRes2 (lo : LitOps) : Option Expr → K (Option Nat)
  | some (.lit (.natVal m)) => mkNatK lo m
  | some (.lit _) => K.fail .internal
  | some (.const k []) =>
    K.read (fun s => if k = s.atoms.name s.cfg.boolTrue then some s.cfg.boolTrue
      else if k = s.atoms.name s.cfg.boolFalse then some s.cfg.boolFalse else none) >>= fun o =>
      match o with
      | none => K.fail .internal
      | some id =>
        K.read (fun s => (s.ct id).kind) >>= fun kd =>
          if kd = 0 then pure none
          else K.lift (internV (.const id 0)) >>= fun v => pure (some v)
  | _ => pure none

/-- `nat_bool_ok`. -/
def bools2 (s : State) : Bool := decide ((s.ct s.cfg.boolTrue).kind ≠ 0) && decide ((s.ct s.cfg.boolFalse).kind ≠ 0)

/-- **`reduce_nat`, the `Nat` cases**: `Nat.succ` on a numeral, a binary operation on two. -/
def natRed2 (lo : LitOps) (wh : Nat → K Nat) (v : Nat) : K (Option Nat) :=
  K.read (fun s => (litShape s v, s.cfg.natLit, bools2 s)) >>= fun q =>
    match q.1 with
    | some (N, [a]) =>
      if N = natSuccName ∧ q.2.1 = true then
        wh a >>= fun w => K.read (fun s => rawNat2 s w) >>= fun o =>
          match o with
          | some n => mkNatK lo (n + 1)
          | none => pure none
      else pure none
    | some (N, [a, b]) =>
      if N ∈ natBinOpNames ∧ q.2.1 = true ∧ (N = natBeqName ∨ N = natBleName → q.2.2 = true) then
        wh a >>= fun wa => K.read (fun s => rawNat2 s wa) >>= fun o =>
          match o with
          | none => pure none
          | some n₁ =>
            wh b >>= fun wb => K.read (fun s => rawNat2 s wb) >>= fun o₂ =>
              match o₂ with
              | none => pure none
              | some n₂ => natRes2 lo (natOpResult N n₁ n₂)
      else pure none
    | _ => pure none

/-- **`reduce_nat`, the byte-array cases**: `ByteArray.size` and get-as-`Nat`. -/
def byteRed2 (lo : LitOps) (wh : Nat → K Nat) (v : Nat) : K (Option Nat) :=
  K.read (fun s => (litShape s v, s.cfg.byteLit)) >>= fun q =>
    match q.1 with
    | some (N, [a]) =>
      if N = byteArraySizeName ∧ q.2 = true then
        wh a >>= fun w => K.read (fun s => rawBytes2 s w) >>= fun o =>
          match o with
          | some b => mkNatK lo b.size
          | none => pure none
      else pure none
    | some (N, [a, i]) =>
      if N = byteArrayGetAsNatName ∧ q.2 = true then
        wh a >>= fun wa => K.read (fun s => rawBytes2 s wa) >>= fun o =>
          match o with
          | none => pure none
          | some b =>
            wh i >>= fun wi => K.read (fun s => rawNat2 s wi) >>= fun o₂ =>
              match o₂ with
              | none => pure none
              | some n => mkNatK lo (byteGetAsNat b n)
      else pure none
    | _ => pure none

/-- **`reduce_nat`** (`reduceLitS`). -/
def lit2 (lo : LitOps) (wh : Nat → K Nat) (v : Nat) : K (Option Nat) :=
  natRed2 lo wh v >>= fun o =>
    match o with
    | none => byteRed2 lo wh v
    | some r => pure (some r)

section Sims
variable {env : Env} {tr : Nat → Option Snap}

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : ite c a b = a := by
  simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : ite c a b = b := by
  simp [h]

theorem optR_none {s : State} : OptR s none none := ⟨rfl, fun _ h => nomatch h⟩

theorem sim_mkNat {lo : LitOps} (hlo : lo.OK) (m : Nat) {pre : State → Prop} :
    Sim env tr pre (mkNatK lo m) (Pure.pure (some (Val.lit (.natVal m))) : NM.M St (Option Val))
      OptR := by
  unfold mkNatK
  refine Sim.bindL (b := ()) (R := fun s v _ => VR s v (.lit (.natVal m)))
    (Sim.lift fun s v s' hI _ hm => ?_) fun v =>
      Sim.pure fun s hI h => ⟨by rw [← h.1.2]; rfl, fun r hr => by cases hr; exact h.1.1⟩
  obtain ⟨hle, hwf', hc', hinj, hceq, hv, habs⟩ := mkNatM_spec hlo hI.wf hI.cok hm
  exact ⟨hle, hwf', hc', hinj hI.inj, by rw [hceq], by rw [hceq],
    hI.cov.plain hI.wf hle (mkNatM_plain hm), hv, habs⟩

theorem kindOf_eq_zero {o : Option ConstantInfo} : kindOf o = 0 ↔ o = none := by
  cases o with
  | none => simp [kindOf]
  | some ci => cases ci <;> simp [kindOf]

theorem sim_natRes {lo : LitOps} (hlo : lo.OK) (e : Option Expr) {pre : State → Prop} :
    Sim env tr pre (natRes2 lo e) (Pure.pure (natResult env e) : NM.M St (Option Val)) OptR := by
  unfold natRes2
  split
  · exact sim_mkNat hlo _
  · exact Sim.fail
  · rename_i k
    refine Sim.readL fun s0 hI0 _ => ?_
    have key : ∀ id, k = s0.atoms.name id → Sim env tr (fun s => s = s0)
        (K.read (fun s => (s.ct id).kind) >>= fun kd =>
          if kd = 0 then pure none
          else K.lift (internV (.const id 0)) >>= fun v => pure (some v))
        (Pure.pure (natResult env (some (.const k []))) : NM.M St (Option Val)) OptR := by
      intro id hk
      refine Sim.readL0 fun _ hct => ?_
      have hkk := hct.kind id
      rw [← hk] at hkk
      by_cases h0 : (s0.ct id).kind = 0
      · have hf : env.find? k = none := kindOf_eq_zero.mp (hkk ▸ h0)
        simp only [h0, ↓reduceIte, natResult, hf, Option.isSome_none, Bool.false_eq_true]
        exact Sim.pure fun _ _ _ => optR_none
      · have hf : (env.find? k).isSome = true := by
          rw [Option.isSome_iff_ne_none]
          exact fun h => h0 (hkk ▸ kindOf_eq_zero.mpr h)
        simp only [h0, ↓reduceIte, natResult, hf]
        refine Sim.bindL (b := ()) (R := fun s v _ => VR s v (.const k []))
          (Sim.lift fun s v s' hI hs hm => ?_) fun v =>
            Sim.pure fun s hI h => ⟨by rw [← h.1.2]; rfl, fun r hr => by cases hr; exact h.1.1⟩
        subst hs
        obtain ⟨hle, hwf', hc', ha, hceq, hv, habs⟩ := internConst_spec hI.wf hI.cok hm
        exact ⟨hle, hwf', hc', ha ▸ hI.inj, by rw [hceq], by rw [hceq],
          hI.cov.plain hI.wf hle (internV_plain rfl hm), hv, by rw [habs, hk]⟩
    by_cases h1 : k = s0.atoms.name s0.cfg.boolTrue
    · rw [ite_pos' h1]; exact key _ h1
    · rw [ite_neg' h1]
      by_cases h2 : k = s0.atoms.name s0.cfg.boolFalse
      · rw [ite_pos' h2]; exact key _ h2
      · rw [ite_neg' h2]; exact Sim.fail
  · rename_i h1 h2 h3
    have : natResult env e = none := by
      unfold natResult
      split
      · exact (h2 _ rfl).elim
      · exact (h3 _ rfl).elim
      · rfl
    rw [this]
    exact Sim.pure fun _ _ _ => optR_none

theorem reduceNatS_not_shape {σ : Type} {wh : Val → NM.M σ Val} {X : Val}
    (h : ∀ c args, X ≠ .app (.const c []) args) : reduceNatS env wh X = Pure.pure none := by
  unfold reduceNatS
  split
  · exact absurd rfl (h _ _)
  · exact absurd rfl (h _ _)
  · rfl

theorem reduceByteS_not_shape {σ : Type} {wh : Val → NM.M σ Val} {X : Val}
    (h : ∀ c args, X ≠ .app (.const c []) args) : reduceByteS env wh X = Pure.pure none := by
  unfold reduceByteS
  split
  · exact absurd rfl (h _ _)
  · exact absurd rfl (h _ _)
  · rfl

/-- **The `Nat` cases of `reduce_nat` are L1's `reduceNatS`.** -/
theorem sim_natRed {lo : LitOps} (hlo : lo.OK) {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (natRed2 lo wh2 v) (reduceNatS env whS X) OptR := by
  unfold natRed2
  refine Sim.readLT fun s0 hI0 hv hct _ => ?_
  obtain ⟨hsome, hnone⟩ := litShape_spec hI0 hv
  rw [hct.natLit]
  cases hsh : litShape s0 v with
  | none =>
    rw [reduceNatS_not_shape (hnone hsh)]
    exact Sim.pure fun _ _ _ => optR_none
  | some q =>
    obtain ⟨N, args⟩ := q
    obtain ⟨rfl, hargs⟩ := hsome N args hsh
    match args, hargs with
    | [], _ => exact Sim.pure fun _ _ _ => optR_none
    | [a], hargs =>
      dsimp only
      simp only [reduceNatS, List.map_cons, List.map_nil]
      by_cases hc : N = natSuccName ∧ natLitStored env = true
      · rw [ite_pos' hc, ite_pos' hc]
        refine Sim.bind ((hwh a _).pre (by
          rintro s hI rfl; exact ⟨hargs a (by simp), rfl⟩)) fun w W => ?_
        refine Sim.readL fun s1 hI1 ⟨hw, _⟩ => ?_
        rw [rawNat2_spec hI1 hw]
        cases W.rawNat? with
        | none => exact Sim.pure fun _ _ _ => optR_none
        | some n => exact sim_mkNat hlo _
      · rw [ite_neg' hc, ite_neg' hc]
        exact Sim.pure fun _ _ _ => optR_none
    | [a, b], hargs =>
      dsimp only
      simp only [reduceNatS, List.map_cons, List.map_nil]
      have hb : bools2 s0 = ((env.find? boolTrueName).isSome && (env.find? boolFalseName).isSome) := by
        have k1 := hct.kind s0.cfg.boolTrue
        have k2 := hct.kind s0.cfg.boolFalse
        rw [hct.boolT] at k1
        rw [hct.boolF] at k2
        unfold bools2
        rw [k1, k2]
        cases env.find? boolTrueName <;> cases env.find? boolFalseName <;>
          simp [show kindOf none = 0 from rfl, fun ci => mt (kindOf_eq_zero (o := some ci)).mp (fun h => nomatch h)]
      have hbo : (N = natBeqName ∨ N = natBleName → bools2 s0 = true) ↔ boolsOk env N = true := by
        rw [hb]; unfold boolsOk
        by_cases c : N = natBeqName ∨ N = natBleName
        · rw [ite_pos' c]; exact ⟨fun h => h c, fun h _ => h⟩
        · rw [ite_neg' c]; exact ⟨fun _ => rfl, fun _ h => absurd h c⟩
      simp only [hbo]
      by_cases hc : N ∈ natBinOpNames ∧ natLitStored env = true ∧ boolsOk env N = true
      · rw [ite_pos' hc, ite_pos' hc]
        refine Sim.bind ((hwh a _).pre (by
          rintro s hI rfl; exact ⟨hargs a (by simp), rfl⟩)) fun wa WA => ?_
        refine Sim.readL fun s1 hI1 ⟨hw, s0', hI0', hs, hle01⟩ => ?_
        subst s0'
        rw [rawNat2_spec hI1 hw]
        cases WA.rawNat? with
        | none => exact Sim.pure fun _ _ _ => optR_none
        | some n₁ =>
          dsimp only
          refine Sim.bind ((hwh b _).pre (by
            rintro s hI rfl; exact VR.mono hI0.wf hle01 ⟨hargs b (by simp), rfl⟩)) fun wb WB => ?_
          refine Sim.readL fun s2 hI2 ⟨hw2, _⟩ => ?_
          rw [rawNat2_spec hI2 hw2]
          cases WB.rawNat? with
          | none => exact Sim.pure fun _ _ _ => optR_none
          | some n₂ => exact sim_natRes hlo _
      · rw [ite_neg' hc, ite_neg' hc]
        exact Sim.pure fun _ _ _ => optR_none
    | _ :: _ :: _ :: _, _ => exact Sim.pure fun _ _ _ => optR_none

/-- **The byte-array cases of `reduce_nat` are L1's `reduceByteS`.** -/
theorem sim_byteRed {lo : LitOps} (hlo : lo.OK) {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (byteRed2 lo wh2 v) (reduceByteS env whS X) OptR := by
  unfold byteRed2
  refine Sim.readLT fun s0 hI0 hv hct _ => ?_
  obtain ⟨hsome, hnone⟩ := litShape_spec hI0 hv
  rw [hct.byteLit]
  cases hsh : litShape s0 v with
  | none =>
    rw [reduceByteS_not_shape (hnone hsh)]
    exact Sim.pure fun _ _ _ => optR_none
  | some q =>
    obtain ⟨N, args⟩ := q
    obtain ⟨rfl, hargs⟩ := hsome N args hsh
    match args, hargs with
    | [], _ => exact Sim.pure fun _ _ _ => optR_none
    | [a], hargs =>
      dsimp only
      simp only [reduceByteS, List.map_cons, List.map_nil]
      by_cases hc : N = byteArraySizeName ∧ byteLitStored env = true
      · rw [ite_pos' hc, ite_pos' hc]
        refine Sim.bind ((hwh a _).pre (by
          rintro s hI rfl; exact ⟨hargs a (by simp), rfl⟩)) fun w W => ?_
        refine Sim.readL fun s1 hI1 ⟨hw, _⟩ => ?_
        rw [rawBytes2_spec hI1 hw]
        cases W.rawBytes? with
        | none => exact Sim.pure fun _ _ _ => optR_none
        | some n => exact sim_mkNat hlo _
      · rw [ite_neg' hc, ite_neg' hc]
        exact Sim.pure fun _ _ _ => optR_none
    | [a, b], hargs =>
      dsimp only
      simp only [reduceByteS, List.map_cons, List.map_nil]
      by_cases hc : N = byteArrayGetAsNatName ∧ byteLitStored env = true
      · rw [ite_pos' hc, ite_pos' hc]
        refine Sim.bind ((hwh a _).pre (by
          rintro s hI rfl; exact ⟨hargs a (by simp), rfl⟩)) fun wa WA => ?_
        refine Sim.readL fun s1 hI1 ⟨hw, s0', hI0', hs, hle01⟩ => ?_
        subst s0'
        rw [rawBytes2_spec hI1 hw]
        cases WA.rawBytes? with
        | none => exact Sim.pure fun _ _ _ => optR_none
        | some bs =>
          dsimp only
          refine Sim.bind ((hwh b _).pre (by
            rintro s hI rfl; exact VR.mono hI0.wf hle01 ⟨hargs b (by simp), rfl⟩)) fun wb WB => ?_
          refine Sim.readL fun s2 hI2 ⟨hw2, _⟩ => ?_
          rw [rawNat2_spec hI2 hw2]
          cases WB.rawNat? with
          | none => exact Sim.pure fun _ _ _ => optR_none
          | some n₂ => exact sim_mkNat hlo _
      · rw [ite_neg' hc, ite_neg' hc]
        exact Sim.pure fun _ _ _ => optR_none
    | _ :: _ :: _ :: _, _ => exact Sim.pure fun _ _ _ => optR_none

/-- **`reduce_nat` on the flat stores is L1's `reduceLitS`.** -/
theorem sim_lit {lo : LitOps} (hlo : lo.OK) {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (lit2 lo wh2 v) (reduceLitS env whS X) OptR := by
  unfold lit2 reduceLitS
  refine Sim.bind (sim_natRed hlo hwh v X) fun o o' => ?_
  refine Sim.fix fun s1 hI1 ⟨⟨ho, hval⟩, s0, hI0, hv0, hle⟩ => ?_
  subst ho
  cases o with
  | none =>
    exact (sim_byteRed hlo hwh v X).pre (by rintro s hI rfl; exact hv0.mono hI0.wf hle)
  | some r => exact Sim.pure (by rintro s hI rfl; exact ⟨rfl, hval⟩)

/-! ## The knot, closed -/

/-- **The steps of the knot**, over the parameters `Sub`.  `k` is the fuel of the
evaluations inside a step. -/
def steps (ops : AtomOps) (io : InstOps) (lo : LitOps) (Sb : Sub) (k : Nat) : Steps where
  core := core2 ops Sb k
  proj := proj2 Sb
  lit := lit2 lo
  unf := unf2
  delta := delta2 ops io k

/-- **`Steps.OK` is discharged** up to the parameters of `Sub`. -/
theorem steps_ok {ops : AtomOps} {io : InstOps} {lo : LitOps} {Sb : Sub} {O : OracleS St}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) (hSb : Sb.OK env tr O)
    (k : Nat) : (steps ops io lo Sb k).OK env tr O where
  core _ _ _ _ _ _ hap hwc hwh v X := sim_core hops hk hSb k hap hwc hwh v X
  proj sn i c N C := sim_proj hSb sn i c N C
  lit _ _ hwh v X := sim_lit hlo hwh v X
  unf := sim_unf
  delta v X B Args hd := sim_delta hops hk hio k v X B Args hd

/-- **The knot of weak-head reduction on the flat stores simulates L1's**: β, ζ, the force of a
thunk, the head cases of `core_step`, projections of constructor applications, the literal
reductions, unfoldability and δ are those of the flat machine; ι and the literal projections
are the parameters `Sub`. -/
theorem knot_sim' {ops : AtomOps} {io : InstOps} {lo : LitOps} {Sb : Sub} {O : OracleS St}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) (hSb : Sb.OK env tr O)
    (k n : Nat) :
    ApSim env tr (applyAll2 ops (steps ops io lo Sb k) n)
        (applyAllS (Policy.trace tr) O env n) ∧
      (∀ cheap, RedSim env tr (whnfCore2 ops (steps ops io lo Sb k) n cheap)
        (whnfCoreS (Policy.trace tr) O env n cheap)) ∧
      RedSim env tr (whnf2 ops (steps ops io lo Sb k) n) (whnfS (Policy.trace tr) O env n) :=
  knot_sim hops hk (steps_ok hops hk hio hlo hSb k) n

/-- The same with the fixed points: a result of `whnf_core` (`whnf`) is a fixed point of the
column `wcc` (`w`). -/
theorem knot_simF' {ops : AtomOps} {io : InstOps} {lo : LitOps} {Sb : Sub} {O : OracleS St}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) (hSb : Sb.OK env tr O)
    (k n : Nat) :
    ApSim env tr (applyAll2 ops (steps ops io lo Sb k) n)
        (applyAllS (Policy.trace tr) O env n) ∧
      (∀ cheap, RedSimC env tr (whnfCore2 ops (steps ops io lo Sb k) n cheap)
        (whnfCoreS (Policy.trace tr) O env n cheap)) ∧
      RedSimW env tr (whnf2 ops (steps ops io lo Sb k) n) (whnfS (Policy.trace tr) O env n) :=
  knot_simF hops hk (steps_ok hops hk hio hlo hSb k) n

end Sims

end NM.L2

#print axioms NM.L2.sim_lit
#print axioms NM.L2.knot_sim'
