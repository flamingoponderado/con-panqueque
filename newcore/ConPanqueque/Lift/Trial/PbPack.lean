import ConPanqueque.Lift.Trial.PinFill

/-!
# Trial: a block is packed

`pb_pack` copies the constants of the block that has just been read into rows: the pinned blocks at the start, and later a block that is compared with them.  **`pb_row_wp`**: the common part of a row.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The addresses of tables. -/
theorem adr (T i g o : Nat) : nw T + nw i <<< g + nw o = nw (T + i * 2 ^ g + o) := by rw [nw_shl, Stores.nw_add, Stores.nw_add]
theorem adr0 (T i g : Nat) : nw T + nw i <<< g = nw (T + i * 2 ^ g) := by rw [nw_shl, Stores.nw_add]

/-- The same as the reader leaves it: the name `c`, the names of the parameters from place `o` of the pool on, the type `w`. -/
structure SrcCv (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B c o : Nat) (w : W) (cv : ConstantVal) : Prop where
  lt : c < nnm
  name : f c = cv.name
  ids : ∃ is : List Nat, ArgsAt C m (plA o) (is.map nw) ∧ (∀ x ∈ is, x < nnm) ∧ is.map f = cv.levelParams
  fit : o + cv.levelParams.length ≤ 134217728
  type : Den C m A B w cv.type

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {P P' P'' : SPar} {Lp : Nat → Nat} {Rl : Nat → W}
  {nn : Nat} {ty : Gh} {b : W} {s s' s'' : St σ} {I : IdMap} {fs fs' fs'' g : State} {l : List (Nat × Nat)} {c : Lsp} {Q : W → St σ → Prop} {lo hi : Nat}

/-- **Lists of names have been made, and words between `lo` and `hi` written.** -/
structure PbS (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (ty : Gh) (b : W) (I : IdMap) (g : State) (l : List (Nat × Nat)) (c : Lsp)
    (lo hi : Nat) (s s' : St σ) (P P' : SPar) (fs fs' : State) : Prop where
  inv : FInv hctx hA hX slot cmp B nnm env P' Lp Rl nn ty b s' I fs' g l c
  sf : SameF s.ffi s'.ffi
  ats : ∃ a, fs' = { fs with atoms := a } ∧ MoreLs fs.atoms a
  nms : ∀ p ps, P.nm p ps → P'.nm p ps
  keep : P'.keep = P.keep
  out : ∀ q, ¬ LlOwn q → ¬ (lo ≤ q.toNat ∧ q.toNat < hi) → s'.mem q = s.mem q

theorem _root_.ConPanqueque.Lift.Stores.MoreLs.refl (a : Atoms) : MoreLs a a := ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem _root_.ConPanqueque.Lift.Stores.MoreLs.trans {a a' a'' : Atoms} (h : MoreLs a a') (h' : MoreLs a' a'') : MoreLs a a'' :=
  ⟨h.ext.trans h'.ext, h'.nl.trans h.nl, h'.nin.trans h.nin, h'.inst.trans h.inst, h'.lvl.trans h.lvl, h'.lit.trans h.lit, h'.litR.trans h.litR, fun i => h'.inj (h.inj i)⟩

theorem PbS.trans (h : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s' P P' fs fs') (h' : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s' s'' P' P'' fs' fs'') :
    PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s'' P P'' fs fs'' := by
  refine ⟨h'.inv, h.sf.trans h'.sf, ?_, fun p ps x => h'.nms p ps (h.nms p ps x), h'.keep.trans h.keep, fun q q1 q2 => (h'.out q q1 q2).trans (h.out q q1 q2)⟩
  obtain ⟨a, rfl, m1⟩ := h.ats
  obtain ⟨a', e, m2⟩ := h'.ats
  exact ⟨a', e, m1.trans m2⟩

theorem PbS.wide (h : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s' P P' fs fs') {lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo' hi' s s' P P' fs fs' :=
  ⟨h.inv, h.sf, h.ats, h.nms, h.keep, fun q q1 q2 => h.out q q1 fun c => q2 (by omega)⟩

theorem PbS.den (h : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s' P P' fs fs') (h1 : 2 ^ 36 ≤ lo) : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs'.atoms B w e := by
  obtain ⟨a, rfl, m1⟩ := h.ats
  exact den_more m1.ext fun q q1 q2 => h.out q (fun x => by have := llNum x; omega) (by omega)

/-- The start. -/
theorem PbS.zero (h : FInv hctx hA hX slot cmp B nnm env P Lp Rl nn ty b s I fs g l c) : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s P P fs fs :=
  ⟨h, .refl _, ⟨_, Eq.refl _, .refl _⟩, fun _ _ x => x, Eq.refl _, fun _ _ _ => Eq.refl _⟩

/-- **Writes between `lo` and `hi`.** -/
theorem PbS.wr (h : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s' P P' fs fs') (h1 : 300647710720 ≤ lo) (h2 : hi ≤ 313532612608) (hf : SameF s'.ffi s''.ffi) (o : ∀ q : W, ¬ (lo ≤ q.toNat ∧ q.toNat < hi) → s''.mem q = s'.mem q) :
    PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c lo hi s s'' P { P' with fe := s''.mem } fs fs' :=
  ⟨h.inv.between hf fun q hq => o q fun x => hq (by unfold StW RkW; omega), h.sf.trans hf, h.ats, h.nms, h.keep, fun q q1 q2 => (o q q2).trans (h.out q q1 q2)⟩

/-- A half word is stored in the row or table that lies in `[lo, hi)`. -/
theorem st_in (hA : DomAll C) (m : W → W) {a : Nat} (w : W) (a4 : a % 4 = 0) (l8 : lo % 8 = 0) (h8 : hi % 8 = 0) (h1 : lo ≤ a) (h2 : a < hi) (l0 : 2 ^ 31 ≤ lo) (h0 : hi ≤ 335007449088) (hw : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (nw a) w = some m' ∧ ld32 C m' (nw a) = some w ∧ (∀ b, b % 4 = 0 → b < 2 ^ 63 → b ≠ a → ld32 C m' (nw b) = ld32 C m (nw b)) ∧ ∀ q : W, ¬ (lo ≤ q.toNat ∧ q.toNat < hi) → m' q = m q := by
  have e : (nw a).toNat = a := nw64 (by omega)
  have a8 := align8_toNat (nw a)
  obtain ⟨m', a0, a1, a2, a3⟩ := st32_frame (C := C) (m := m) (a := nw a) w (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m', a0, a1.trans (congrArg some (lo32_of hw)), fun b b4 b1 hb => a2 _ (by rw [nw64 (by omega)]; exact b4) fun c => hb ?_, fun q hq => a3 q (ne_of_toNat (by omega))⟩
  have := congrArg BitVec.toNat c
  rwa [e, nw64 (by omega)] at this

set_option maxRecDepth 8000 in
/-- **The common part of a row.** -/
theorem pb_row_wp (h : FInv hctx hA hX slot cmp B nnm env P Lp Rl nn ty b s I fs g l c) {f : Nat → Name} (hf : fs.atoms.name = f) {a kd ci o : Nat} {w : W} {cv : ConstantVal} (hs : SrcCv C f nnm s.mem fs.atoms B ci o w cv) (hk : kd < 256)
    (a8 : a % 8 = 0) (h1 : 300647710720 ≤ a) (h2 : a + 64 ≤ 313532612608)
    (hK : ∀ s' P' fs', PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c a (a + 64) s s' P P' fs fs' → PbCv C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) a kd cv → Q 0 s') :
    wp (Nm.l_pb_row C (nw a) (nw kd) (nw ci) (nw o) (nw cv.levelParams.length) w) Q X s := by
  obtain ⟨is, i1, i2, i3⟩ := hs.ids
  have bd := h.nam.bd
  have clt := hs.lt
  have il : is.length = cv.levelParams.length := by rw [← i3, List.length_map]
  have fit := hs.fit
  have po := plA_nat (k := o) (by omega)
  have w32 : w.toNat < 2 ^ 32 := by obtain ⟨_, _, _, _, r⟩ := hs.type.row; exact r.hi
  dsimp only [Nm.l_pb_row, Nm.s_pb_row]
  have hll := FInv.addN (X := X) (s := s.dec) (h.between (.refl _) fun _ _ => Eq.refl _) (p := plA o) (xs := is) i1 (fun x hx => by have := i2 x hx; omega) (by omega) (by omega) (by omega)
  rw [il] at hll
  refine wp_retS (wp_call (hll.imp ?_ fun _ _ _ x => wp_throw x))
  rintro w' s1 ⟨sf, o1, j, a', rfl, j26, hm, hF⟩
  have ad : ∀ x : Nat, nw a + nw x = nw (a + x) := Stores.nw_add a
  have small : ∀ {k : Nat}, k < 2 ^ 32 → (nw k).toNat < 2 ^ 32 := fun {k} hk => by rw [nw64 (by omega)]; exact hk
  obtain ⟨m0, a0, a1, a2, a3⟩ := st_in (lo := a) (hi := a + 64) hA s1.mem (a := a) (nw kd) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (small (by omega))
  refine wp_upd (m := m0) a0 ?_
  obtain ⟨m1, b0, b1, b2, b3⟩ := st_in (lo := a) (hi := a + 64) hA m0 (a := a + 4) (nw ci) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (small (by omega))
  refine wp_upd (m := m1) ((congrArg (fun x => st32 C m0 x (nw ci)) (ad 4)).trans b0) ?_
  obtain ⟨m2, c0, c1, c2, c3⟩ := st_in (lo := a) (hi := a + 64) hA m1 (a := a + 8) (nw j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (small (by omega))
  refine wp_upd (m := m2) ((congrArg (fun x => st32 C m1 x (nw j)) (ad 8)).trans c0) ?_
  obtain ⟨m3, d0, d1, d2, d3⟩ := st_in (lo := a) (hi := a + 64) hA m2 (a := a + 12) (nw cv.levelParams.length) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (small (by omega))
  refine wp_upd (m := m3) ((congrArg (fun x => st32 C m2 x (nw cv.levelParams.length)) (ad 12)).trans d0) ?_
  obtain ⟨m4, e0, e1, e2, e3⟩ := st_in (lo := a) (hi := a + 64) hA m3 (a := a + 16) w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w32
  refine wp_upd (m := m4) ((congrArg (fun x => st32 C m3 x w) (ad 16)).trans e0) (wp_pure (hK _ _ _ (PbS.wr (s'' := ⟨m4, s1.clock, s1.ffi⟩) ⟨hF, sf, ⟨a', Eq.refl _, hm⟩, fun p ps x => Or.inl x, Eq.refl _, fun q q1 _ => o1 q q1⟩ h1 h2 (.refl _) fun q hq => ?_) ?_))
  · exact (e3 q hq).trans ((d3 q hq).trans ((c3 q hq).trans ((b3 q hq).trans (a3 q hq))))
  · have ob : ∀ q : W, ¬ (a ≤ q.toNat ∧ q.toNat < a + 64) → m4 q = s1.mem q := fun q hq => (e3 q hq).trans ((d3 q hq).trans ((c3 q hq).trans ((b3 q hq).trans (a3 q hq))))
    refine ⟨?_, ⟨ci, clt, hs.name, ?_⟩, ⟨j, by omega, Or.inr ⟨Eq.refl _, ?_⟩, ?_⟩, ?_, ⟨w, e1, den_more hm.ext (fun q q1 q2 => (ob q (by omega)).trans (o1 q fun x => by have := llNum x; omega)) _ _ hs.type⟩⟩
    · rw [e2 _ (by omega) (by omega) (by omega), d2 _ (by omega) (by omega) (by omega), c2 _ (by omega) (by omega) (by omega), b2 _ (by omega) (by omega) (by omega), a1]
    · rw [e2 _ (by omega) (by omega) (by omega), d2 _ (by omega) (by omega) (by omega), c2 _ (by omega) (by omega) (by omega), b1]
    · rw [hf]; exact i3.symm
    · rw [e2 _ (by omega) (by omega) (by omega), d2 _ (by omega) (by omega) (by omega), c1]
    · rw [e2 _ (by omega) (by omega) (by omega), d1]

/-! ## The block as the reader leaves it -/

/-- The words of a row that every kind of constant has, `lo` and `ln` the places of the level parameters. -/
def SrcAt (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B a lo : Nat) (cv : ConstantVal) : Prop :=
  ∃ c o w, SrcCv C f nnm m A B c o w cv ∧ ld32 C m (nw a) = some (nw c) ∧ ld32 C m (nw (a + lo)) = some (nw o) ∧ ld32 C m (nw (a + (lo + 4))) = some (nw cv.levelParams.length) ∧ ld32 C m (nw (a + 4)) = some w

def SrcTy (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B a : Nat) (ci : ConstantInfo) : Prop := ∃ cv caps, ci = .indInfo cv caps ∧ SrcAt C f nnm m A B a 16 cv

def SrcCt (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B a : Nat) (ci : ConstantInfo) : Prop :=
  ∃ cv nP nF T, ci = .ctorInfo cv nP nF T ∧ SrcAt C f nnm m A B a 16 cv ∧ ld32 C m (nw (a + 12)) = some (nw nP) ∧ nP < 2 ^ 32 ∧ ld32 C m (nw (a + 8)) = some (nw nF) ∧ nF < 2 ^ 32 ∧ IdAt C f nnm m (a + 32) T

/-- A rule as the reader leaves it. -/
structure SrcRu (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B a : Nat) (u : RecRule) : Prop where
  ctor : IdAt C f nnm m a u.ctor
  nf : ld32 C m (nw (a + 4)) = some (nw u.nfields)
  nfl : u.nfields < 2 ^ 32
  rhs : ∃ w, ld32 C m (nw (a + 8)) = some w ∧ Den C m A B w u.rhs
  plain : u.fire = .plain

def SrcRc (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B N a : Nat) (ci : ConstantInfo) : Prop :=
  ∃ cv nP nM nN nI isK rules r0, ci = .recInfo cv (nP + nM + nN + nI) (nP + nM + nN) isK rules ∧ SrcAt C f nnm m A B a 24 cv ∧ ld32 C m (nw (a + 8)) = some (nw nP) ∧ ld32 C m (nw (a + 12)) = some (nw nM) ∧ ld32 C m (nw (a + 16)) = some (nw nN) ∧ ld32 C m (nw (a + 20)) = some (nw nI) ∧
    nP < 2 ^ 30 ∧ nM < 2 ^ 30 ∧ nN < 2 ^ 30 ∧ nI < 2 ^ 30 ∧ ld32 C m (nw (a + 48)) = some (if isK then 1 else 0) ∧ ld32 C m (nw (a + 36)) = some (nw rules.length) ∧ ld32 C m (nw (a + 32)) = some (nw r0) ∧ r0 + rules.length ≤ N ∧
    ∀ x (h : x < rules.length), SrcRu C f nnm m A B (292074553344 + 16 * (r0 + x)) rules[x]

/-- **The block that has been read**: its types, constructors and recursors, and `N` rules. -/
structure SrcBlk (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B : Nat) (ts cs rs : List ConstantInfo) (N : Nat) : Prop where
  nt : m 292057776128 = nw ts.length
  nc : m 292057776136 = nw cs.length
  nr : m 292057776144 = nw rs.length
  rl : m 292057776152 = nw N
  ntl : ts.length ≤ 16384
  ncl : cs.length ≤ 65536
  nrl : rs.length ≤ 16384
  rll : N ≤ 1048576
  ty : ∀ i (h : i < ts.length), SrcTy C f nnm m A B (292058824704 + 64 * i) ts[i]
  ct : ∀ i (h : i < cs.length), SrcCt C f nnm m A B (292066164736 + 64 * i) cs[i]
  rc : ∀ i (h : i < rs.length), SrcRc C f nnm m A B N (292059873280 + 64 * i) rs[i]

section
variable {f : Nat → Name} {m m' : W → W} {A A' : Atoms} {cv : ConstantVal}

/-- The reader's words are all below the rows. -/
def SrcW (q : W) : Prop := 2 ^ 38 ≤ q.toNat ∧ q.toNat < 300647710720

theorem ld32_src (o : ∀ q, SrcW q → m' q = m q) {a : Nat} (a4 : a % 4 = 0) (h1 : 2 ^ 38 + 8 ≤ a) (h2 : a < 300647710720) : ld32 C m' (nw a) = ld32 C m (nw a) := by
  have e : (nw a).toNat = a := nw64 (by omega)
  have := align8_toNat (nw a)
  exact ld32_congr (by omega) (o _ ⟨by omega, by omega⟩)

theorem SrcCv.keep {ci o : Nat} {w : W} (h : SrcCv C f nnm m A B ci o w cv) (hd : ∀ w e, Den C m A B w e → Den C m' A' B w e) (ho : ∀ q, SrcW q → m' q = m q) : SrcCv C f nnm m' A' B ci o w cv := by
  obtain ⟨is, i1, i2, i3⟩ := h.ids
  have fit := h.fit
  have il : is.length = cv.levelParams.length := by rw [← i3, List.length_map]
  have po := plA_nat (k := o) (by omega)
  refine ⟨h.lt, h.name, ⟨is, i1.congr fun q q1 q2 q3 => ?_, i2, i3⟩, fit, hd _ _ h.type⟩
  rw [List.length_map] at q3
  have := align8_toNat q
  exact ld32_congr q1 (ho _ ⟨by omega, by omega⟩)

theorem SrcAt.keep {a lo : Nat} (h : SrcAt C f nnm m A B a lo cv) (hd : ∀ w e, Den C m A B w e → Den C m' A' B w e) (ho : ∀ q, SrcW q → m' q = m q) (a8 : a % 8 = 0) (l4 : lo % 4 = 0) (h1 : 2 ^ 38 + 8 ≤ a) (h2 : a + lo + 64 ≤ 300647710720) : SrcAt C f nnm m' A' B a lo cv := by
  obtain ⟨c, o, w, x, x1, x2, x3, x4⟩ := h
  exact ⟨c, o, w, x.keep hd ho, (ld32_src ho (by omega) (by omega) (by omega)).trans x1, (ld32_src ho (by omega) (by omega) (by omega)).trans x2, (ld32_src ho (by omega) (by omega) (by omega)).trans x3, (ld32_src ho (by omega) (by omega) (by omega)).trans x4⟩
end

/-! ## The loops -/

/-- **`k` rows are written.** -/
structure PbL (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (ty : Gh) (b : W) (I : IdMap) (g : State) (l : List (Nat × Nat)) (c : Lsp)
    (f : Nat → Name) (Ru : Nat → RecRule → Prop) (base n : Nat) (all : List ConstantInfo) (s0 : St σ) (P0 : SPar) (fs0 : State) (k : Nat) (s : St σ) (P : SPar) (fs : State) : Prop where
  st : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c base (base + 268435456) s0 s P0 P fs0 fs
  n : s.mem (nw base) = nw n
  row : ∀ i (h : i < all.length), i < k → PbRow C P.nm f nnm s.mem (Den C s.mem fs.atoms B) Ru (base + 64 + 64 * i) all[i]

variable {f : Nat → Name} {Ru : Nat → RecRule → Prop} {base n k : Nat} {all : List ConstantInfo} {s0 : St σ} {P0 : SPar} {fs0 : State}

theorem PbL.src (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) : ∀ q, SrcW q → s.mem q = s0.mem q := fun q hq =>
  h.st.out q (fun x => by have := llNum x; unfold SrcW at hq; omega) (by unfold SrcW at hq; omega)

theorem PbL.dec (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s.dec { P with fe := s.mem } fs :=
  ⟨⟨h.st.inv.between (s' := s.dec) (.refl _) fun _ _ => rfl, h.st.sf, h.st.ats, h.st.nms, h.st.keep, h.st.out⟩, h.n, h.row⟩

/-- **One more row.** -/
theorem PbL.next (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k < 98304)
    (h' : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * k) (base + 64 + 64 * k + 64) s s' P P' fs fs') (hr : ∀ hk : k < all.length, PbRow C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) Ru (base + 64 + 64 * k) all[k]) :
    PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 (k + 1) s' P' fs' := by
  have nl : ∀ q : W, 300647710720 ≤ q.toNat → ¬ LlOwn q := fun q hq x => by have := llNum x; omega
  refine ⟨h.st.trans (h'.wide (by omega) (by omega)), ?_, fun i hi hik => ?_⟩
  · have e : (nw base).toNat = base := nw64 (by omega)
    rw [h'.out _ (nl _ (by omega)) (by omega)]; exact h.n
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with c | rfl
    · refine (h.row i hi c).keep h'.nms (h'.den (by omega)) (fun j j4 hj => ?_) fun _ _ _ x => x
      have e : (nw (base + 64 + 64 * i + j)).toNat = base + 64 + 64 * i + j := nw64 (by omega)
      have := align8_toNat (nw (base + 64 + 64 * i + j))
      exact ld32_congr (by omega) (h'.out _ (nl _ (by omega)) (by omega))
    · exact hr hi

/-- A word of the block that has been read. -/
theorem PbL.rd (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) {a : Nat} {v : W} (e : ld32 C s0.mem (nw a) = some v) (a4 : a % 4 = 0) (h1 : 2 ^ 38 + 8 ≤ a) (h2 : a < 300647710720) : ld32 C s.mem (nw a) = some v :=
  (ld32_src (h.src b1) a4 h1 h2).trans e

/-- **The common part of row `k`.** -/
theorem PbL.head (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (hf : fs0.atoms.name = f) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k < 98304) {kd ci o : Nat} (hkd : kd < 256) {w : W} {cv : ConstantVal}
    (hs : SrcCv C f nnm s0.mem fs0.atoms B ci o w cv) (hK : ∀ s' P' fs', PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * k) (base + 64 + 64 * k + 64) s s' P P' fs fs' → PbCv C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) (base + 64 + 64 * k) kd cv → Q 0 s') :
    wp (Nm.l_pb_row C (nw (base + 64 + 64 * k)) (nw kd) (nw ci) (nw o) (nw cv.levelParams.length) w) Q X s := by
  have hn : fs.atoms.name = f := by obtain ⟨a, rfl, m1⟩ := h.st.ats; exact m1.ext.name.trans hf
  exact pb_row_wp h.st.inv hn (hs.keep (h.st.den (by omega)) (h.src b1)) hkd (by omega) (by omega) (by omega) hK

/-- Row `k` is a type. -/
theorem PbL.rTy (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (hf : fs0.atoms.name = f) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k < 98304) {ci o : Nat} {w : W} {cv : ConstantVal} {caps : IndCaps}
    (hs : SrcCv C f nnm s0.mem fs0.atoms B ci o w cv) (ha : ∀ hk : k < all.length, all[k] = .indInfo cv caps) (hK : ∀ s' P' fs', PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 (k + 1) s' P' fs' → Q 0 s') :
    wp (Nm.l_pb_row C (nw (base + 64 + 64 * k)) 4 (nw ci) (nw o) (nw cv.levelParams.length) w) Q X s :=
  h.head hf b1 b2 b8 hk (kd := 4) (by decide) hs fun s' P' fs' h1 h2 => hK s' P' fs' (h.next b1 b2 b8 hk h1 fun hk => by rw [ha hk]; exact h2)

/-- The constants before row `k` stay, and row `k` is written further. -/
theorem PbL.more (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k < 98304)
    (h' : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * k) (base + 64 + 64 * k + 64) s s' P P' fs fs') {m : W → W} (o : ∀ q : W, ¬ (base + 64 + 64 * k ≤ q.toNat ∧ q.toNat < base + 64 + 64 * k + 64) → m q = s'.mem q)
    (hr : ∀ hk : k < all.length, PbRow C P'.nm f nnm m (Den C m fs'.atoms B) Ru (base + 64 + 64 * k) all[k]) (κ : Nat) :
    PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 (k + 1) ⟨m, κ, s'.ffi⟩ { P' with fe := m } fs' :=
  h.next b1 b2 b8 hk (h'.wr (s'' := ⟨m, κ, s'.ffi⟩) (by omega) (by omega) (.refl _) o) hr

/-- **Row `k` is a constructor.** -/
theorem PbL.rCt (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k < 98304)
    (h' : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * k) (base + 64 + 64 * k + 64) s s' P P' fs fs') {cv : ConstantVal} {nP nF tn : Nat} {T : Name} (hcv : PbCv C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) (base + 64 + 64 * k) 5 cv) (p1 : nP < 2 ^ 32) (p2 : nF < 2 ^ 32) (p3 : tn < nnm) (p4 : f tn = T) (nn32 : nnm ≤ 2 ^ 28)
    (ha : ∀ hk : k < all.length, all[k] = .ctorInfo cv nP nF T) :
    ∃ m0, st32 C s'.mem (nw (base + 64 + 64 * k + 20)) (nw nP) = some m0 ∧ (∀ q, SrcW q → m0 q = s0.mem q) ∧ ∃ m1, st32 C m0 (nw (base + 64 + 64 * k + 24)) (nw nF) = some m1 ∧ (∀ q, SrcW q → m1 q = s0.mem q) ∧ ∃ m2, st32 C m1 (nw (base + 64 + 64 * k + 32)) (nw tn) = some m2 ∧ (∀ q, SrcW q → m2 q = s0.mem q) ∧ ∀ κ, PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 (k + 1) ⟨m2, κ, s'.ffi⟩ { P' with fe := m2 } fs' := by
  have nl : ∀ q : W, SrcW q → ¬ LlOwn q := fun q hq x => by have := llNum x; unfold SrcW at hq; omega
  have hs : ∀ q, SrcW q → s'.mem q = s0.mem q := fun q hq => (h'.out q (nl q hq) (by unfold SrcW at hq; omega)).trans (h.src b1 q hq)
  have nr : ∀ q : W, SrcW q → ¬ (base + 64 + 64 * k ≤ q.toNat ∧ q.toNat < base + 64 + 64 * k + 64) := fun q hq => by unfold SrcW at hq; omega
  obtain ⟨m0, a0, e0, c0, d0⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA s'.mem (a := base + 64 + 64 * k + 20) (nw nP) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  obtain ⟨m1, a1, e1, c1, d1⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA m0 (a := base + 64 + 64 * k + 24) (nw nF) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  obtain ⟨m2, a2, e2, c2, d2⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA m1 (a := base + 64 + 64 * k + 32) (nw tn) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  have o : ∀ q : W, ¬ (base + 64 + 64 * k ≤ q.toNat ∧ q.toNat < base + 64 + 64 * k + 64) → m2 q = s'.mem q := fun q hq => ((d2 q hq).trans ((d1 q hq).trans (d0 q hq)))
  refine ⟨m0, a0, fun q hq => (d0 _ (nr q hq)).trans (hs q hq), m1, a1, fun q hq => (d1 _ (nr q hq)).trans ((d0 _ (nr q hq)).trans (hs q hq)), m2, a2, fun q hq => (d2 _ (nr q hq)).trans ((d1 _ (nr q hq)).trans ((d0 _ (nr q hq)).trans (hs q hq))), fun κ => h.more b1 b2 b8 hk h' o (fun hk => ?_) κ⟩
  rw [ha hk]
  refine ⟨hcv.keep (fun _ _ x => x) (den_more (.refl _) fun q q1 q2 => o q (by omega)) fun i i4 hi => ?_, by rw [c2 _ (by omega) (by omega) (by omega), c1 _ (by omega) (by omega) (by omega), e0], p1, by rw [c2 _ (by omega) (by omega) (by omega), e1], p2, ⟨tn, p3, p4, by rw [e2]⟩⟩
  rw [c2 _ (by omega) (by omega) (by omega), c1 _ (by omega) (by omega) (by omega), c0 _ (by omega) (by omega) (by omega)]

/-- **Row `k` is a recursor.** -/
theorem PbL.rRc (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k < 98304)
    (h' : PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * k) (base + 64 + 64 * k + 64) s s' P P' fs fs') {cv : ConstantVal} {mI rP r0 : Nat} {isK : Bool} {rules : List RecRule} (hcv : PbCv C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) (base + 64 + 64 * k) 6 cv) (p1 : mI < 2 ^ 32) (p2 : rP < 2 ^ 32) (p3 : r0 + rules.length ≤ 1048576)
    (hR : ∀ x (h : x < rules.length), Ru (r0 + x) rules[x]) (ha : ∀ hk : k < all.length, all[k] = .recInfo cv mI rP isK rules) :
    ∃ m0, st32 C s'.mem (nw (base + 64 + 64 * k + 20)) (nw mI) = some m0 ∧ (∀ q, SrcW q → m0 q = s0.mem q) ∧ ∃ m1, st32 C m0 (nw (base + 64 + 64 * k + 24)) (nw rP) = some m1 ∧ (∀ q, SrcW q → m1 q = s0.mem q) ∧ ∃ m2, st32 C m1 (nw (base + 64 + 64 * k + 28)) (if isK then 1 else 0) = some m2 ∧ (∀ q, SrcW q → m2 q = s0.mem q) ∧ ∃ m3, st32 C m2 (nw (base + 64 + 64 * k + 36)) (nw rules.length) = some m3 ∧ (∀ q, SrcW q → m3 q = s0.mem q) ∧ ∃ m4, st32 C m3 (nw (base + 64 + 64 * k + 40)) (nw r0) = some m4 ∧ (∀ q, SrcW q → m4 q = s0.mem q) ∧ ∀ κ, PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 (k + 1) ⟨m4, κ, s'.ffi⟩ { P' with fe := m4 } fs' := by
  have nl : ∀ q : W, SrcW q → ¬ LlOwn q := fun q hq x => by have := llNum x; unfold SrcW at hq; omega
  have hs : ∀ q, SrcW q → s'.mem q = s0.mem q := fun q hq => (h'.out q (nl q hq) (by unfold SrcW at hq; omega)).trans (h.src b1 q hq)
  have nr : ∀ q : W, SrcW q → ¬ (base + 64 + 64 * k ≤ q.toNat ∧ q.toNat < base + 64 + 64 * k + 64) := fun q hq => by unfold SrcW at hq; omega
  obtain ⟨m0, a0, e0, c0, d0⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA s'.mem (a := base + 64 + 64 * k + 20) (nw mI) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  obtain ⟨m1, a1, e1, c1, d1⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA m0 (a := base + 64 + 64 * k + 24) (nw rP) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  obtain ⟨m2, a2, e2, c2, d2⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA m1 (a := base + 64 + 64 * k + 28) (if isK then 1 else 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by split <;> decide)
  obtain ⟨m3, a3, e3, c3, d3⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA m2 (a := base + 64 + 64 * k + 36) (nw rules.length) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  obtain ⟨m4, a4, e4, c4, d4⟩ := st_in (lo := base + 64 + 64 * k) (hi := base + 64 + 64 * k + 64) hA m3 (a := base + 64 + 64 * k + 40) (nw r0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  have o : ∀ q : W, ¬ (base + 64 + 64 * k ≤ q.toNat ∧ q.toNat < base + 64 + 64 * k + 64) → m4 q = s'.mem q := fun q hq => ((d4 q hq).trans ((d3 q hq).trans ((d2 q hq).trans ((d1 q hq).trans (d0 q hq)))))
  refine ⟨m0, a0, fun q hq => (d0 _ (nr q hq)).trans (hs q hq), m1, a1, fun q hq => (d1 _ (nr q hq)).trans ((d0 _ (nr q hq)).trans (hs q hq)), m2, a2, fun q hq => (d2 _ (nr q hq)).trans ((d1 _ (nr q hq)).trans ((d0 _ (nr q hq)).trans (hs q hq))), m3, a3, fun q hq => (d3 _ (nr q hq)).trans ((d2 _ (nr q hq)).trans ((d1 _ (nr q hq)).trans ((d0 _ (nr q hq)).trans (hs q hq)))), m4, a4, fun q hq => (d4 _ (nr q hq)).trans ((d3 _ (nr q hq)).trans ((d2 _ (nr q hq)).trans ((d1 _ (nr q hq)).trans ((d0 _ (nr q hq)).trans (hs q hq))))), fun κ => h.more b1 b2 b8 hk h' o (fun hk => ?_) κ⟩
  rw [ha hk]
  refine ⟨hcv.keep (fun _ _ x => x) (den_more (.refl _) fun q q1 q2 => o q (by omega)) fun i i4 hi => ?_, by rw [c4 _ (by omega) (by omega) (by omega), c3 _ (by omega) (by omega) (by omega), c2 _ (by omega) (by omega) (by omega), c1 _ (by omega) (by omega) (by omega), e0], p1, by rw [c4 _ (by omega) (by omega) (by omega), c3 _ (by omega) (by omega) (by omega), c2 _ (by omega) (by omega) (by omega), e1], p2, by rw [c4 _ (by omega) (by omega) (by omega), c3 _ (by omega) (by omega) (by omega), e2], by rw [c4 _ (by omega) (by omega) (by omega), e3], ⟨r0, by rw [e4], p3, hR⟩⟩
  rw [c4 _ (by omega) (by omega) (by omega), c3 _ (by omega) (by omega) (by omega), c2 _ (by omega) (by omega) (by omega), c1 _ (by omega) (by omega) (by omega), c0 _ (by omega) (by omega) (by omega)]

theorem adr6 (T i o : Nat) : nw T + nw i <<< (6 : Nat) + nw o = nw (T + 64 * i + o) := (adr T i 6 o).trans (congrArg nw (by omega))
theorem adr4 (T i o : Nat) : nw T + nw i <<< (4 : Nat) + nw o = nw (T + 16 * i + o) := (adr T i 4 o).trans (congrArg nw (by omega))

/-- Words among the rules are written. -/
theorem PbL.low (h : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k s P fs) (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0) (hk : k ≤ 98304) (_hal : all.length ≤ k)
    {m : W → W} (o : ∀ q : W, ¬ (base + 67108864 ≤ q.toNat ∧ q.toNat < base + 67108864 + 12582912) → m q = s.mem q) (κ : Nat) : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f Ru base n all s0 P0 fs0 k ⟨m, κ, s.ffi⟩ { P with fe := m } fs := by
  refine ⟨h.st.wr (s'' := ⟨m, κ, s.ffi⟩) b1 b2 (.refl _) fun q hq => o q (by omega), ?_, fun i hi hik => (h.row i hi hik).keep (fun _ _ x => x) (den_more (.refl _) fun q q1 q2 => o q (by omega)) (fun j j4 hj => ?_) fun _ _ _ x => x⟩
  · have e : (nw base).toNat = base := nw64 (by omega)
    exact (o _ (by omega)).trans h.n
  · have e : (nw (base + 64 + 64 * i + j)).toNat = base + 64 + 64 * i + j := nw64 (by omega)
    have := align8_toNat (nw (base + 64 + 64 * i + j))
    exact ld32_congr (by omega) (o _ (by omega))

/-- Half word `o` of rule `y`, copied. -/
def RuEq (C : Ctx) (base : Nat) (m0 m : W → W) (y : Nat) : Prop := ∀ o, o = 0 ∨ o = 4 ∨ o = 8 → ld32 C m (nw (base + 67108864 + 12 * y + o)) = ld32 C m0 (nw (292074553344 + 16 * y + o))

set_option maxRecDepth 8000 in
/-- **A block is packed.** -/
theorem pb_pack_wp (hF : FInv hctx hA hX slot cmp B nnm env P Lp Rl nn ty b s I fs g l c) (hf : fs.atoms.name = f) {ts cs rs : List ConstantInfo} {N : Nat} (hs : SrcBlk C f nnm s.mem fs.atoms B ts cs rs N)
    (b1 : 300647710720 ≤ base) (b2 : base + 268435456 ≤ 313532612608) (b8 : base % 8 = 0)
    (hK : ∀ s' P' fs', PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c base (base + 268435456) s s' P P' fs fs' → PbAt C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) base (ts ++ cs ++ rs) → Q 0 s') : wp (Nm.l_pb_pack C (nw base)) Q X s := by
  have l1 := hs.ntl; have l2 := hs.ncl; have l3 := hs.nrl; have l4 := hs.rll
  have bd := hF.nam.bd
  have eb : (nw base).toNat = base := nw64 (by omega)
  have ad : ∀ x : Nat, nw base + nw x = nw (base + x) := Stores.nw_add base
  generalize hall : ts ++ cs ++ rs = all
  have la : all.length = ts.length + cs.length + rs.length := by rw [← hall, List.length_append, List.length_append]
  have at1 : ∀ i (h : i < ts.length) (h' : i < all.length), all[i] = ts[i] := fun i h h' => by
    subst hall; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left h]
  have at2 : ∀ i (h : i < cs.length) (h' : ts.length + i < all.length), all[ts.length + i] = cs[i] := fun i h h' => by
    subst hall; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]
  have at3 : ∀ i (h : i < rs.length) (h' : ts.length + cs.length + i < all.length), all[ts.length + cs.length + i] = rs[i] := fun i h h' => by
    subst hall; rw [List.getElem_append_right (by rw [List.length_append]; omega)]; simp only [List.length_append, Nat.add_sub_cancel_left]
  dsimp only [Nm.l_pb_pack, Nm.s_pb_pack]
  refine wp_ev (a := nw ts.length) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hs.nt)) ?_
  refine wp_ev (a := nw cs.length) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hs.nc)) ?_
  refine wp_ev (a := nw rs.length) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hs.nr)) ?_
  refine wp_st64 (hA _ (by omega) (by omega) (by omega)) ?_
  have L0 : PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs 0 ⟨upd1 s.mem (nw base) (nw ts.length + nw cs.length + nw rs.length), s.clock, s.ffi⟩ { P with fe := upd1 s.mem (nw base) (nw ts.length + nw cs.length + nw rs.length) } fs :=
    ⟨(PbS.zero hF).wr (s'' := ⟨upd1 s.mem (nw base) (nw ts.length + nw cs.length + nw rs.length), s.clock, s.ffi⟩) b1 b2 (.refl _) fun q hq => upd1_ne _ _ (ne_of_toNat (by omega)),
      (upd1_self _ _ _).trans (by rw [Stores.nw_add, Stores.nw_add, la]), fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  refine wp_retS (wp_seqS (wp_popS ?_))
  have src : ∀ {k : Nat} {x : St σ} {P' : SPar} {fs' : State}, PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs k x P' fs' → ∀ {T i o : Nat} {v : W}, ld32 C s.mem (nw (T + 64 * i + o)) = some v → 2 ^ 38 + 8 ≤ T → T + 64 * i + o < 300647710720 → (T + 64 * i + o) % 4 = 0 → ld32 C x.mem (nw T + nw i <<< (6 : Nat) + nw o) = some v :=
    fun h T i o v e h1 h2 h3 => (congrArg (ld32 C _) (adr6 T i o)).trans (h.rd b1 e h3 (by omega) h2)
  have src' : ∀ {m : W → W}, (∀ q, SrcW q → m q = s.mem q) → ∀ {T i o : Nat} {v : W}, ld32 C s.mem (nw (T + 64 * i + o)) = some v → 2 ^ 38 + 8 ≤ T → T + 64 * i + o < 300647710720 → (T + 64 * i + o) % 4 = 0 → ld32 C m (nw T + nw i <<< (6 : Nat) + nw o) = some v :=
    fun h T i o v e h1 h2 h3 => (congrArg (ld32 C _) (adr6 T i o)).trans ((ld32_src h h3 (by omega) h2).trans e)
  have up : ∀ k : Nat, nw (base + 64 + 64 * k) + 64 = nw (base + 64 + 64 * (k + 1)) := fun k => (Stores.nw_add _ 64).trans (congrArg nw (by omega))
  have on : ∀ k : Nat, nw k + 1 = nw (k + 1) := fun k => Stores.nw_add k 1
  -- the types
  refine wp_for (fun i vs x => vs = [nw i, nw (base + 64 + 64 * i), nw rs.length, nw cs.length, nw ts.length, nw base] ∧ ∃ P' fs', PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs i x P' fs') ts.length (by omega) (by rintro i _ x ⟨rfl, -⟩; rfl) ?_ ?_ ⟨by rw [show nw base + 64 = nw (base + 64) from ad 64]; rfl, _, _, L0⟩
  · rintro i _ x hi ⟨rfl, P1, fs1, h1⟩
    obtain ⟨cv, caps, e, ci, o, w, hcv, r0, r1, r2, r3⟩ := hs.ty i hi
    refine wp_ev (a := nw ci) (src (T := 292058824704) (i := i) (o := 0) h1 r0 (by omega) (by omega) (by omega)) (wp_ev (a := nw o) (src (T := 292058824704) (i := i) (o := 16) h1 r1 (by omega) (by omega) (by omega)) (wp_ev (a := nw cv.levelParams.length) (src (T := 292058824704) (i := i) (o := 20) h1 r2 (by omega) (by omega) (by omega)) (wp_ev (a := w) (src (T := 292058824704) (i := i) (o := 4) h1 r3 (by omega) (by omega) (by omega)) ?_)))
    refine wp_seqS (wp_call ((PbL.rTy (Q := fun _ s' => ∃ P' fs', PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs (i + 1) s' P' fs') h1.dec.dec hf b1 b2 b8 (by omega) hcv (fun hk => (at1 i hi hk).trans e) fun s' P' fs' h2 => ⟨P', fs', h2⟩).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s' ⟨P2, fs2, h2⟩
    refine wp_pure (wp_pure ⟨?_, P2, fs2, h2⟩)
    show [nw i + 1, nw (base + 64 + 64 * i) + 64, _, _, _, _] = _
    rw [on, up]
  rintro _ x ⟨rfl, P1, fs1, h1⟩
  -- the constructors
  refine wp_seqS (wp_popS ?_)
  refine wp_for (fun i vs x => vs = [nw i, nw (base + 64 + 64 * (ts.length + i)), nw rs.length, nw cs.length, nw ts.length, nw base] ∧ ∃ P' fs', PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs (ts.length + i) x P' fs') cs.length (by omega) (by rintro i _ x ⟨rfl, -⟩; rfl) ?_ ?_ ⟨rfl, _, _, h1⟩
  · rintro i _ x hi ⟨rfl, P1, fs1, h1⟩
    obtain ⟨cv, nP, nF, T, e, ⟨ci, o, w, hcv, r0, r1, r2, r3⟩, q1, q2, q3, q4, ⟨tn, t1, t2, t3⟩⟩ := hs.ct i hi
    refine wp_ev (a := nw ci) (src (T := 292066164736) (i := i) (o := 0) h1 r0 (by omega) (by omega) (by omega)) (wp_ev (a := nw o) (src (T := 292066164736) (i := i) (o := 16) h1 r1 (by omega) (by omega) (by omega)) (wp_ev (a := nw cv.levelParams.length) (src (T := 292066164736) (i := i) (o := 20) h1 r2 (by omega) (by omega) (by omega)) (wp_ev (a := w) (src (T := 292066164736) (i := i) (o := 4) h1 r3 (by omega) (by omega) (by omega)) ?_)))
    refine wp_seqS (wp_call ((PbL.head (Q := fun _ s' => ∃ P' fs', PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * (ts.length + i)) (base + 64 + 64 * (ts.length + i) + 64) x.dec.dec s' _ P' fs1 fs' ∧ PbCv C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) (base + 64 + 64 * (ts.length + i)) 5 cv)
      h1.dec.dec hf b1 b2 b8 (by omega) (kd := 5) (by decide) hcv fun s' P' fs' h2 h3 => ⟨P', fs', h2, h3⟩).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s' ⟨P2, fs2, h2, h3⟩
    obtain ⟨m0, a0, o0, m1, a1, o1, m2, a2, o2, hL⟩ := h1.dec.dec.rCt b1 b2 b8 (by omega) h2 h3 q2 q4 t1 t2 (by omega) (fun hk => (at2 i hi hk).trans e)
    have hs' : ∀ q, SrcW q → s'.mem q = s.mem q := fun q hq => (h2.out q (fun x => by have := llNum x; unfold SrcW at hq; omega) (by unfold SrcW at hq; omega)).trans (h1.src b1 q hq)
    have adr' : ∀ y : Nat, nw (base + 64 + 64 * (ts.length + i)) + nw y = nw (base + 64 + 64 * (ts.length + i) + y) := Stores.nw_add _
    refine wp_pure (wp_ev (a := nw nP) (src' (T := 292066164736) (i := i) (o := 12) hs' q1 (by omega) (by omega) (by omega)) (wp_upd (m := m0) ((congrArg (fun a => st32 C s'.mem a (nw nP)) (adr' 20)).trans a0) ?_))
    refine wp_ev (a := nw nF) (src' (T := 292066164736) (i := i) (o := 8) o0 q3 (by omega) (by omega) (by omega)) (wp_upd (m := m1) ((congrArg (fun a => st32 C m0 a (nw nF)) (adr' 24)).trans a1) ?_)
    refine wp_ev (a := nw tn) (src' (T := 292066164736) (i := i) (o := 32) o1 t3 (by omega) (by omega) (by omega)) (wp_upd (m := m2) ((congrArg (fun a => st32 C m1 a (nw tn)) (adr' 32)).trans a2) ?_)
    refine wp_pure ⟨?_, _, _, hL _⟩
    show [nw i + 1, nw (base + 64 + 64 * (ts.length + i)) + 64, _, _, _, _] = _
    rw [on, up]; rfl
  clear h1 P1 fs1 x
  rintro _ x ⟨rfl, P1, fs1, h1⟩
  -- the recursors
  refine wp_seqS (wp_popS ?_)
  refine wp_for (fun i vs x => vs = [nw i, nw (base + 64 + 64 * (ts.length + cs.length + i)), nw rs.length, nw cs.length, nw ts.length, nw base] ∧ ∃ P' fs', PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs (ts.length + cs.length + i) x P' fs') rs.length (by omega) (by rintro i _ x ⟨rfl, -⟩; rfl) ?_ ?_ ⟨rfl, _, _, h1⟩
  · rintro i _ x hi ⟨rfl, P1, fs1, h1⟩
    obtain ⟨cv, nP, nM, nN, nI, isK, rules, r0', e, ⟨ci, o, w, hcv, r0, r1, r2, r3⟩, q1, q2, q3, q4, p1, p2, p3, p4, q5, q6, q7, q8, q9⟩ := hs.rc i hi
    refine wp_ev (a := nw ci) (src (T := 292059873280) (i := i) (o := 0) h1 r0 (by omega) (by omega) (by omega)) (wp_ev (a := nw o) (src (T := 292059873280) (i := i) (o := 24) h1 r1 (by omega) (by omega) (by omega)) (wp_ev (a := nw cv.levelParams.length) (src (T := 292059873280) (i := i) (o := 28) h1 r2 (by omega) (by omega) (by omega)) (wp_ev (a := w) (src (T := 292059873280) (i := i) (o := 4) h1 r3 (by omega) (by omega) (by omega)) ?_)))
    refine wp_seqS (wp_call ((PbL.head (Q := fun _ s' => ∃ P' fs', PbS hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c (base + 64 + 64 * (ts.length + cs.length + i)) (base + 64 + 64 * (ts.length + cs.length + i) + 64) x.dec.dec s' _ P' fs1 fs' ∧ PbCv C P'.nm f nnm s'.mem (Den C s'.mem fs'.atoms B) (base + 64 + 64 * (ts.length + cs.length + i)) 6 cv)
      h1.dec.dec hf b1 b2 b8 (by omega) (kd := 6) (by decide) hcv fun s' P' fs' h2 h3 => ⟨P', fs', h2, h3⟩).imp ?_ fun _ _ _ x => wp_throw x))
    rintro _ s' ⟨P2, fs2, h2, h3⟩
    obtain ⟨m0, a0, o0, m1, a1, o1, m2, a2, o2, m3, a3, o3, m4, a4, o4, hL⟩ := h1.dec.dec.rRc b1 b2 b8 (by omega) h2 h3 (mI := nP + nM + nN + nI) (rP := nP + nM + nN) (r0 := r0') (isK := isK) (rules := rules) (by omega) (by omega) (by omega) (fun x hx => ⟨by omega, q9 x hx⟩) (fun hk => (at3 i hi hk).trans e)
    have hs' : ∀ q, SrcW q → s'.mem q = s.mem q := fun q hq => (h2.out q (fun x => by have := llNum x; unfold SrcW at hq; omega) (by unfold SrcW at hq; omega)).trans (h1.src b1 q hq)
    have adr' : ∀ y : Nat, nw (base + 64 + 64 * (ts.length + cs.length + i)) + nw y = nw (base + 64 + 64 * (ts.length + cs.length + i) + y) := Stores.nw_add _
    refine wp_pure (wp_ev (a := nw nP) (src' (T := 292059873280) (i := i) (o := 8) hs' q1 (by omega) (by omega) (by omega)) (wp_ev (a := nw nM) (src' (T := 292059873280) (i := i) (o := 12) hs' q2 (by omega) (by omega) (by omega)) (wp_ev (a := nw nN) (src' (T := 292059873280) (i := i) (o := 16) hs' q3 (by omega) (by omega) (by omega)) (wp_ev (a := nw nI) (src' (T := 292059873280) (i := i) (o := 20) hs' q4 (by omega) (by omega) (by omega)) ?_))))
    refine wp_upd (m := m0) (by rw [show nw nP + nw nM + nw nN + nw nI = nw (nP + nM + nN + nI) by rw [Stores.nw_add, Stores.nw_add, Stores.nw_add]]; exact (congrArg (fun a => st32 C s'.mem a (nw (nP + nM + nN + nI))) (adr' 20)).trans a0) ?_
    refine wp_ev (a := nw nP) (src' (T := 292059873280) (i := i) (o := 8) o0 q1 (by omega) (by omega) (by omega)) (wp_ev (a := nw nM) (src' (T := 292059873280) (i := i) (o := 12) o0 q2 (by omega) (by omega) (by omega)) (wp_ev (a := nw nN) (src' (T := 292059873280) (i := i) (o := 16) o0 q3 (by omega) (by omega) (by omega)) ?_))
    refine wp_upd (m := m1) (by rw [show nw nP + nw nM + nw nN = nw (nP + nM + nN) by rw [Stores.nw_add, Stores.nw_add]]; exact (congrArg (fun a => st32 C m0 a (nw (nP + nM + nN))) (adr' 24)).trans a1) ?_
    refine wp_ev (a := if isK then 1 else 0) (src' (T := 292059873280) (i := i) (o := 48) o1 q5 (by omega) (by omega) (by omega)) (wp_upd (m := m2) ((congrArg (fun a => st32 C m1 a (if isK then 1 else 0)) (adr' 28)).trans a2) ?_)
    refine wp_ev (a := nw rules.length) (src' (T := 292059873280) (i := i) (o := 36) o2 q6 (by omega) (by omega) (by omega)) (wp_upd (m := m3) ((congrArg (fun a => st32 C m2 a (nw rules.length)) (adr' 36)).trans a3) ?_)
    refine wp_ev (a := nw r0') (src' (T := 292059873280) (i := i) (o := 32) o3 q7 (by omega) (by omega) (by omega)) (wp_upd (m := m4) ((congrArg (fun a => st32 C m3 a (nw r0')) (adr' 40)).trans a4) ?_)
    refine wp_pure ⟨?_, _, _, hL _⟩
    show [nw i + 1, nw (base + 64 + 64 * (ts.length + cs.length + i)) + 64, _, _, _, _] = _
    rw [on, up]; rfl
  clear h1 P1 fs1 x
  rintro _ x ⟨rfl, P1, fs1, h1⟩
  -- the rules
  have hrl : x.mem 292057776152 = nw N := (h1.src b1 _ (by unfold SrcW; decide)).trans hs.rl
  refine wp_ev (a := nw N) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hrl)) (wp_seqS (wp_popS ?_))
  have kl : ts.length + cs.length + rs.length ≤ 98304 := by omega
  refine wp_for (fun i vs x => vs = [nw (base + 67108864 + 12 * i), nw N, nw i, nw (base + 64 + 64 * (ts.length + cs.length + rs.length)), nw rs.length, nw cs.length, nw ts.length, nw base] ∧
    (∃ P' fs', PbL hctx hA hX slot cmp B nnm env Lp Rl nn ty b I g l c f (fun y u => y < N ∧ SrcRu C f nnm s.mem fs.atoms B (292074553344 + 16 * y) u) base all.length all s P fs (ts.length + cs.length + rs.length) x P' fs') ∧ ∀ y, y < i → RuEq C base s.mem x.mem y) N (by omega) (by rintro i _ x ⟨rfl, -⟩; rfl) ?_ ?_ ⟨congrArg (fun a => [a, nw N, 0, nw (base + 64 + 64 * (ts.length + cs.length + rs.length)), nw rs.length, nw cs.length, nw ts.length, nw base]) (ad 67108864), ⟨_, _, h1⟩, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
  · rintro i _ x hi ⟨rfl, ⟨P2, fs2, h2⟩, hr⟩
    have wd : ∀ o, o = 0 ∨ o = 4 ∨ o = 8 → ∃ w, ld32 C s.mem (nw (292074553344 + 16 * i + o)) = some w ∧ w.toNat < 2 ^ 32 := fun o ho => by
      have e : (nw (292074553344 + 16 * i + o)).toNat = 292074553344 + 16 * i + o := nw64 (by omega)
      obtain ⟨w, hw⟩ := ld32_ex hA s.mem (a := nw (292074553344 + 16 * i + o)) (by omega) (by omega) (by omega)
      exact ⟨w, hw, Txt.ld32_lt (by omega) hw⟩
    obtain ⟨w0, r0, v0⟩ := wd 0 (.inl rfl)
    obtain ⟨w1, r1, v1⟩ := wd 4 (.inr (.inl rfl))
    obtain ⟨w2, r2, v2⟩ := wd 8 (.inr (.inr rfl))
    have hs0 := h2.src b1
    have nr : ∀ q : W, SrcW q → ¬ (base + 67108864 ≤ q.toNat ∧ q.toNat < base + 67108864 + 12582912) := fun q hq => by unfold SrcW at hq; omega
    obtain ⟨m0, a0, e0, c0, d0⟩ := st_in (lo := base + 67108864) (hi := base + 67108864 + 12582912) hA x.mem (a := base + 67108864 + 12 * i + 0) w0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v0
    obtain ⟨m1, a1, e1, c1, d1⟩ := st_in (lo := base + 67108864) (hi := base + 67108864 + 12582912) hA m0 (a := base + 67108864 + 12 * i + 4) w1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v1
    obtain ⟨m2, a2, e2, c2, d2⟩ := st_in (lo := base + 67108864) (hi := base + 67108864 + 12582912) hA m1 (a := base + 67108864 + 12 * i + 8) w2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v2
    have g0 : ∀ q, SrcW q → m0 q = s.mem q := fun q hq => (d0 q (nr q hq)).trans (hs0 q hq)
    have g1 : ∀ q, SrcW q → m1 q = s.mem q := fun q hq => (d1 q (nr q hq)).trans (g0 q hq)
    have rd : ∀ {m : W → W}, (∀ q, SrcW q → m q = s.mem q) → ∀ {o : Nat} {v : W}, ld32 C s.mem (nw (292074553344 + 16 * i + o)) = some v → o = 0 ∨ o = 4 ∨ o = 8 → ld32 C m (nw 292074553344 + nw i <<< (4 : Nat) + nw o) = some v :=
      fun h o v e ho => (congrArg (ld32 C _) (adr4 292074553344 i o)).trans ((ld32_src h (by omega) (by omega) (by omega)).trans e)
    have ar : ∀ y : Nat, nw (base + 67108864 + 12 * i) + nw y = nw (base + 67108864 + 12 * i + y) := Stores.nw_add _
    refine wp_ev (a := w0) (by have := rd (m := x.mem) hs0 r0 (.inl rfl); rwa [show nw 292074553344 + nw i <<< (4 : Nat) + nw 0 = nw 292074553344 + nw i <<< (4 : Nat) from BitVec.add_zero _] at this) (wp_upd (m := m0) a0 ?_)
    refine wp_ev (a := w1) (rd g0 r1 (.inr (.inl rfl))) (wp_upd (m := m1) ((congrArg (fun a => st32 C m0 a w1) (ar 4)).trans a1) ?_)
    refine wp_ev (a := w2) (rd g1 r2 (.inr (.inr rfl))) (wp_upd (m := m2) ((congrArg (fun a => st32 C m1 a w2) (ar 8)).trans a2) ?_)
    refine wp_pure ⟨?_, ⟨_, _, h2.low b1 b2 b8 kl (by omega) (m := m2) (fun q hq => (d2 q hq).trans ((d1 q hq).trans (d0 q hq))) _⟩, fun y hy o ho => ?_⟩
    · show [nw (base + 67108864 + 12 * i) + 12, _, nw i + 1, _, _, _, _, _] = _
      rw [on, show nw (base + 67108864 + 12 * i) + 12 = nw (base + 67108864 + 12 * (i + 1)) from (ar 12).trans (congrArg nw (by omega))]
    · show ld32 C m2 _ = _
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with c | rfl
      · exact (c2 _ (by omega) (by omega) (by omega)).trans ((c1 _ (by omega) (by omega) (by omega)).trans ((c0 _ (by omega) (by omega) (by omega)).trans (hr y c o ho)))
      · rcases ho with rfl | rfl | rfl
        · exact (c2 _ (by omega) (by omega) (by omega)).trans ((c1 _ (by omega) (by omega) (by omega)).trans (e0.trans r0.symm))
        · exact (c2 _ (by omega) (by omega) (by omega)).trans (e1.trans r1.symm)
        · exact e2.trans r2.symm
  clear h1 P1 fs1 hrl x
  rintro _ x ⟨rfl, ⟨P1, fs1, h1⟩, hr⟩
  rw [hall] at hK
  refine wp_pure (X := X) (hK x P1 fs1 h1.st ⟨h1.n, by omega, fun i hi => (h1.row i hi (by omega)).keep (fun _ _ x => x) (fun _ _ x => x) (fun _ _ _ => rfl) fun y u _ hu => ?_⟩)
  obtain ⟨yN, ⟨j, j1, j2, j3⟩, u1, u2, ⟨w, w1, w2⟩, u3⟩ := hu
  have e0 := hr y yN 0 (.inl rfl)
  exact ⟨⟨j, j1, j2, e0.trans j3⟩, (hr y yN 4 (.inr (.inl rfl))).trans u1, u2, ⟨w, (hr y yN 8 (.inr (.inr rfl))).trans w1, h1.st.den (by omega) _ _ w2⟩, u3⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.pb_row_wp
#print axioms ConPanqueque.Lift.Front.pb_pack_wp
