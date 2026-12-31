import ConPanqueque.Lift.Trial.BkCb

/-!
# Trial: the state of `nest_ctors`

`CtP`: what a call is given.  `Kx.CtB`: the state it starts in.  `Kx.CtI`: the state after `i` constructors.  `CtK`: the run
of the constructors for every model of the state left.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem nameNodup_iff : ∀ {ns : List Name}, Name.nodup ns = true ↔ ns.Nodup
  | [] => ⟨fun _ => List.nodup_nil, fun _ => rfl⟩
  | n :: ns => by
    rw [Name.nodup, Bool.and_eq_true, nameNodup_iff, List.nodup_cons, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]

/-- What a call of `nest_ctors` is given. -/
structure CtP where
  ctx : NestCtx
  q : QCtx
  T : Nat → Expr
  /-- the fuel of a constructor's walk -/
  F : Expr → Nat
  H : Nat → Prop
  st : NestState
  l : List NestKey
  t : Nat
  prog : List NestHole
  us : List Level
  ds : List Expr
  names : List Name
  hs : List Expr
  cs : List (ConstantVal × Nat)
  (root ff pp uw dw gn hp cd : W)

/-- The first variable of the fields. -/
def CtP.hi (A : CtP) : Nat := A.ctx.hiAt A.prog.length

/-- **The constructors walked**, for every model of the state left. -/
def CtK {V : Type _} [ConLeche.SetTheory V] (env : Env) (M : Name → List Nat → V) (A : CtP) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × Expr)) (st' : NestState) : Prop :=
  ∀ env' ps, Stg A.q A.T env env' ps → EnvX env env' → StoredFacts env' →
    CtsR A.ctx (semOps V env M A.ctx.sort) env' (fun crest => nestPos (semOps V env M A.ctx.sort) env' A.ctx (A.F crest)) A.prog A.hi A.us A.ds A.names A.hs cs A.st os st'

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

/-- **The state a call starts in.** -/
structure Kx.CtB (x : Kx V G g0 s) (A : CtP) : Prop where
  W : x.Wx A.ctx A.q A.T
  K : x.Wks A.H A.st A.l A.t
  hH : ∀ a, A.H a → a < x.top
  F : x.Frm A.ctx A.pp A.prog A.t
  P : ∀ E, PosK V G g0 (C := C) (X := X) A.ctx A.q A.T (A.F E)
  f0 : A.root = 0 → ∀ E, A.ff = nw (A.F E)
  f1 : A.root ≠ 0 → ∀ E, A.F E = whnfWalkFuel E
  u : x.Lz A.uw A.us
  d : x.Ts A.dw A.ds
  dl : A.ds.length + A.names.length < 2 ^ 30
  gn : x.RNs A.gn (nw A.names.length) A.names
  hp : x.Ts A.hp A.hs
  hsl : A.hs.length = A.names.length
  cd : x.Dsc A.cd A.cs
  c8 : A.cd.toNat % 8 = 0
  c1 : 283467841536 ≤ A.cd.toNat
  c2 : A.cd.toNat + 16 * A.cs.length ≤ x.top
  cc : ∀ c ∈ A.cs, c.1.type.looseBVarsBounded 0 = true
  dc : ∀ e ∈ A.ds, e.looseBVarsBounded 0 = true
  hc : ∀ e ∈ A.hs, e.looseBVarsBounded 0 = true
  l0 : A.root = 0 → ∀ c ∈ A.cs, A.us.length = c.1.levelParams.length
  l1 : A.root ≠ 0 → ∀ c ∈ A.cs, c.1.type.instantiateLevelParams c.1.levelParams A.us = c.1.type

/-- **The arrays after `i` constructors**: `ou` the rows of the answers, `ph` the placeholders, `mp` the map, `di` the parameters read back (0 before the first use). -/
structure Kx.CtS (x : Kx V G g0 s) (z : Kx V G g0 s0) (A : CtP) (ou ph mp di : W) (i : Nat) (os : List (List NestFieldKind × Expr)) : Prop where
  o : ou.toNat = x.top
  le : x.Le x.top (WkZ A.t) z
  lo : x.top + 16 * (A.cs.length + 1) ≤ z.top
  phT : z.Ts ph (nestPhs A.ds.length)
  phA : Avd (fun a => x.top ≤ a ∧ a < x.top + 16 * (A.cs.length + 1)) ph.toNat A.ds.length
  mpT : z.Map mp (A.ds.length + A.names.length) 0 (nestKeyMap A.ds A.hs)
  mpO : x.top + 16 * (A.cs.length + 1) ≤ mp.toNat
  diT : di = 0 ∨ (z.Ts di (A.ds.map (·.replaceFVars (nestHoleImg A.ctx A.prog))) ∧ x.top + 16 * (A.cs.length + 1) ≤ di.toNat)
  osT : z.OsA ou (x.top + 16 * (A.cs.length + 1)) os
  ol : os.length = i
  il : i ≤ A.cs.length

/-- The places that the walks below must leave alone. -/
def CtP.Hx (A : CtP) (T : Nat) : Nat → Prop := fun a => A.H a ∨ (T ≤ a ∧ a < T + 16 * (A.cs.length + 1))

/-- **The state after `i` constructors.** -/
structure Kx.CtI (x : Kx V G g0 s) (z : Kx V G g0 s0) (A : CtP) (ou ph mp di : W) (i : Nat) (st' : NestState) (os : List (List NestFieldKind × Expr)) : Prop where
  S : x.CtS z A ou ph mp di i os
  K : z.Wks (A.Hx x.top) st' A.l A.t
  run : ∀ m, z.P m → x.P m ∧ CtK G.env m.M A (A.cs.take i) os st'

theorem Kx.CtS.move {x : Kx V G g0 s} {z : Kx V G g0 s0} {s1 : St σ} {y : Kx V G g0 s1} {A : CtP} {ou ph mp di : W} {i : Nat} {os : List (List NestFieldKind × Expr)} (h : x.CtS z A ou ph mp di i os) (hl : z.Le z.top (WkZ A.t) y) : x.CtS y A ou ph mp di i os := by
  have r := Nat.le_refl z.top
  have x8 := x.t8
  have xl := x.tl
  have h1 := h.o; have h2 := h.lo; have h3 := h.ol; have h4 := h.il
  exact ⟨h.o, h.le.trans hl h.le.top, Nat.le_trans h.lo hl.top, hl.ts h.phT r, h.phA, hl.map h.mpT r, h.mpO, h.diT.imp id fun q => ⟨hl.ts q.1 r, q.2⟩, h.osT.le hl r (by omega) (by omega) (by omega), h.ol, h.il⟩

/-! ### Reading -/

/-- The row of a list of names, and the names. -/
theorem Kx.nmsRow (x : Kx V G g0 s) {w : W} {ps : List Name} (h : x.Nms w ps) : ∃ o : W, ld32 C s.mem (91268055040 + w <<< (4 : Nat)) = some o ∧ ld32 C s.mem (91268055040 + w <<< (4 : Nat) + 4) = some (nw ps.length) ∧ ps.length < 2 ^ 31 ∧
    ∀ j (hj : j < ps.length), ∃ v, ld32 C s.mem (ad4 (92341796864 + o <<< (2 : Nat)) j) = some v ∧ x.Nj v ps[j] := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨h1, h2⟩ := x.Q.view.2 _ _ hp
  rcases h2 with ⟨rfl, rfl⟩ | ⟨-, k, k1, k2, -, k4, rfl⟩
  · obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
    obtain ⟨hR, -⟩ : RepsN C x.Q.S s.mem x.Q.fs.atoms := hp0.evm.lvl
    obtain ⟨r, P, -, -, hl, -⟩ := hR.ls
    obtain ⟨-, r2⟩ := hl.r0
    have hr := hl.rows 0 h1
    exact ⟨_, hr.w0, by have := hr.w4; rw [r2] at this; exact this, by decide, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · refine ⟨_, k1.w0, by rw [List.length_map]; exact k1.w4, by rw [List.length_map]; omega, fun j hj => ?_⟩
    rw [List.length_map] at hj
    obtain ⟨e1, -⟩ := k1.el j _ (List.getElem?_eq_getElem hj)
    refine ⟨_, ?_, k.l[j], rfl, k4 _ (List.getElem_mem hj), by rw [List.getElem_map]⟩
    rw [show ad4 (92341796864 + nw k.off <<< (2 : Nat)) j = LEA (k.off + j) from BitVec.eq_of_toNat_eq (by
      have a1 := LEA_toNat (o := k.off) (by omega)
      rw [LEA_toNat (by omega)]
      show (ad4 (LEA k.off) j).toNat = _
      rw [ad4_toNat (by omega), a1]; omega)]
    exact e1

/-- Room for rows of 16 bytes. -/
theorem Kx.room16 (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C ((nw n + 1) <<< (4 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ y.Buf p (4 * (n + 1))) X s := by
  have e : (nw n + 1) <<< (4 : Nat) = nw (4 * (4 * (n + 1))) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  have := x.t8; have := x.tl
  exact (xalloc_wp x (n := 4 * (4 * (n + 1))) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; have y3 : x.top + 4 * (4 * (n + 1)) ≤ y.top := y3; omega⟩) fun _ _ _ q => q
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.nmsRow
#print axioms ConPanqueque.Lift.Front.Kx.CtS.move
#print axioms ConPanqueque.Lift.Front.Kx.room16
#print axioms ConPanqueque.Lift.Front.nameNodup_iff
