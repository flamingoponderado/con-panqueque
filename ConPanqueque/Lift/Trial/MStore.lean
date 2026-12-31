import ConPanqueque.NM.MachStep
import ConPanqueque.NM.L2.Mach
import ConPanqueque.Lift.Trial.MTy
import ConPanqueque.Lift.Trial.Mach

/-!
# Trial: the store of the head machine

The machine keeps cells, environments and memo rows in an area of its own and refers to them by index.  The ghost `MSt` says of each of them what it *means*: a cell denotes a value (the
closure `clo` of its node and environment, or a constant applied to references), a chunk an instance and a list of values, a row the state it was made for.  **`ObjOK`**: the words in memory
say the same; it looks one level deep only, since the meaning of the references inside is in the ghost.  What was evaluated is a fact about the meaning: `Fact D R`, the machine's steps
lead from `D` to `R` in every environment that fits this state or a later one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (State VRec FRec NEnt VOK absV absN absF CtOK Atoms)
open NM (MRed Eqv clo slot)
open ConLeche (Name Level Expr Literal)

/-- `t` is a later state of the same region: more of everything. -/
structure Later (s t : State) : Prop where
  atoms : s.atoms.Ext t.atoms
  vals : ∀ (i : Nat) (r : VRec), s.vals[i]? = some r → t.vals[i]? = some r
  frames : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → t.frames[f]? = some fr
  wcc : ∀ (k r : Nat), NM.assoc k s.c.t.wcc = some r → NM.assoc k t.c.t.wcc = some r
  w : ∀ (k r : Nat), NM.assoc k s.c.t.w = some r → NM.assoc k t.c.t.w = some r
  nodes : ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → t.nodes[n]? = some e
  ct : ∀ c, (s.ct c).kind ≠ 0 ∨ (s.ct c).tbl ≠ none → t.ct c = s.ct c
  /-- once there are literals of `Nat`, there are -/
  nat : s.cfg.natLit = true → t.cfg.natLit = true

theorem Later.refl (s : State) : Later s s :=
  ⟨.refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ => rfl, id⟩

theorem Later.trans {s t u : State} (h : Later s t) (h' : Later t u) : Later s u where
  atoms := h.atoms.trans h'.atoms
  vals i r q := h'.vals i r (h.vals i r q)
  frames i r q := h'.frames i r (h.frames i r q)
  wcc k r q := h'.wcc k r (h.wcc k r q)
  w k r q := h'.w k r (h.w k r q)
  nodes n e q := h'.nodes n e (h.nodes n e q)
  ct c q := by have e := h.ct c q; exact (h'.ct c (by rw [e]; exact q)).trans e
  nat q := h'.nat (h.nat q)

theorem Later.of_le {s t : State} (h : s.Le t) : Later s t :=
  ⟨h.atoms, h.vals, h.frames, h.wcc, h.w, h.nodes, fun c _ => by rw [h.ct], fun q => by rw [h.cfg]; exact q⟩

/-- `t` with the constants of `s`. -/
def ctOf (s t : State) : State := { t with ct := s.ct, cfg := s.cfg }

theorem Later.le {s t : State} (h : Later s t) : s.Le (ctOf s t) :=
  ⟨h.atoms, h.nodes, h.vals, h.frames, rfl, rfl, h.wcc, h.w⟩

theorem absV_ct (s t : State) : ∀ v, absV (ctOf s t) v = absV t v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [absV, absV]
    show (match t.vals[v]? with | none => _ | some r => _) = _
    cases h : t.vals[v]? with
    | none => rfl
    | some r =>
      dsimp only
      have e : (fun x => if _h : x < v then absV (ctOf s t) x else NM.Val.dummy) = fun x => if _h : x < v then absV t x else NM.Val.dummy := by
        funext x; split
        · rename_i hx; exact ih x hx
        · rfl
      rw [e]; rfl

theorem absF_ct (s t : State) (f : Nat) : absF (ctOf s t) f = absF t f := by
  unfold absF
  have e : absV (ctOf s t) = absV t := funext (absV_ct s t)
  rw [e]; rfl

theorem Later.absV {s t : State} (h : Later s t) (hwf : s.WF) {v : Nat} (hv : v < s.vals.size) : NM.L2.absV t v = NM.L2.absV s v := by
  rw [← absV_ct s t]; exact NM.L2.absV_le' hwf h.le hv

theorem Later.absN {s t : State} (h : Later s t) (hwf : s.WF) {n : Nat} (hn : n < s.nodes.size) :
    NM.L2.absN t.atoms t.nodes n = NM.L2.absN s.atoms s.nodes n := NM.L2.absN_le hwf h.le hn

theorem Later.absF {s t : State} (h : Later s t) (hwf : s.WF) {f : Nat} {fr : FRec} (hf : s.frames[f]? = some fr) : NM.L2.absF t f = NM.L2.absF s f := by
  rw [← absF_ct s t]; exact NM.L2.absF_le hwf h.le hf

theorem Later.vok {s t : State} (h : Later s t) {v : Nat} (hv : VOK s v) : VOK t v := ⟨hv.1, h.le.vlt hv.2⟩

/-! ## Facts -/

/-- An environment that fits the state or a later one. -/
def EnvAt (env : ConLeche.Env) (s : State) : Prop := ∃ t, Later s t ∧ t.WF ∧ CtOK env t

theorem EnvAt.of {env : ConLeche.Env} {s : State} (hw : s.WF) (h : CtOK env s) : EnvAt env s := ⟨s, .refl s, hw, h⟩
theorem EnvAt.nat {env : ConLeche.Env} {s : State} (h : EnvAt env s) (q : s.cfg.natLit = true) : ConLeche.natLitStored env = true := by
  obtain ⟨t, h1, -, h3⟩ := h; exact (NM.L2.CtOK'.natLit h3).symm.trans (h1.nat q)

theorem EnvAt.back {env : ConLeche.Env} {s t : State} (h : EnvAt env t) (hl : Later s t) : EnvAt env s := by
  obtain ⟨u, h1, h2⟩ := h; exact ⟨u, hl.trans h1, h2⟩

/-- What the column `w` says, as values. -/
def rowsA (s : State) (x y : NM.Val) : Prop := ∃ k r, VOK s k ∧ VOK s r ∧ NM.assoc k s.c.t.w = some r ∧ absV s k = x ∧ absV s r = y

theorem rowsA_rows2 {s : State} {x y : NM.Val} (h : rowsA s x y) : NM.L2.rows2 s x y := by
  obtain ⟨k, r, -, -, h1, h2, h3⟩ := h
  exact ⟨(k, r), assoc_in h1, h2, h3⟩

theorem Later.rowsA {s t : State} (h : Later s t) (hwf : s.WF) {x y : NM.Val} (q : Stores.rowsA s x y) : Stores.rowsA t x y := by
  obtain ⟨k, r, h1, h2, h3, h4, h5⟩ := q
  exact ⟨k, r, h.vok h1, h.vok h2, h.w k r h3, by rw [h.absV hwf h1.2]; exact h4, by rw [h.absV hwf h2.2]; exact h5⟩

/-- **The machine's steps lead from `D` to `R`.** -/
def Fact (s : State) (D R : NM.Val) : Prop := ∀ env, EnvAt env s → MRed env (rowsA s) D R
/-- `D` may be replaced by `R` anywhere. -/
def FEqv (s : State) (D R : NM.Val) : Prop := ∀ env, EnvAt env s → Eqv env D R

theorem Fact.refl (s : State) (D : NM.Val) : Fact s D D := fun _ _ => .refl D
theorem Fact.trans {s : State} {D E R : NM.Val} (h : Fact s D E) (h' : Fact s E R) : Fact s D R := fun env q => (h env q).trans (h' env q)
theorem FEqv.refl (s : State) (D : NM.Val) : FEqv s D D := fun _ _ => .refl D
theorem FEqv.trans {s : State} {D E R : NM.Val} (h : FEqv s D E) (h' : FEqv s E R) : FEqv s D R := fun env q => (h env q).trans (h' env q)
theorem FEqv.fact {s : State} {D R : NM.Val} (h : FEqv s D R) : Fact s D R := fun env q => (h env q).red
theorem Fact.later {s t : State} {D R : NM.Val} (h : Fact s D R) (hl : Later s t) (hwf : s.WF) : Fact t D R :=
  fun env q => (h env (q.back hl)).mono fun _ _ => hl.rowsA hwf
theorem FEqv.later {s t : State} {D R : NM.Val} (h : FEqv s D R) (hl : Later s t) : FEqv t D R := fun env q => h env (q.back hl)

/-! ## Meanings -/

def MSt.Le (a b : MSt) : Prop := ∀ i e, a i = some e → b i = some e
theorem MSt.Le.refl (a : MSt) : a.Le a := fun _ _ h => h
theorem MSt.Le.trans {a b c : MSt} (h : a.Le b) (h' : b.Le c) : a.Le c := fun i e q => h' i e (h i e q)

/-- The index `i` as a reference. -/
def cref (i : Nat) : W := BitVec.ofNat 64 (2 ^ 30 + i)

theorem cref_toNat {i : Nat} (h : i < 2 ^ 30) : (cref i).toNat = 2 ^ 30 + i := by
  rw [cref, BitVec.toNat_ofNat]; omega
theorem cref_inj {i j : Nat} (h : i < 2 ^ 30) (h' : j < 2 ^ 30) (e : cref i = cref j) : i = j := by
  have := congrArg BitVec.toNat e; rw [cref_toNat h, cref_toNat h'] at this; omega

section
variable (σ : MSt) (I : IdMap) (s : State)

/-- **The reference `r` denotes `V`.** -/
inductive RefM (r : W) : NM.Val → Prop
  | lit : 2 ^ 31 ≤ r.toNat → r.toNat < 2 ^ 32 → RefM r (.lit (.natVal (r.toNat - 2 ^ 31)))
  | val {v : Nat} : VOK s v → r = I.V v → RefM r (absV s v)
  | cell {i : Nat} {V : NM.Val} {z : Nat} : i < 2 ^ 29 → r = cref i → σ i = some ⟨.cell V, z⟩ → RefM r V

/-- An entry of an environment: a reference, or 0 for none. -/
def EntM (r : W) (V : NM.Val) : Prop := (r = 0 ∧ V = .dummy) ∨ RefM σ I s r V

/-- **The word `y` is the environment with the instance `ii` and the entries `l`.** -/
inductive EnvM (y : W) : Nat → List NM.Val → Prop
  | nil : y = 0 → EnvM y 0 []
  | frame {f : Nat} {fr : FRec} : s.frames[f]? = some fr → y = I.F f → EnvM y fr.inst (absF s f).slots
  | chunk {i ii : Nat} {l : List NM.Val} {z : Nat} : i < 2 ^ 29 → y = cref i → ii < s.atoms.nin → σ i = some ⟨.chunk ii l, z⟩ → EnvM y ii l

/-- References, one after the other. -/
def RefsM (ws : List W) (Vs : List NM.Val) : Prop := ws.length = Vs.length ∧ ∀ (j : Nat) (w : W) (V : NM.Val), ws[j]? = some w → Vs[j]? = some V → RefM σ I s w V
def EntsM (ws : List W) (Vs : List NM.Val) : Prop := ws.length = Vs.length ∧ ∀ (j : Nat) (w : W) (V : NM.Val), ws[j]? = some w → Vs[j]? = some V → EntM σ I s w V
end

section
variable {σ σ' : MSt} {I I' : IdMap} {s t : State} {r y : W}

theorem RefM.mono {V : NM.Val} (h : RefM σ I s r V) (hs : σ.Le σ') (hx : ∀ v, v < s.vals.size → I'.V v = I.V v) (hl : Later s t) (hwf : s.WF) :
    RefM σ' I' t r V := by
  cases h with
  | lit h1 h2 => exact .lit h1 h2
  | @val v h1 h2 => rw [← hl.absV hwf h1.2]; exact .val (hl.vok h1) (by rw [hx v h1.2]; exact h2)
  | cell h1 h2 h3 => exact .cell h1 h2 (hs _ _ h3)

theorem EntM.mono {V : NM.Val} (h : EntM σ I s r V) (hs : σ.Le σ') (hx : ∀ v, v < s.vals.size → I'.V v = I.V v) (hl : Later s t) (hwf : s.WF) :
    EntM σ' I' t r V := h.imp_right fun q => q.mono hs hx hl hwf

theorem EnvM.mono {ii : Nat} {l : List NM.Val} (h : EnvM σ I s y ii l) (hs : σ.Le σ') (hx : ∀ f, f < s.frames.size → I'.F f = I.F f) (hl : Later s t) (hwf : s.WF) :
    EnvM σ' I' t y ii l := by
  cases h with
  | nil h => exact .nil h
  | @frame f fr h1 h2 =>
    rw [← hl.absF hwf h1]
    exact .frame (hl.frames _ _ h1) (by rw [hx f (Array.getElem?_eq_some_iff.mp h1).1]; exact h2)
  | chunk h1 h2 h0 h3 => exact .chunk h1 h2 (Nat.lt_of_lt_of_le h0 hl.atoms.nin) (hs _ _ h3)

theorem EnvM.nin {ii : Nat} {l : List NM.Val} (h : EnvM σ I s y ii l) (hwf : s.WF) : ii < s.atoms.nin := by
  cases h with
  | nil => exact hwf.atoms.nin
  | frame h1 => exact (hwf.frames _ _ h1).1
  | chunk _ _ h1 _ => exact h1

theorem RefsM.mono {ws : List W} {Vs : List NM.Val} (h : RefsM σ I s ws Vs) (hs : σ.Le σ') (hx : ∀ v, v < s.vals.size → I'.V v = I.V v) (hl : Later s t)
    (hwf : s.WF) : RefsM σ' I' t ws Vs := ⟨h.1, fun j w V a b => (h.2 j w V a b).mono hs hx hl hwf⟩
theorem EntsM.mono {ws : List W} {Vs : List NM.Val} (h : EntsM σ I s ws Vs) (hs : σ.Le σ') (hx : ∀ v, v < s.vals.size → I'.V v = I.V v) (hl : Later s t)
    (hwf : s.WF) : EntsM σ' I' t ws Vs := ⟨h.1, fun j w V a b => (h.2 j w V a b).mono hs hx hl hwf⟩

/-- **A reference denotes one value.** -/
theorem RefM.det {V V' : NM.Val} {nf nn : Nat} (hI : IdOK I s.vals.size nf nn) (h : RefM σ I s r V) (h' : RefM σ I s r V') : V = V' := by
  have lo : ∀ v, VOK s v → 2 ^ 27 < (I.V v).toNat ∧ (I.V v).toNat < 2 ^ 28 := fun v hv => by
    have := hI.V_lo v hv.1 hv.2; exact ⟨by have := hv.1; omega, hI.V_hi v hv.1 hv.2⟩
  cases h with
  | lit h1 h2 =>
    cases h' with
    | lit => rfl
    | val q1 q2 => have := lo _ q1; rw [← q2] at this; omega
    | cell q1 q2 => rw [q2, cref_toNat (by omega)] at h1; omega
  | val h1 h2 =>
    have := lo _ h1; rw [← h2] at this
    cases h' with
    | lit q1 q2 => omega
    | val q1 q2 => rw [hI.V_inj h1.1 h1.2 q1.1 q1.2 (h2.symm.trans q2)]
    | cell q1 q2 => rw [q2, cref_toNat (by omega)] at this; omega
  | cell h1 h2 h3 =>
    cases h' with
    | lit q1 q2 => rw [h2, cref_toNat (by omega)] at q1; omega
    | val q1 q2 => have := lo _ q1; rw [← q2, h2, cref_toNat (by omega)] at this; omega
    | cell q1 q2 q3 =>
      obtain rfl := cref_inj (by omega) (by omega) (h2.symm.trans q2)
      rw [h3] at q3; cases q3; rfl

theorem RefsM.det {Vs Vs' : List NM.Val} {ws : List W} {nf nn : Nat} (hI : IdOK I s.vals.size nf nn) (h : RefsM σ I s ws Vs) (h' : RefsM σ I s ws Vs') : Vs = Vs' := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < ws.length
  · have a := List.getElem?_eq_getElem hj
    have b := List.getElem?_eq_getElem (l := Vs) (by have := h.1; omega : j < Vs.length)
    have c := List.getElem?_eq_getElem (l := Vs') (by have := h'.1; omega : j < Vs'.length)
    rw [b, c, (h.2 j _ _ a b).det hI (h'.2 j _ _ a c)]
  · rw [List.getElem?_eq_none (by have := h.1; omega), List.getElem?_eq_none (by have := h'.1; omega)]
end

/-! ## The words -/

/-- Word `k` (4 bytes each) of the object at `i`. -/
def MA (i k : Nat) : W := BitVec.ofNat 64 (265214230528 + 8 * i + 4 * k)

theorem MA_toNat {i k : Nat} (h : 8 * i + 4 * k < 2 ^ 33) : (MA i k).toNat = 265214230528 + 8 * i + 4 * k := by
  rw [MA, BitVec.toNat_ofNat]; omega

/-- Consecutive words from word `k` on. -/
def WordsM (C : Ctx) (m : W → W) (i k : Nat) (ws : List W) : Prop := ∀ (j : Nat) (w : W), ws[j]? = some w → ld32 C m (MA i (k + j)) = some w

/-- The variables a node's closure has, in order (the bits of its mask). -/
def usedL (e : Expr) : List Nat := (List.range 63).filter (NM.uses e)

section
variable (C : Ctx) (σ : MSt) (m : W → W) (I : IdMap) (s : State)

/-- The words of a cell with the node `n` under an environment. -/
structure CloM (i : Nat) (V : NM.Val) : Prop where
  rd : ∃ k x y r n ii l, ld32 C m (MA i 0) = some k ∧ ld32 C m (MA i 1) = some x ∧ ld32 C m (MA i 2) = some y ∧ ld32 C m (MA i 3) = some r ∧
    n < s.nodes.size ∧ x = I.N n ∧ EnvM σ I s y ii l ∧ V = clo (absN s.atoms s.nodes n) (s.atoms.inst ii) l ∧
    ((k = 3 ∨ k = 7) ∧ (∃ R, RefM σ I s r R ∧ Fact s V R) ∨ k = 5 ∧ RefM σ I s r V ∨
      (k = 0 ∨ k = 1 ∨ k = 4) ∧ (r = 0 ∨ ∃ v, VOK s v ∧ r = I.V v ∧ FEqv s V (absV s v)))

/-- The words of a constant applied to references. -/
structure ConM (i : Nat) (V : NM.Val) (z : Nat) : Prop where
  rd : ∃ c ls r as Ds, ld32 C m (MA i 0) = some 2 ∧ ld32 C m (MA i 1) = some (nw c) ∧ ld32 C m (MA i 2) = some (nw ls) ∧ ld32 C m (MA i 3) = some r ∧
    ld32 C m (MA i 4) = some (nw as.length) ∧ WordsM C m i 5 as ∧ c < 2 ^ 27 ∧ ls < s.atoms.nls ∧ ls < 2 ^ 32 ∧ 5 + as.length ≤ 2 * z ∧ RefsM σ I s as Ds ∧
    V = .app (.const (s.atoms.name c) (s.atoms.lvls ls)) Ds ∧ (r = 0 ∨ ∃ v, VOK s v ∧ r = I.V v ∧ FEqv s V (absV s v))

/-- **The words of an object say what the ghost says.** -/
def ObjOK (i : Nat) : MEnt → Prop
  | ⟨.cell V, z⟩ => (z = 2 ∧ CloM C σ m I s i V) ∨ ConM C σ m I s i V z
  | ⟨.chunk ii l, z⟩ => ∃ es p jj l0 Es, ld32 C m (MA i 0) = some (nw ii) ∧ ld32 C m (MA i 1) = some (nw es.length) ∧ ld32 C m (MA i 2) = some p ∧ WordsM C m i 3 es ∧
      ii < s.atoms.nin ∧ ii < 2 ^ 32 ∧ 3 + es.length ≤ 2 * z ∧ EntsM σ I s es Es ∧ EnvM σ I s p jj l0 ∧ l = Es.reverse ++ l0 ∧ (p = 0 ∨ jj = ii)
  | ⟨.row S tr, z⟩ => ∃ c ls r as Ds, ld32 C m (MA i 0) = some r ∧ ld32 C m (MA i 1) = some tr ∧ ld32 C m (MA i 2) = some (nw c) ∧ ld32 C m (MA i 3) = some (nw ls) ∧
      ld32 C m (MA i 4) = some (nw as.length) ∧ WordsM C m i 5 as ∧ c < 2 ^ 27 ∧ ls < s.atoms.nls ∧ ls < 2 ^ 32 ∧ 5 + as.length ≤ 2 * z ∧ RefsM σ I s as Ds ∧
      S = .app (.const (s.atoms.name c) (s.atoms.lvls ls)) Ds ∧ (r = 0 ∨ ∃ R, RefM σ I s r R ∧ Fact s S R)
  | ⟨.crow V, z⟩ => ∃ n ii l r as, ld32 C m (MA i 0) = some r ∧ ld32 C m (MA i 2) = some (I.N n) ∧ ld32 C m (MA i 3) = some (nw ii) ∧
      ld32 C m (MA i 4) = some (nw as.length) ∧ WordsM C m i 5 as ∧ n < s.nodes.size ∧ ii < s.atoms.nin ∧ ii < 2 ^ 32 ∧ 5 + as.length ≤ 2 * z ∧
      RefsM σ I s as ((usedL (absN s.atoms s.nodes n)).map (slot l)) ∧ V = clo (absN s.atoms s.nodes n) (s.atoms.inst ii) l ∧ (r = 0 ∨ RefM σ I s r V ∧ ∃ j, j < 2 ^ 29 ∧ r = cref j)
end

theorem WordsM.congr {C : Ctx} {m m' : W → W} {i k : Nat} {ws : List W} (h : WordsM C m i k ws)
    (hm : ∀ j, j < ws.length → ld32 C m' (MA i (k + j)) = ld32 C m (MA i (k + j))) : WordsM C m' i k ws :=
  fun j w q => (hm j (List.getElem?_eq_some_iff.mp q).1).trans (h j w q)

section
variable {C : Ctx} {σ σ' : MSt} {m m' : W → W} {I I' : IdMap} {s t : State} {i : Nat}

/-- **An object keeps its meaning** when the stores grow and its own words stay. -/
theorem ObjOK.mono {e : MEnt} (h : ObjOK C σ m I s i e) (hs : σ.Le σ') (hV : ∀ v, v < s.vals.size → I'.V v = I.V v) (hF : ∀ f, f < s.frames.size → I'.F f = I.F f)
    (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hl : Later s t) (hwf : s.WF) (hm : ∀ k, k < 2 * e.sz → ld32 C m' (MA i k) = ld32 C m (MA i k)) : ObjOK C σ' m' I' t i e := by
  have hsz : s.nodes.size ≤ t.nodes.size := by
    refine Nat.le_of_not_lt fun q => ?_
    exact absurd (Array.getElem?_eq_some_iff.mp (hl.nodes _ _ (Array.getElem?_eq_getElem q))).1 (Nat.lt_irrefl _)
  have hv : ∀ {V : NM.Val} {r : W}, (r = 0 ∨ ∃ v, VOK s v ∧ r = I.V v ∧ FEqv s V (absV s v)) → r = 0 ∨ ∃ v, VOK t v ∧ r = I'.V v ∧ FEqv t V (absV t v) := by
    rintro V r (h | ⟨v, h1, h2, h3⟩)
    · exact .inl h
    · exact .inr ⟨v, hl.vok h1, by rw [hV v h1.2]; exact h2, by rw [hl.absV hwf h1.2]; exact h3.later hl⟩
  have hr : ∀ {V : NM.Val} {r : W}, RefM σ I s r V → RefM σ' I' t r V := fun q => q.mono hs hV hl hwf
  have hf : ∀ {V : NM.Val} {r : W}, (∃ R, RefM σ I s r R ∧ Fact s V R) → ∃ R, RefM σ' I' t r R ∧ Fact t V R := fun ⟨R, a, b⟩ => ⟨R, hr a, b.later hl hwf⟩
  have hin := hl.atoms.nin
  have hls := hl.atoms.nls
  obtain ⟨o, z⟩ := e
  replace hm : ∀ k, k < 2 * z → ld32 C m' (MA i k) = ld32 C m (MA i k) := hm
  cases o with
  | cell V =>
    obtain ⟨hz, h⟩ | h := h
    · refine .inl ⟨hz, ?_⟩
      obtain ⟨k, x, y, r, n, ii, l, a0, a1, a2, a3, hn, hx, he, hV', hk⟩ := h
      refine ⟨k, x, y, r, n, ii, l, (hm 0 (by omega)).trans a0, (hm 1 (by omega)).trans a1, (hm 2 (by omega)).trans a2, (hm 3 (by omega)).trans a3, by omega,
        by rw [hN n hn]; exact hx, he.mono hs hF hl hwf, by rw [hl.absN hwf hn, hl.atoms.inst _ (he.nin hwf)]; exact hV', ?_⟩
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, hf h2⟩
      · exact .inr (.inl ⟨h1, hr h2⟩)
      · exact .inr (.inr ⟨h1, hv h2⟩)
    · refine .inr ?_
      obtain ⟨c, ls, r, as, Ds, a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨c, ls, r, as, Ds, (hm 0 (by omega)).trans a0, (hm 1 (by omega)).trans a1, (hm 2 (by omega)).trans a2, (hm 3 (by omega)).trans a3,
        (hm 4 (by omega)).trans a4, a5.congr fun j hj => hm _ (by omega), h1, by omega, h3, h4, h5.mono hs hV hl hwf,
        by rw [hl.atoms.name, hl.atoms.lvls _ h2]; exact h6, hv h7⟩
  | chunk ii l =>
    obtain ⟨es, p, jj, l0, Es, a0, a1, a2, a3, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨es, p, jj, l0, Es, (hm 0 (by omega)).trans a0, (hm 1 (by omega)).trans a1, (hm 2 (by omega)).trans a2,
      a3.congr fun j hj => hm _ (by omega), by omega, h2, h3, h4.mono hs hV hl hwf, h5.mono hs hF hl hwf, h6⟩
  | row S tr =>
    obtain ⟨c, ls, r, as, Ds, a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨c, ls, r, as, Ds, (hm 0 (by omega)).trans a0, (hm 1 (by omega)).trans a1, (hm 2 (by omega)).trans a2,
      (hm 3 (by omega)).trans a3, (hm 4 (by omega)).trans a4, a5.congr fun j hj => hm _ (by omega), h1, by omega, h3, h4,
      h5.mono hs hV hl hwf, by rw [hl.atoms.name, hl.atoms.lvls _ h2]; exact h6, h7.imp_right hf⟩
  | crow V =>
    obtain ⟨n, ii, l, r, as, a0, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨n, ii, l, r, as, (hm 0 (by omega)).trans a0, by rw [hN n h1]; exact (hm 2 (by omega)).trans a2,
      (hm 3 (by omega)).trans a3, (hm 4 (by omega)).trans a4, a5.congr fun j hj => hm _ (by omega), by omega, by omega, h3, h4,
      by rw [hl.absN hwf h1]; exact h5.mono hs hV hl hwf, by rw [hl.absN hwf h1, hl.atoms.inst _ h2]; exact h6, h7.imp_right fun q => ⟨hr q.1, q.2⟩⟩
end
end ConPanqueque.Lift.Stores
