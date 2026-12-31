import ConPanqueque.Lift.Trial.RecChk
import ConPanqueque.Lift.Trial.EngStart

/-!
# Trial: the tables at the start of a region

**`tb_start`**: after `region_reset` the tables of the engine hold of the empty flat state, given what the front end keeps in memory (`Stat`): the levels' memos, the rows of the
constants with their classes, the names of the numeral constants.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConPanqueque.Lift.Nf (LeqRep)
open NM.L2

variable {σ : Type}

section
variable {C : Ctx} {m0 m : W → W} {I : IdMap} {fs : State}

/-- A table that a region starts with is empty. -/
theorem empty_tab (hP : Region.Post C m0 m) (t : T64.Tb) (h1 : t ∈ Region.regTabs) : T64.Map64 C m t.d t.p t.cap fun _ => 0 :=
  (hP.tabs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))).2 h1

theorem Fresh.noV (hF : Fresh fs) {v : Nat} {r : VRec} (h0 : 0 < v) (h : fs.vals[v]? = some r) : False := by
  have := (hF.v1 h).1; omega

theorem tyRep_start (hP : Region.Post C m0 m) (hF : Fresh fs) {ch : W} (hc : ld64 C m GCHP = some ch) : TyRep C ch gh0 m I fs where
  vz _ _ := rfl
  kok := by rw [hF.c]; intro p hp; exact nomatch hp
  gok := by rw [hF.c]; intro p hp; exact nomatch hp
  plain v r h0 h _ := (hF.noV h0 h).elim
  thunk v n f h _ _ := nomatch (hF.v1 h).2
  bind v n f _ := rfl
  tyi := ⟨_, empty_tab hP Region.tTYI (by decide), fun _ h => absurd rfl h, by rw [hF.c]; intro n f t _ h; exact nomatch h⟩
  gua := ⟨_, empty_tab hP Region.tGUARD (by decide), fun _ h => absurd rfl h, by rw [hF.c]; intro p hp; exact nomatch hp⟩
  chp := hc

theorem pfRep_start (hF : Fresh fs) : PfRep gh0 fs where
  vz _ _ := rfl
  v _ _ _ := by rw [hF.c]; show (0 : W) &&& 48 = pfW none; decide
  rg := by rw [hF.c]; intro p hp; exact nomatch hp

theorem prRep_start (hP : Region.Post C m0 m) (hF : Fresh fs) (hd : C.dom PDN = true) : PrRep C m I fs where
  ok neg := by rw [hF.c]; cases neg <;> exact fun p hp => nomatch hp
  map := by
    refine ⟨fun _ _ => 0, fun _ => 0, 1, fun neg => ?_, empty_tab hP Region.tPX (by decide), ?_, Nat.le_refl _, by decide, fun neg k u _ _ => ?_, fun _ _ h => absurd (show (0 : W) >>> (31 : Nat) = 0 by decide) h, fun _ _ _ _ h => absurd (show (0 : W) >>> (31 : Nat) = 0 by decide) h, fun _ _ _ _ h => absurd rfl h⟩
    · cases neg
      · exact empty_tab hP Region.tPOS (by decide)
      · exact empty_tab hP Region.tNEG (by decide)
    · rw [ld64, ite_eq_left hd]; exact congrArg some hP.ctr.pdn
    · rw [hF.c]; cases neg <;> simp [hitW, hitWL, prL, wordsOf]

theorem fyRep_start (hP : Region.Post C m0 m) (hF : Fresh fs) (h1 : C.dom LSRN = true) (h2 : C.dom LSQN = true) (hN : ∀ n, n < fs.nodes.size → (I.N n).toNat < 2 ^ 31 + 2 ^ 27) : FyRep C gh0 m I fs [] where
  vz _ _ := rfl
  nz _ _ _ := rfl
  kok := by rw [hF.c]; intro p hp; exact nomatch hp
  plain v r h0 h _ := (hF.noV h0 h).elim
  clos _ _ _ _ _ _ h := absurd rfl h
  node n f _ h := by rw [hF.frames] at h; exact nomatch h
  org := by
    refine ⟨_, 1, 0, empty_tab hP Region.tTYO (by decide), ?_, ?_, by decide, by decide, by decide, fun _ h => absurd rfl h, by rw [hF.c]; intro k p h; exact nomatch h⟩
    · rw [ld64, ite_eq_left h1]; exact congrArg some hP.ctr.lsrn
    · rw [ld64, ite_eq_left h2]; exact congrArg some hP.ctr.lsqn
  nhi := hN

theorem chRep_start (hP : Region.Post C m0 m) (hF : Fresh fs) : ChRep C m I fs where
  kok := by rw [hF.c]; intro p hp; exact nomatch hp
  map := ⟨_, empty_tab hP Region.tCHKM (by decide), fun _ h => absurd rfl h, by rw [hF.c]; intro k r h; exact nomatch h⟩

theorem subRep_start (hP : Region.Post C m0 m) : SubRep C m :=
  ⟨_, 0, empty_tab hP Region.tSUB (by decide), hP.ctr.subg, by decide, fun _ h => absurd rfl h⟩

theorem sipRep_start (hF : Fresh fs) (h : m SIPN = 0) : SipRep m I fs [] where
  eq := by rw [hF.c]
  ok _ hp := nomatch hp
  cnt := h
  lt := by decide
  prs i p h := by simp at h
end

/-- **What the front end keeps in memory** for the engine, whatever the region. -/
structure Stat (C : Ctx) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) : Prop where
  leq : LeqRep C m fs.atoms
  ct : CtTab C S Lp Rl nn m I fs.atoms fs.ct
  cfg : CfgRep C S.fe m φ fs.atoms fs.cfg fs.ct
  more : CtMore Lp fs.ct
  cls : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → ∃ w y, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ w ≠ 0 ∧ w.toNat < 2 ^ 25 ∧
    ld8 C m (94489280512 + w <<< (7 : Nat) + 2) = some y ∧ (y = 0 ∨ ∃ r, y - 1 = tri r ∧ CCls (lvlOps slot) (lvlInst slot) cmp fs c r)
  ci : ∀ c c' w, c < 2 ^ 27 → c' < 2 ^ 27 → (fs.ct c).kind ≠ 0 → (fs.ct c').kind ≠ 0 → ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w →
    ld32 C m (98784247808 + nw c' <<< (2 : Nat)) = some w → c = c'
  ar : ArOK fs
  nhi : ∀ n, n < fs.nodes.size → (I.N n).toNat < 2 ^ 31 + 2 ^ 27

section
variable {C : Ctx} {m0 m : W → W} {I : IdMap} {fs : State} {hD : DomL C} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {φ : HolFfiState σ}

/-- **The tables of the engine at the start of a region.** -/
theorem tb_start (hA : DomAll C) (hP : Region.Post C m0 m) (hF : Fresh fs) (hS : Stat C S Lp Rl nn slot cmp m φ I fs) (hc : ld64 C m GCHP = some 0) (c : Lsp) (hn : c.n = 0) (hMa : MSnap C gh0.pool.ms m I fs) :
    (((tb (σ := σ) C hD S Lp Rl nn slot cmp 0 []).withSip []).withLsp c).J gh0 m φ I fs := by
  have d1 : C.dom PDN = true := hA _ (by decide) (by decide) (by decide)
  have d2 : C.dom LSRN = true := hA _ (by decide) (by decide) (by decide)
  have d3 : C.dom LSQN = true := hA _ (by decide) (by decide) (by decide)
  have hcls : ClsRep C (lvlOps slot) (lvlInst slot) cmp gh0 m fs := ⟨fun _ _ => rfl, fun _ _ _ => .inl (show (0 : W) &&& 3 = 0 by decide), hS.cls, hS.ci, hS.ar⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tyRep_start hP hF hc, hMa⟩, pfRep_start hF⟩, prRep_start hP hF d1⟩, fyRep_start hP hF d2 d3 hS.nhi⟩, chRep_start hP hF⟩, subRep_start hP⟩, hS.leq⟩, hS.ct⟩, hS.cfg⟩, hS.more⟩, hcls⟩,
    sipRep_start hF hP.ctr.sipn⟩, ⟨by rw [hn]; exact hP.ctr.lspn, by omega, fun q h1 h2 => by omega⟩⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.tb_start
