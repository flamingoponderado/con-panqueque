import ConPanqueque.Lift.Checker.RecInv
import ConPanqueque.Lift.Checker.CallAns
import ConPanqueque.Lift.Checker.XeBase
import ConPanqueque.Lift.Checker.NdFront
import ConPanqueque.Lift.Checker.ShPerm
import ConPanqueque.NM.L2.Install

/-!
# the steps of the driver's invariant

`FInv`, the invariant between two records.  **`FInv.step`**: the front end's tests keep it; **`FInv.check`**: `nm_check` keeps it, and the model's state is the engine's;
**`FInv.install`**: storing a constant extends the environment.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK CtOK' kindOf Bnd NR RowOf PlainC typeLeaf2 Carry EnvLe)

variable {σ : Type}

/-- **From the state of the chain to the engine's state**: what the front end did since the last record. -/
structure Near (g fs : State) : Prop where
  atoms : g.atoms.Ext fs.atoms
  nodes : ∀ (n : Nat) (e : NEnt), g.nodes[n]? = some e → fs.nodes[n]? = some e
  vals : fs.vals = g.vals
  frames : fs.frames = g.frames
  c : fs.c = g.c

theorem Near.refl (g : State) : Near g g := ⟨.refl _, fun _ _ h => h, rfl, rfl, rfl⟩

theorem Near.bnd {g fs fs0 : State} (h : Near g fs) (hb : Bnd fs fs0) : Bnd g fs0 := by
  cases hb with
  | reset a b => exact .reset a b
  | keep a b c d e f g => exact .keep (h.atoms.trans a) (fun n x q => b n x (h.nodes n x q)) (c.trans h.vals) (d.trans h.frames) (e.trans h.c) f g

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The calls to the outside whose answer is not used, or may be any (as many bytes as there were): `@ferel`, `@early`, `@instr`, `@femsg`. -/
def freeNames : List MlS := [nm [102, 101, 114, 101, 108], nm [101, 97, 114, 108, 121], nm [105, 110, 115, 116, 114], nm [102, 101, 109, 115, 103]]

/-- **What is asked of the outside**: `@stat` leaves its array, the others leave its length. -/
structure KpF (f : HolFfiState σ) : Prop where
  stat : KeepOk f Region.statName
  free : ∀ x ∈ freeNames, RetOk f x

theorem KpF.same {f f' : HolFfiState σ} (h : KpF f) (s : SameF f f') : KpF f' :=
  ⟨by have := h.stat; unfold KeepOk at this ⊢; rw [s.1]; exact this, fun x hx => (h.free x hx).same s⟩

/-- **The rules in use**: every recursor's are below the counter of the rules (`G_RLN`); and the constructor of a stored structure is stored. -/
def RulB (C : Ctx) (m : W → W) (Rl : Nat → W) (ct : CTab) : Prop :=
  ∃ r0, ld64 C m 68719476824 = some (nw r0) ∧ r0 ≤ 2 ^ 25 ∧ (∀ c, c < 2 ^ 27 → (ct c).kind = 6 → (Rl c).toNat + (ct c).rules.length ≤ r0) ∧
    ∀ T tc np nf nl, (ct T).tbl = some (tc, np, nf, nl) → (ct tc).kind ≠ 0

theorem RulB.keep {m m' : W → W} {Rl : Nat → W} {ct : CTab} (h : RulB C m Rl ct) (e : m' 68719476824 = m 68719476824) : RulB C m' Rl ct := by
  obtain ⟨r0, h1, h2, h3⟩ := h
  exact ⟨r0, (ld64_congr' e).trans h1, h2, h3⟩

/-- **The invariant between two records.** -/
structure FInv (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (S : SPar)
    (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs g : State) (l : List (Nat × Nat)) (c : Lsp) : Prop where
  pre : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs
  fr : FrS C s.mem fs.atoms B env
  ct : CtOK env fs
  inj : fs.atoms.Inj
  lt : LitLt fs.nodes S.keep
  nam : NamC C s.mem fs.atoms nnm
  room : NameRoom fs.atoms
  cin : CinC C s.mem
  tok : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (typeLeaf2 fs (fs.ct c).ty)
  tbl0 : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none
  bB : B ≤ 3221225472
  hi : ∀ n, n < nn → (I.N n).toNat < B
  mono : ∀ i j, i < j → j < nn → (I.N i).toNat < (I.N j).toNat
  /-- every node has its term … -/
  den : Nd.DenC C s.mem (cutN fs.atoms S.keep) B
  /-- … and those without free variables are the model's -/
  sur : ∀ N t, Den C s.mem fs.atoms B N t → t.hasFvar = false → ∃ n, n < nn ∧ I.N n = N
  nd : ∃ cnt ps n P sl hn, Nd.NdF C s.mem fs.atoms env B cnt ps n P sl hn
  z : ld8 C s.mem ((2147483648 : W) <<< (4 : Nat) + 12) = some 0
  /-- the unused fields of the nodes -/
  cano : Nd.RowC C s.mem B
  near : Near g fs
  car : ∃ t, Carry env g t
  drop : DropOk s.ffi relName
  stat : KpF s.ffi
  /-- the state of the record checkers' entries -/
  xo : XoOK C s.mem
  /-- the rules of the stored recursors -/
  rul : RulB C s.mem Rl fs.ct
  /-- the pool's counter -/
  cxn : (s.mem 68719476816).toNat ≤ 2 ^ 28
  /-- what the core on shared terms keeps -/
  core : Sh.CoreI C env s.mem fs.atoms B

/-- Every node has its term. -/
theorem FInv.dens {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
    {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp} (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : Nd.DenC C s.mem fs.atoms B :=
  fun N h1 h2 => (h.den N h1 h2).imp fun _ hd => hd.keep (cutN_ext _ _) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem watch_nat {c : Nat} (h : c < 2 ^ 27) : (115964116992 + nw c <<< (4 : Nat) + 8 : W).toNat = 115964116992 + 16 * c + 8 := by
  have e : (nw c).toNat = c := nw_toNat (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, show (115964116992 : W).toNat = 115964116992 from rfl, show (8 : W).toNat = 8 from rfl]; omega

theorem NamC.move {m m' : W → W} {A A' : Atoms} {nnm : Nat} (h : NamC C m A nnm) (hn : A'.name = A.name)
    (hm : ∀ q : W, 115964116992 ≤ q.toNat → q.toNat < 118111600640 → m' q = m q) : NamC C m' A' nnm := by
  refine ⟨by rw [hn]; exact h.inj, h.bd, fun c hc => ?_⟩
  obtain ⟨w, w1, w2⟩ := h.watch c hc
  have := watch_nat (Nat.lt_of_lt_of_le hc h.bd); have := h.bd
  exact ⟨w, (ld64_congr' (hm _ (by omega) (by omega))).trans w1, by rw [hn]; exact w2⟩

section
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty ty' : Gh} {b b' : W} {s s' : St σ} {I I' : IdMap} {fs fs' g : State} {l : List (Nat × Nat)} {c c' : Lsp}

/-- **The front end's tests keep the invariant.** -/
theorem FInv.step (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hs : PStep s.mem s'.mem) (hF : FrS C s'.mem fs.atoms B env) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c where
  pre := EPre.step hA h.pre hφ hs h.fr.dep.lits hF.dep.lits h.tbl0 h.tok
  fr := hF
  ct := h.ct
  inj := h.inj
  lt := h.lt
  nam := h.nam.move rfl fun q q1 q2 => hs.same fun x => by have := x.num; omega
  room := h.room
  cin := h.cin.keep (hs.same fun x => by have := x.num; revert this; decide) fun q q1 q2 => hs.same fun x => by have := x.num; omega
  tok := h.tok
  tbl0 := h.tbl0
  bB := h.bB
  hi := h.hi
  mono := h.mono
  den := fun N h1 h2 => (h.den N h1 h2).imp fun _ => (Nd.den_p hA hs).2
  sur := fun N t hd => h.sur N t ((Nd.den_p hA hs).1 hd)
  nd := by obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd; exact ⟨cnt, ps, n, P, sl, hn, q.pstep hA hs hF.dep.ok⟩
  z := (hs.node hA (N := 2147483648) (by decide) (by decide)).1.trans h.z
  cano := h.cano.p hA hs
  near := h.near
  car := h.car
  drop := h.drop.same hφ
  stat := h.stat.same hφ
  xo := h.xo.keep hA fun q hq => hs.same fun x => by have := x.num; unfold XoR at hq; omega
  rul := h.rul.keep (hs.same fun x => by have := x.num; revert this; decide)
  cxn := by rw [hs.same fun x => by have := x.num; revert this; decide]; exact h.cxn
  core := h.core.step (fun q hq => hs.same fun x => by have := x.num; unfold CoreW at hq; omega) (.refl _) (.refl _) (Nat.le_refl _) fun _ _ => (Nd.den_p hA hs).2

theorem NRs_cut {a : Atoms} {ns : Array NEnt} (N : Nat) : ∀ {l : List Nat} {l' : List Expr}, NM.L2.NRs a ns l l' → NM.L2.NRs (cutN a N) ns l l'
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | n :: _, _ :: _, ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, (absN_cut a N ns n).trans h2⟩, NRs_cut N h⟩

theorem RulesR_cut {a : Atoms} {ns : Array NEnt} (N : Nat) {rP : Nat} : ∀ {l : List NM.L2.RuleEnt} {l' : List RecRule}, NM.L2.RulesR a ns rP l l' → NM.L2.RulesR (cutN a N) ns rP l l'
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | re :: _, rl :: _, ⟨⟨h1, h2, h3, h4, h5⟩, h⟩ => by
    refine ⟨⟨h1, h2, h3, (absN_cut a N ns _).trans h4, ?_⟩, RulesR_cut N h⟩
    unfold NM.L2.FireR at h5 ⊢
    split
    · rename_i hf; rw [hf] at h5; exact h5
    · rename_i lvls pins hf; rw [hf] at h5; exact ⟨h5.1, h5.2.1, NRs_cut N h5.2.2⟩
    · rename_i lvls hf; rw [hf] at h5; exact h5

/-- The table against the environment, without the numbers that a new region drops. -/
theorem CtOK'.cut {ct : CTab} {cfg : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns) (N : Nat) : CtOK' env ct cfg (cutN a N) ns := by
  have e : absN (cutN a N) ns = absN a ns := funext fun n => absN_cut a N ns n
  have hr := h.recr
  cases h
  constructor
  case recr => exact fun c cv mI rP isK rules q => by obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hr c cv mI rP isK rules q; exact ⟨a1, a2, a3, a4, a5, RulesR_cut N a6⟩
  all_goals (try rw [e]) <;> assumption

/-- The numbers of the permanent nodes end at `N1`. -/
theorem FInv.bN (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : B ≤ 2281701376 := by
  obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
  have := q.b; have := q.t.tab.cap; omega

/-- **The terms after a check**: those of before, at the new atoms. -/
theorem FInv.denK (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {m' : W → W} {a' : Atoms} (hm : ∀ q, AreaG q → m' q = s.mem q) (hx : (cutN fs.atoms S.keep).Ext a') {N : W} {t : Expr}
    (hd : Den C s.mem fs.atoms B N t) : Den C m' a' B N t := by
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 36507222016 → m' q = s.mem q := fun q q1 q2 => hm q (by unfold AreaG; omega)
  have zz : ld8 C m' ((2147483648 : W) <<< (4 : Nat) + 12) = some 0 :=
    (ld8_congr (hm _ (by unfold AreaG; have e : (align8 ((2147483648 : W) <<< (4 : Nat) + 12)).toNat = 34359738376 := by decide
                         omega))).trans h.z
  have hden : Nd.DenC C m' (cutN fs.atoms S.keep) B := fun N h1 h2 => (h.den N h1 h2).imp fun _ => Nd.den_memB h.bN mn
  exact Nd.den_back2 zz hden hx (cutN_ext _ _) (Nd.den_memB h.bN mn hd)

/-- **`nm_check` keeps the invariant.** -/
theorem FInv.checkF {f : W → W} (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, AreaG q → s'.mem q = s.mem q)
    (hx : (cutN fs.atoms S.keep).Ext fs'.atoms) (e1 : fs'.nodes = fs.nodes) (e2 : fs'.ct = fs.ct) (e3 : fs'.cfg = fs.cfg) (e4 : I'.N = I.N)
    (hp : EPre (lvlSvc hctx hA.domL hX slot { S with fe := f }) (recSvc hctx hA hX slot { S with fe := f } Lp Rl nn cmp [] c') nn ty' b' s' I' fs') (hc : ∃ t, Carry env fs' t)
    (hco : Sh.CoreI C env s'.mem fs'.atoms B) : FInv hctx hA hX slot cmp B nnm env { S with fe := f } Lp Rl nn ty' b' s' I' fs' fs' [] c' := by
  have hw := h.pre.wf
  have hnm : fs'.atoms.name = fs.atoms.name := hx.name
  have okc : NodesOK (cutN fs.atoms S.keep) fs.nodes := nodesOK_cut hw.nodes h.lt
  have ab : ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := fun n hn => by
    obtain ⟨cells, hp0, -⟩ := h.pre.far
    obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hp0.evm.nod.sz]; exact hn)⟩
    exact (NM.L2.absN_ext okc hx (fun _ _ q => q) n e he).trans (absN_cut _ _ _ _)
  have ct : CtOK env fs' := by
    have q := CtOK'.cut h.ct S.keep
    have hI := regState_inv hw h.inj h.lt
    have hle : (regState fs S.keep).Le { regState fs S.keep with atoms := fs'.atoms } := (hI.wf.setAtoms hx).1
    have := CtOK.mono (env := env) (s := regState fs S.keep) q hI.wf hle
    unfold CtOK at this ⊢
    rw [e1, e2, e3]; exact this
  obtain ⟨cells, hp1, -⟩ := hp.far
  have hJ := hp.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hJ
  have hK : Kinds C s'.mem fs.atoms env := by
    have := kinds_of hct ct.kind
    unfold Kinds at this ⊢; rw [hnm] at this; exact this
  have nod : NodeRep C s'.mem I nn fs.nodes := by
    have q := hp1.evm.nod
    rw [e1] at q
    refine ⟨q.sz, q.cap, by rw [← e4]; exact q.lo, fun n e he => ?_, by rw [← e4]; exact q.ovf, by rw [← e4]; exact q.far, by rw [← e4]; exact q.rng⟩
    obtain ⟨r1, r2, r3⟩ := q.row n e he
    rw [e4] at r1 r2 r3
    refine ⟨?_, r2, r3⟩
    generalize e.row = r at r1 ⊢
    cases r <;> (simp only [NRow] at r1 ⊢; (try rw [e4] at r1); exact r1)
  have zz : ld8 C s'.mem ((2147483648 : W) <<< (4 : Nat) + 12) = some 0 :=
    (ld8_congr (hm _ (by unfold AreaG; have e : (align8 ((2147483648 : W) <<< (4 : Nat) + 12)).toNat = 34359738376 := by decide
                         omega))).trans h.z
  have hN := h.bN
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 36507222016 → s'.mem q = s.mem q := fun q q1 q2 => hm q (by unfold AreaG; omega)
  have hden : Nd.DenC C s'.mem (cutN fs.atoms S.keep) B := fun N h1 h2 => (h.den N h1 h2).imp fun _ => Nd.den_memB hN mn
  have hbk : ∀ N t, Den C s'.mem fs'.atoms B N t → Den C s'.mem fs.atoms B N t := fun _ _ => Nd.den_back2 zz hden (cutN_ext _ _) hx
  have mn' : ∀ {N t}, Den C s'.mem fs.atoms B N t → Den C s.mem fs.atoms B N t := Nd.den_memB hN fun q q1 q2 => (mn q q1 q2).symm
  have hF : FrS C s'.mem fs'.atoms B env := (h.fr.same hA h.bN (fun q hq => hm q hq.g) hK (fun _ q => q) rfl rfl rfl).atoms hbk (fun _ _ => Nd.den_back2 zz hden hx (cutN_ext _ _)) hnm
  refine ⟨hp, hF, ct, hc.elim fun _ q => q.1.inj, by rw [e1]; exact h.lt, h.nam.move hnm fun q q1 q2 => hm q (by unfold AreaG; omega), by have := h.room; unfold NameRoom at this ⊢; rw [hnm]; exact this,
    h.cin.keep (hm _ (by unfold AreaG; decide)) fun q q1 q2 => hm q (by unfold AreaG; omega), ?_, by rw [e2]; exact h.tbl0, h.bB, by rw [e4]; exact h.hi, by rw [e4]; exact h.mono,
    fun N h1 h2 => (hden N h1 h2).imp fun _ hd => hd.keep (Nd.cut_cut hx) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun N t hd => by rw [e4]; exact h.sur N t (mn' (hbk N t hd)),
    by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => hm q hq.g) (fun q q1 q2 => .inl (mn q q1 q2)) hnm ⟨hx.nl, hx.lvl⟩ ⟨hx.nls, hx.lvls⟩ (fun N t hd => mn' (hbk N t hd)) hF.dep.ok fun _ x => x⟩, zz, h.cano.memB hN mn, .refl _, hc, h.drop.same hφ, h.stat.same hφ,
    h.xo.keep hA fun q hq => hm q hq.g, by rw [e2]; exact h.rul.keep (hm _ (by unfold AreaG; decide)), by rw [hm _ (by unfold AreaG; decide)]; exact h.cxn, hco⟩
  · intro c0 h0 hk
    rw [e2] at hk ⊢
    rw [typeLeaf_nodes (s := fs) (t := fs') e1]
    exact h.tok c0 h0 hk

theorem FInv.check (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, AreaGc q → s'.mem q = s.mem q)
    (hx : (cutN fs.atoms S.keep).Ext fs'.atoms) (e1 : fs'.nodes = fs.nodes) (e2 : fs'.ct = fs.ct) (e3 : fs'.cfg = fs.cfg) (e4 : I'.N = I.N)
    (hp : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp [] c') nn ty' b' s' I' fs') (hc : ∃ t, Carry env fs' t) :
    FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b' s' I' fs' fs' [] c' :=
  h.checkF (f := S.fe) hφ (fun q hq => hm q hq.c) hx e1 e2 e3 e4 hp hc
    (h.core.step (fun q hq => hm q hq.c) (.refl _) ⟨hx.nl, hx.lvl, hx.nls, hx.lvls, hx.nin, hx.inst, hx.name⟩ (Nat.le_refl _) fun _ _ => h.denK (fun q hq => hm q hq.c) hx)
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.step
#print axioms ConPanqueque.Lift.Front.FInv.check
