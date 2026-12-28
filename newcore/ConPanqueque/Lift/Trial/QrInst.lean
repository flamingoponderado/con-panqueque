import ConPanqueque.Lift.Trial.QrMk
import ConPanqueque.Lift.Trial.QrPure
import ConPanqueque.Lift.Trial.PkAx

/-!
# Trial: installing a constant whose row has further words

**`FInv.instK`**: the invariant after `fe_inst` and the writes of the words that its kind has.  **`PinC.grow`**: the pins stay when the state grows.  **`FInv.pq`**: what the comparisons at other names read.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK CtOK' absN Bnd NR kindOf RowOf sortOf)

variable {σ : Type}

/-- The words of the pins: the gates' tables lie between them. -/
def PinB (q : W) : Prop := PinA q ∧ ¬ (300647972864 ≤ q.toNat ∧ q.toNat < 300648014336)

theorem pinCells_atB : ∀ x ∈ pinCells, PinB x.1 := by unfold PinB PinA; decide +kernel

/-- **The pins stay** when the state grows; the gates' tables may change. -/
theorem PinC.growB {C : Ctx} {m m' : W → W} {A A' : Atoms} {ns ns' : Array NEnt} {I I' : IdMap} {nn nn' nnm : Nat} {nl nl' : Nat → List Name → Prop} (h : PinC C m A ns I nn nnm nl)
    (hm : ∀ q, PinB q → m' q = m q) (hn : A'.name = A.name) (hle : nn ≤ nn') (hns : ∀ n, n < nn → absN A' ns' n = absN A ns n) (hI : ∀ n, n < nn → I'.N n = I.N n) (hl : ∀ p xs, nl p xs → nl' p xs) :
    PinC C m' A' ns' I' nn' nnm nl' := by
  have hd : ∀ w e, NdD A ns I nn w e → NdD A' ns' I' nn' w e := fun w e ⟨n, n1, n2, n3⟩ => ⟨n, Nat.lt_of_lt_of_le n1 hle, by rw [hI n n1]; exact n2, (hns n n1).trans n3⟩
  refine ⟨fun a n hx => ?_, fun a p hx => ?_, (hm _ (by unfold PinB PinA; decide)).trans h.nblk, fun j hj => ?_, h.tbl.keep hd fun q hq => hm q (by unfold PaW at hq; unfold PinB PinA; omega),
    h.v0.imp fun w ⟨a, b⟩ => ⟨(ld32_congr (by decide) (hm _ (by unfold PinB PinA; decide))).trans a, hd _ _ b⟩, h.v1.imp fun w ⟨a, b⟩ => ⟨(ld32_congr (by decide) (hm _ (by unfold PinB PinA; decide))).trans a, hd _ _ b⟩⟩
  · obtain ⟨i, i1, i2, i3⟩ := h.cell a n hx
    exact ⟨i, i1, (ld64_congr' (hm _ (pinCells_atB _ hx))).trans i2, by rw [hn]; exact i3⟩
  · obtain ⟨b1, b2, b3⟩ := cvPins_at _ hx
    have b1 : 300647841792 ≤ a.toNat := b1
    have b2 : a.toNat < 300647842176 := b2
    have b3 : a.toNat % 16 = 0 := b3
    have e : ∀ k : Nat, k < 16 → k % 4 = 0 → ld32 C m' (a + BitVec.ofNat 64 k) = ld32 C m (a + BitVec.ofNat 64 k) := fun k h1 h2 => by
      have r := addK a k (by omega)
      have := align8_toNat (a + BitVec.ofNat 64 k)
      exact ld32_congr (by omega) (hm _ (by unfold PinB PinA; omega))
    have e0 : ld32 C m' a = ld32 C m a := by have := e 0 (by decide) (by decide); rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
    obtain ⟨⟨i, i1, i2, i3⟩, ⟨q, q1, q2, q3⟩, ⟨t, t1, t2, t3⟩, g⟩ := h.row a p hx
    exact ⟨⟨i, i1, e0.trans i2, by rw [hn]; exact i3⟩, ⟨q, (e 4 (by decide) (by decide)).trans q1, q2, hl _ _ q3⟩, ⟨t, Nat.lt_of_lt_of_le t1 hle, by rw [hI t t1]; exact (e 8 (by decide) (by decide)).trans t2, (hns t t1).trans t3⟩,
      (e 12 (by decide) (by decide)).trans g⟩
  · have k4 : kinds.length = 4 := rfl
    rw [hn]
    exact (h.blk j hj).keep (by unfold pbP; omega) (by unfold pbP; omega) hl hd fun q q1 q2 => hm q (by unfold pbP at q1 q2; unfold PinB PinA; omega)

/-- **The pins stay** when the state grows. -/
theorem PinC.grow {C : Ctx} {m m' : W → W} {A A' : Atoms} {ns ns' : Array NEnt} {I I' : IdMap} {nn nn' nnm : Nat} {nl nl' : Nat → List Name → Prop} (h : PinC C m A ns I nn nnm nl)
    (hm : ∀ q, PinA q → m' q = m q) (hn : A'.name = A.name) (hle : nn ≤ nn') (hns : ∀ n, n < nn → absN A' ns' n = absN A ns n) (hI : ∀ n, n < nn → I'.N n = I.N n) (hl : ∀ p xs, nl p xs → nl' p xs) :
    PinC C m' A' ns' I' nn' nnm nl' := h.growB (fun q hq => hm q hq.1) hn hle hns hI hl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

theorem FInv.denN (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) : ∀ n, n < nn → Den C s.mem fs.atoms B (I.N n) (absN fs.atoms fs.nodes n) := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hB := h.bB
  exact den_of_rep hA hp0.evm.nod h.pre.wf.nodes (fun n q => ⟨by have := h.hi n q; omega, h.hi n q⟩) h.mono

theorem FInv.pq (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) : PqCtx C s.mem fs.atoms fs.nodes I nn B :=
  ⟨h.pre.rep.1, h.fr.par, h.denN⟩

theorem RuleRow.keep {m m' : W → W} {nn : Nat} {re : NM.L2.RuleEnt} {r : W} (h : RuleRow C m I nn r re) (hr : r.toNat < 2 ^ 25) (hf : re.fire ≠ 1) (e : ∀ q : W, 104152956928 ≤ q.toNat → q.toNat < 105226698752 → m' q = m q) : RuleRow C m' I nn r re := by
  have q32 : ∀ k : W, k.toNat < 32 → k.toNat % 4 = 0 → ld32 C m' (104152956928 + r <<< (5 : Nat) + k) = ld32 C m (104152956928 + r <<< (5 : Nat) + k) := fun k k1 k2 => by
    have := rlA hr k1
    have := align8_toNat (104152956928 + r <<< (5 : Nat) + k)
    exact ld32_congr (by omega) (e _ (by omega) (by omega))
  have q0 := q32 0 (by decide) (by decide)
  rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at q0
  exact ⟨q0.trans h.ctor, (q32 4 (by decide) (by decide)).trans h.nf, (q32 8 (by decide) (by decide)).trans h.body, (q32 12 (by decide) (by decide)).trans h.fire, (q32 16 (by decide) (by decide)).trans h.lvls,
    h.ctorLt, h.nfLt, h.bodyLt, h.fireLt, fun c => absurd c hf⟩

/-- The words of a row that its kind adds. -/
structure KdW (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (a : Atoms) (i : Nat) (fl r : W) (E : NM.L2.CEnt) : Prop where
  ctor : E.kind = 5 → E.cnp < 2 ^ 32 ∧ E.cnf < 2 ^ 32 ∧ E.induct < 2 ^ 27 ∧ ld32 C m (rowA i + 36) = some (nw E.cnp) ∧ ld32 C m (rowA i + 40) = some (nw E.cnf) ∧ ld32 C m (rowA i + 44) = some (nw E.induct)
  ind : E.kind = 4 → (fl &&& 4 = 0 ↔ E.nz = false) ∧ (fl &&& 2 = 0 ↔ E.eta = false) ∧ ld32 C m (rowA i + 28) = some (nw E.inp) ∧ ld32 C m (rowA i + 32) = some (nw E.nidx) ∧ E.inp + E.nidx < 2 ^ 32 ∧
    ∃ off, ld32 C m (rowA i + 64) = some (nw off) ∧ ld32 C m (rowA i + 68) = some (nw E.cts.length) ∧ off + E.cts.length < 2 ^ 28 ∧ ∀ (k : Nat) j, E.cts[k]? = some j → ld32 C m (103079215104 + nw (off + k) <<< (2 : Nat)) = some (nw j) ∧ j < 2 ^ 27
  recu : E.kind = 6 → E.mi < 2 ^ 32 ∧ E.rp ≤ E.mi ∧ r.toNat + E.rules.length < 2 ^ 25 ∧ ld32 C m (rowA i + 48) = some (nw E.mi) ∧ ld32 C m (rowA i + 52) = some (nw E.rp) ∧
    ld32 C m (rowA i + 72) = some r ∧ ld32 C m (rowA i + 76) = some (nw E.rules.length) ∧
    ∀ (j : Nat) (re : NM.L2.RuleEnt), E.rules[j]? = some re → RuleRow C m I nn (r + BitVec.ofNat 64 j) re ∧ (re.fire ≠ 0 → re.lvls < a.nls)

/-- **A constant of any kind but a definition**, with the words of its kind. -/
theorem FInv.instK (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hφ : SameF s.ffi s'.ffi) {c i pl k n tn : Nat} {fl r kw : W} {xs : List Nat} {P : List (W × W)}
    {m1 : W → W} {a' : Atoms} {ci : ConstantInfo} {E : NM.L2.CEnt} (hcn : c < 2 ^ 27) (c00 : c ≠ 0)
    (hq : InstQ C S fs I s.mem c kw fl 0 tn xs i pl k n a' m1) (hkw : kw = nw E.kind) (hW : RowWr C m1 s'.mem (rowA i) 128 P) (hP : ∀ x ∈ P, 28 ≤ x.1.toNat)
    (e1 : E.kind = kindOf (some ci)) (e2 : E.lps = xs.map fs.atoms.name) (e3 : E.nlps = xs.length) (e4 : E.ty = tn) (e5 : E.arity = k) (e6 : E.res = sortOf fs n) (e7 : E.tbl = none) (hk2 : ∀ cv v u, ci ≠ .defnInfo cv v u)
    (f1 : fl &&& 16 = 0) (f2 : fl &&& 8 = 0 ↔ E.isk = false) (hK : KdW C s'.mem I nn fs.atoms i fl r E) (hPl : RowPl C s'.mem r (nw i) E 0)
    (hlen : xs.length < 2 ^ 28) (hcname : fs.atoms.name c = ci.name) (hfr : env.find? ci.name = none) (hsp : ci.name ∉ NM.L2.litNeeds) (hwf : EnvWF (env.consC ci)) (ht : tn < nn) (hty : NR fs tn ci.toConstantVal.type)
    (hlps : ci.toConstantVal.levelParams = xs.map fs.atoms.name)
    (g1 : ∀ cv np nf ind, ci = .ctorInfo cv np nf ind → E.cnp = np ∧ E.cnf = nf ∧ fs.atoms.name E.induct = ind)
    (g2 : ∀ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules → E.mi = mI ∧ E.rp = rP ∧ E.isk = isK ∧ NM.L2.RulesR fs.atoms fs.nodes rP E.rules rules)
    (g3 : ∀ cv caps, ci = .indInfo cv caps → E.eta = caps.eta ∧ E.nz = caps.neverZero ∧ E.inp = caps.nparams ∧ E.nidx = caps.nIdx ∧ E.cts.map fs.atoms.name = caps.ctors)
    (hE6 : E.kind = 6 → ∃ r0, ld64 C s.mem 68719476824 = some (nw r0) ∧ r0 ≤ 2 ^ 25 ∧ r.toNat + E.rules.length ≤ r0) :
    ∃ S' Lp' fs', FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' (updN Rl c r) nn ty b s' I fs' g l c0 ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := by
  have hw := h.pre.wf
  have iB := hq.lt
  have r0 := rowA_nat iB
  have kd : E.kind < 256 ∧ E.kind ≠ 0 ∧ E.kind ≠ 2 := by
    rw [e1]
    cases ci <;> first | exact absurd rfl (hk2 _ _ _) | exact ⟨by simp [kindOf], by simp [kindOf], by simp [kindOf]⟩
  have hct := h.pre.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcfg⟩, -⟩, -⟩, -⟩, -⟩ := hct
  obtain ⟨d1, l1, l2, l3⟩ := (CtOK'.cfgIs h.ct).consC h.ct.wf hfr hsp
  have ne : ∀ {k : Nat} {N : Name}, fs.atoms.name k = N → N ∈ NM.L2.litNeeds → k ≠ c := fun e1 e2 e => hsp (by rw [← hcname, ← e, e1]; exact e2)
  have hl := h.ct.lits
  have hmo : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → s'.mem q = m1 q := fun q x => hW.out q (by omega)
  have w32 : ∀ k : W, k.toNat < 28 → k.toNat % 4 = 0 → ld32 C s'.mem (rowA i + k) = ld32 C m1 (rowA i + k) := fun k hk h4 => by
    have a1 := rowA_add iB (k := k) (by omega)
    refine hW.kp _ (by omega) fun x hx c => ?_
    have a2 := rowA_add iB (k := x.1) (by have := (hW.rd x hx).2.2; omega)
    have := hP x hx
    have := congrArg BitVec.toNat c; omega
  have w8 : ∀ k : W, k.toNat < 3 → ld8 C s'.mem (rowA i + k) = ld8 C m1 (rowA i + k) := fun k hk => by
    have a1 := rowA_add iB (k := k) (by omega)
    have a3 := align8_toNat (rowA i + k)
    refine ld8_congr (hW.wd _ fun x hx c => ?_)
    have a2 := rowA_add iB (k := x.1) (by have := (hW.rd x hx).2.2; omega)
    have a4 := align8_toNat (rowA i + x.1)
    have := hP x hx
    have := congrArg BitVec.toNat c; omega
  have hR := hq.row
  have k0 := w8 0 (by decide)
  rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at k0
  have hsort : ∀ rs, sortOf fs n = some rs → rs < fs.atoms.nl := fun rs e' => by
    unfold NM.L2.sortOf NM.L2.nodeRow at e'
    cases z : fs.nodes[n]? with
    | none => rw [z] at e'; exact nomatch e'
    | some x =>
      rw [z] at e'
      cases z' : x.row with
      | sort u =>
        simp only [Option.map_some, z'] at e'
        obtain rfl := Option.some.inj e'
        have := hw.nodes.atoms n x z; rw [z'] at this; exact this
      | _ => simp only [Option.map_some, z'] at e'; exact nomatch e'
  have hnl : a'.nl ≤ 2 ^ 28 := (hq.rep s'.mem).1.nl.1
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have cap := hp0.evm.nod.cap
  have rowOf : NM.L2.RowG fs.atoms fs.nodes ci E :=
    { RowOf.mk' hw hq.pi.peel hq.pi.stop hty e1 (e2.trans hlps.symm) (by rw [e3, hlps, List.length_map]) e4 e5 e6 e7 (fun cv v u e => absurd e (hk2 cv v u)) with
      ctor := g1
      recr := g2
      ind := g3 }
  have le : ∀ {q : W}, LlOwn q → LvA q := fun x => .inr (.inl x.ls)
  have res0 : E.res = none → ld32 C s'.mem (rowA i + 24) = some 4294967295 := fun e => by rw [w32 24 (by decide) (by decide), hR.rs, ← e6, e]; rfl
  have res1 : ∀ rs, E.res = some rs → ld32 C s'.mem (rowA i + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < a'.nl := fun rs e => by
    have := hsort rs (e6.symm.trans e)
    have := hq.more.nl
    exact ⟨by rw [w32 24 (by decide) (by decide), hR.rs, ← e6, e]; rfl, by omega, by omega⟩
  have tyw : ld32 C s'.mem (rowA i + 4) = some (I.N E.ty) := by rw [w32 4 (by decide) (by decide), e4]; exact hR.ty
  have flw : ld8 C s'.mem (rowA i + 1) = some fl := (w8 1 (by decide)).trans hR.fl
  have hrw : CtW C (S.add pl (xs.map fs.atoms.name) s'.mem) s'.mem I nn a' pl r (nw i) E := {
    lt := by rw [nw_toNat (by omega)]; exact iB
    kind := ⟨by rw [← hkw]; exact k0.trans hR.kd, kd.1⟩
    flags := ⟨fl, flw, ⟨fun _ => e7, fun _ => f1⟩, f2⟩
    arity := ⟨by rw [e5]; exact (w32 20 (by decide) (by decide)).trans hR.ar, by rw [e5]; have := hq.pi.le; omega⟩
    nlps := ⟨by rw [e3]; exact (w32 16 (by decide) (by decide)).trans hR.np, by rw [e3]; omega⟩
    lps := ⟨(w32 12 (by decide) (by decide)).trans hR.ls, by rw [e2]; exact .inr ⟨rfl, rfl⟩⟩
    tbl := fun _ _ _ _ e => nomatch e7.symm.trans e
    val := fun e => absurd e kd.2.2
    ctor := fun e => let ⟨a1, _, a3, a4, _, a6⟩ := hK.ctor e; ⟨a1, a3, a4, a6, tyw, by rw [e4]; exact ht⟩
    ind := fun e => let ⟨a1, a2, a3, a4, a5, _⟩ := hK.ind e; ⟨⟨fl, flw, a1, a2⟩, res0, res1, tyw, by rw [e4]; exact ht, a3, a4, a5⟩
    gen := fun _ => ⟨res0, res1, tyw, by rw [e4]; exact ht⟩
    bod := fun e => absurd e7 e
    recu := fun e => let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hK.recu e; ⟨a1, a2, a3, a4, a5, a6, a7, fun j re hj => ⟨(a8 j re hj).1, fun z => Nat.lt_of_lt_of_le ((a8 j re hj).2 z) hq.more.ext.nls⟩⟩
    ctnf := fun e => let ⟨_, a2, _, _, a5, _⟩ := hK.ctor e; ⟨a2, a5⟩
    dfn := fun e => absurd e kd.2.2
    cts := fun e => (hK.ind e).2.2.2.2.2
    pool := hPl.mono (Nat.zero_le _) }
  exact h.installG hφ (r := r) hcn c00 hq hmo ((w8 2 (by decide)).trans hR.cl) hrw e5 e4 hcname hfr hwf hty hlps rowOf hE6 d1
    (CfgTab.move hcfg.toCfgTab hφ hq.more.ext (fun q hq' => by
      unfold AreaCf at hq'
      exact (hmo q (by omega)).trans (hq.out q (by omega) (by omega) (by omega) (fun x => by have := (le x).num; omega) (by omega)))
      (updN_ne _ _ (ne hcfg.str.2 (by decide))) (updN_ne _ _ (ne hcfg.byt.2 (by decide))) (updN_ne _ _ (ne hcfg.strN (by decide))) (updN_ne _ _ (ne hl.2.2.1 (by decide))) (updN_ne _ _ (ne hl.2.1 (by decide)))) l1 l2 l3
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.PinC.grow
#print axioms ConPanqueque.Lift.Front.FInv.instK
