import ConPanqueque.Lift.Trial.RecInst
import ConPanqueque.Lift.Trial.OfI

/-!
# Trial: storing a definition whose name the literals read

**`FInv.installF`**: like `FInv.install`, for a definition at any fresh name: the flags of the literals are computed anew, and the configuration changes with them.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (defnC)
open NM (hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN CtOK CtOK' kindOf NR RowOf sortOf hintReg)

variable {σ : Type}

/-- The configuration with the flags of the environment. -/
def cfgF (cfg : LitCfg) (env : Env) : LitCfg :=
  { cfg with natLit := natLitStored env, byteLit := byteLitStored env, strOk := strLitStored env && strTableOk env, bytesOk := byteLitStored env && byteTableOk env, ofList := ofListOn env }

/-- What `str_table_ok` asks of a table. -/
def tblQ (o : Option ProjTable) (K : Name) (n : Nat) : Bool :=
  match o with
  | some t => t.ctor == K && t.numParams == 0 && t.numFields == n && t.levelParams.isEmpty
  | none => false

theorem strQ (env : Env) : strTableOk env = tblQ (env.findTable? stringName) stringOfByteArrayName 2 := by
  unfold strTableOk Env.findProj? tblQ
  cases env.findTable? stringName with
  | none => rfl
  | some t =>
    dsimp only
    by_cases h : 1 < t.numFields
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      have : (t.numFields == 2) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [this]; simp

theorem bytQ (env : Env) : byteTableOk env = tblQ (env.findTable? byteArrayName) byteArrayMkName 1 := by
  unfold byteTableOk Env.findProj? tblQ
  cases env.findTable? byteArrayName with
  | none => rfl
  | some t =>
    dsimp only
    by_cases h : 0 < t.numFields
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      have : (t.numFields == 1) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [this]; simp

/-- **The machine's test of a table is con-leche's.** -/
theorem tbl_ok {env : Env} {ct : CTab} {cfg : LitCfg} {a : Atoms} {ns : Array NEnt} (h : CtOK' env ct cfg a ns) (hinj : ∀ i j, a.name i = a.name j → i = j) (c : Nat) {d n : Nat} {K : Name} (hd : a.name d = K) :
    tblIs (ct c) d n = tblQ (env.findTable? (a.name c)) K n := by
  have ht := h.tbl c
  unfold tblIs tblQ
  cases e1 : (ct c).tbl with
  | none =>
    cases e2 : env.findTable? (a.name c) with
    | none => rfl
    | some t => rw [e1, e2] at ht; exact ht.elim
  | some x =>
    obtain ⟨tc, np, nf, nl⟩ := x
    cases e2 : env.findTable? (a.name c) with
    | none => rw [e1, e2] at ht; exact ht.elim
    | some t =>
      rw [e1, e2] at ht
      obtain ⟨t1, rfl, rfl, rfl⟩ := ht
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.length_eq_zero_iff, ← t1, ← hd]
      exact ⟨fun ⟨a1, a2, a3, a4⟩ => ⟨⟨⟨by rw [a1], a2⟩, a3⟩, a4⟩, fun ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ => ⟨hinj _ _ a1, a2, a3, a4⟩⟩

section
variable {C : Ctx}

theorem cell_name {m : W → W} {A : Atoms} {env : Env} {p : W} {c : Nat} {N : Name} (h : Cell C m p c) (hL : LitI m A env) (hp : (p, N) ∈ litCells) : A.name c = N := by
  obtain ⟨d, d1, -, d2, d3⟩ := hL.cell p N hp
  have e := h.1
  unfold ld64 at e
  split at e
  · have := nw_inj (a := d) (b := c) (by omega) (by have := h.2; omega) (d1.symm.trans (Option.some.inj e))
    rw [← this]; exact d3
  · exact nomatch e

theorem flag_anew {m m' : W → W} {p : W} {f b : Bool} (h : Flag C m p f) (hb : m' p ≠ 0 ↔ b = true) : Flag C m' p b := by
  obtain ⟨w, w1, -⟩ := h
  unfold ld64 at w1
  split at w1
  · rename_i hd
    refine ⟨m' p, by unfold ld64; rw [ite_eq_left hd], ?_⟩
    rw [← Bool.not_eq_true, ← hb]; exact (Decidable.not_not).symm
  · exact nomatch w1

/-- **The configuration with new flags.** -/
theorem CfgTab.anew {m m' : W → W} {φ φ' : HolFfiState σ} {a a' : Atoms} {cfg : LitCfg} {ct ct' : CTab} {env : Env} {ns : Array NEnt} (h : CfgTab C m φ a cfg ct) (hφ : SameF φ φ') (ha : a.Ext a')
    (e : ∀ q, AreaCf q → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m' q = m q) (hL : LitI m' a env) (hinj : ∀ i j, a.name i = a.name j → i = j) (ok : CtOK' env ct' (cfgF cfg env) a ns) (ho : OfI env) :
    CfgTab C m' φ' a' (cfgF cfg env) ct' := by
  have ec : ∀ {p c}, AreaCf p ∧ ¬ (68719476792 ≤ p.toNat ∧ p.toNat < 68719476816) → Cell C m p c → Cell C m' p c := fun hp q => ⟨by rw [ld64, e _ hp.1 hp.2]; exact q.1, q.2⟩
  have hn : a'.name = a.name := ha.name
  have hi : ∀ (i : Nat) N, opNs[i]? = some N → AreaCf (68719477272 + nw i <<< (3 : Nat)) ∧ ¬ (68719476792 ≤ (68719477272 + nw i <<< (3 : Nat) : W).toNat ∧ (68719477272 + nw i <<< (3 : Nat) : W).toNat < 68719476816) := fun i N q => by
    have q : i < 14 := (List.getElem?_eq_some_iff.mp q).1
    have e1 : (nw i).toNat = i := nw_toNat (by omega)
    unfold AreaCf
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1, show (68719477272 : W).toNat = 68719477272 from rfl]; omega
  constructor
  · exact h.instr.same hφ
  · exact flag_anew h.natLit hL.fN
  · exact flag_anew h.byteLit hL.fB
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.zero.1, h.zero.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.succ.1, h.succ.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.tru.1, h.tru.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.fls.1, h.fls.2⟩
  · rw [hn]; exact fun i N q => let ⟨c, c1, c2⟩ := h.ops i N q; ⟨c, ec (hi i N q) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.size; ⟨c, ec (by unfold AreaCf; decide) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.get; ⟨c, ec (by unfold AreaCf; decide) c1, c2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.str.1, h.str.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.byt.1, h.byt.2⟩
  · obtain ⟨f, c, c1, c2, -⟩ := h.strT
    have c3 : Cell C m' 68719477408 c := ec (by unfold AreaCf; decide) c2
    have c4 : a.name c = stringOfByteArrayName := cell_name (p := 68719477408) c3 (N := stringOfByteArrayName) (A := a) hL (by simp [litCells])
    refine ⟨strLitStored env, c, flag_anew c1 hL.fS, c3, ?_⟩
    show (strLitStored env && strTableOk env) = _
    rw [strQ, show (cfgF cfg env).strTy = cfg.strTy from rfl, tbl_ok ok hinj cfg.strTy c4, h.str.2]
  · obtain ⟨c, c2, -⟩ := h.bytT
    have c3 : Cell C m' 68719477432 c := ec (by unfold AreaCf; decide) c2
    have c4 : a.name c = byteArrayMkName := cell_name (p := 68719477432) c3 (N := byteArrayMkName) (A := a) hL (by simp [litCells])
    refine ⟨c, c3, ?_⟩
    show (byteLitStored env && byteTableOk env) = (byteLitStored env && _)
    rw [bytQ, show (cfgF cfg env).bytesTy = cfg.bytesTy from rfl, tbl_ok ok hinj cfg.bytesTy c4, h.byt.2]
  · exact ec (by unfold AreaCf; decide) h.amk
  · exact ec (by unfold AreaCf; decide) h.u8
  · exact ec (by unfold AreaCf; decide) h.u8o
  · exact ec (by unfold AreaCf; decide) h.nil
  · exact ec (by unfold AreaCf; decide) h.cons
  · exact ec (by unfold AreaCf; decide) h.chr
  · exact ec (by unfold AreaCf; decide) h.chrO
  · exact ec (by unfold AreaCf; decide) h.strO
  · exact ec (by unfold AreaCf; decide) h.nat
  · rw [hn]; exact h.strN
  · rw [hn]; exact h.natN
  · have hl := ok.lits
    rw [ok.kind, ok.kind, ok.kind, hl.2.1, hl.2.2.1, show a.name (cfgF cfg env).strOfList = _ from h.strN]
    exact ho.on
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- **Storing a theorem, a definition or an axiom at any fresh name**; the literals' flags are exact afterwards. -/
theorem FInv.installF (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hφ : SameF s.ffi s'.ffi) {c i pl k n tn vn : Nat} {fl vw rk : W} {xs : List Nat}
    {m1 : W → W} {a' : Atoms} {ci : ConstantInfo} {rank : Option Nat} {reg : Bool} (hcn : c < 2 ^ 27) (c00 : c ≠ 0)
    (hq : InstQ C S fs I s.mem c (nw (kindOf (some ci))) fl vw tn xs i pl k n a' m1) (hm : ∀ q : W, q ≠ rowA i + 56 → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s'.mem q = m1 q) (hr : ld64 C s'.mem (rowA i + 56) = some rk)
    (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0) (hlen : xs.length < 2 ^ 28) (hcname : fs.atoms.name c = ci.name) (hfr : env.find? ci.name = none)
    (hpl : NM.L2.PlainC ci) (hwf : EnvWF (env.consC ci)) (ht : tn < nn) (hty : NR fs tn ci.toConstantVal.type)
    (hlps : ci.toConstantVal.levelParams = xs.map fs.atoms.name)
    (hv : kindOf (some ci) = 2 → vw = I.N vn ∧ vn < nn ∧ rk = rkW rank ∧ (∀ r, rank = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ reg = false))
    (hd : ∀ cv value hint, ci = .defnInfo cv value hint → NR fs vn value ∧ rank = hintRank hint ∧ reg = hintReg hint)
    (hL : LitI s'.mem fs.atoms (env.consC ci)) (ho : OfI (env.consC ci)) :
    ∃ S' Lp' fs', FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty b s' I fs' g l c0 ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := by
  have hw := h.pre.wf
  have iB := hq.lt
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  have kd : 0 < kindOf (some ci) ∧ kindOf (some ci) < 4 := by
    cases ci <;> first | exact (hpl : False).elim | exact ⟨by simp [kindOf], by simp [kindOf]⟩
  have hct := h.pre.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcfg⟩, -⟩, -⟩, -⟩, -⟩ := hct
  have hmo : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s'.mem q = m1 q := fun q x => hm q fun e => x (by rw [e]; omega)
  have hrow := hq.row.keep (m' := s'.mem) iB fun q q1 q2 => hm q (ne_of_toNat (by omega)) (by omega)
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
  have rowOf : NM.L2.RowG fs.atoms fs.nodes ci { kind := kindOf (some ci), lps := xs.map fs.atoms.name, nlps := (xs.map fs.atoms.name).length, ty := tn, val := vn, arity := k, res := sortOf fs n, rank := rank, reg := reg } :=
    { RowOf.mk' hw hq.pi.peel hq.pi.stop hty rfl hlps.symm (by rw [hlps]) rfl rfl rfl rfl hd with
      ctor := fun cv np nf ind e => by rw [e] at hpl; exact hpl.elim
      recr := fun cv mI rP isK rules e => by rw [e] at hpl; exact hpl.elim
      ind := fun cv caps e => by rw [e] at hpl; exact hpl.elim }
  have le : ∀ {q : W}, LlOwn q → LvA q := fun x => .inr (.inl x.ls)
  have hc := CtOK'.cfgIs h.ct
  have d1 : NM.L2.CfgIs (env.consC ci) (cfgF fs.cfg (env.consC ci)) fs.atoms :=
    ⟨rfl, rfl, rfl, rfl, hc.natTy, hc.strTy, hc.bytesTy, hc.boolT, hc.boolF, ⟨rfl, hc.lits.2⟩, hc.natC⟩
  have ct0 := CtOK'.installG h.ct h.inj.name hcname hfr hwf d1 rowOf
  have key := h.installL hφ (r := Rl c) hcn c00 hq hmo hrow.cl
    (CtW.plain iB (by rw [List.length_map]; exact hrow) hr kd.1 kd.2 hf hf8 (by have := hq.pi.le; omega) (by rw [List.length_map]; omega) (.inr ⟨rfl, rfl⟩) ht hnl (fun rs e' => by rw [hq.more.nl]; exact hsort rs e') hv)
    rfl rfl hcname hfr hwf hty hlps rowOf (fun e => absurd (show kindOf (some ci) = 6 from e) (by omega)) d1
    (CfgTab.anew hcfg.toCfgTab hφ hq.more.ext (fun q hq' hn => by
      unfold AreaCf at hq'
      exact (hmo q (by omega) hn).trans (hq.out q (by omega) (by omega) (by omega) (fun x => by have := (le x).num; omega) (by omega))) hL h.inj.name ct0 ho) hL
  rw [show updN Rl c (Rl c) = Rl from funext fun x => by unfold updN; split <;> simp_all] at key
  exact key
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.installF
