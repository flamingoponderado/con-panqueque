import ConPanqueque.Lift.Checker.LitMk
import ConPanqueque.Lift.Checker.ClsTab

/-!
# the words of the configuration

`CfgTab`: the flags of the literals and the cells of the pinned names, which the front end writes between records; the call that reads the
instruction counter returns.  **`RestSvc.withCfg`** adds them to the tables of the engine.  `SuccRd` follows, and **`nat_num_eng`**: the number of a value.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK internV rowD mkNatM rawNat2)

variable {σ : Type}

/-- The runtime call that reads the instruction counter. -/
def instrName : MlS := nm [105, 110, 115, 116, 114]

/-- The binary operations, in the order of `G_P_OPS`. -/
def opNs : List Name := [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName, natLorName,
  natXorName, natShiftLeftName, natShiftRightName]

/-- The cell `p` holds the name id `c`. -/
def Cell (C : Ctx) (m : W → W) (p : W) (c : Nat) : Prop := ld64 C m p = some (nw c) ∧ c < 2 ^ 27

/-- The cell `p` holds the flag `f`. -/
def Flag (C : Ctx) (m : W → W) (p : W) (f : Bool) : Prop := ∃ w, ld64 C m p = some w ∧ (w = 0 ↔ f = false)

/-- The table of a structure without parameters and level parameters, with the constructor `c` and `nf` fields. -/
def tblIs (e : NM.L2.CEnt) (c nf : Nat) : Bool := decide (e.tbl = some (c, 0, nf, 0))

/-- **The configuration in memory.** -/
structure CfgTab (C : Ctx) (m : W → W) (φ : HolFfiState σ) (a : Atoms) (cfg : LitCfg) (ct : NM.L2.CTab) : Prop where
  instr : RetOk φ instrName
  natLit : Flag C m 68719476792 cfg.natLit
  byteLit : Flag C m 68719476800 cfg.byteLit
  zero : Cell C m 68719477256 cfg.natZero ∧ a.name cfg.natZero = natZeroName
  succ : Cell C m 68719477264 cfg.natSucc ∧ a.name cfg.natSucc = natSuccName
  tru : Cell C m 68719477384 cfg.boolTrue ∧ a.name cfg.boolTrue = boolTrueName ∧ 0 < cfg.boolTrue
  fls : Cell C m 68719477392 cfg.boolFalse ∧ a.name cfg.boolFalse = boolFalseName ∧ 0 < cfg.boolFalse
  ops : ∀ (i : Nat) N, opNs[i]? = some N → ∃ c, Cell C m (68719477272 + nw i <<< (3 : Nat)) c ∧ a.name c = N ∧ 0 < c
  size : ∃ c, Cell C m 68719477512 c ∧ a.name c = byteArraySizeName
  get : ∃ c, Cell C m 68719477520 c ∧ a.name c = byteArrayGetAsNatName
  str : Cell C m 68719477400 cfg.strTy ∧ a.name cfg.strTy = stringName
  byt : Cell C m 68719477424 cfg.bytesTy ∧ a.name cfg.bytesTy = byteArrayName
  strT : ∃ f c, Flag C m 68719476808 f ∧ Cell C m 68719477408 c ∧ cfg.strOk = (f && tblIs (ct cfg.strTy) c 2)
  bytT : ∃ c, Cell C m 68719477432 c ∧ cfg.bytesOk = (cfg.byteLit && tblIs (ct cfg.bytesTy) c 1)
  amk : Cell C m 68719477448 cfg.arrayMk
  u8 : Cell C m 68719477456 cfg.uint8
  u8o : Cell C m 68719477464 cfg.uint8OfNat
  nil : Cell C m 68719477480 cfg.listNil
  cons : Cell C m 68719477488 cfg.listCons
  chr : Cell C m 68719477496 cfg.charC
  chrO : Cell C m 68719477504 cfg.charOfNat
  strO : Cell C m 68719477416 cfg.strOfList
  nat : Cell C m 68719477248 cfg.natTy
  strN : a.name cfg.strOfList = stringOfListName
  natN : a.name cfg.natTy = natName
  ofl : cfg.ofList = (cfg.strOk && (decide ((ct cfg.strOfList).kind = 2) && (decide ((ct cfg.charOfNat).kind = 2) && !decide ((ct cfg.charC).kind = 0))))

/-- Where the configuration is, **and the memory of the front end**: every word above the start of the global cells that is no word of the engine's, but for the rows of the constants.
In order: the counters and the cells of the names, the driver's cells, the descriptors of its tables; the input; the node index and the tables of the names and the expressions; the
tables of the names and of the parameter sets, the tables of the rewriter; the areas of the other checkers, of the pins and of the records; the masks, the nodes, the wide masks; which row a constant has.  The head machine's area and cells are left out (`MInv.lean`). -/
def AreaG (q : W) : Prop := (68719476784 ≤ q.toNat ∧ q.toNat < 68719477760) ∨ (68719476736 ≤ q.toNat ∧ q.toNat < 68719476752) ∨ (68719477944 ≤ q.toNat ∧ q.toNat < 68719478032) ∨
  q.toNat = 68719478144 ∨ (68719478160 ≤ q.toNat ∧ q.toNat < 68719479296) ∨ (68719479448 ≤ q.toNat ∧ q.toNat < 68719480832) ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ (68719483072 ≤ q.toNat ∧ q.toNat < 68719483232) ∨
  (68719483240 ≤ q.toNat ∧ q.toNat < 68719483408) ∨ (68719483416 ≤ q.toNat ∧ q.toNat < 68719483904) ∨ (68719483968 ≤ q.toNat ∧ q.toNat < 68719484928) ∨
  (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 126701535232) ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 138512695296) ∨
  (172603998208 ≤ q.toNat ∧ q.toNat < 176901062656) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181732900864) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ (251524024320 ≤ q.toNat ∧ q.toNat < 265214230528) ∨ (273804165120 ≤ q.toNat ∧ q.toNat < 313532612608) ∨
  (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904) ∨
  (1073741824 ≤ q.toNat ∧ q.toNat < 1610612736) ∨ (2147483648 ≤ q.toNat ∧ q.toNat < 4026531840) ∨ (4294967296 ≤ q.toNat ∧ q.toNat < 4294967296) ∨ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨
  (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720)

/-- **The words of the core on shared terms** (`61_sc.pk`) that persist between two declarations: its cells, the tables of facts, the last terms made, the walks, the tables of the terms,
the open variables, the log, the cells of the terms, and the rows of its own terms. -/
def CoreW (k : Nat) : Prop := (68720001024 ≤ k ∧ k < 68720001600) ∨ (227903799296 ≤ k ∧ k < 237567475712) ∨ (240518168576 ≤ k ∧ k < 240786669568) ∨ (240803381248 ≤ k ∧ k < 240803397632) ∨ (242665652224 ≤ k ∧ k < 251524024320) ∨ (4026531840 ≤ k ∧ k < 4294967296)

/-- The memory of the front end **with the core's**: what the engine leaves as it is. -/
def AreaGc (q : W) : Prop := (68719476784 ≤ q.toNat ∧ q.toNat < 68719477760) ∨ (68719476736 ≤ q.toNat ∧ q.toNat < 68719476752) ∨ (68719477944 ≤ q.toNat ∧ q.toNat < 68719478032) ∨
  q.toNat = 68719478144 ∨ (68719478160 ≤ q.toNat ∧ q.toNat < 68719479296) ∨ (68719479448 ≤ q.toNat ∧ q.toNat < 68719480832) ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ (68719483072 ≤ q.toNat ∧ q.toNat < 68719483232) ∨
  (68719483240 ≤ q.toNat ∧ q.toNat < 68719483408) ∨ (68719483416 ≤ q.toNat ∧ q.toNat < 68719483904) ∨ (68719483968 ≤ q.toNat ∧ q.toNat < 68719484928) ∨
  (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 126701535232) ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 138512695296) ∨
  (172603998208 ≤ q.toNat ∧ q.toNat < 176901062656) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181732900864) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 265214230528) ∨ (273804165120 ≤ q.toNat ∧ q.toNat < 313532612608) ∨
  (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904) ∨
  (1073741824 ≤ q.toNat ∧ q.toNat < 1610612736) ∨ (2147483648 ≤ q.toNat ∧ q.toNat < 4294967296) ∨ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨
  (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) ∨
  (68720001024 ≤ q.toNat ∧ q.toNat < 68720001600)

theorem AreaG.c {q : W} (h : AreaG q) : AreaGc q := by unfold AreaG at h; unfold AreaGc; omega
theorem CoreW.c {q : W} (h : CoreW q.toNat) : AreaGc q := by unfold CoreW at h; unfold AreaGc; omega
theorem AreaG.nc {q : W} (h : AreaG q) : ¬ CoreW q.toNat := by unfold AreaG at h; unfold CoreW; omega

theorem CfgTab.keep {C : Ctx} {m m' : W → W} {φ φ' : HolFfiState σ} {a a' : Atoms} {cfg : LitCfg} {ct : NM.L2.CTab} (h : CfgTab C m φ a cfg ct) (hφ : SameF φ φ') (ha : a.Ext a')
    (e : ∀ q, AreaG q → m' q = m q) : CfgTab C m' φ' a' cfg ct := by
  have ec : ∀ {p c}, AreaG p → Cell C m p c → Cell C m' p c := fun hp q => ⟨by rw [ld64, e _ hp]; exact q.1, q.2⟩
  have ef : ∀ {p f}, AreaG p → Flag C m p f → Flag C m' p f := fun hp ⟨w, q, r⟩ => ⟨w, by rw [ld64, e _ hp]; exact q, r⟩
  have hn : a'.name = a.name := ha.name
  have hi : ∀ (i : Nat) N, opNs[i]? = some N → AreaG (68719477272 + nw i <<< (3 : Nat)) := fun i N q => by
    have q : i < 14 := (List.getElem?_eq_some_iff.mp q).1
    have e1 : (nw i).toNat = i := nw_toNat (by omega)
    unfold AreaG
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1, show (68719477272 : W).toNat = 68719477272 from rfl]; omega
  constructor
  · exact h.instr.same hφ
  · exact ef (by unfold AreaG; decide) h.natLit
  · exact ef (by unfold AreaG; decide) h.byteLit
  · rw [hn]; exact ⟨ec (by unfold AreaG; decide) h.zero.1, h.zero.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaG; decide) h.succ.1, h.succ.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaG; decide) h.tru.1, h.tru.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaG; decide) h.fls.1, h.fls.2⟩
  · rw [hn]; exact fun i N q => let ⟨c, c1, c2⟩ := h.ops i N q; ⟨c, ec (hi i N q) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.size; ⟨c, ec (by unfold AreaG; decide) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.get; ⟨c, ec (by unfold AreaG; decide) c1, c2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaG; decide) h.str.1, h.str.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaG; decide) h.byt.1, h.byt.2⟩
  · exact let ⟨f, c, c1, c2, c3⟩ := h.strT; ⟨f, c, ef (by unfold AreaG; decide) c1, ec (by unfold AreaG; decide) c2, c3⟩
  · exact let ⟨c, c1, c2⟩ := h.bytT; ⟨c, ec (by unfold AreaG; decide) c1, c2⟩
  · exact ec (by unfold AreaG; decide) h.amk
  · exact ec (by unfold AreaG; decide) h.u8
  · exact ec (by unfold AreaG; decide) h.u8o
  · exact ec (by unfold AreaG; decide) h.nil
  · exact ec (by unfold AreaG; decide) h.cons
  · exact ec (by unfold AreaG; decide) h.chr
  · exact ec (by unfold AreaG; decide) h.chrO
  · exact ec (by unfold AreaG; decide) h.strO
  · exact ec (by unfold AreaG; decide) h.nat
  · rw [hn]; exact h.strN
  · rw [hn]; exact h.natN
  · exact h.ofl

/-- The configuration, and the memory `F` of the front end. -/
structure CfgRep (C : Ctx) (F : W → W) (m : W → W) (φ : HolFfiState σ) (a : Atoms) (cfg : LitCfg) (ct : NM.L2.CTab) : Prop extends CfgTab C m φ a cfg ct where
  fe : ∀ q, AreaGc q → m q = F q

theorem CfgRep.keep {C : Ctx} {F : W → W} {m m' : W → W} {φ φ' : HolFfiState σ} {a a' : Atoms} {cfg : LitCfg} {ct : NM.L2.CTab} (h : CfgRep C F m φ a cfg ct) (hφ : SameF φ φ') (ha : a.Ext a')
    (e : ∀ q, AreaGc q → m' q = m q) : CfgRep C F m' φ' a' cfg ct := ⟨h.toCfgTab.keep hφ ha fun q hq => e q hq.c, fun q hq => (e q hq).trans (h.fe q hq)⟩

theorem AreaGc.sep {q : W} (h : AreaGc q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ ¬ FuelA q := by
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e5 : GSS.toNat = 68719477760 := rfl
  have e6 : SSBn = 143881404416 := rfl
  have e7 : VN.toNat = 68719477768 := rfl
  have e8 : SPP.toNat = 68719477776 := rfl
  have e9 : FWP.toNat = 68719477784 := rfl
  unfold AreaGc at h
  refine ⟨?_, ?_, fun q => by omega⟩
  · rintro ((c | c | c) | c | c | c | c | rfl | c)
    · rcases c with c | rfl | rfl | c | c | c <;> omega
    · rcases c with c | rfl | c | c <;> omega
    · unfold AreaM at c; omega
    · unfold AreaC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT at c; omega
    · omega
    · rcases c with c | c
      · have := c.num; omega
      · have := c.num; have := c.nhl; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; rw [e1, e2] at c; omega

/-- Tables `T` and the configuration. -/
def _root_.ConPanqueque.Lift.Stores.RestSvc.withCfg (T : RestSvc σ AtA) (C : Ctx) (F : W → W) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ CfgRep C F m φ fs.atoms fs.cfg fs.ct
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, by
    rw [h3.cfg, h3.ct]; exact h.2.keep h1 h3.atoms fun q hq => h7 q hq.sep.1 hq.sep.2.1 hq.sep.2.2⟩
  pool h := ⟨T.pool h.1, h.2⟩

theorem leqFree_withCfg {C : Ctx} {F : W → W} {T : RestSvc σ AtA} (h : LeqFree T) : LeqFree (T.withCfg C F) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, hj.2.keep h1 (.refl _) fun q hq => h2 q fun c => by have := c.num; unfold AreaGc at hq; omega⟩

theorem clsFree_withCfg {C : Ctx} {F : W → W} {T : RestSvc σ AtA} (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withCfg C F) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, hj.2.keep (.refl _) (.refl _) fun q hq => hm q fun c => by
    rcases c with c | c | c
    · unfold AreaGc at hq; omega
    · unfold AreaGc at hq; omega
    · exact hq.sep.2.2 c⟩
  c {g m m' φ I fs w x} hj hw hs := by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ (by unfold AreaCt; omega) (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    exact ⟨h.c hj.1 hw hs, hj.2.keep (.refl _) (.refl _) fun q hq => h2 q fun e => by unfold AreaGc at hq; rw [e] at hq; omega⟩

/-- The tables hold the configuration. -/
def CfgIn (C : Ctx) (T : RestSvc σ AtA) : Prop := ∀ {g m φ I fs}, T.J g m φ I fs → CfgTab C m φ fs.atoms fs.cfg fs.ct

theorem cfgIn_withCfg {C : Ctx} {F : W → W} (T : RestSvc σ AtA) : CfgIn C (T.withCfg C F) := fun h => h.2.toCfgTab
theorem CfgIn.withLeq {C : Ctx} {T : RestSvc σ AtA} (h : CfgIn C T) (hD : DomL C) : CfgIn C (T.withLeq C hD) := fun hj => h hj.1
theorem CfgIn.withCt {C : Ctx} {T : RestSvc σ AtA} (h : CfgIn C T) {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} :
    CfgIn C (T.withCt C S Lp Rl nn) := fun hj => h hj.1
theorem CfgIn.withCls {C : Ctx} {T : RestSvc σ AtA} (h : CfgIn C T) {ops : NM.L2.AtomOps} {io : NM.L2.InstOps} {cmp : NM.L2.LvlCmp} : CfgIn C (T.withCls C ops io cmp) :=
  fun hj => h hj.1

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`Nat.succ`'s cell.** -/
theorem CfgIn.succRd (h : CfgIn C T) : SuccRd (lvlSvc hctx hD hX slot S) T nn := fun _ _ _ _ _ hp => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (h hp.tab).succ
  exact ⟨_, h1, h2, h3⟩

theorem tagW_num {nv nf : Nat} {r : VRec} {k : Nat} (h : Rng nv nf nn r) (hk : k = 2 ∨ k = 3) (q : tagW r = nw k) : ∃ x, r = .lit k x := by
  cases r with
  | lit k' x =>
    have h2 := h.2.1
    have q : nw k' = nw k := q
    exact ⟨x, by rw [nw_inj (by omega) (by omega) q]⟩
  | _ => rcases hk with rfl | rfl <;> exact absurd q (by simp only [tagW]; decide)

/-- **`nat_num`**: the number of a value, as a word. -/
theorem nat_num_eng (hG : CfgIn C T) (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_nat_num C (I.V v)) (fun x s' => s' = s ∧ (match rawNat2 fs v with
      | none => x = 18446744073709551615
      | some n => x ≠ 18446744073709551615 ∧ NumL fs.atoms x n)) X s := by
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  have hw := h.wf.rows v r hr
  have hN := h1.rep.n1
  unfold rawNat2
  rw [NM.L2.rowD_of hr]
  dsimp only [Nm.l_nat_num, Nm.s_nat_num]
  refine wp_ev (a := tagW r) (by exact g1) (wp_ite (fun q => ?_) fun q2 => wp_ite (fun q => ?_) fun q3 => wp_retS (wp_seqI (fun _ s' => s' = s ∧ (match r with
      | .const c ls => if fs.atoms.name c = natZeroName ∧ ls = 0 then some 0 else none
      | _ => none) = (none : Option Nat)) ?_ fun vs s' ⟨e1, e2⟩ => wp_pure ⟨e1, ?_⟩))
  · obtain ⟨x, rfl⟩ := tagW_num (k := 2) g2 (.inl rfl) q
    obtain ⟨g3, -⟩ := h.vrow hv.1 hr rfl
    have hl : fs.atoms.litR 2 x := hw
    refine wp_ev (a := nw x) (by exact g3) (wp_pure ⟨rfl, ?_⟩)
    dsimp only
    rw [h3.natV x g2.2.2]
    refine ⟨fun c => ?_, 2, x, .inl ⟨rfl, rfl, g2.2.2⟩, hl, h3.natV x g2.2.2⟩
    have c := congrArg BitVec.toNat c
    rw [nw_toNat g2.2.2, show (18446744073709551615 : W).toNat = 18446744073709551615 from rfl] at c; have := g2.2.2; omega
  · obtain ⟨x, rfl⟩ := tagW_num (k := 3) g2 (.inr rfl) q
    obtain ⟨g3, -⟩ := h.vrow hv.1 hr rfl
    have hl : fs.atoms.litR 3 x := hw
    obtain ⟨x0, x1⟩ := (h3.big x).mp hl
    refine wp_ev (a := nw x) (by exact g3) (wp_pure ⟨rfl, ?_⟩)
    dsimp only
    rw [h3.bigV x x0 x1]
    refine ⟨fun c => ?_, 3, x, .inr ⟨rfl, rfl, by omega⟩, hl, h3.bigV x x0 x1⟩
    have c := congrArg BitVec.toNat c
    rw [big_nat (by omega), show (18446744073709551615 : W).toNat = 18446744073709551615 from rfl] at c; omega
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, ?_⟩
    · obtain ⟨c, ls, rfl⟩ := tagW_const g2 q
      obtain ⟨g3, g4, -⟩ := h.vrow hv.1 hr rfl
      obtain ⟨⟨z1, z2⟩, z3⟩ := (hG h.tab).zero
      have hz : (nw c = nw fs.cfg.natZero) ↔ fs.atoms.name c = natZeroName :=
        ⟨fun e => by rw [nw_inj (by have := g2.1; omega) (by omega) e, z3], fun e => by rw [hMj.name _ _ _ _ _ h _ _ (e.trans z3.symm)]⟩
      refine wp_ev (a := nw c) (by exact g3) (wp_ev (a := nw fs.cfg.natZero) (by exact z1) (wp_ite (fun q => wp_ev (a := nw ls) (by exact g4) (wp_ite (fun q' => wp_pure ?_) fun q' => wp_pure ⟨rfl, ?_⟩)) fun q => wp_pure ⟨rfl, ?_⟩))
      · have l0 : ls = 0 := nw_inj (by have := g2.2; omega) (by decide) q'
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [ite_eq_left ⟨hz.mp q, l0⟩]
        exact ⟨by decide, 2, 0, .inl ⟨rfl, rfl, by decide⟩, (h3.nat 0).mpr (by decide), h3.natV 0 (by decide)⟩
      · exact ite_eq_right fun c => q' (by rw [c.2]; rfl)
      · exact ite_eq_right fun c => q (hz.mpr c.1)
    · cases r with
      | const c ls => exact absurd rfl q
      | _ => rfl
  · cases r with
    | lit k x =>
      have hk := h3.oth k x hw
      have n2 : k ≠ 2 := fun e => q2 (by rw [e]; rfl)
      have n3 : k ≠ 3 := fun e => q3 (by rw [e]; rfl)
      have hl : fs.atoms.litR k x := hw
      dsimp only
      rcases hk with rfl | rfl | rfl | rfl
      · exact absurd rfl n2
      · exact absurd rfl n3
      · obtain ⟨a1, a2⟩ := (h3.str x).mp hl
        obtain ⟨t, t1, -⟩ := h3.strV x a1.1 a1.2 a2
        rw [t1]
      · obtain ⟨a1, a2⟩ := (h3.byt x).mp hl
        obtain ⟨t, t1, -⟩ := h3.bytV x a1.1 a1.2 a2
        rw [t1]
    | const c ls => dsimp only at e2 ⊢; rw [e2]
    | _ => rfl
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.nat_num_eng
#print axioms ConPanqueque.Lift.Lit.clsFree_withCfg
