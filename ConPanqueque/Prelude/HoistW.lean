import ConPanqueque.Prelude.OverDen
import ConPanqueque.Prelude.HoistSpec
import ConPanqueque.Prelude.UsedConsts

/-! # The ground hoist on handles

The model the hoist pass computes, over the registry's records `L` (handles) in a store `st`:

* `exprsOf`: the expressions a record's used names are read from (`exprsP` on handles);
* `Ment st h x`: expression `x` mentions the name `h` (con-leche's `mentionsAnyConst [h]`, through the
  denotations — what the `mentionsAnyGo` procedure answers);
* `firstW L h`: the first record declaring `h`;
* `EdgeW`: record `k` mentions a name whose first record is `m`; `SeedW`: a pinned operation's ground
  (`opTable`, the pin words) is first declared at `j`, after the operation;
* `tgtW`, `hoistI`: the first targets and the hoisted list.

`hoistI_denote`: the hoisted list denotes con-leche's `hoistNatOpGround usedConsts` of the records. -/

open ConRon.Arena ConRon.Bridge ConRon.Bridge.Frontend ConRon.Arena.Frontend

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

/-! ## The pinned operations and their grounds, by pin slot -/

/-- Pin slot of each pinned operation, and its ground's slots. -/
def opTable : List (Nat × List Nat) :=
  [(14, [14]), (15, [15]), (16, [14, 16]), (17, [15, 17]), (18, [15, 17, 18]), (19, [19]), (20, [20]),
   (21, [14, 16, 20, 21]), (22, [14, 16, 20, 22]), (23, [20, 22, 23]), (24, [15, 17, 20, 21, 22, 24]),
   (25, [15, 16, 17, 20, 21, 22, 25]), (26, [15, 17, 20, 21, 22, 26]), (27, [16, 17, 20, 27]),
   (28, [16, 20, 21, 28])]

theorem opTable_bool : (ConLeche.natDivModNames ++ ConLeche.natOpNames).all (fun c => opTable.any (fun og =>
    pinNames[og.1]? == some c && natOpDeps c == og.2.map (fun g => pinNames[g]!))) = true := by
  decide +kernel

theorem opTable_back : opTable.all (fun og => (ConLeche.natDivModNames.contains pinNames[og.1]! ||
    ConLeche.natOpNames.contains pinNames[og.1]!) && natOpDeps pinNames[og.1]! == og.2.map (fun g => pinNames[g]!)) =
    true := by
  decide +kernel

theorem opTable_lt : ∀ og ∈ opTable, og.1 < 52 ∧ ∀ g ∈ og.2, g < 52 := by decide

theorem opTable_spec {c : Name} (hc : (ConLeche.natDivModNames.contains c || ConLeche.natOpNames.contains c) = true) :
    ∃ o gs, (o, gs) ∈ opTable ∧ pinNames[o]? = some c ∧ natOpDeps c = gs.map (fun g => pinNames[g]!) := by
  have h := opTable_bool
  rw [List.all_eq_true] at h
  have hm : c ∈ ConLeche.natDivModNames ++ ConLeche.natOpNames := by
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
    exact List.mem_append.mpr hc
  have := h c hm
  rw [List.any_eq_true] at this
  obtain ⟨⟨o, gs⟩, hog, hb⟩ := this
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨o, gs, hog, hb.1, hb.2⟩

theorem opTable_op {o : Nat} {gs : List Nat} (h : (o, gs) ∈ opTable) :
    (ConLeche.natDivModNames.contains pinNames[o]! || ConLeche.natOpNames.contains pinNames[o]!) = true ∧
      natOpDeps pinNames[o]! = gs.map (fun g => pinNames[g]!) := by
  have := List.all_eq_true.mp opTable_back _ h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

theorem denoteNL_get' {st : EStore} : ∀ {hs : List NIdx} {xs : List ConLeche.Name}, denoteNL st hs xs →
    hs.length = xs.length ∧ ∀ i (hi : i < xs.length) (hi' : i < hs.length), denoteN st.ns hs[i] = some xs[i]
  | [], [], _ => ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | h :: hs, x :: xs, ⟨h1, h2⟩ => by
    obtain ⟨hl, hg⟩ := denoteNL_get' h2
    refine ⟨by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact h1
    | succ i => exact hg i (by simpa using hi) (by simpa using hi')
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pinH_denote {st : EStore} {pinH : Array NIdx} (hp : denoteNL st pinH.toList pinNames) (i : Nat)
    (hi : i < 52) : denoteN st.ns pinH[i]! = some pinNames[i]! := by
  obtain ⟨hl, hg⟩ := denoteNL_get' hp
  have hlen : pinNames.length = 52 := by decide
  have hi' : i < pinH.size := by simp at hl; omega
  have := hg i (by omega) (by simpa using hi')
  rw [getElem!_pos pinH i hi', getElem!_pos pinNames i (by omega)]
  simpa using this

/-! ## The model -/

/-- A block member's expressions, on handles. -/
def ciExprsI (ci : IConstantInfo) : List EIdx :=
  ci.toConstantVal.type :: (match ci with
    | .recInfo _ _ _ _ rules => rules.map (·.rhs)
    | _ => [])

/-- The expressions a record's used names are read from. -/
def exprsOf : IDeclaration → List EIdx
  | .axiomDecl cv => [cv.type]
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v => [cv.type, v]
  | .indDecl block _ => block.flatMap ciExprsI
  | .quotDecl .. => []

/-- Expression `x` mentions name `h`. -/
def Ment (st : EStore) (h : NIdx) (x : EIdx) : Prop :=
  ∃ e nm, denoteE st x = some e ∧ denoteN st.ns h = some nm ∧ Occ nm e

/-- The first record declaring `h`. -/
def firstW (L : Array IDeclaration) (h : NIdx) : Option Nat :=
  (List.range L.size).find? (fun i => declW h L[i]!)

/-- Record `k` mentions a name first declared by record `m`. -/
def EdgeW (st : EStore) (L : Array IDeclaration) (k m : Nat) : Prop :=
  ∃ h ∈ L[m]!.names, firstW L h = some m ∧ ∃ x ∈ exprsOf L[k]!, Ment st h x

/-- Record `i` is a pinned operation whose ground slot `g` is first declared at `j`, after `i`. -/
def SeedW (pinH : Array NIdx) (L : Array IDeclaration) (i j : Nat) : Prop :=
  ∃ o gs, (o, gs) ∈ opTable ∧ (∃ cv v hh, L[i]! = .defnDecl cv v hh ∧ cv.name = pinH[o]!) ∧
    ∃ g ∈ gs, firstW L pinH[g]! = some j ∧ i < j

abbrev ReachW (st : EStore) (pinH : Array NIdx) (L : Array IDeclaration) : Nat → Nat → Prop :=
  Reach (SeedW pinH L) (EdgeW st L)

/-- Each record's first target. -/
noncomputable def tgtW (st : EStore) (pinH : Array NIdx) (L : Array IDeclaration) : Nat → Option Nat :=
  tgtOf (ReachW st pinH L) L.size

/-- **The hoisted records.** -/
noncomputable def hoistI (st : EStore) (pinH : Array NIdx) (L : Array IDeclaration) : List IDeclaration :=
  (hoistOrder (tgtW st pinH L) L.size).map (fun k => L[k]!)

theorem seedW_lt {pinH : Array NIdx} {L : Array IDeclaration} : ∀ i j, SeedW pinH L i j → i < j :=
  fun _ _ ⟨_, _, _, _, _, _, _, h⟩ => h

theorem tgtW_lt {st : EStore} {pinH : Array NIdx} {L : Array IDeclaration} {k t : Nat}
    (h : tgtW st pinH L k = some t) : t < L.size ∧ t < k :=
  ⟨(tgtOf_some h).1, reach_gt seedW_lt (tgtOf_some h).2.1⟩

/-! ## At con-leche's records -/

/-- Two expression lists denote each other's members. -/
def MemRel (st : EStore) (A : List EIdx) (B : List Expr) : Prop :=
  (∀ x ∈ A, ∃ e ∈ B, denoteE st x = some e) ∧ (∀ e ∈ B, ∃ x ∈ A, denoteE st x = some e)

theorem memRel_append {st : EStore} {A A' : List EIdx} {B B' : List Expr} (h : MemRel st A B) (h' : MemRel st A' B') :
    MemRel st (A ++ A') (B ++ B') := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, hd⟩ := h.1 x hx; exact ⟨e, List.mem_append_left _ he, hd⟩
    · obtain ⟨e, he, hd⟩ := h'.1 x hx; exact ⟨e, List.mem_append_right _ he, hd⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨x, hx, hd⟩ := h.2 e he; exact ⟨x, List.mem_append_left _ hx, hd⟩
    · obtain ⟨x, hx, hd⟩ := h'.2 e he; exact ⟨x, List.mem_append_right _ hx, hd⟩

theorem memRel_single {st : EStore} {x : EIdx} {e : Expr} (h : denoteE st x = some e) : MemRel st [x] [e] :=
  ⟨fun y hy => ⟨e, by simp, by rw [List.mem_singleton.mp hy]; exact h⟩,
    fun f hf => ⟨x, by simp, by rw [List.mem_singleton.mp hf]; exact h⟩⟩

theorem memRel_nil (st : EStore) : MemRel st [] [] := ⟨fun x hx => by simp at hx, fun e he => by simp at he⟩

theorem memRel_rules {st : EStore} : ∀ {rs : List IRecRule} {rsP : List RecRule}, denoteRules st rs = some rsP →
    MemRel st (rs.map (·.rhs)) (rsP.map (·.rhs))
  | [], rsP, h => by simp [denoteRules] at h; subst h; exact memRel_nil st
  | r :: rs, rsP, h => by
    simp only [denoteRules] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h; subst h
      simp only [denoteRule] at hx
      split at hx
      · rename_i c f rr _ _ hr
        simp only [Option.some.injEq] at hx; subst hx
        exact memRel_append (memRel_single hr) (memRel_rules hxs)
      · cases hx
    · cases h

theorem memRel_ci {st : EStore} {ci : IConstantInfo} {ciP : ConstantInfo} (h : denoteCI st ci = some ciP) :
    MemRel st (ciExprsI ci) (ciExprs ciP) := by
  cases ci with
  | axiomInfo v =>
    simp only [denoteCI, Option.map_eq_some_iff] at h
    obtain ⟨cv, hcv, rfl⟩ := h
    exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_nil st)
  | thmInfo v =>
    simp only [denoteCI, Option.map_eq_some_iff] at h
    obtain ⟨cv, hcv, rfl⟩ := h
    exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_nil st)
  | defnInfo v e hh =>
    simp only [denoteCI] at h
    split at h
    · rename_i cv x hcv _
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_nil st)
    · cases h
  | indInfo v c =>
    simp only [denoteCI] at h
    split at h
    · rename_i cv x hcv _
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_nil st)
    · cases h
  | ctorInfo v nP nF T =>
    simp only [denoteCI] at h
    split at h
    · rename_i cv x hcv _
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_nil st)
    · cases h
  | recInfo v mI rP k rs =>
    simp only [denoteCI] at h
    split at h
    · rename_i cv rules hcv hrs
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_rules hrs)
    · cases h

theorem memRel_block {st : EStore} : ∀ {bl : List IConstantInfo} {blP : List ConstantInfo}, denoteCIList st bl = some blP →
    MemRel st (bl.flatMap ciExprsI) (blP.flatMap ciExprs)
  | [], blP, h => by simp [denoteCIList] at h; subst h; exact memRel_nil st
  | c :: cs, blP, h => by
    simp only [denoteCIList] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h; subst h
      simp only [List.flatMap_cons]
      exact memRel_append (memRel_ci hx) (memRel_block hxs)
    · cases h

theorem exprsOf_denote {st : EStore} {d : IDeclaration} {dP : Declaration} (h : denoteDecl st d = some dP) :
    MemRel st (exprsOf d) (exprsP dP) := by
  cases d with
  | axiomDecl v =>
    simp only [denoteDecl, Option.map_eq_some_iff] at h
    obtain ⟨cv, hcv, rfl⟩ := h
    exact memRel_single (denoteCV_inv hcv).2.2
  | defnDecl v e hh =>
    simp only [denoteDecl] at h
    split at h
    · rename_i cv x hcv hx
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_single hx)
    · cases h
  | thmDecl v e =>
    simp only [denoteDecl] at h
    split at h
    · rename_i cv x hcv hx
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_single hx)
    · cases h
  | opaqueDecl v e =>
    simp only [denoteDecl] at h
    split at h
    · rename_i cv x hcv hx
      simp only [Option.some.injEq] at h; subst h
      exact memRel_append (memRel_single (denoteCV_inv hcv).2.2) (memRel_single hx)
    · cases h
  | indDecl bl nP =>
    simp only [denoteDecl, Option.map_eq_some_iff] at h
    obtain ⟨blP, hbl, rfl⟩ := h
    exact memRel_block hbl
  | quotDecl k v =>
    simp only [denoteDecl, Option.map_eq_some_iff] at h
    obtain ⟨cv, hcv, rfl⟩ := h
    exact memRel_nil st

theorem find_range_congr {p q : Nat → Bool} {n : Nat} (h : ∀ i, i < n → p i = q i) :
    (List.range n).find? p = (List.range n).find? q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.find?_append, List.find?_append, ih (fun i hi => h i (by omega))]
    simp only [List.find?_cons, List.find?_nil, h n (by omega)]

theorem decl_getD {st : EStore} {L : Array IDeclaration} {X : List Declaration} (hL : denoteDecls st L.toList = some X)
    {i : Nat} (hi : i < L.size) : denoteDecl st L[i]! = some X.toArray[i]! := by
  have hl := denoteDecls_len hL
  rw [getElem!_pos L i hi, getElem!_pos X.toArray i (by simp at hl ⊢; omega)]
  have := denoteDecls_get hL i (by simpa using hi) (by simp at hl ⊢; omega)
  simpa using this

/-- The first record declaring a handle is the first declaring its name. -/
theorem firstW_denote {st : EStore} (hwf : StoreWF st) {L : Array IDeclaration} {X : List Declaration}
    (hL : denoteDecls st L.toList = some X) {h : NIdx} {nm : Name} (hn : denoteN st.ns h = some nm) :
    firstW L h = firstDecl X.toArray nm := by
  have hl := denoteDecls_len hL
  unfold firstW firstDecl
  rw [show X.toArray.size = L.size by simp at hl ⊢; omega]
  apply find_range_congr
  intro i hi
  have e := declares_denote hwf hn (decl_getD hL hi)
  simp only [declW]
  rw [show declares h L[i]! = L[i]!.names.contains h from rfl] at e
  rw [e]
  simp [ConLeche.Frontend.declares]

theorem denoteNList_mem {ns : NStore} : ∀ {hs : List NIdx} {xs : List Name}, denoteNList ns hs = some xs →
    (∀ h ∈ hs, ∃ nm ∈ xs, denoteN ns h = some nm) ∧ (∀ nm ∈ xs, ∃ h ∈ hs, denoteN ns h = some nm)
  | [], xs, hd => by simp [denoteNList] at hd; subst hd; simp
  | h :: hs, xs, hd => by
    simp only [denoteNList] at hd
    split at hd
    · rename_i x xs' hx hxs
      simp only [Option.some.injEq] at hd; subst hd
      obtain ⟨a1, a2⟩ := denoteNList_mem hxs
      refine ⟨fun h' hh => ?_, fun nm hnm => ?_⟩
      · rcases List.mem_cons.mp hh with rfl | hh
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨nm, hnm, hd⟩ := a1 h' hh; exact ⟨nm, List.mem_cons_of_mem _ hnm, hd⟩
      · rcases List.mem_cons.mp hnm with rfl | hnm
        · exact ⟨h, by simp, hx⟩
        · obtain ⟨h', hh, hd⟩ := a2 nm hnm; exact ⟨h', List.mem_cons_of_mem _ hh, hd⟩
    · cases hd

/-- **The edges agree.** -/
theorem edgeW_iff {st : EStore} (hwf : StoreWF st) {L : Array IDeclaration} {X : List Declaration}
    (hL : denoteDecls st L.toList = some X) {k m : Nat} (hk : k < L.size) (hm : m < L.size) :
    EdgeW st L k m ↔ EdgeP Declaration.usedConsts X.toArray k m := by
  have hdk := decl_getD hL hk
  have hdm := decl_getD hL hm
  obtain ⟨n1, n2⟩ := denoteNList_mem (declNames_denote hdm)
  have hx := exprsOf_denote hdk
  constructor
  · rintro ⟨h, hh, hf, x, hx', e, nm, he, hn, ho⟩
    refine ⟨nm, (usedConsts_iff _ _).mpr ?_, by rw [← firstW_denote hwf hL hn]; exact hf⟩
    obtain ⟨e', he', hd⟩ := hx.1 x hx'
    rw [he] at hd; cases hd
    exact ⟨e, he', ho⟩
  · rintro ⟨nm, hu, hf⟩
    obtain ⟨e, he, ho⟩ := (usedConsts_iff _ _).mp hu
    obtain ⟨x, hx', hd⟩ := hx.2 e he
    have hmem := (firstDecl_some hf).2.1
    obtain ⟨h, hh, hn⟩ := n2 nm hmem
    exact ⟨h, hh, by rw [firstW_denote hwf hL hn]; exact hf, x, hx', e, nm, hd, hn, ho⟩

/-- **The seeds agree.** -/
theorem seedW_iff {st : EStore} (hwf : StoreWF st) {pinH : Array NIdx} (hp : denoteNL st pinH.toList pinNames)
    {L : Array IDeclaration} {X : List Declaration} (hL : denoteDecls st L.toList = some X) {i j : Nat}
    (hi : i < L.size) : SeedW pinH L i j ↔ SeedP X.toArray i j := by
  have hdi := decl_getD hL hi
  constructor
  · rintro ⟨o, gs, hog, ⟨cv, v, hh, hLi, hcv⟩, g, hg, hf, hij⟩
    rw [hLi] at hdi
    simp only [denoteDecl] at hdi
    split at hdi
    · rename_i cvP x hcvP _
      simp only [Option.some.injEq] at hdi
      have ho52 := (opTable_lt _ hog).1
      have hg52 := (opTable_lt _ hog).2 g hg
      have hname : cvP.name = pinNames[o]! := by
        have h1 := (denoteCV_inv hcvP).1
        rw [hcv, pinH_denote hp o ho52] at h1
        exact (Option.some.inj h1).symm
      obtain ⟨hop, hdeps⟩ := opTable_op hog
      refine ⟨cvP.name, ?_, pinNames[g]!, ?_, ?_, hij⟩
      · rw [← hdi]; simp only [ConLeche.Frontend.isNatOpRecord]; rw [hname]; simp only [hop, ite_true]
      · rw [hname, hdeps]; exact List.mem_map_of_mem hg
      · rw [← firstW_denote hwf hL (pinH_denote hp g hg52)]; exact hf
    · cases hdi
  · rintro ⟨c, hc, g', hg', hf, hij⟩
    cases hXi : X.toArray[i]! with
    | defnDecl cvP x hh =>
      rw [hXi] at hc
      simp only [ConLeche.Frontend.isNatOpRecord] at hc
      split at hc
      · rename_i hop
        simp only [Option.some.injEq] at hc; subst hc
        obtain ⟨o, gs, hog, hpo, hdeps⟩ := opTable_spec hop
        have ho52 := (opTable_lt _ hog).1
        have hpl : pinNames.length = 52 := by decide
        have hpo2 : pinNames[o]! = cvP.name := by
          rw [getElem!_pos pinNames o (by omega)]
          rw [List.getElem?_eq_getElem (by omega)] at hpo
          exact Option.some.inj hpo
        rw [hXi] at hdi
        cases hLi : L[i]! with
        | defnDecl cv v hh' =>
          rw [hLi] at hdi
          simp only [denoteDecl] at hdi
          split at hdi
          · rename_i cvQ y hcvQ _
            simp only [Option.some.injEq, Declaration.defnDecl.injEq] at hdi
            obtain ⟨rfl, -, -⟩ := hdi
            have hn := (denoteCV_inv hcvQ).1
            have hname : cv.name = pinH[o]! :=
              denoteN_injS hwf hn (by rw [pinH_denote hp o ho52, hpo2])
            rw [hdeps] at hg'
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
            have hg52 := (opTable_lt _ hog).2 g hg
            exact ⟨o, gs, hog, ⟨cv, v, hh', hLi, hname⟩, g, hg,
              by rw [firstW_denote hwf hL (pinH_denote hp g hg52)]; exact hf, hij⟩
          · cases hdi
        | _ =>
          rw [hLi] at hdi
          simp only [denoteDecl, Option.map_eq_some_iff] at hdi
          first
          | (obtain ⟨_, _, hdi⟩ := hdi; cases hdi)
          | (split at hdi
             · simp only [Option.some.injEq] at hdi; cases hdi
             · cases hdi)
      · cases hc
    | _ => rw [hXi] at hc; simp [ConLeche.Frontend.isNatOpRecord] at hc

theorem tgtOf_congr {R R' : Nat → Nat → Prop} {a : Nat} (h : ∀ i k, i < a → (R i k ↔ R' i k)) :
    tgtOf R a = tgtOf R' a := by
  funext k
  unfold tgtOf
  apply find_range_congr
  intro i hi
  simp [h i k hi]

/-- **The targets agree.** -/
theorem tgtW_eq {st : EStore} (hwf : StoreWF st) {pinH : Array NIdx} (hp : denoteNL st pinH.toList pinNames)
    {L : Array IDeclaration} {X : List Declaration} (hL : denoteDecls st L.toList = some X) :
    tgtW st pinH L = tgtOf (ReachP Declaration.usedConsts X.toArray) X.toArray.size := by
  have hl := denoteDecls_len hL
  have hsz : X.toArray.size = L.size := by simp at hl ⊢; omega
  unfold tgtW
  rw [hsz]
  apply tgtOf_congr
  intro i k hi
  refine reach_iff_lt i L.size (fun j => seedW_iff hwf hp hL hi) (fun j ⟨_, _, _, _, _, _, hf, _⟩ =>
    (find_range_some hf).1) (fun k m ⟨_, _, hf, _⟩ => (find_range_some hf).1)
    (fun k m ⟨_, _, hf⟩ => by have := (firstDecl_some hf).1; rw [hsz] at this; exact this)
    (fun k' m him hk' => ?_) k
  constructor
  · intro he
    obtain ⟨_, _, hf, _⟩ := id he
    exact (edgeW_iff hwf hL hk' (find_range_some hf).1).mp he
  · intro he
    obtain ⟨_, _, hf⟩ := id he
    have hm := (firstDecl_some hf).1
    exact (edgeW_iff hwf hL hk' (by omega)).mpr he

theorem denoteDecls_map_idx {st : EStore} {L : Array IDeclaration} {X : List Declaration}
    (hL : denoteDecls st L.toList = some X) : ∀ (ks : List Nat), (∀ k ∈ ks, k < L.size) →
    denoteDecls st (ks.map (fun k => L[k]!)) = some (ks.map (fun k => X.toArray[k]!))
  | [], _ => by simp [denoteDecls]
  | k :: ks, h => by
    simp only [List.map_cons, denoteDecls]
    rw [decl_getD hL (h k (by simp)), denoteDecls_map_idx hL ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))]

/-- **The hoisted records denote con-leche's hoist.** -/
theorem hoistI_denote {st : EStore} (hwf : StoreWF st) {pinH : Array NIdx} (hp : denoteNL st pinH.toList pinNames)
    {L : Array IDeclaration} {X : List Declaration} (hL : denoteDecls st L.toList = some X) :
    denoteDecls st (hoistI st pinH L) = some (hoistNatOpGround Declaration.usedConsts X.toArray).1.toList := by
  have hl := denoteDecls_len hL
  have hsz : X.toArray.size = L.size := by simp at hl ⊢; omega
  rw [hoistNatOpGround_eq, ← tgtW_eq hwf hp hL, hsz]
  unfold hoistI
  exact denoteDecls_map_idx hL _ (fun k hk => (mem_hoistOrder (fun k t _ h => (tgtW_lt h).1) k).mp hk)

end ConPanqueque.Prelude
