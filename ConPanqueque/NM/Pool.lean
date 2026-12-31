import ConPanqueque.NM.L2.Record
import ConPanqueque.NM.L2.Install

/-!
# NM/Pool: several processes check one stream

Every process walks the whole stream in the same order.  At a position that is not its own it only
stores the constant (`Skp`); its own positions it checks (`Oth2` and the other steps).  Here is why
that is enough: if every position is checked by a process, given that the positions before it are
good, then all are (`own_good`, `all_good`).

`Rch V ds env m`: `m` is a model of `env` that is built along `ds`, one agreeing extension per
declaration.  A position is *good* if every such model extends over its declaration.  The tables of
a process hold at every such model of the prefix (`Tbl`): a step of its own keeps that, and so does a
constant that is only stored, because a larger model agrees with the smaller one on the old names.
-/

namespace NM.L2
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory NM

universe w
variable {V : Type w} [SetTheory V]

/-- The models built along a stream. -/
inductive Rch (V : Type w) [SetTheory V] : List Declaration → (env : Env) → EnvModel V env → Prop
  | nil {m : EnvModel V Env.empty} : LfpCover m [] → Rch V [] Env.empty m
  | snoc {ds : List Declaration} {env env₁ : Env} {m : EnvModel V env} {m' : EnvModel V env₁} {d : Declaration} :
      Rch V ds env m → env₁ = env.pushDelta (declConstants d) (declTables d) → AgreeOn env m.M m'.M → LfpCover m' [] →
      Rch V (ds ++ [d]) env₁ m'

theorem Rch.cover {ds : List Declaration} {env : Env} {m : EnvModel V env} (h : Rch V ds env m) : LfpCover m [] := by
  cases h with
  | nil h => exact h
  | snoc _ _ _ h => exact h

theorem Rch.last {ds : List Declaration} {d : Declaration} {env₁ : Env} {m' : EnvModel V env₁} (h : Rch V (ds ++ [d]) env₁ m') :
    ∃ (env : Env) (m : EnvModel V env), Rch V ds env m ∧ env₁ = env.pushDelta (declConstants d) (declTables d) ∧ AgreeOn env m.M m'.M := by
  generalize e : ds ++ [d] = ds' at h
  cases h with
  | nil _ => simp at e
  | snoc h1 h2 h3 _ =>
    obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
    obtain rfl := List.singleton_inj.mp e2
    exact ⟨_, _, h1, h2, h3⟩

theorem streamEnv_snoc (ds : List Declaration) (d : Declaration) (env : Env) :
    streamEnv (ds ++ [d]) env = (streamEnv ds env).pushDelta (declConstants d) (declTables d) := by
  unfold streamEnv; rw [List.foldl_append]; rfl

theorem Rch.env {ds : List Declaration} {env : Env} {m : EnvModel V env} (h : Rch V ds env m) : env = streamEnv ds := by
  induction h with
  | nil _ => rfl
  | snoc _ h _ _ ih => rw [streamEnv_snoc, ← ih, h]

/-- **What is known of a declaration without a model.** -/
structure SynAt (env : Env) (d : Declaration) (env₁ : Env) : Prop where
  nat : NatFacts env → NatFacts env₁
  fresh : ∀ c ∈ declConstants d, env.find? c.name = none
  nodup : ((declConstants d).map (·.name)).Nodup
  tables : ∀ t ∈ declTables d, ∃ c ∈ declConstants d, c.name = t.structName
  push : env₁ = env.pushDelta (declConstants d) (declTables d)
  rd : BlkReads d env₁

/-- **The guards of a declaration with a value**, at a name without a special meaning: what a process that only stores the constant must know of it. -/
def Grd (env : Env) (d : Declaration) : Prop :=
  ∀ cv value, (d = .thmDecl cv value ∨ (∃ hint, d = .defnDecl cv value hint) ∨ d = .opaqueDecl cv value) → special cv.name = false → cv.name ∉ ConLeche.reduceOpNames → HeaderGuards env cv ∧ ValueGuards env cv value

/-- **A declaration that is good after the ones before it.** -/
structure GoodAt (V : Type w) [SetTheory V] (ds : List Declaration) (d : Declaration) : Prop where
  syn : SynAt (streamEnv ds) d (streamEnv (ds ++ [d]))
  sem : ∀ m : EnvModel V (streamEnv ds), Rch V ds (streamEnv ds) m → ∃ m' : EnvModel V (streamEnv (ds ++ [d])), AgreeOn (streamEnv ds) m.M m'.M ∧ LfpCover m' []
  grd : Grd (streamEnv ds) d

/-- The first `ds` are good, one after the other. -/
def AllG (V : Type w) [SetTheory V] (ds : List Declaration) : Prop :=
  ∀ i d, ds[i]? = some d → GoodAt V (ds.take i) d

/-- What is true of an environment whose stream is good. -/
structure HistG (V : Type w) [SetTheory V] (ds : List Declaration) : Prop where
  ex : ∃ m : EnvModel V (streamEnv ds), Rch V ds (streamEnv ds) m
  nat : NatFacts (streamEnv ds)
  names : ((streamEnv ds).consts.map (·.name)).Nodup

theorem HistG.nil : HistG V [] :=
  ⟨⟨EnvModel.base, .nil (lfpCover_empty EnvModel.base_lfpBlocks)⟩, (FoldInv.empty (V := V)).nat, List.nodup_nil⟩

theorem HistG.snoc {ds : List Declaration} {d : Declaration} (h : HistG V ds) (hg : GoodAt V ds d) : HistG V (ds ++ [d]) := by
  obtain ⟨m, hm⟩ := h.ex
  obtain ⟨m', a1, a2⟩ := hg.sem m hm
  refine ⟨⟨m', .snoc hm (streamEnv_snoc ..) a1 a2⟩, hg.syn.nat h.nat, ?_⟩
  rw [streamEnv_snoc]
  show (((declConstants d).reverse ++ (streamEnv ds).consts).map (·.name)).Nodup
  rw [List.map_append, List.nodup_append, List.map_reverse]
  refine ⟨(List.reverse_perm _).nodup_iff.mpr hg.syn.nodup, h.names, fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  exact ConLeche.Cached.not_mem_names_of_find_none (hg.syn.fresh c hc) hb

theorem AllG.take {ds : List Declaration} (h : AllG V ds) (n : Nat) : AllG V (ds.take n) := fun i d e => by
  rw [List.getElem?_take] at e
  split at e
  · have := h i d e
    rwa [List.take_take, Nat.min_eq_left (by omega)]
  · exact nomatch e

theorem AllG.append {ds ds' : List Declaration} (h : AllG V (ds ++ ds')) : AllG V ds := by
  have := h.take ds.length; rwa [List.take_left'  rfl] at this

theorem AllG.last {ds : List Declaration} {d : Declaration} (h : AllG V (ds ++ [d])) : GoodAt V ds d := by
  have := h ds.length d (by simp); rwa [List.take_left' rfl] at this

theorem AllG.snoc {ds : List Declaration} {d : Declaration} (h : AllG V ds) (hd : GoodAt V ds d) : AllG V (ds ++ [d]) := fun i x e => by
  rcases Nat.lt_trichotomy i ds.length with c | c | c
  · rw [List.getElem?_append_left c] at e
    rw [List.take_append_of_le_length (by omega)]; exact h i x e
  · subst c
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at e
    obtain rfl := Option.some.inj e
    rwa [List.take_left' rfl]
  · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at e; exact nomatch e

theorem AllG.hist : ∀ {ds : List Declaration}, AllG V ds → HistG V ds := by
  have key : ∀ (r : List Declaration), AllG V r.reverse → HistG V r.reverse := by
    intro r
    induction r with
    | nil => exact fun _ => HistG.nil
    | cons d r ih =>
      intro h
      rw [List.reverse_cons] at h ⊢
      exact (ih h.append).snoc h.last
  intro ds h
  have := key ds.reverse (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at this

/-- **A good stream has a model, and no constant of it has type `False`.** -/
theorem all_good {ds : List Declaration} (h : AllG V ds) :
    Nonempty (EnvModel V (streamEnv ds)) ∧ ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨⟨m, hm⟩, h2, h3⟩ := h.hist
  have hinv : FoldInv V (streamEnv ds) := ⟨⟨m, hm.cover⟩, h2, h3⟩
  exact ⟨hinv.nonempty, hinv.no_False⟩

/-! ## The tables of a process -/

section
variable (C : Core V)

/-- The tables hold at every model that is built along the prefix. -/
def Tbl (ds : List Declaration) (env : Env) (st : C.St) : Prop :=
  ∀ m : EnvModel V env, Rch V ds env m → C.Inv env m.M st

variable {C} {pins : List NatOpPinSet} {ds : List Declaration} {d : Declaration} {env env₁ : Env} {st st₁ : C.St}

/-- A constant that is only stored keeps the tables. -/
theorem Tbl.push (h : Tbl C ds env st) (he : env = streamEnv ds) (hs : SynAt env d env₁) : Tbl C (ds ++ [d]) env₁ st := fun m' hm' => by
  obtain ⟨env', m, h1, h2, h3⟩ := hm'.last
  obtain rfl : env' = env := h1.env.trans he.symm
  have := C.mono hs.fresh hs.tables (C.stable h3 (h m h1))
  rwa [← hs.push] at this

/-- The tables after a step hold wherever those before it do. -/
theorem CStep.keep (h : CStep C pins env st d env₁ st₁) (m : EnvModel V env) (hI : C.Inv env m.M st) : C.Inv env m.M st₁ := by
  have ag := m.normalize_agree
  have hoff := m.normalize_offBase
  have hI := C.stable ag hI
  refine C.stable (fun n hn => (ag n hn).symm) ?_
  cases h with
  | old _ => exact hI
  | facts _ => exact hI
  | thm hr => exact (C.sound m.normalize hoff hI hr).2.2.2.2
  | defn hr => exact (C.sound m.normalize hoff hI hr).2.2.2.2
  | opq hr _ => exact (C.sound m.normalize hoff hI hr).2.2.2.2
  | axm hr _ _ => exact (C.soundTy m.normalize hoff hI hr).2
  | skip hr _ => exact (C.soundTy m.normalize hoff hI hr).2
  | sem hq _ => exact (hq m.normalize hoff hI).2

theorem DeclFacts.new (hd : DeclFacts env d env₁) : ∀ n ci, env₁.find? n = some ci → env.find? n = none → ci ∈ declConstants d := by
  intro n ci hf hn
  rw [hd.push] at hf
  have hm := ConLeche.Env.find?_mem hf
  simp only [ConLeche.Env.pushDelta, List.mem_append, List.mem_reverse] at hm
  rcases hm with hm | hm
  · exact hm
  · have : (env.find? ci.name).isSome = true := by
      unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, hm, by simp⟩
    rw [ConLeche.Env.find?_name hf, hn] at this; exact nomatch this

theorem DeclFacts.syn (hd : DeclFacts env d env₁) (m : EnvModel V env) (hcov : LfpCover m []) : SynAt env d env₁ :=
  ⟨fun hN => (declStepS indTier m hcov hN hd.run hd.fresh (DeclFacts.new hd) hd.push).2, hd.fresh, hd.nodup, hd.tables, hd.push, hd.rd⟩

theorem SynAt.one {c : ConstantInfo} (e1 : declConstants d = [c]) (e2 : declTables d = []) (hf : env.find? c.name = none) (hr : reservedBasisNames.contains c.name = false) (hb : ∀ block nP, d ≠ .indDecl block nP) :
    SynAt env d (env.consC c) := by
  refine ⟨fun hN => (PlainStep.cons (c := c) hr).nat hN, fun x hx => ?_, by rw [e1]; exact List.pairwise_singleton _ _, fun t ht => ?_, by rw [e1, e2]; rfl, fun b n e => absurd e (hb b n)⟩
  · rw [e1] at hx; rw [List.mem_singleton.mp hx]; exact hf
  · rw [e2] at ht; exact nomatch ht

/-- What a step is without a model. -/
theorem CStep.syn (h : CStep C pins env st d env₁ st₁) (m : EnvModel V env) (hcov : LfpCover m []) (hI : C.Inv env m.M st) : SynAt env d env₁ := by
  have hoff := m.normalize_offBase
  have hI := C.stable m.normalize_agree hI
  have push := h.pushes
  cases h with
  | old hd => exact DeclFacts.syn (.ofCheck hd) m hcov
  | facts hd => exact DeclFacts.syn hd m hcov
  | thm hr => obtain ⟨g, -⟩ := C.sound m.normalize hoff hI hr; exact .one (c := thmC _) rfl rfl g.fresh g.unreserved fun _ _ h => nomatch h
  | defn hr => obtain ⟨g, -⟩ := C.sound m.normalize hoff hI hr; exact .one (c := defnC _ _ _) rfl rfl g.fresh g.unreserved fun _ _ h => nomatch h
  | opq hr _ => obtain ⟨g, -⟩ := C.sound m.normalize hoff hI hr; exact .one (c := .axiomInfo _) rfl rfl g.fresh g.unreserved fun _ _ h => nomatch h
  | axm hr g hok =>
    rename_i cv
    have e1 : declConstants (.axiomDecl cv) = [.axiomInfo cv] := by
      have h := hok.name
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      show (if cv.name = ConLeche.quotSoundName then _
        else if cv.name = ConLeche.sorryAxName then [] else [ConstantInfo.axiomInfo cv]) = _
      rcases h with h | h | h | h | h <;>
        rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide)]
    exact .one (c := .axiomInfo _) e1 rfl g.fresh g.unreserved fun _ _ h => nomatch h
  | skip hr hn =>
    rename_i cv
    have e1 : declConstants (.axiomDecl cv) = [] := by
      show (if cv.name = ConLeche.quotSoundName then _ else if cv.name = ConLeche.sorryAxName then [] else _) = _
      rw [ite_eq_right (by rw [hn]; decide), ite_eq_left hn]
    refine ⟨fun hN => hN, fun c hc => ?_, by rw [e1]; exact List.nodup_nil, fun _ ht => (nomatch ht), push, fun _ _ h => nomatch h⟩
    rw [e1] at hc; exact nomatch hc
  | sem _ hs => exact ⟨hs.nat, hs.fresh, hs.nodup, hs.tables, hs.push, hs.rd⟩

/-- A model at which the tables hold extends over the step. -/
theorem CStep.ext (h : CStep C pins env st d env₁ st₁) (m : EnvModel V env) (hcov : LfpCover m []) (hN : NatFacts env) (hI : C.Inv env m.M st) :
    ∃ m' : EnvModel V env₁, AgreeOn env m.M m'.M ∧ LfpCover m' [] := by
  have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
  have ag := m.normalize_agree
  have hoff := m.normalize_offBase
  have hI := C.stable ag hI
  have back : ∀ {env₂ : Env}, StepS V env m.normalize.M env₂ → ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] :=
    fun ⟨m', a1, a2, _⟩ => ⟨m', fun n hn => (ag n hn).trans (a1 n hn), a2⟩
  have facts : ∀ {env₂ : Env}, DeclFacts env d env₂ → ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] := fun {env₂} hd => by
    obtain ⟨⟨m', a1, a2, -⟩, -⟩ := declStepS indTier m hcov hN hd.run hd.fresh (DeclFacts.new hd) hd.push
    exact ⟨m', a1, a2⟩
  cases h with
  | old hd => exact facts (.ofCheck hd)
  | facts hd => exact facts hd
  | thm hr =>
    obtain ⟨g, -, rows, prop, -⟩ := C.sound m.normalize hoff hI hr
    exact back (thmStepSem m.normalize hcov₀ g rows (prop rfl))
  | defn hr =>
    rename_i cv value hint
    obtain ⟨g, gv, rows, -, -⟩ := C.sound m.normalize hoff hI hr
    exact back (defnStepSem m.normalize hcov₀ hint g gv rows)
  | opq hr hnr =>
    obtain ⟨g, gv, rows, -, -⟩ := C.sound m.normalize hoff hI hr
    exact back (opaqueStepSem m.normalize hcov₀ g gv rows hnr)
  | axm hr g hok =>
    obtain ⟨rows, -⟩ := C.soundTy m.normalize hoff hI hr
    exact back (axiomStepSem m.normalize hcov₀ g rows hok)
  | skip hr _ => exact ⟨m, fun _ _ => rfl, hcov⟩
  | sem hq hs =>
    obtain ⟨hP, -⟩ := hq m.normalize hoff hI
    exact back (hs.step m.normalize hoff hcov₀ hN hP)

/-- **A step of the machine** after a good stream is good, and the tables after it hold at the models of the longer stream. -/
theorem CStep.good (h : CStep C pins env st d env₁ st₁) (he : env = streamEnv ds) (hT : Tbl C ds env st) (hH : HistG V ds) (hG : Grd env d) :
    GoodAt V ds d ∧ Tbl C (ds ++ [d]) env₁ st₁ := by
  subst he
  have hp : env₁ = streamEnv (ds ++ [d]) := by rw [CStep.pushes C h, streamEnv_snoc]
  obtain ⟨m, hm⟩ := hH.ex
  have syn := CStep.syn h m hm.cover (hT m hm)
  refine ⟨⟨hp ▸ syn, fun m hm => ?_, hG⟩, Tbl.push (st := st₁) (fun m hm => CStep.keep h m (hT m hm)) rfl syn⟩
  have := CStep.ext h m hm.cover hH.nat (hT m hm)
  rw [hp] at this; exact this
end

/-! ## Runs in which some constants are only stored -/

/-- **One record of a run**, with the state after it and its segments (the cases of `Run2`). -/
inductive Step2 (R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop)
    (Q : Env → State → Declaration → Env → State → List (List Snap) → Prop)
    (T : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet) :
    Env → State → Declaration → Env → State → List (List Snap) → Prop
  | old {env env₁ : Env} {s : State} {d : Declaration} :
      checkDecl .verified (pureOps .verified) pins env d = .ok env₁ → Grd env d → Step2 R Q T pins env s d env₁ s []
  | thm {env : Env} {s s₀ s₁ : State} {cv : ConstantVal} {value : Expr} {seg : List Snap} :
      Bnd s s₀ → R env s₀ s₁ cv value true seg → Step2 R Q T pins env s (.thmDecl cv value) (env.consC (thmC cv)) s₁ [seg]
  | defn {env : Env} {s s₀ s₁ : State} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {seg : List Snap} :
      Bnd s s₀ → R env s₀ s₁ cv value false seg → Step2 R Q T pins env s (.defnDecl cv value hint) (env.consC (defnC cv value hint)) s₁ [seg]
  | facts {env env₁ : Env} {s : State} {d : Declaration}  : DeclFacts env d env₁ → Grd env d → Step2 R Q T pins env s d env₁ s []
  | opq {env : Env} {s s₀ s₁ : State} {cv : ConstantVal} {value : Expr} {seg : List Snap} :
      Bnd s s₀ → R env s₀ s₁ cv value false seg → cv.name ∉ ConLeche.reduceOpNames → Step2 R Q T pins env s (.opaqueDecl cv value) (env.consC (.axiomInfo cv)) s₁ [seg]
  | axm {env : Env} {s s₀ s₁ : State} {cv : ConstantVal} {seg : List Snap} :
      Bnd s s₀ → T env s₀ s₁ cv.type seg → HeaderGuards env cv → AxOk env cv → Step2 R Q T pins env s (.axiomDecl cv) (env.consC (.axiomInfo cv)) s₁ [seg]
  | skip {env : Env} {s s₀ s₁ : State} {cv : ConstantVal} {seg : List Snap} :
      Bnd s s₀ → T env s₀ s₁ cv.type seg → cv.name = ConLeche.sorryAxName → Step2 R Q T pins env s (.axiomDecl cv) env s₁ [seg]
  | oth {env env₁ : Env} {s s₁ : State} {d : Declaration} {L : List (List Snap)} : Q env s d env₁ s₁ L → Grd env d → Step2 R Q T pins env s d env₁ s₁ L

/-- A record of a run of one of several processes: checked, or only stored.  What the machine asks while it stores a constant is sound, and nothing is concluded from it. -/
def StepK (V : Type w) [SetTheory V] (R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop)
    (Q : Env → State → Declaration → Env → State → List (List Snap) → Prop)
    (T : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet)
    (env : Env) (s : State) (d : Declaration) (env₁ : Env) (s₁ : State) (L : List (List Snap)) : Prop :=
  Step2 R Q T pins env s d env₁ s₁ L ∨ ((∃ P, QP2 V env s s₁ L P) ∧ SynAt env d env₁)

/-- Records one after the other. -/
inductive Chn (K : Env → State → Declaration → Env → State → List (List Snap) → Prop) (env : Env) (s : State) :
    List Declaration → Env → State → List (List Snap) → Prop
  | nil : Chn K env s [] env s []
  | snoc {ds : List Declaration} {d : Declaration} {env₁ env₂ : Env} {s₁ s₂ : State} {L L' : List (List Snap)} :
      Chn K env s ds env₁ s₁ L → K env₁ s₁ d env₂ s₂ L' → Chn K env s (ds ++ [d]) env₂ s₂ (L ++ L')

/-- What the record relations must give (`run2_crun`). -/
structure RelsOk (V : Type w) [SetTheory V] (R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop)
    (Q : Env → State → Declaration → Env → State → List (List Snap) → Prop)
    (T : Env → State → State → Expr → List Snap → Prop) : Prop where
  hR : ∀ env s s' cv value isThm seg, R env s s' cv value isThm seg → ∀ t, Inv s →
      TRelN env s t → ∀ tr, AgreeSeg tr t.clk seg → HeaderGuards env cv ∧
        ∃ t₁ j n st', t₁.Sub t ∧ t₁.clk = t.clk ∧
          checkRecordS (Policy.trace tr) env j n t₁ cv value isThm = some st' ∧
          st'.clk = t.clk + seg.length ∧ Inv s' ∧ TRelN env s' st'
  hQ : ∀ env s d env₁ s₁ L, Q env s d env₁ s₁ L → Oth2 V env s d env₁ s₁ L
  hTy : ∀ env s s' ty seg, T env s s' ty seg → ∀ t, Inv s → TRelN env s t → ∀ tr,
      AgreeSeg tr t.clk seg →
        ∃ t₁ j n st', t₁.Sub t ∧ t₁.clk = t.clk ∧
          checkTypeS (Policy.trace tr) env j n t₁ ty = some st' ∧
          st'.clk = t.clk + seg.length ∧ Inv s' ∧ TRelN env s' st'

section
variable {R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Q : Env → State → Declaration → Env → State → List (List Snap) → Prop}
  {T : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet} {env env₁ env₂ : Env} {s s₁ s₂ : State} {d : Declaration} {ds : List Declaration} {L L' : List (List Snap)}

theorem St.Sub.trans' {a b c : St} (h1 : a.Sub b) (h2 : b.Sub c) : a.Sub c :=
  ⟨fun p h => h2.wcc p (h1.wcc p h), fun p h => h2.w p (h1.w p h),
    fun p h => h2.red p (h1.red p h), fun p h => h2.tyio p (h1.tyio p h),
    fun p h => h2.tyf p (h1.tyf p h), fun p h => h2.pos p (h1.pos p h),
    fun p h => h2.prf p (h1.prf p h), fun p h => h2.chk p (h1.chk p h),
    fun p h => h2.org p (h1.org p h), fun p h => h2.guard p (h1.guard p h)⟩

/-- **A record is a step of L1's machine** that leaves related tables. -/
theorem Step2.cstep (hK : RelsOk V R Q T) (h : Step2 R Q T pins env s d env₁ s₁ L) (tr : Nat → Option Snap) (st : St) (hag : AgreeSeg tr st.clk L.flatten)
    (hC : Carry env s st) : ∃ st₁, CStep (nmCoreS V (Policy.trace tr)) pins env st d env₁ st₁ ∧ st₁.clk = st.clk + L.flatten.length ∧ Carry env₁ s₁ st₁ := by
  have one : ∀ {seg : List Snap}, [seg].flatten = seg := by simp
  have ext : ∀ {c : ConstantInfo}, env.find? c.name = none → EnvLe env (env.consC c) := fun {c} hf =>
    EnvLe.push (L := [c]) (Q := []) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hf)
  cases h with
  | old hd _ =>
    have hp := ConLeche.Cached.checkDecl_pushes hd
    exact ⟨st, .old hd, rfl, hC.envLe (hp ▸ EnvLe.push (ConLeche.Cached.checkDecl_fresh hd).2)⟩
  | facts hd _ => exact ⟨st, .facts hd, rfl, hC.envLe (hd.push ▸ EnvLe.push hd.fresh)⟩
  | thm hb hr =>
    rw [one] at hag ⊢
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ := hK.hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag)
    exact ⟨st1, .thm ⟨j, n, t₁, St.Sub.trans' hsub1 hsub, h1⟩, by rw [hclk1, hclk0], Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ (ext (c := thmC _) g.fresh)⟩
  | defn hb hr =>
    rename_i cv value hint seg
    rw [one] at hag ⊢
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ := hK.hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag)
    exact ⟨st1, .defn ⟨j, n, t₁, St.Sub.trans' hsub1 hsub, h1⟩, by rw [hclk1, hclk0], Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ (ext (c := defnC cv value hint) g.fresh)⟩
  | opq hb hr hnr =>
    rw [one] at hag ⊢
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ := hK.hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag)
    exact ⟨st1, .opq ⟨j, n, t₁, St.Sub.trans' hsub1 hsub, h1⟩ hnr, by rw [hclk1, hclk0], Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ (ext (c := .axiomInfo _) g.fresh)⟩
  | axm hb hr g hok =>
    rw [one] at hag ⊢
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ := hK.hTy _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag)
    exact ⟨st1, .axm ⟨j, n, t₁, St.Sub.trans' hsub1 hsub, h1⟩ g hok, by rw [hclk1, hclk0], Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ (ext (c := .axiomInfo _) g.fresh)⟩
  | skip hb hr hn =>
    rw [one] at hag ⊢
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ := hK.hTy _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag)
    exact ⟨st1, .skip ⟨j, n, t₁, St.Sub.trans' hsub1 hsub, h1⟩ hn, by rw [hclk1, hclk0], ⟨hI1, env, EnvLe.refl _, hT1⟩⟩
  | oth hq _ =>
    obtain ⟨P, hq, hs⟩ := hK.hQ _ _ _ _ _ _ hq
    obtain ⟨st1, h1, hclk1, hC1⟩ := hq tr st hag hC
    exact ⟨st1, .sem h1 hs, hclk1, hC1.envLe (hs.push ▸ EnvLe.push hs.fresh)⟩

theorem Grd.of {cv : ConstantVal} {value : Expr} (h : HeaderGuards env cv ∧ ValueGuards env cv value) (hd : d = .thmDecl cv value ∨ (∃ hint, d = .defnDecl cv value hint) ∨ d = .opaqueDecl cv value) : Grd env d := by
  intro cv' value' e _ _
  rcases hd with rfl | ⟨_, rfl⟩ | rfl <;> rcases e with e | ⟨_, e⟩ | e <;> cases e <;> exact h

/-- **A step of the owner shows the guards.** -/
theorem Step2.grd (hK : RelsOk V R Q T) (h : Step2 R Q T pins env s d env₁ s₁ L) (tr : Nat → Option Snap) (st : St) (hag : AgreeSeg tr st.clk L.flatten)
    (hC : Carry env s st) (m : EnvModel V env) (hI : (nmCoreS V (Policy.trace tr)).Inv env m.M st) : Grd env d := by
  have one : ∀ {seg : List Snap}, [seg].flatten = seg := by simp
  have key : ∀ {s₀ s₁ : State} {cv : ConstantVal} {value : Expr} {b : Bool} {seg : List Snap}, Bnd s s₀ → R env s₀ s₁ cv value b seg → AgreeSeg tr st.clk seg → HeaderGuards env cv ∧ ValueGuards env cv value := fun hb hr hag => by
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, -⟩ := hK.hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag)
    obtain ⟨-, gv, -⟩ := (nmCoreS V (Policy.trace tr)).sound m.normalize m.normalize_offBase ((nmCoreS V _).stable m.normalize_agree hI) ⟨j, n, t₁, St.Sub.trans' hsub1 hsub, h1⟩
    exact ⟨g, gv⟩
  cases h with
  | old _ hg => exact hg
  | facts _ hg => exact hg
  | oth _ hg => exact hg
  | thm hb hr => exact .of (key hb hr (by rw [one] at hag; exact hag)) (.inl rfl)
  | defn hb hr => exact .of (key hb hr (by rw [one] at hag; exact hag)) (.inr (.inl ⟨_, rfl⟩))
  | opq hb hr _ => exact .of (key hb hr (by rw [one] at hag; exact hag)) (.inr (.inr rfl))
  | axm _ _ _ _ => intro _ _ e; rcases e with e | ⟨_, e⟩ | e <;> exact nomatch e
  | skip _ _ _ => intro _ _ e; rcases e with e | ⟨_, e⟩ | e <;> exact nomatch e

/-- **The tables after a run in which some constants are only stored**, if every declaration of it is good. -/
theorem Chn.tbl (hK : RelsOk V R Q T) (h0 : Inv s) (hc0 : s.c = {}) (h : Chn (StepK V R Q T pins) Env.empty s ds env₁ s₁ L) (hall : AllG V ds) (tr : Nat → Option Snap)
    (hag : AgreeSeg tr 0 L.flatten) : ∃ t, Carry env₁ s₁ t ∧ t.clk = L.flatten.length ∧ Tbl (nmCoreS V (Policy.trace tr)) ds env₁ t ∧ env₁ = streamEnv ds := by
  induction h with
  | nil => exact ⟨{}, ⟨h0, Env.empty, EnvLe.refl _, TRelN.fresh hc0 0⟩, rfl, fun m _ => (nmCoreS V (Policy.trace tr)).init_inv m.M, rfl⟩
  | @snoc ds d env₁ env₂ s₁ s₂ L L' h hk ih =>
    rw [List.flatten_append] at hag
    obtain ⟨t, a1, a2, a3, a4⟩ := ih hall.append hag.left
    have hg := hall.last
    rcases hk with hk | ⟨⟨P, hq⟩, hs⟩
    · obtain ⟨t', b1, b2, b3⟩ := hk.cstep hK tr t (by have := hag.right; rwa [Nat.zero_add, ← a2] at this) a1
      exact ⟨t', b3, by rw [b2, a2, List.flatten_append, List.length_append], (CStep.good b1 a4 a3 hall.append.hist (a4 ▸ hg.grd)).2, by rw [b1.pushes, a4, streamEnv_snoc]⟩
    · obtain ⟨t', b1, b2, b3⟩ := hq tr t (by have := hag.right; rwa [Nat.zero_add, ← a2] at this) a1
      have a3' : Tbl (nmCoreS V (Policy.trace tr)) ds env₁ t' := fun m hm =>
        (nmCoreS V _).stable (fun n hn => (m.normalize_agree n hn).symm) (b1 m.normalize m.normalize_offBase ((nmCoreS V _).stable m.normalize_agree (a3 m hm))).2
      exact ⟨t', b3.envLe (hs.push ▸ EnvLe.push hs.fresh), by rw [b2, a2, List.flatten_append, List.length_append], a3'.push a4 hs, by rw [hs.push, a4, streamEnv_snoc]⟩

/-- **The owner's lemma**: a declaration that is checked after a good stream is good. -/
theorem own_good (hK : RelsOk V R Q T) (h0 : Inv s) (hc0 : s.c = {}) (h : Chn (StepK V R Q T pins) Env.empty s ds env₁ s₁ L) (hall : AllG V ds)
    (hs : Step2 R Q T pins env₁ s₁ d env₂ s₂ L') : GoodAt V ds d := by
  have ag : AgreeSeg (fun i => (L.flatten ++ L'.flatten)[i]?) 0 (L.flatten ++ L'.flatten) := fun i x hx => by rw [Nat.zero_add]; exact hx
  obtain ⟨t, a1, a2, a3, a4⟩ := h.tbl hK h0 hc0 hall _ ag.left
  have ag' := ag.right
  rw [Nat.zero_add, ← a2] at ag'
  obtain ⟨t', b1, -, -⟩ := hs.cstep hK _ t ag' a1
  have hH := hall.hist
  have hG : Grd env₁ d := by
    subst a4
    obtain ⟨m, hm⟩ := hH.ex
    exact hs.grd hK _ t ag' a1 m (a3 m hm)
  exact (CStep.good b1 a4 a3 hH hG).1

/-- **What the machine's queries establish after such a run is true at a model.** -/
theorem Chn.model (hK : RelsOk V R Q T) (h0 : Inv s) (hc0 : s.c = {}) (h : Chn (StepK V R Q T pins) Env.empty s ds env₁ s₁ L) (hall : AllG V ds)
    {g' : State} {sg : List (List Snap)} {P : EnvModel V env₁ → Prop} (hq : QP2 V env₁ s₁ g' sg P) :
    ∃ m : EnvModel V env₁, OffBase env₁ m.M ∧ LfpCover m [] ∧ NatFacts env₁ ∧ P m := by
  have ag : AgreeSeg (fun i => (L.flatten ++ sg.flatten)[i]?) 0 (L.flatten ++ sg.flatten) := fun i x hx => by rw [Nat.zero_add]; exact hx
  obtain ⟨t, a1, a2, a3, a4⟩ := h.tbl hK h0 hc0 hall _ ag.left
  obtain ⟨t', b1, -, -⟩ := hq _ t (by have := ag.right; rwa [Nat.zero_add, ← a2] at this) a1
  subst a4
  obtain ⟨⟨m, hm⟩, hN, -⟩ := hall.hist
  exact ⟨m.normalize, m.normalize_offBase, hm.cover.ofLfpBlocks m.normalize_lfpBlocks, hN,
    (b1 m.normalize m.normalize_offBase ((nmCoreS V _).stable m.normalize_agree (a3 m hm))).1⟩

/-- **The step that was only stored** is the one its owner checked. -/
theorem Chn.stored (h : Chn (StepK V R Q T pins) Env.empty s ds env₁ s₁ L) (he : env₁ = streamEnv ds) (hg : GoodAt V ds d) : SynAt env₁ d (env₁.pushDelta (declConstants d) (declTables d)) := by
  subst he; have := hg.syn; rwa [streamEnv_snoc] at this

/-- The environment after a good declaration is well-formed: it has a model. -/
theorem GoodAt.wf (hg : GoodAt V ds d) (hall : AllG V ds) : EnvWF ((streamEnv ds).pushDelta (declConstants d) (declTables d)) := by
  obtain ⟨m, -⟩ := (hall.snoc hg).hist.ex
  rw [← streamEnv_snoc]; exact m.wf
end
end NM.L2
#print axioms NM.L2.all_good
#print axioms NM.L2.CStep.good
#print axioms NM.L2.own_good
#print axioms NM.L2.Chn.model
