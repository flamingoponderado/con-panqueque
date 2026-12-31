import ConPanqueque.Lift.Trial.EndThm
import Flapjack.Pancake.Semantics.PanSem.Semantics

/-!
# Trial: the program in Pancake's own semantics

**`main_decls`**: the behaviour `semanticsDecls` gives to the program (its text, as declarations, from an empty state whose memory holds the two texts) is not a failure, and whatever it does (it ends, or it runs for ever), a verdict
"accepted" is among its events only for a sound input.  **`pool_decls`**: the same for a pool of processes that shares the records.  This is the form in which the compiler's theorem asks for a source program.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift.Memo

variable {σ : Type}

/-! ## A program as declarations -/

/-- The declarations of a program: its exceptions, then its functions; `inl` says which are marked `inline`. -/
def declsOf (P : Prog) (exns : List MlS) (inl : MlS → Bool) : List (DeclHOL 64) :=
  exns.map (.exnDecl · .one) ++ P.map fun e => .function ⟨e.1, inl e.1, false, e.2.1.map (·, .one), e.2.2, .one⟩

theorem stc_exns (c : StructContextExact) (r : List (DeclHOL 64)) : ∀ l : List MlS, decsStcnamesHOLExact c (l.map (DeclHOL.exnDecl (width := 64) · .one) ++ r) = decsStcnamesHOLExact c r
  | [] => rfl
  | _ :: l => stc_exns c r l

theorem stc_funs (c : StructContextExact) (g : MlS × List MlS × ProgHOL 64 → FunDeclHOL 64) : ∀ P : Prog, decsStcnamesHOLExact c (P.map fun e => DeclHOL.function (g e)) = some c
  | [] => rfl
  | _ :: l => stc_funs c g l

theorem stc_decls (P : Prog) (exns : List MlS) (inl : MlS → Bool) : decsStcnamesHOLExact [] (declsOf P exns inl) = some [] := (stc_exns _ _ _).trans (stc_funs _ _ _)

/-- The functions go into the code map; the first of a name stays if no name comes twice. -/
theorem eval_funs (inl : MlS → Bool) : ∀ (P : Prog) (s : PState σ) [DecidablePred s.memaddrs], (P.map Prod.fst).Nodup →
    ∃ c, evaluateDeclsHOLFinite s (P.map fun e => DeclHOL.function ⟨e.1, inl e.1, false, e.2.1.map (·, ShapeHOL.one), e.2.2, .one⟩) = some { s with code := c } ∧
      ∀ f, c.lookup f = ((P.lookup f).map fun pb => (pb.1.map (·, ShapeHOL.one), pb.2, ShapeHOL.one)).or (s.code.lookup f)
  | [], s, _, _ => ⟨s.code, rfl, fun f => by simp⟩
  | e :: P, s, hd, hn => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have hw : ((e.2.1.map (·, ShapeHOL.one)).all (fun q => isWfShapeExactHOL s.structs q.2) && isWfShapeExactHOL s.structs ShapeHOL.one) = true := by
      simp [List.all_map, isWfShapeExactHOL]
    obtain ⟨c, h1, h2⟩ := @eval_funs inl P { s with code := s.code.update (e.1, (e.2.1.map (·, ShapeHOL.one), e.2.2, ShapeHOL.one)) } hd n2
    refine ⟨c, ?_, fun f => (h2 f).trans ?_⟩
    · rw [List.map_cons, evaluateDeclsHOLFinite, ite_eq_left hw]; exact h1
    · obtain ⟨g, y⟩ := e
      rw [List.lookup_cons]
      by_cases q : f = g
      · subst q
        have : P.lookup f = none := List.lookup_eq_none_iff.2 fun p hp => by
          simp only [beq_eq_false_iff_ne, ne_eq, bne_iff_ne]
          exact fun e => n1 (by show f ∈ _; rw [show f = p.1 from e]; exact List.mem_map_of_mem hp)
        simp [this, FUPDATE]
      · rw [show (f == g) = false from beq_eq_false_iff_ne.2 q]
        simp [FUPDATE, show ¬ g = f from fun e => q e.symm]

/-- The state a program's declarations give. -/
theorem eval_decls (P : Prog) {exn : MlS} (inl : MlS → Bool) (s : PState σ) [DecidablePred s.memaddrs] (hn : (P.map Prod.fst).Nodup) (h0 : s.code.lookup = fun _ => none) (h1 : s.eshapes.lookup exn = none) :
    ∃ c es, evaluateDeclsHOLFinite s (declsOf P [exn] inl) = some { s with code := c, eshapes := es } ∧ es = s.eshapes.update (exn, .one) ∧ es.lookup exn = some .one ∧ ∀ f, c.lookup f = (P.lookup f).map fun pb => (pb.1.map (·, ShapeHOL.one), pb.2, ShapeHOL.one) := by
  rename_i hd
  obtain ⟨c, e1, e2⟩ := @eval_funs σ inl P { s with eshapes := s.eshapes.update (exn, .one) } hd hn
  refine ⟨c, _, ?_, rfl, ?_, fun f => (e2 f).trans (by rw [show ({ s with eshapes := s.eshapes.update (exn, .one) } : PState σ).code.lookup f = none from congrFun h0 f, Option.or_none])⟩
  · have hw : ((s.eshapes.lookup exn).isNone && isWfShapeExactHOL s.structs ShapeHOL.one) = true := by simp [h1, isWfShapeExactHOL]
    rw [declsOf, List.map_cons, List.map_nil, List.singleton_append, evaluateDeclsHOLFinite, ite_eq_left hw]
    exact e1
  · simp [FUPDATE]

/-! ## Behaviours -/

/-- Every event of a behaviour is of the kind `G`, and it is not a failure. -/
def BehAll (G : HolIoEvent → Prop) : HolBehaviour → Prop
  | .diverge ll => ∀ n ev, HolLList.lnth n ll = some ev → G ev
  | .terminate _ l => ∀ ev ∈ l, G ev
  | .fail => False

theorem lunfold_mem {α β : Type} (f : β → Option (β × α)) (b : β) : ∀ (n : Nat) (p : β × α), HolLList.lunfoldStep f b n = some p → ∃ c, f c = some p
  | 0, p, h => ⟨b, h⟩
  | n + 1, p, h => by
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨_, h⟩

theorem lub_mem {α : Type} {ls : HolLList α → Prop} {n : Nat} {x : α} (h : HolLList.lnth n (HolLList.buildLprefixLub ls) = some x) : ∃ l m, ls l ∧ HolLList.lnth m l = some x := by
  rw [HolLList.lnth_eq_rep] at h
  obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.1 (show (HolLList.lunfoldStep (HolLList.buildLprefixLubF ls) 0 n).map Prod.snd = some x from h)
  obtain ⟨c, h3⟩ := lunfold_mem _ _ _ _ h1
  obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.1 (show (HolLList.lprefixChainNth c ls).map (fun x => (c + 1, x)) = some p from h3)
  obtain rfl : y = x := h2
  have := holOptionSome_some h4
  obtain ⟨l, l1, l2⟩ := this
  exact ⟨l, c, l1, l2⟩

theorem fromList_mem {α : Type} : ∀ {l : List α} {n : Nat} {x : α}, HolLList.lnth n (HolLList.fromList l) = some x → x ∈ l
  | [], n, x, h => by rw [HolLList.lnth_eq_rep] at h; exact nomatch h
  | a :: l, 0, x, h => by rw [HolLList.lnth_eq_rep] at h; obtain rfl := Option.some.inj h; exact List.mem_cons_self
  | a :: l, n + 1, x, h => by
    rw [HolLList.lnth_eq_rep] at h
    exact List.mem_cons_of_mem _ (fromList_mem (n := n) (by rw [HolLList.lnth_eq_rep]; exact h))

/-- A program's behaviour, from what every run of the call of its start function does. -/
theorem semantics_all {G : HolIoEvent → Prop} {s : PState σ} {f : MlS}
    (h : ∀ k, ((evaluateHOLFiniteState { s with clock := k } (.call none f [])).1 = some .timeOut ∨ (∃ e, (evaluateHOLFiniteState { s with clock := k } (.call none f [])).1 = some (.finalFfi e)) ∨
      ∃ v, (evaluateHOLFiniteState { s with clock := k } (.call none f [])).1 = some (.returned v)) ∧ ∀ ev ∈ (evaluateHOLFiniteState { s with clock := k } (.call none f [])).2.ffi.ioEvents, G ev) :
    BehAll G (semantics s f) := by
  unfold semantics
  dsimp only
  rw [ite_eq_right (fun ⟨k, hk⟩ => by rcases (h k).1 with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hk <;> exact hk)]
  split
  · rename_i res e
    obtain ⟨k, t, r, out, e1, -, rfl⟩ := holOptionSome_some e
    have := (h k).2
    rw [e1] at this
    exact this
  · intro n ev e
    obtain ⟨l, m, ⟨k, rfl⟩, h2⟩ := lub_mem e
    exact (h k).2 ev (fromList_mem h2)

namespace Front
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Txt
open ConLeche ConLeche.SetModel SetTheory

universe w
variable (V : Type w) [SetTheory V]

/-- The functions marked `inline` (the mark has no meaning in the semantics). -/
noncomputable def declsNm (inl : MlS → Bool) : List (DeclHOL 64) := declsOf Nm.prog Nm.exns inl

/-- **How the program is started**: nothing is declared yet, the memory from 2^30 to 335007449088 is the program's and holds the two texts and otherwise zeros, and the outside answers as asked. -/
structure PanStart (s : PState σ) (l pl : List UInt8) : Prop where
  code : s.code.lookup = fun _ => none
  eshapes : s.eshapes.lookup = fun _ => none
  locals : s.locals.lookup = fun _ => none
  be : s.be = false
  dom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → s.memaddrs a
  mem : InMem (unwM s.memory) l pl
  ffi : FfiOk s.ffi
  io : s.ffi.ioEvents = []

theorem nm_nodup : (Nm.prog.map Prod.fst).Nodup := by decide +kernel

/-- An event that is no verdict "accepted", unless `P`. -/
def EvP (P : Prop) (ev : HolIoEvent) : Prop := ev.name = .extCall vdName → codeZ ev → P

theorem evOk_of {P : Prop} {φ f : HolFfiState σ} (h0 : φ.ioEvents = []) (h : Vd φ P f) : ∀ ev ∈ f.ioEvents, EvP P ev := fun ev he hn hz => by
  have hm : ev ∈ vdOf f := List.mem_filter.2 ⟨he, decide_eq_true hn⟩
  have e0 : vdOf φ = [] := by unfold vdOf; rw [h0]; rfl
  rcases h with h | ⟨x, h, hx⟩
  · rw [h, e0] at hm; exact nomatch hm
  · rw [h, e0, List.nil_append] at hm
    obtain rfl := List.mem_singleton.1 hm
    exact hx hz

/-- What the program's text is run with. -/
noncomputable def ctxOf (s : PState σ) (c : HolFiniteMapExact MlS (List (MlS × ShapeHOL) × ProgHOL 64 × ShapeHOL)) : Ctx := ⟨s.globals, [], c, s.eshapes.update (nm [69, 114, 114], .one), fun a => @decide (s.memaddrs a) (Classical.propDecidable _), s.shMemaddrs, s.baseAddr, s.topAddr⟩

set_option maxRecDepth 20000 in
/-- **From the lifted text to the semantics of the declarations**, for the outsides `φ`; the text's context is the same for all. -/
theorem decls_of {s : PState σ} {l pl : List UInt8} (h : PanStart s l pl) (inl : MlS → Bool) : ∃ C : Ctx, CtxOK C Nm.prog Nm.exns ∧ DomAll C ∧ ∀ (φ : HolFfiState σ), φ.ioEvents = [] → ∀ P : Prop,
    (∀ k, vwp φ P (Nm.l_main C) (fun _ s' => Vd φ P s'.ffi) (⟨unwM s.memory, k, φ⟩ : St σ)) → BehAll (EvP P) (semanticsDecls { s with ffi := φ } (nm [109, 97, 105, 110]) (declsNm inl)) := by
  obtain ⟨c0, -, -, -, -, e30⟩ := @eval_decls σ Nm.prog (nm [69, 114, 114]) inl { s with structs := [] } (fun _ => Classical.propDecidable _) nm_nodup h.code (congrFun h.eshapes _)
  have hctx : CtxOK (ctxOf s c0) Nm.prog Nm.exns := ⟨e30, fun id hi => by obtain rfl : id = nm [69, 114, 114] := by simpa [Nm.exns] using hi
                                                                          show (s.eshapes.update _).lookup _ = _; simp [FUPDATE], fun f ps b hf => by
    have := List.all_eq_true.1 Nm.wf (f, ps, b) (by
      obtain ⟨a, b', e, -⟩ := List.lookup_eq_some_iff.1 hf
      rw [e]; simp)
    exact this⟩
  have hA : DomAll (ctxOf s c0) := fun a a1 a2 a3 => @decide_eq_true _ (Classical.propDecidable _) (h.dom a a1 a2 a3)
  refine ⟨ctxOf s c0, hctx, hA, fun φ io P hv => ?_⟩
  unfold semanticsDecls
  rw [declsNm, stc_decls]
  dsimp only
  obtain ⟨c, es, e1, rfl, -, e3⟩ := @eval_decls σ Nm.prog (nm [69, 114, 114]) inl { s with structs := [], ffi := φ } (fun _ => Classical.propDecidable _) nm_nodup h.code (congrFun h.eshapes _)
  obtain rfl : c = c0 := HolFiniteMapExact.ext (funext fun f => (e3 f).trans (e30 f).symm)
  rw [show Nm.exns = [nm [69, 114, 114]] from rfl, e1]
  dsimp only
  suffices fin : ∀ t' : PState σ, (∀ k, ({ t' with clock := k } : PState σ) = mk (ctxOf s c) (envOf [] []) (⟨unwM s.memory, k, φ⟩ : St σ)) → BehAll (EvP P) (semantics t' (nm [109, 97, 105, 110])) by
    refine fin _ fun k => ?_
    have hl : s.locals = envOf [] [] := HolFiniteMapExact.ext h.locals
    have hb := h.be
    have hm : ∀ m : W → Prop, m = Dom ⟨s.globals, [], c, s.eshapes.update (nm [69, 114, 114], .one), fun a => @decide (m a) (Classical.propDecidable _), s.shMemaddrs, s.baseAddr, s.topAddr⟩ := fun m => funext fun a => propext (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
    simp only [mk, ctxOf, wrapM_unwM, hl, hb]
    congr 1
    exact hm _
  intro t' ht
  refine semantics_all fun k => ?_
  let s0 : St σ := ⟨unwM s.memory, k, φ⟩
  rw [ht k]
  show ((evaluateHOLFiniteState (mk (ctxOf s c) (envOf [] []) s0) _).1 = _ ∨ _) ∧ _
  have hR := den_sound (ctxOf s c) Nm.exns hctx.exnsOK (F (ctxOf s c) Nm.prog) k (F_sound hctx k) (.call none (nm [109, 97, 105, 110]) []) [] [] s0 rfl rfl (Nat.le_refl _)
  have hV := hv (k - 1)
  have hD : (den (ctxOf s c) (F (ctxOf s c) Nm.prog) [] (.call none (nm [109, 97, 105, 110]) []) [] : PM σ SR) = PM.call (Nm.l_main (ctxOf s c)) (fun w => PM.pure (.retv w)) PM.throw := by
    rw [den]
    funext z
    show (match (some [] : Option (List W)) with | some a => (match F (ctxOf s c) Nm.prog (nm [109, 97, 105, 110]) a with | none => PM.fault | some m => PM.call m (onRet [] [] none) PM.throw : PM σ SR) z | none => Out.fault) = _
    dsimp only
    rw [Nm.F_main hctx]
    rfl
  rw [hD] at hR
  revert hR
  unfold PM.call
  split
  · rintro ⟨_, hR⟩
    rw [hR]; exact ⟨.inl rfl, fun ev he => by rw [show (mk (ctxOf s c) _ s0 : PState σ).ffi.ioEvents = [] from io] at he; exact nomatch he⟩
  · unfold vwp at hV
    rcases hm : (Nm.l_main (ctxOf s c) : PM σ W) s0.dec with ⟨w, s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [show (⟨unwM s.memory, k - 1, φ⟩ : St σ) = s0.dec from rfl, hm] at hV
    · rintro ⟨_, hR⟩; rw [hR]; exact ⟨.inr (.inr ⟨_, rfl⟩), evOk_of io hV⟩
    · exact hV.elim
    · rintro ⟨_, hR⟩; rw [hR]; exact ⟨.inl rfl, evOk_of io hV⟩
    · rintro ⟨_, hR⟩; rw [hR]; exact ⟨.inr (.inl ⟨_, rfl⟩), evOk_of io hV⟩
    · exact hV.elim

set_option maxRecDepth 20000 in
/-- **The program is sound, in Pancake's semantics**, for one process. -/
theorem main_decls {s : PState σ} {l pl : List UInt8} (h : PanStart s l pl) {N : W} (h1 : AnsOk (fun _ => 1) N s.ffi claimN) {PA : W → W → Prop} (hag : TwoOk PA s.ffi agreeN) (hsp : TwoOk (fun _ f => f = 0 ∨ f = 1) s.ffi spawnN) (inl : MlS → Bool) : BehAll (EvP (Sound V l)) (semanticsDecls s (nm [109, 97, 105, 110]) (declsNm inl)) := by
  obtain ⟨C, hctx, hA, hC⟩ := decls_of h inl
  exact hC s.ffi h.io _ fun k => main_sound (V := V) hctx hA (fun a a1 a2 a3 => hA a a1 a2 (by omega)) (s := ⟨unwM s.memory, k, s.ffi⟩) h.mem h.ffi h1 hag hsp

/-- **That a behaviour shows an acceptance**: whatever holds of all events of the program's behaviour in the source semantics (if that is not a failure) holds of some verdict "accepted".  A machine's behaviour that shows such an event does so by the compiler's
theorem. -/
def Shows (b : HolBehaviour) : Prop := ∀ G : HolIoEvent → Prop, BehAll G b → ∃ ev, G ev ∧ ev.name = .extCall vdName ∧ codeZ ev

set_option maxRecDepth 20000 in
/-- **The program is sound, in Pancake's semantics, for a pool of processes.**  The processes start in the same state but for the outside. -/
theorem pool_decls {s : PState σ} {l pl : List UInt8} (h : PanStart s l pl) (inl : MlS → Bool) {ι : Type} {φ : ι → HolFfiState σ} {ans : ι → W → BitVec 8} {K : W → W} {M F : ι → W} {M0 F0 : W} (hP : PoolOk φ ans K M F M0 F0) (io : ∀ p, (φ p).ioEvents = [])
    {A : ι → Prop} (hN : PoolAcc ans M F M0 A) (hac : ∀ p, A p → Shows (semanticsDecls { s with ffi := φ p } (nm [109, 97, 105, 110]) (declsNm inl))) : Sound V l := by
  obtain ⟨C, hctx, hA, hC⟩ := decls_of h inl
  refine pool_sound (V := V) hctx hA (fun a a1 a2 a3 => hA a a1 a2 (by omega)) h.mem hP hN fun p hp P hv => ?_
  obtain ⟨ev, a1, a2, a3⟩ := hac p hp _ (hC (φ p) (io p) P hv)
  exact a1 a2 a3
end Front
end ConPanqueque.Lift
#print axioms ConPanqueque.Lift.Front.main_decls
#print axioms ConPanqueque.Lift.Front.pool_decls
