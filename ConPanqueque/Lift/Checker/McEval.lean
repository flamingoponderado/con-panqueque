import ConPanqueque.Lift.Checker.McCell

/-!
# the machine calls the evaluator

**`eval_mc`**: `eval` of a node under a frame whose slots mean what the closure's entries mean gives a value that means the same as the closure.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- A node: its row in memory, and its term. -/
theorem EPre.nodeR (h : EPre L T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) : ∃ r, NRow C s.mem I nn (I.N a) r ∧
    absN fs.atoms fs.nodes a = absNRow fs.atoms (absN fs.atoms fs.nodes) r ∧ (∀ m ∈ r.kids, m < a) ∧ r.AtomsOK fs.atoms ∧ RowIs fs.nodes a r := by
  obtain ⟨e, h1, -, h3, h4, h5⟩ := h.node (by rw [← h.nsz.1]; exact ha)
  exact ⟨e.row, h3, NM.L2.absN_eq h4 h1, h4, h5, e, h1, rfl⟩
end

/-- **The origins of an evaluation depend on what the mask keeps only.** -/
theorem _root_.NM.orgsOf_congr : ∀ (e : ConLeche.Expr) (f g : NM.Frame), instFor e f.inst = instFor e g.inst →
    (∀ k, (nmask e).keep k = true → NM.slot f.slots k = NM.slot g.slots k) → NM.orgsOf e f = NM.orgsOf e g := by
  intro e
  induction e with
  | app h a _ _ => intro f g hi hs; rw [NM.orgsOf, NM.orgsOf, NM.trimFor_congr hi hs, NM.eval_congr _ f g hi hs]
  | proj s i e ih =>
    intro f g hi hs
    rw [NM.orgsOf, NM.orgsOf, ih f g hi fun k hk => hs k ?_]
    show ((nmask e).clip (NM.rng e)).keep k = true
    by_cases hr : NM.rng e ≤ 63
    · exact NM.Mask.keep_clip (NM.keep_rng hk hr) hk
    · unfold NM.Mask.clip; rw [ite_eq_right hr]; exact hk
  | _ => intro f g _ _; rw [NM.orgsOf, NM.orgsOf]

/-- A closure as a thunk with the entries that it uses. -/
theorem _root_.NM.clo_thunk {env : ConLeche.Env} (e : ConLeche.Expr) (i : NM.Inst) (l : List NM.Val) : Eqv env (clo e i l) (.thunk e i (NM.pick (uses e) 0 l)) := by
  refine ⟨fun d hg => ⟨?_, (NM.SlotsAt.of_thunk hg).thunk⟩, fun hg => NM.Val.ok_thunk.mpr (NM.Val.ok_thunk.mp hg)⟩
  rw [clo, NM.Val.rb, NM.Val.rb]
  unfold NM.clos
  rw [NM.instLevels_for]

theorem fEqv_dummy {fs : State} : FEqv fs NM.Val.dummy NM.Val.dummy := .refl _ _

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **`eval`**, either copy, for the machine. -/
theorem eval_mc {wr : Bool} (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {a f : Nat} {fr : FRec} (ha : a < fs.nodes.size) (hf : fs.frames[f]? = some fr)
    {i : NM.Inst} {l : List NM.Val} (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) i l)) (hi : instFor (absN fs.atoms fs.nodes a) i = instFor (absN fs.atoms fs.nodes a) (absF fs f).inst)
    (hs : ∀ k, uses (absN fs.atoms fs.nodes a) k = true → (NM.slot l k = .dummy → NM.slot (absF fs f).slots k = .dummy) ∧ FEqv fs (NM.slot l k) (NM.slot (absF fs f).slots k))
    (ho : ∀ k, (nmask (absN fs.atoms fs.nodes a)).keep k = true → uses (absN fs.atoms fs.nodes a) k = false → NM.slot (absF fs f).slots k = .dummy) :
    wp (lEval C wr (I.N a) (I.F f)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) i l))) X s := by
  have hE := fun (wr : Bool) (cells : Array NM.L2.FCell) (ty : Gh) (N : Nat) => eval_lvl (cells := cells) (nn := nn) (ty := ty) (wr := wr) hctx hD hX slot S N
  have hwf := h.wf
  refine (evals_eng (wr := wr) (lvlOps_ok slot) H.env hE h.pre.pre (by rw [← h.pre.pre.nsz.1]; exact ha) hf).imp ?_ fun _ _ _ x => x
  rintro y s' ⟨v, fs', I', ty', ⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hk : ∀ k, (nmask (absN fs.atoms fs.nodes a)).keep k = true → NM.slot (absF fs f).slots k = NM.slot (NM.pick (uses (absN fs.atoms fs.nodes a)) 0 (absF fs f).slots) k := fun k hk => by
    rw [NM.slot_pick, Nat.zero_add]
    cases hu : uses (absN fs.atoms fs.nodes a) k with
    | true => rfl
    | false => exact ho k hk hu
  have hrt : Rea v0 fs (.thunk (absN fs.atoms fs.nodes a) (absF fs f).inst (NM.pick (uses (absN fs.atoms fs.nodes a)) 0 (absF fs f).slots)) := by
    have e1 : clo (absN fs.atoms fs.nodes a) i l = clo (absN fs.atoms fs.nodes a) (absF fs f).inst l := by unfold clo; rw [hi]
    rw [e1] at hr
    exact hr.feqv fun env q => (NM.clo_eqv fun k hu => ⟨(hs k hu).1, (hs k hu).2 env q⟩).trans (NM.clo_thunk _ _ _)
  have hmv : MR (lvlOps slot) Sx v0 fs fs' := .org fun env hct hI => ⟨?_, (hrt env (.of hI.wf hct)).mono fun _ _ => rowsA_rows2⟩
  rotate_left
  · rw [← NM.orgsOf_congr _ (absF fs f) ⟨(absF fs f).inst, NM.pick (uses (absN fs.atoms fs.nodes a)) 0 (absF fs f).slots⟩ rfl hk]
    refine laterO_eval (lvlOps_ok slot) (lvlOps_keepsInj slot) h1 hf (fun env hct hIn => ?_) hct hI
    refine NM.covers_iff.mpr fun k hk => ?_
    have hu := NM.uses_loose hk
    have h5 := (NM.clo_ok.mp (hr.ok h.v0 hct hIn)).good hk
    exact (((hs k hu).2 env (.of hwf hct)).2 h5).2
  refine ⟨ty', I', fs', .eng h.pre h4 hmv, v, h2, h3, fun env q => ?_⟩
  obtain ⟨K, h1⟩ := h1
  obtain ⟨-, -, -, -, -, c6, -⟩ := NM.L2.eval_sim (lvlOps_ok slot) hwf h.pre.pre.cok hf (h1 K (Nat.le_refl _))
  exact NM.eval_eqv c6 hi (fun k hk => ⟨(hs k hk).1, (hs k hk).2 env (q.back (.of_le h4.le))⟩) ho
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.eval_mc
