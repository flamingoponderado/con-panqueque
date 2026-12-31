import ConPanqueque.Lift.Checker.RcDef
import ConPanqueque.Lift.Checker.RcOpq
import ConPanqueque.Lift.Checker.RcAx1
import ConPanqueque.Lift.Checker.RcQt1
import ConPanqueque.Lift.Checker.RdLoop

/-!
# the first reading of a record

**`rread1_wp`**: `fe_rread` in the first phase, but for inductive blocks: the line has been read to its end, con-leche takes the record (`Dk`), and its expressions are noted.  **`RdI.declOk`**: con-leche's side.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- What the first reading knows of a record: the names are there, and nothing is unsafe. -/
def Dk (C : Ctx) (s : St σ) : DeclRec → Prop
  | .ax cv u => u = false ∧ ∃ c ws, DcN C s cv c ws
  | .quot cv y => (y = "type" ∨ y = "ctor" ∨ y = "lift" ∨ y = "ind") ∧ ∃ c ws, DcN C s cv c ws
  | .thm cv _ => ∃ c ws, DcN C s cv c ws
  | .defn cv _ _ y => y = "safe" ∧ ∃ c ws, DcN C s cv c ws
  | .opaq cv _ u => u = false ∧ ∃ c ws, DcN C s cv c ws
  | .ind _ _ _ => False

theorem Dk.dec {C : Ctx} {s : St σ} {d : DeclRec} (h : Dk C s.dec d) : Dk C s d := by
  have g : ∀ {cv c ws}, DcN C s.dec cv c ws → DcN C s cv c ws := fun q => ⟨q.hn, q.nm, q.ne, q.hps, q.ps⟩
  cases d with
  | ax _ _ => obtain ⟨a, c, ws, q⟩ := h; exact ⟨a, c, ws, g q⟩
  | quot _ _ => obtain ⟨a, c, ws, q⟩ := h; exact ⟨a, c, ws, g q⟩
  | thm _ _ => obtain ⟨c, ws, q⟩ := h; exact ⟨c, ws, g q⟩
  | defn _ _ _ _ => obtain ⟨a, c, ws, q⟩ := h; exact ⟨a, c, ws, g q⟩
  | opaq _ _ _ => obtain ⟨a, c, ws, q⟩ := h; exact ⟨a, c, ws, g q⟩
  | ind _ _ _ => exact h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z k : Nat} {s : St σ} {Q : W → St σ → Prop}

theorem Fd_r_thm (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 95, 116, 104, 109]) [a] = Nm.l_fe_r_thm C a := by unfold Fd; rw [Nm.F_fe_r_thm hctx]; rfl
theorem Fd_r_def (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 95, 100, 101, 102]) [a] = Nm.l_fe_r_def C a := by unfold Fd; rw [Nm.F_fe_r_def hctx]; rfl
theorem Fd_r_ind (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 95, 105, 110, 100]) [a] = Nm.l_fe_r_ind C a := by unfold Fd; rw [Nm.F_fe_r_ind hctx]; rfl
theorem Fd_r_opaque (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 95, 111, 112, 97, 113, 117, 101]) [a] = Nm.l_fe_r_opaque C a := by unfold Fd; rw [Nm.F_fe_r_opaque hctx]; rfl
theorem Fd_r_axiom (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 95, 97, 120, 105, 111, 109]) [a, b] = Nm.l_fe_r_axiom C a b := by unfold Fd; rw [Nm.F_fe_r_axiom hctx]; rfl

/-- **The first reading**, by the kind; an inductive block's is asked for. -/
theorem rread1_wp (hctx : CtxOK C Nm.prog Nm.exns) (h : RcC C X RcS p n z s) (h0 : P1 s k) {kd : W}
    (hI : kd = 6 → wp (Nm.l_fe_r_ind C p) Q X s.dec)
    (hK : ∀ s' l d, LnAt s.mem p l (.decl d) → Dk C s d → Nt C k (dcEs d) s s' → Q (p + nw (l.length + 1)) s') : wp (Nm.l_fe_rread C p kd) Q X s := by
  have hd : RcC C X RcS p n z s.dec := { h with z0 := h.z0 }
  have h1 : P1 s.dec k := { h0 with }
  have hF : ∀ q, RcS q → RcS q := fun _ h => h
  have go : ∀ s' l d, LnAt s.dec.mem p l (.decl d) → Dk C s.dec d → Nt C k (dcEs d) s.dec s' → Q (p + nw (l.length + 1)) s' := fun s' l d a b c => hK s' l d a b.dec ⟨c.ffi, c.xnt, c.cap, c.prs, c.low, c.out, c.nb⟩
  have fin : ∀ {m : PM σ W}, wp m Q X s.dec → wp ((m.call (fun w => PM.pure (SR.retv w)) PM.throw).retS) Q X s := fun q => wp_retS (wp_call (q.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))
  dsimp only [Nm.l_fe_rread, Nm.s_fe_rread]
  refine wp_ite (fun _ => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => wp_ite (fun c => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => ?_
  · rw [Fd_r_thm hctx]
    exact fin (fe_r_thm_wp hctx hd hF fun s' l ps n t v D hv => fe_decl1_wp h.A h.P h.cap h.dec (h1.ff D.ff) (cv := ⟨n, ps, t⟩) D.args D.lt D.len D.hn D.ht hv fun s2 c ws _ dn nt => go s2 l _ D.ln ⟨c, ws, dn.ff h1 D.ff⟩ (nt.ff h1 D.ff))
  · rw [Fd_r_def hctx]
    refine fin (fe_r_def_wp hctx hd hF fun s' l ps n t v hh y r f D hv _ => fe_decl1_wp h.A h.P h.cap h.dec (h1.ff D.ff) (cv := ⟨n, ps, t⟩) D.args D.lt D.len D.hn D.ht hv fun s2 c ws hu dn nt => go s2 l _ D.ln ⟨?_, c, ws, dn.ff h1 D.ff⟩ (nt.ff h1 D.ff))
    by_cases c : y = "safe"
    · exact c
    · rw [ite_eq_right c] at hu; exact absurd hu (by decide)
  · rw [Fd_r_ind hctx]; exact fin (hI c)
  · rw [Fd_r_opaque hctx]
    refine fin (fe_r_opaque_wp hctx hd hF fun s' l ps n t v u D hv => fe_decl1_wp h.A h.P h.cap h.dec (h1.ff D.ff) (cv := ⟨n, ps, t⟩) D.args D.lt D.len D.hn D.ht hv fun s2 c ws hu dn nt => go s2 l _ D.ln ⟨?_, c, ws, dn.ff h1 D.ff⟩ (nt.ff h1 D.ff))
    cases u
    · rfl
    · exact absurd hu (by decide)
  · rw [Fd_r_axiom hctx]
    exact fin (fe_r_ax1_wp hd h1 fun s' l ps n t c ws a b d => go s' l _ a ⟨rfl, c, ws, b⟩ d)
  · rw [Fd_r_axiom hctx]
    exact fin (fe_r_qt1_wp hd h1 fun s' l ps n t y c ws a hy b d => go s' l _ a ⟨hy, c, ws, b⟩ d)
end

/-! ### con-leche's side -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 s' : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL n : Nat} {Q : W → St σ → Prop}

theorem RdI.cvOk (h : RdI R S l st p s slot B P nn ty I fs NE NL) {cv : CVRec} {c : W} {ws : List W} (hd : DcN C s cv c ws) {t : Expr} (ht : st.expr cv.type = .ok t) : ∃ v, cvOfF st.name st.level st.expr cv = .ok v := by
  obtain ⟨x, -, -, -, e1⟩ := h.nmAt hd.hn hd.nm hd.ne
  have hps : ∀ (us : List Nat) (ws : List W), (∀ u ∈ us, u < (s.mem 68719483144).toNat) → TabL C s.mem 114890375168 us ws → ∃ vs, us.mapM st.name = .ok vs := by
    intro us
    induction us with
    | nil => intro _ _ _; exact ⟨[], rfl⟩
    | cons u us ih =>
      intro ws h1 h2
      cases h2 with
      | cons a b =>
        obtain ⟨_, -, -, -, e⟩ := h.nmAt (h1 u (List.mem_cons_self ..)) a.1 a.2
        obtain ⟨vs, e'⟩ := ih _ (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) b
        exact ⟨_, by rw [List.mapM_cons, e, e']; rfl⟩
  obtain ⟨vs, e2⟩ := hps _ _ hd.hps hd.ps
  exact ⟨_, by unfold cvOfF; rw [e1, ht, e2]; rfl⟩

/-- **con-leche takes the record.** -/
theorem RdI.declOk (h : RdI R S l st p s slot B P nn ty I fs NE NL) {d : DeclRec} (hd : Dk C s d) (he : ∀ i ∈ dcEs d, ∃ t, st.expr i = .ok t) : ∃ D, declOf st.lk d = .ok (.inl D) := by
  show ∃ D, declOfF st.name st.level st.expr d = _
  cases d with
  | ax cv u =>
    obtain ⟨rfl, c, ws, q⟩ := hd
    obtain ⟨t, et⟩ := he cv.type (List.mem_cons_self ..)
    obtain ⟨v, ev⟩ := h.cvOk q et
    exact ⟨_, by unfold declOfF; (try dsimp only); rw [ev]; rfl⟩
  | quot cv y =>
    obtain ⟨hy, c, ws, q⟩ := hd
    obtain ⟨t, et⟩ := he cv.type (List.mem_cons_self ..)
    obtain ⟨v, ev⟩ := h.cvOk q et
    rcases hy with rfl | rfl | rfl | rfl <;> exact ⟨_, by unfold declOfF; (try dsimp only); rw [ev]; rfl⟩
  | thm cv w =>
    obtain ⟨c, ws, q⟩ := hd
    obtain ⟨t, et⟩ := he cv.type (List.mem_cons_self ..)
    obtain ⟨u, eu⟩ := he w (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v, ev⟩ := h.cvOk q et
    exact ⟨_, by unfold declOfF; (try dsimp only); rw [ev]; simp only [eu]; rfl⟩
  | defn cv w hh y =>
    obtain ⟨rfl, c, ws, q⟩ := hd
    obtain ⟨t, et⟩ := he cv.type (List.mem_cons_self ..)
    obtain ⟨u, eu⟩ := he w (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v, ev⟩ := h.cvOk q et
    exact ⟨_, by unfold declOfF; (try dsimp only); rw [ev]; simp only [eu]; rfl⟩
  | opaq cv w u =>
    obtain ⟨rfl, c, ws, q⟩ := hd
    obtain ⟨t, et⟩ := he cv.type (List.mem_cons_self ..)
    obtain ⟨u, eu⟩ := he w (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v, ev⟩ := h.cvOk q et
    exact ⟨_, by unfold declOfF; (try dsimp only); rw [ev]; simp only [eu]; rfl⟩
  | ind _ _ _ => exact hd.elim

/-- A record on con-leche's side. -/
theorem decl_apply {st : StateD} {d : DeclRec} {D : Declaration} (h : declOf st.lk d = .ok (.inl D)) {lineNo : Nat} (hl : lineNo ≠ 0) : applyOk st (.decl d) lineNo = some (pushDecl st D) := by
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, applyDeclD, processLineCoreD, h]
  rfl
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rread1_wp
#print axioms ConPanqueque.Lift.Front.RdI.declOk
#print axioms ConPanqueque.Lift.Front.decl_apply
