import ConPanqueque.Lift.Checker.Unfold
import ConPanqueque.Lift.Checker.LvlSvc
import ConPanqueque.Lift.Checker.LvlIns

/-!
# `inst_mk` for the level store in memory, and the recursion with `unfold`

`instAt_lvl` discharges the contract `InstAt` of `Unfold.lean`; `whnf_knot2` is `whnf_knot` with `unfold` proved.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FCell AtomOps InstOps Atoms Sub)

variable {σ : Type}

/-- **The instance service**: `addInst`.  `lp` is the service of `iota` (`lparams`), given from outside.  A store without the identity
instance is given back an error; the program's always has it. -/
noncomputable def instOps (lp : Atoms → List ConLeche.Name → Nat → Except NM.L2.Err (Nat × Atoms)) : InstOps where
  instMk a ps u := open Classical in if 0 < a.nin ∧ a.inst 0 = NM.Inst.id then .ok (addInst a ps u) else .error .internal
  lparams := lp

theorem instOps_ok {lp : Atoms → List ConLeche.Name → Nat → Except NM.L2.Err (Nat × Atoms)}
    (hlp : ∀ (a a' : Atoms) (ps : List ConLeche.Name) (i l : Nat), i < a.nin → lp a ps i = .ok (l, a') →
      a.Ext a' ∧ l < a'.nls ∧ a'.lvls l = ps.map (fun p => ConLeche.Level.subst (a.inst i).ps (a.inst i).us (.param p)) ∧ (a.Inj → a'.Inj)) :
    (instOps lp).OK where
  instMk a a' ps ls i _ h := by
    dsimp only [instOps] at h
    split at h
    · rename_i q
      exact addInst_ok q.1 q.2 (Except.ok.inj h)
    · exact nomatch h
  lparams := hlp

/-- What `inst_mk` needs of its two lists. -/
def InstP (C : Ctx) (m : W → W) (a : Atoms) (p : Nat) (ps : List ConLeche.Name) (ls : Nat) : Prop := NmL C m a p ps ∧ ls < a.nls

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem IcOwn.lv {q : W} (h : IcOwn q) : LvA q := h.elim (fun c => .inr (.inl (.inl (by omega)))) IOwn.lv

/-- **`inst_mk`** keeps the level store and gives the instance. -/
theorem instAt_lvl (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (slot : Nat → Nat → Nat) (S : SPar)
    (lp : Atoms → List ConLeche.Name → Nat → Except NM.L2.Err (Nat × Atoms)) :
    InstAt (lvlSvc hctx hD hX slot S) (instOps lp) (InstP C) := by
  intro s a p ls ps hr hp hf
  have hS : RepsN C S s.mem a := hr
  have hr : Reps C s.mem a := hS.1
  refine (inst_mk_wp hD hX hX1 hr hf hp.1 hp.2).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, i, a', e2, rfl, e3, e4⟩
  obtain ⟨_, _, -, -, -, h2⟩ := hr.ls
  have hx := (addInst_ok h2.pos h2.id e2).1
  have hi := (addInst_ok h2.pos h2.id e2).2.1
  have hc := e3.ls.nin
  have hl : a'.lit = a.lit ∧ a'.litR = a.litR := by
    have q : (addInst a ps ls).2 = a' := congrArg Prod.snd e2
    rw [← q]; unfold addInst putInst
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  exact ⟨e1, i, a', by show ite _ _ _ = _; rw [ite_eq_left ⟨h2.pos, h2.id⟩, e2], rfl, by omega, hS.next e3 hx (fun q c => e4 q fun d => d.num.1 c)
    (hS.2.2.frame hD.reg hl.1 hl.2 fun q c => e4 q fun d => LvA.nlt (IcOwn.lv d) c), fun q hq => e4 q fun c => hq (.inl (IcOwn.lv c))⟩
end

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub} {nn : Nat}

/-- **The recursion closed with `unfold`**: what is left of weak-head reduction is `iota`, the literals and the tables of the front end. -/
theorem whnf_knot2 {M : Nat} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 ops io k)
    (hCt : CtRd L T nn) (hDf : DefRd L T nn IP) (hIn : InstAt L io IP) (hLit : ProjLitAt L T Sb nn)
    (hI : ∀ N, N < M → WhAt L T Sx nn N → WnAt L T Sx nn N → IotaAt L T Sx Sb nn N) (hLi : ∀ N, N < M → WhAt L T Sx nn N → WnAt L T Sx nn N → LitAt L T Sx nn N)
    (hMw : ∀ N, N < M → WhAt L T Sx nn N → WfAt L T Sx nn N → WgAt L T Sx nn N → MwAt L T Sx nn N) :
    ∀ N, N ≤ M → WhAt L T Sx nn N ∧ WfAt L T Sx nn N ∧
      WgAt L T Sx nn N :=
  whnf_knot hctx hops hV hE hSx hSp hCt hLit hI hLi (fun N _ h _ => unf_at hctx hops hio hV hE hSu hSd hCt hDf hIn N h) hMw
end

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.instOps_ok
#print axioms ConPanqueque.Lift.Stores.instAt_lvl
#print axioms ConPanqueque.Lift.Stores.whnf_knot2
