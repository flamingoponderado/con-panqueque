import ConPanqueque.Lift.Trial.RegAtoms

/-!
# Trial: the state of a new region, and the tables of the front end in it

`regState fs N`: the nodes and constants of `fs`, its atoms without the numbers from `N` on, nothing else. **`regState_ok`**, **`regState_inv`**: it is in order when the nodes name
only numbers below `N`; **`stat_reset`**: the tables of the front end are as good for it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK relName ld32_congr pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Nf
open ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open NM.L2 (State NEnt)

variable {σ : Type}

/-- The state after the reset of a region. -/
def regState (fs : State) (N : Nat) : State := { atoms := cutN fs.atoms N, nodes := fs.nodes, vals := #[.none], frames := #[], c := {}, ct := fs.ct, cfg := fs.cfg }

theorem regState_fresh (fs : State) (N : Nat) : Fresh (regState fs N) := ⟨rfl, rfl, rfl⟩

/-- The nodes name only numbers below `K`. -/
def LitLt (nodes : Array NEnt) (K : Nat) : Prop := ∀ (n : Nat) (e : NEnt) (x : Nat), nodes[n]? = some e → e.row = .lit 3 x → x < K

section
variable {a : NM.L2.Atoms} {nodes : Array NEnt} {N : Nat}

theorem cutN_ext (a : NM.L2.Atoms) (N : Nat) : (cutN a N).Ext a :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ h => ⟨h.1, rfl⟩⟩

theorem absN_cut (a : NM.L2.Atoms) (N : Nat) (nodes : Array NEnt) : ∀ n, NM.L2.absN (cutN a N) nodes n = NM.L2.absN a nodes n := fun n => by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [NM.L2.absN, NM.L2.absN]
    cases nodes[n]? with
    | none => rfl
    | some e =>
      have hg : (fun m => if _h : m < n then NM.L2.absN (cutN a N) nodes m else ConLeche.Expr.sort .zero) = fun m => if _h : m < n then NM.L2.absN a nodes m else .sort .zero := by
        funext m; split
        · rename_i q; exact ih m q
        · rfl
      dsimp only
      rw [hg]
      cases e.row <;> rfl

theorem nodesOK_cut (h : NM.L2.NodesOK a nodes) (hl : LitLt nodes N) : NM.L2.NodesOK (cutN a N) nodes where
  kids := h.kids
  atoms n e q := by
    have hq := h.atoms n e q
    cases hr : e.row with
    | lit k x =>
      rw [hr] at hq
      exact ⟨hq, fun k3 => hl n e x q (by rw [hr, k3])⟩
    | _ => rw [hr] at hq; exact hq
  mask n e q := by rw [absN_cut]; exact h.mask n e q
  far n e q := by rw [absN_cut]; exact h.far n e q
  lp n e q := by rw [absN_cut]; exact h.lp n e q
  head n e f x hd q r := by rw [absN_cut, absN_cut]; exact h.head n e f x hd q r
  nodup := h.nodup

theorem injN_cut (h : a.Inj) : (cutN a N).Inj := ⟨h.lvl, h.lvls, h.inst, h.name, fun k x k' x' h1 h2 e => h.lit k x k' x' h1.1 h2.1 e⟩
end

theorem regState_inv {fs : State} {N : Nat} (hw : fs.WF) (hi : fs.atoms.Inj) (hl : LitLt fs.nodes N) : NM.L2.Inv (regState fs N) := by
  have hF := regState_fresh fs N
  have ha : (cutN fs.atoms N).OK := ⟨hw.atoms.nin, hw.atoms.inst0, hw.atoms.nls, hw.atoms.lvls0⟩
  have hwf : (regState fs N).WF := hF.wf ha (nodesOK_cut hw.nodes hl)
  refine ⟨hwf, hF.cok, injN_cut hi, fun p hp => (nomatch hp), fun p hp => (nomatch hp), fun p hp => (nomatch hp), fun p hp => (nomatch hp),
    ⟨fun p hp => (nomatch hp), fun p hp => (nomatch hp), fun p hp => (nomatch hp), ⟨fun p hp => (nomatch hp), fun p hp => (nomatch hp), fun p hp => (nomatch hp), fun p hp => (nomatch hp), fun p hp => (nomatch hp)⟩⟩,
    fun id r hr => ?_, fun k r hk => (nomatch hk), fun k r hk => (nomatch hk)⟩
  obtain ⟨rfl, rfl⟩ := hF.v1 hr
  trivial

/-! ### The tables of the front end -/

section
variable {C : Ctx} {m : W → W} {a b : NM.L2.Atoms}

theorem LeqRep.mix (h : LeqRep C m a) : LeqRep C m (mix a b) := by
  obtain ⟨⟨al, lo, hi, f, h1, h2⟩, ⟨g, g1, g2⟩⟩ := h
  exact ⟨⟨al, lo, hi, f, h1, fun k hk => have ⟨l, q1, q2, q3⟩ := h2 k hk; ⟨l, q1, q2, q3.al, q3.lo, q3.ex⟩⟩, ⟨g, g1, g2⟩⟩

theorem CfgRep.mix {F : W → W} {φ : HolFfiState σ} {cfg : NM.L2.LitCfg} {ct : NM.L2.CTab} (h : CfgRep C F m φ a cfg ct) : CfgRep C F m φ (mix a b) cfg ct := { h with }

theorem CtTab.mix {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {I I' : IdMap} {ct : NM.L2.CTab} (h : CtTab C S Lp Rl nn m I a ct) (hN : I'.N = I.N) :
    CtTab C S Lp Rl nn m I' (mix a b) ct := fun c hc => by
  obtain ⟨w, h1, h2⟩ := (h.keep (m' := m) hN (.refl a) fun _ _ => rfl) c hc
  exact ⟨w, h1, { h2 with }⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.regState_inv
