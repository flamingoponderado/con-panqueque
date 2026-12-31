import ConPanqueque.Lift.Trial.BootRun
import ConPanqueque.Lift.Trial.RkMain
import ConPanqueque.Lift.Trial.Fst0

/-!
# Trial: the first state of the machine

No constant, no node, no level but zero, the names of the watch table.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart Carry)

variable {name : Nat → Name}

theorem fsI_fresh : Fresh (fsI name) := ⟨rfl, rfl, rfl⟩

theorem atomsI_ok : (atomsI name).OK := by
  constructor <;> first | rfl | exact Nat.zero_lt_one

theorem atomsI_inj (hi : ∀ i j, name i = name j → i = j) : (atomsI name).Inj := by
  refine ⟨fun i j h1 h2 _ => ?_, fun i j h1 h2 _ => ?_, fun i j h1 h2 _ => ?_, hi, fun k x k' x' h1 h2 e => ?_⟩
  · have h1 : i < 1 := h1; have h2 : j < 1 := h2; omega
  · have h1 : i < 1 := h1; have h2 : j < 1 := h2; omega
  · have h1 : i < 1 := h1; have h2 : j < 1 := h2; omega
  · exact ⟨h1.1.trans h2.1.symm, Literal.natVal.inj e⟩

theorem env0_find (n : Name) : Env.empty.find? n = none := rfl

theorem env0_tab (n : Name) : Env.empty.findTable? n = none := rfl

theorem fsI_ct (hn : ∀ i, 1 ≤ i → i < 86 → name i = WNm.getD i .anonymous) : CtOK Env.empty (fsI name) := by
  have nx : ∀ i n, 1 ≤ i → i < 86 → WNm.getD i .anonymous = n → (atomsI name).name i = n := fun i n h0 h1 h2 => (hn i h0 h1).trans h2
  constructor
  case wf => exact ConLeche.Semantics.EnvWF.empty
  case lits => exact ⟨rfl, nx 47 _ (by decide) (by decide) rfl, nx 48 _ (by decide) (by decide) rfl, nx 44 _ (by decide) (by decide) rfl, nx 45 _ (by decide) (by decide) rfl, nx 33 _ (by decide) (by decide) rfl, nx 41 _ (by decide) (by decide) rfl, nx 42 _ (by decide) (by decide) rfl, nx 40 _ (by decide) (by decide) rfl⟩
  case natC => exact ⟨nx 3 _ (by decide) (by decide) rfl, nx 4 _ (by decide) (by decide) rfl⟩
  case natTy => exact nx 2 _ (by decide) (by decide) rfl
  case strTy => exact nx 31 _ (by decide) (by decide) rfl
  case bytesTy => exact nx 34 _ (by decide) (by decide) rfl
  case boolT => exact nx 22 _ (by decide) (by decide) rfl
  case boolF => exact nx 23 _ (by decide) (by decide) rfl
  case tbl => exact fun _ => trivial
  all_goals first | rfl | exact fun _ => rfl | (intros; rename_i h; exact nomatch h)

theorem fsI_inv (hi : ∀ i j, name i = name j → i = j) : NM.L2.Inv (fsI name) := by
  constructor
  case wf =>
    have n0 : ∀ (n : Nat) (e : NM.L2.NEnt), (fsI name).nodes[n]? = some e → False := fun n e h => by
      have h : (#[] : Array NM.L2.NEnt)[n]? = some e := h
      simp at h
    exact fsI_fresh.wf atomsI_ok ⟨fun _ _ h => (n0 _ _ h).elim, fun _ _ h => (n0 _ _ h).elim, fun _ _ h => (n0 _ _ h).elim, fun _ _ h => (n0 _ _ h).elim, fun _ _ h => (n0 _ _ h).elim, fun _ _ _ _ _ h => (n0 _ _ h).elim, fun _ _ _ _ h => (n0 _ _ h).elim⟩
  case cok => exact fsI_fresh.cok
  case inj => exact atomsI_inj hi
  case ty =>
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals (intro p hp; exact nomatch hp)
  case cov => exact fun id r h => .of_plain (by rw [(fsI_fresh.v1 h).2]; rfl)
  case fixC => intro k r hp; simp [fsI, NM.assoc] at hp
  case fixW => intro k r hp; simp [fsI, NM.assoc] at hp
  all_goals (intro p hp; exact nomatch hp)

theorem fsI_car (hi : ∀ i j, name i = name j → i = j) : ∃ t, Carry Env.empty (fsI name) t := by
  refine ⟨{}, fsI_inv hi, Env.empty, fun _ _ h => h, ?_⟩
  constructor
  case ty => exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  all_goals first | rfl | (intro p hp; exact nomatch hp)

end ConPanqueque.Lift.Front
