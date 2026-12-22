import ConPanqueque.T.Blk
import ConPanqueque.T.Store

/-!
# Inductive blocks in the value heap: the relation

A block (`IndBlk`): a heap block of record pointers `[n, cellA o₀, …]`, record `i` at `oᵢ` in the
environment's own layout (`CIE`), a type record followed by its feature flags as one word (`FlagCell`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

namespace ConPanqueque.T.Ind

open ConPanqueque.T

/-- A type record's feature flags as one word: `0` when it declares none, else bit 0 set and bits 1 to 5 the
flags (`isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`). -/
def flagW (f : ConLeche.IndFlags) : BitVec 64 :=
  1 + 2 * boolW f.isImpredicative + 4 * boolW f.isK + 8 * boolW f.hasProjections + 16 * boolW f.hasEta +
    32 * boolW f.hasLargeElim

def flagOW : Option ConLeche.IndFlags → BitVec 64
  | none => 0
  | some f => flagW f

/-- The flags cell of a record at `o`: a type record's flags word, past the environment layout's ten cells. -/
def FlagCell (H : List (BitVec 64)) (o : Nat) (ci : IConstantInfo) : Prop :=
  ∀ cv caps, ci = .indInfo cv caps → H[o + 10]? = some (flagOW caps.flags)

/-- The block's records in the value heap: pointer block at `ob`, record `i` at `os[i]`, a type record followed
by its flags cell. -/
def IndBlk (C : Ctx) (H : List (BitVec 64)) (ob : Nat) (blk : List IConstantInfo) : Prop :=
  ∃ os : List Nat, os.length = blk.length ∧ BlkAt H ob (os.map (cellA C)) ∧
    (∀ i (hi : i < blk.length) (ho : i < os.length), CIE C.HB H os[i] blk[i]) ∧
    ∀ i (hi : i < blk.length) (ho : i < os.length), FlagCell H os[i] blk[i]

end ConPanqueque.T.Ind
