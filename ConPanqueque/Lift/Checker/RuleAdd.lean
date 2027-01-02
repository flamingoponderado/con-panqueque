import ConPanqueque.Lift.Checker.RecInst
import ConPanqueque.Lift.Checker.NmInv

/-!
# a rule is written

**`FInv.ruleAdd`**: the invariant does not see a rule row at the counter, and the counter goes up.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The counter of the rules, and the row at it. -/
def RuW (r0 : Nat) (q : W) : Prop := q.toNat = 68719476824 ∨ (104152956928 + 32 * r0 ≤ q.toNat ∧ q.toNat < 104152956928 + 32 * r0 + 32)

theorem ruN {r : Nat} {q : W} (h : q.toNat < 104152956928 ∧ q.toNat ≠ 68719476824) : ¬ RuW r q := by unfold RuW; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm nnm' : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

theorem FInv.ruleAdd (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) {r0 : Nat} (hr0 : ld64 C s.mem 68719476824 = some (nw r0)) (hr2 : r0 + 1 ≤ 2 ^ 25)
    (hs : ∀ q, ¬ RuW r0 q → s'.mem q = s.mem q) (hr1 : ld64 C s'.mem 68719476824 = some (nw (r0 + 1))) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c := by
  have o := hs
  obtain ⟨r1, h1, h2, hold, h4⟩ := h.rul
  obtain rfl : r1 = r0 := nw_inj (by omega) (by omega) (Option.some.inj (h1.symm.trans hr0))
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => o q (by unfold RuW; omega)
  have hF : FrS C s'.mem fs.atoms B env := by
    refine h.fr.same hA h.bN (fun q hq => ?_) (h.fr.dep.kinds.congr fun q h1 h2 => o q (by unfold RuW; omega)) (fun _ x => x) rfl rfl rfl
    rcases hq with x | x | x | x | x
    · exact o q (by unfold RuW; omega)
    · exact o q (by unfold RuW; omega)
    · exact o q (by unfold RuW; omega)
    · exact o q (by unfold RuW; omega)
    · rcases x with x | x
      · have := rwOwn_num x; exact o q (by unfold RuW; omega)
      · have := pnOwn_num x; exact o q (by unfold RuW; omega)
  have hp := h.pre
  obtain ⟨cells, hp0, -⟩ := hp.far
  have hJ := hp.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp0.evm.mach
  have hS := hp0.evm.lvl
  have ct : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 104152956928 → s'.mem q = s.mem q := fun q q1 q2 => o q (by unfold RuW; omega)
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => by have := hq.imp LvA.num LtA.num; exact o q (by unfold RuW; omega)
  have an : ∀ q, AreaN q → s'.mem q = s.mem q := fun q hq => by unfold AreaN at hq; exact o q (by unfold RuW; omega)
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); omega) (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); omega))
  have pre : EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
    refine hp.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
      (fun q q1 q2 _ => hs q fun x => x.elim (fun x => q1 (by unfold AreaGc; omega)) fun x => q2 (by unfold AreaCt; omega)) (hp0.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl an) (.refl _) ?_ (fun c hc => by
        obtain ⟨w, w1, q⟩ := hct c hc
        have hw := q.lt
        refine ⟨w, (e32 c hc).trans w1, q.keepR (Nat.le_of_eq (congrArg BitVec.toNat ((o _ (ruN (by decide))).trans (hcfg.fe _ (by unfold AreaGc; decide))).symm)) (fun _ _ x => x) (.refl _) (fun k k1 k2 _ => ?_) (fun k k1 => ?_) (fun x x1 x2 x3 => ?_) (fun hk j k hj hr k1 k2 => ?_) (ld64_congr' ?_)⟩
        · have := ctA hw k1; have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
          exact ld32_congr (by omega) (ct _ (by omega) (by omega))
        · have := ctA hw (k := k) (by omega); have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
          exact ld8_congr (ct _ (by omega) (by omega))
        · have := align8_toNat x
          exact ld32_congr x1 (ct _ (by omega) (by omega))
        · have a1 := rlA hr k1; have := align8_toNat (104152956928 + (Rl c + BitVec.ofNat 64 j) <<< (5 : Nat) + k)
          have := hold c hc hk
          have a2 : (Rl c + BitVec.ofNat 64 j).toNat < r1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine ld32_congr (by omega) (o _ ?_)
          unfold RuW; omega
        · have := ctA hw (k := 56) (by decide); have e56 : (56 : W).toNat = 56 := rfl
          exact ct _ (by omega) (by omega))
      ⟨cfg_step hcfg.toCfgTab hφ (.refl _) h.fr.dep.lits hF.dep.lits fun q q1 q2 => o q (by unfold RuW; omega), fun _ _ => rfl⟩ hmo ?_
    · exact ⟨hS.1.frame hA.domL fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hA.domL.reg rfl rfl fun q hq => fr q (.inr hq)⟩
    · refine ⟨⟨fun _ _ => rfl, h.tbl0⟩, h.tok, fun c w hc hk w1 => ⟨(e32 c hc).trans w1, ?_⟩, fun c _ h1 h2 => absurd h1 h2, fun c c' w hc hc' k1 k2 w1 w2 => ?_, hcls.ar⟩
      · obtain ⟨w', y, w1', -, w3, -⟩ := hcls.c c hc hk
        obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
        have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
        exact ld8_congr (ct _ (by omega) (by omega))
      · exact hcls.ci c c' w hc hc' k1 k2 ((e32 c hc).symm.trans w1) ((e32 c' hc').symm.trans w2)
  exact {
    pre := pre
    fr := hF
    ct := h.ct
    inj := h.inj
    lt := h.lt
    nam := h.nam.move rfl fun q q1 q2 => o q (by unfold RuW; omega)
    room := h.room
    cin := h.cin.keep (o _ (ruN (by decide))) fun q q1 q2 => o q (by unfold RuW; omega)
    tok := h.tok
    tbl0 := h.tbl0
    bB := h.bB
    hi := h.hi
    mono := h.mono
    den := fun N h1 h2 h0 => (h.den N h1 h2 h0).imp fun _ => Nd.den_mem mn
    sur := fun N t hd => h.sur N t (Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd)
    nd := by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => o q (by have := hq.num; unfold RuW; omega)) (fun q q1 q2 => .inl (mn q q1 (by omega))) rfl ⟨Nat.le_refl _, fun _ _ => rfl⟩ ⟨Nat.le_refl _, fun _ _ => rfl⟩
        (fun N t hd => Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd) hF.dep.ok fun _ x => x⟩
    cano := h.cano.mem mn
    z := (ld8_congr (o _ (ruN (by decide)))).trans h.z
    near := h.near
    car := h.car
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := by
      refine ⟨by rw [o _ (ruN (by decide))]; exact h.xo.xd, fun t ht => (h.xo.tab t ht).imp fun _ q => q.frame (xLay hA t ht) fun a ha => o a ?_⟩
      have := xOwnR ht ha
      unfold RuW; omega
    rul := ⟨r1 + 1, hr1, hr2, fun c c1 c2 => Nat.le_succ_of_le (hold c c1 c2), h4⟩
    cxn := by rw [o _ (ruN (by decide))]; exact h.cxn
    core := h.core.step (fun q hq => o q (by unfold CoreW at hq; unfold RuW; omega)) (.refl _) (.refl _) (Nat.le_refl _) fun _ _ => Nd.den_mem mn }


end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.ruleAdd
