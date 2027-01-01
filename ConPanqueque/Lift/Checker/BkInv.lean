import ConPanqueque.Lift.Checker.GtEq
import ConPanqueque.Lift.Checker.CtxWp

/-!
# the memory of the block checker

**`BvW`**: the words that the checker of inductive blocks writes itself (the arena, the tables and cells of
`60_xo.pk` and `72_ind*.pk`, the block as read).  **`FInv.blk`**: the invariant between two records does not
see them.  **`Bst.blk`**: a step of the building state in these words.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- **The words of the block checker.** -/
def BvW (q : W) : Prop := (68719478272 ≤ q.toNat ∧ q.toNat < 68719478336) ∨ q.toNat = 68719478352 ∨ (68719478528 ≤ q.toNat ∧ q.toNat < 68719478656) ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482752) ∨
  (224145702912 ≤ q.toNat ∧ q.toNat < 226427404288) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ (283467841536 ≤ q.toNat ∧ q.toNat < 287763070976) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600) ∨
  (302795194368 ≤ q.toNat ∧ q.toNat < 303063629824)

theorem BvW.g {q : W} (h : BvW q) : AreaG q := by unfold BvW at h; unfold AreaG; omega

theorem BvW.arn {q : W} (h : Arn q) : BvW q := by unfold Arn at h; unfold BvW; omega

theorem BvW.nqu {q : W} (h : BvW q) : ¬ QuW q := fun x => by
  unfold QuW at x; unfold BvW at h
  rcases x with x | x | x | x | x
  · have x := x.1; unfold NW at x; omega
  · have := x.num'; omega
  · omega
  · omega
  · omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

/-- **The driver does not see the block checker's memory.** -/
theorem FInv.blk (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ BvW q → s'.mem q = s.mem q) (hxo : XoOK C s'.mem) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c := by
  have o := hs
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => o q (by unfold BvW; omega)
  have hF : FrS C s'.mem fs.atoms B env := by
    refine h.fr.same hA h.bN (fun q hq => ?_) (h.fr.dep.kinds.congr fun q h1 h2 => o q (by unfold BvW; omega)) (fun _ x => x) rfl rfl rfl
    rcases hq with x | x | x | x | x
    · exact o q (by unfold BvW; omega)
    · exact o q (by unfold BvW; omega)
    · exact o q (by unfold BvW; omega)
    · exact o q (by unfold BvW; omega)
    · rcases x with x | x
      · have := rwOwn_num x; exact o q (by unfold BvW; omega)
      · have := pnOwn_num x; exact o q (by unfold BvW; omega)
  have hp := h.pre
  obtain ⟨cells, hp0, -⟩ := hp.far
  have hJ := hp.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp0.evm.mach
  have hS := hp0.evm.lvl
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => by unfold AreaCt at hq; exact o q (by unfold BvW; omega)
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => by have := hq.imp LvA.num LtA.num; exact o q (by unfold BvW; omega)
  have an : ∀ q, AreaN q → s'.mem q = s.mem q := fun q hq => by unfold AreaN at hq; exact o q (by unfold BvW; omega)
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  have pre : EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
    refine hp.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
      (fun q q1 _ _ => hs q fun x => q1 x.g.c) (hp0.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl an) (.refl _) ?_ (fun c hc => by
        obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := I) rfl (.refl _) ct c hc
        exact ⟨w, w1, { q with pool := by rw [show poolE { S with fe := s'.mem } = poolE S from congrArg BitVec.toNat ((hs _ (by unfold BvW; decide)).trans (hcfg.fe _ (by unfold AreaGc; decide)))]; exact q.pool }⟩)
      ⟨cfg_step hcfg.toCfgTab hφ (.refl _) h.fr.dep.lits hF.dep.lits fun q q1 q2 => o q (by unfold BvW; omega), fun _ _ => rfl⟩ hmo ?_
    · exact ⟨hS.1.frame hA.domL fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hA.domL.reg rfl rfl fun q hq => fr q (.inr hq)⟩
    · refine ⟨⟨fun _ _ => rfl, h.tbl0⟩, h.tok, fun c w hc hk w1 => ⟨(e32 c hc).trans w1, ?_⟩, fun c _ h1 h2 => absurd h1 h2, fun c c' w hc hc' k1 k2 w1 w2 => ?_, hcls.ar⟩
      · obtain ⟨w', y, w1', -, w3, -⟩ := hcls.c c hc hk
        obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
        have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
        exact ld8_congr (ct _ (by unfold AreaCt; omega))
      · exact hcls.ci c c' w hc hc' k1 k2 ((e32 c hc).symm.trans w1) ((e32 c' hc').symm.trans w2)
  exact {
    pre := pre
    fr := hF
    ct := h.ct
    inj := h.inj
    lt := h.lt
    nam := h.nam.move rfl fun q q1 q2 => o q (by unfold BvW; omega)
    room := h.room
    cin := h.cin.keep (o _ (by unfold BvW; decide)) fun q q1 q2 => o q (by unfold BvW; omega)
    tok := h.tok
    tbl0 := h.tbl0
    bB := h.bB
    hi := h.hi
    mono := h.mono
    den := fun N h1 h2 h0 => (h.den N h1 h2 h0).imp fun _ => Nd.den_mem mn
    sur := fun N t hd => h.sur N t (Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd)
    nd := by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => hs q fun x => by have := hq.num; unfold BvW at x; omega) (fun q q1 q2 => .inl (mn q q1 (by omega))) rfl ⟨Nat.le_refl _, fun _ _ => rfl⟩ ⟨Nat.le_refl _, fun _ _ => rfl⟩
        (fun N t hd => Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd) hF.dep.ok fun _ x => x⟩
    cano := h.cano.mem mn
    z := (ld8_congr (o _ (by unfold BvW; decide))).trans h.z
    near := h.near
    car := h.car
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := hxo
    rul := h.rul.keep (hs _ (by unfold BvW; decide))
    cxn := by rw [hs _ (by unfold BvW; decide)]; exact h.cxn
    core := h.core.step (fun q hq => hs q fun x => by unfold BvW at x; unfold CoreW at hq; omega) (.refl _) (.refl _) (Nat.le_refl _) fun _ _ => Nd.den_mem mn }

end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {G : Gx σ C X} {g : State} {s s' : St σ}

/-- **A step in the block checker's words.** -/
theorem Bst.blk {Z : W → Prop} (Q : Bst G g s) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ Z q → s'.mem q = s.mem q) (hZ : ∀ q, Z q → BvW q) (hx : XoOK C s'.mem) : ∃ Q' : Bst G g s', Q.Le Z Q' ∧ Q'.fs = Q.fs ∧ Q'.B = Q.B := by
  have hz : ∀ q, ¬ BvW q → s'.mem q = s.mem q := fun q hq => hs q fun x => hq (hZ q x)
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => hz q fun x => by unfold BvW at x; omega
  exact ⟨{ Q with S := _, inv := Q.inv.blk hφ hz hx }, ⟨hφ, rfl, fun _ _ h => h, fun w t h => Nd.den_mem mn h, fun _ h => ⟨h, rfl⟩, fun q _ q3 _ => hs q q3, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩, rfl, rfl⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Bst.blk
