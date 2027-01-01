import ConPanqueque.Lift.Checker.NmPure
import ConPanqueque.Lift.Checker.XeSort

/-!
# the driver's invariant and the name lines

**`FInv.names`** (the steps of `FInv.xo'`): the invariant does not see the words that a name line writes, but for the new names themselves.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The words of the names, the scratch arrays and the arguments. -/
def NmV (q : W) : Prop := q.toNat = 68719476784 ∨ q.toNat = 68719483184 ∨ (68719482880 ≤ q.toNat ∧ q.toNat < 68719482944) ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483392 ∨ q.toNat = 68719483416 ∨
  (114890375168 ≤ q.toNat ∧ q.toNat < 119185342464) ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ (136368357376 ≤ q.toNat ∧ q.toNat < 136372551680) ∨ (172603998208 ≤ q.toNat ∧ q.toNat < 176898965504)

theorem NmV.g {q : W} (h : NmV q) : AreaG q := by unfold NmV at h; unfold AreaG; omega

/-- The words of the saved records: the driver's cells, the counters, and the pools; the input, the map of the expression lines and the ordering's memory; the pins. -/
def RkW (q : W) : Prop := q.toNat = 68719478344 ∨ (68719478368 ≤ q.toNat ∧ q.toNat < 68719478480) ∨ (68719479040 ≤ q.toNat ∧ q.toNat < 68719479248) ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 313532612608) ∨ (68719478784 ≤ q.toNat ∧ q.toNat < 68719478912) ∨ (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904) ∨ q.toNat = 68719483160 ∨ q.toNat = 68719483496 ∨
  q.toNat = 68719483560 ∨ q.toNat = 68719483568 ∨ q.toNat = 68719483616 ∨ (68719484736 ≤ q.toNat ∧ q.toNat < 68719484784) ∨ q.toNat = 68719477984 ∨ (68719483240 ≤ q.toNat ∧ q.toNat < 68719483264) ∨ q.toNat = 68719483440 ∨ q.toNat = 68719483552 ∨ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600) ∨
  (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q.toNat = 68719478304 ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824)

/-- Both, and the work area of the re-spelling. -/
def NmU (q : W) : Prop := NmV q ∨ RkW q ∨ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912)

theorem NmU.g {q : W} (h : NmU q) : AreaG q := by unfold NmU NmV RkW at h; unfold AreaG; omega

theorem NmV.of {q : W} (h : Txt.NmW q) : NmV q := by
  unfold NmV
  rcases h with (h | h | h | h | h) | h
  · rcases h with h | h | h | h
    · omega
    · omega
    · have := Txt.ownN h; omega
    · omega
  all_goals omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm nnm' : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

/-- **The driver does not see the names' memory, nor the saved records.** -/
theorem FInv.namesU (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ NmU q → s'.mem q = s.mem q) (hnam : NamC C s'.mem fs.atoms nnm') :
    FInv hctx hA hX slot cmp B nnm' env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c := by
  have o := hs
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => o q (by unfold NmU NmV RkW; omega)
  have hF : FrS C s'.mem fs.atoms B env := by
    refine h.fr.same hA h.bN (fun q hq => ?_) (h.fr.dep.kinds.congr fun q h1 h2 => o q (by unfold NmU NmV RkW; omega)) (fun _ x => x) rfl rfl rfl
    rcases hq with x | x | x | x | x
    · exact o q (by unfold NmU NmV RkW; omega)
    · exact o q (by unfold NmU NmV RkW; omega)
    · exact o q (by unfold NmU NmV RkW; omega)
    · exact o q (by unfold NmU NmV RkW; omega)
    · rcases x with x | x
      · have := rwOwn_num x; exact o q (by unfold NmU NmV RkW; omega)
      · have := pnOwn_num x; exact o q (by unfold NmU NmV RkW; omega)
  have hp := h.pre
  obtain ⟨cells, hp0, -⟩ := hp.far
  have hJ := hp.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp0.evm.mach
  have hS := hp0.evm.lvl
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => by unfold AreaCt at hq; exact o q (by unfold NmU NmV RkW; omega)
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => by have := hq.imp LvA.num LtA.num; exact o q (by unfold NmU NmV RkW; omega)
  have an : ∀ q, AreaN q → s'.mem q = s.mem q := fun q hq => by unfold AreaN at hq; exact o q (by unfold NmU NmV RkW; omega)
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  have pre : EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
    refine hp.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
      (fun q q1 _ _ => hs q fun x => q1 x.g.c) (hp0.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl an) (.refl _) ?_ (fun c hc => by
        obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := I) rfl (.refl _) ct c hc
        exact ⟨w, w1, { q with pool := by rw [show poolE { S with fe := s'.mem } = poolE S from congrArg BitVec.toNat ((o _ (by unfold NmU NmV RkW; decide)).trans (hcfg.fe _ (by unfold AreaGc; decide)))]; exact q.pool }⟩)
      ⟨cfg_step hcfg.toCfgTab hφ (.refl _) h.fr.dep.lits hF.dep.lits fun q q1 q2 => o q (by unfold NmU NmV RkW; omega), fun _ _ => rfl⟩ hmo ?_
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
    nam := hnam
    room := h.room
    cin := h.cin.keep (o _ (by unfold NmU NmV RkW; decide)) fun q q1 q2 => o q (by unfold NmU NmV RkW; omega)
    tok := h.tok
    tbl0 := h.tbl0
    bB := h.bB
    hi := h.hi
    mono := h.mono
    den := fun N h1 h2 h0 => (h.den N h1 h2 h0).imp fun _ => Nd.den_mem mn
    sur := fun N t hd => h.sur N t (Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd)
    nd := by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => o q (by have := hq.num; unfold NmU NmV RkW; omega)) (fun q q1 q2 => .inl (mn q q1 (by omega))) rfl ⟨Nat.le_refl _, fun _ _ => rfl⟩ ⟨Nat.le_refl _, fun _ _ => rfl⟩
        (fun N t hd => Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd) hF.dep.ok fun _ x => x⟩
    cano := h.cano.mem mn
    z := (ld8_congr (o _ (by unfold NmU NmV RkW; decide))).trans h.z
    near := h.near
    car := h.car
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := by
      refine ⟨by rw [o _ (by unfold NmU NmV RkW; decide)]; exact h.xo.xd, fun t ht => (h.xo.tab t ht).imp fun _ q => q.frame (xLay hA t ht) fun a ha => o a ?_⟩
      have := xOwnR ht ha
      unfold NmU NmV RkW; omega
    rul := h.rul.keep (o _ (by unfold NmU NmV RkW; decide))
    cxn := by rw [o _ (by unfold NmU NmV RkW; decide)]; exact h.cxn
    core := h.core.step (fun q hq => o q (by unfold CoreW at hq; unfold NmU NmV RkW; omega)) (.refl _) (.refl _) (Nat.le_refl _) fun _ _ => Nd.den_mem mn }


/-- **The driver does not see the names' memory.** -/
theorem FInv.names (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ NmV q → s'.mem q = s.mem q) (hnam : NamC C s'.mem fs.atoms nnm') :
    FInv hctx hA hX slot cmp B nnm' env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c := h.namesU hφ (fun q hq => hs q fun c => hq (.inl c)) hnam

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FInv.names
#print axioms ConPanqueque.Lift.Front.FInv.namesU
