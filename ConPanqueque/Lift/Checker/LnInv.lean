import ConPanqueque.Lift.Checker.LnBind
import ConPanqueque.Lift.Checker.NdInv

/-!
# a line of the export, for the driver

**`lnPost_finv`**: what the inline constructors leave (`LnPost`) carries the driver's invariant, with every term where it was and the new line's term at its index.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN absNRow NodesOK CtOK kindOf Bnd typeLeaf2 nodeRow)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

/-- `nd_mk` leaves the reader's words. -/
theorem mkF_prs {m m' : W → W} (hB0 : 2 ^ 31 ≤ B) (hB : B ≤ 4026531840) (h : MkF B m m') {q : W} (hq : Prs q) : m' q = m q := by
  have e1 : (68719478024 : W).toNat = 68719478024 := rfl
  have e2 : (68719478144 : W).toNat = 68719478144 := rfl
  unfold Prs at hq
  refine h q (fun c => ?_) (fun c => by have c := c.1; unfold Ph2 at c; omega) (fun c => by unfold InT at c; omega) (fun c => by rw [c] at hq; omega) (fun c => by rw [c] at hq; omega)
  rcases c with ((c | c | c | c) | c) | c | c
  · rcases c with rfl | rfl | c | c
    · revert hq; decide
    · revert hq; decide
    · omega
    · have := ownPS c; omega
  · unfold InArg at c; omega
  · omega
  · subst c; revert hq; decide
  · omega
  · rcases c with rfl | rfl | rfl <;> revert hq <;> decide
  · subst c; revert hq; decide

/-- **What a line writes**, but for the reader's words and the nodes. -/
def LnF (B : Nat) (m m' : W → W) : Prop := ∀ q, ¬ Prs q → ¬ Ph1 q → ¬ Ph2 B q → ¬ InT q → q ≠ 68719478024 → q ≠ 68719478144 → ¬ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 32) → m' q = m q

/-- **After a line of the export**: the invariant, every term where it was, and the term `t` at the line's index `i`. -/
def LnNew (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (b : W) (s : St σ) (I : IdMap)
    (fs g : State) (l : List (Nat × Nat)) (c : Lsp) (t : Expr) (i : Nat) (s' : St σ) : Prop :=
  ∃ w slot' B' K nn' ty' N' ns', FInv hctx hA hX slot' cmp B' nnm env { S with fe := s'.mem, keep := K } Lp Rl nn' ty' b s' (reN I N') (withNs fs ns') g l c ∧ B ≤ B' ∧ S.keep ≤ K ∧
    (∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ns'[n]? = some e) ∧ (∀ n, n < nn → N' n = I.N n) ∧ (∀ N t, Den C s.mem fs.atoms B N t → Den C s'.mem fs.atoms B' N t) ∧ Den C s'.mem fs.atoms B' w t ∧
    LnF B s.mem s'.mem ∧ LnX C s.mem s'.mem i w

theorem view_mono {A : Atoms} {D D' : W → Expr → Prop} {N a b c : W} {k : Nat} {t : Expr} (h : View A D N a b c k t) (f : ∀ N t, D N t → D' N t) : View A D' N a b c k t := by
  cases h with
  | bvar e h => exact .bvar e h
  | sort e h h1 => exact .sort e h h1
  | const e e' h h1 h2 => exact .const e e' h h1 h2
  | app o1 o2 h1 h2 => exact .app o1 o2 (f _ _ h1) (f _ _ h2)
  | lam o1 o2 h1 h2 => exact .lam o1 o2 (f _ _ h1) (f _ _ h2)
  | pi o1 o2 h1 h2 => exact .pi o1 o2 (f _ _ h1) (f _ _ h2)
  | letE o1 o2 o3 h1 h2 h3 => exact .letE o1 o2 o3 (f _ _ h1) (f _ _ h2) (f _ _ h3)
  | lit e e' h1 h2 h3 h4 => exact .lit e e' h1 h2 h3 h4
  | proj e e' h1 h2 o h => exact .proj e e' h1 h2 o (f _ _ h)
  | fvar e h o h1 => exact .fvar e h o (f _ _ h1)

theorem prF_p {m m' : W → W} (h : PrF m m') : PStep m m' := .scr fun q hq => h q fun x => hq (.inr (.inr (.inr x)))

theorem FInv.bnd (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : 2 ^ 31 ≤ B ∧ B ≤ 4026531840 := by
  obtain ⟨cnt, _, _, _, _, _, rfl, hM⟩ := h.ndm
  have := hM.t.tab.cap; omega

/-- The invariant ignores the reader's words. -/
theorem FInv.prs (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hm : PrF s.mem s'.mem) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c :=
  h.step hφ (prF_p hm) (h.fr.scr hA (by have := h.bnd; omega) fun q hq => hm q fun x => hq (.inr (.inr (.inr x))))

/-- **From the constructors' result to the driver's invariant.** -/
theorem lnPost_finv {cnt : Nat} {ps : Nat → List W} {n P : Nat} {k : Nat} {a b1 c1 : W} {t : Expr} {i : Nat} (h : FInv hctx hA hX slot cmp (2 ^ 31 + 16 * cnt) nnm env S Lp Rl nn ty b s I fs g l c)
    (h0 : 0 < cnt) (hv : View fs.atoms (Den C s.mem fs.atoms (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (hp : LnPost C fs.atoms env cnt ps n P k a b1 c1 t i s s') : LnNew hctx hA hX cmp (2 ^ 31 + 16 * cnt) nnm env S Lp Rl nn b s I fs g l c t i s' := by
  obtain ⟨w, m0, κ, hm, hp, hx⟩ := hp
  have h27 : cnt ≤ 117440512 := by have := h.bnd; omega
  have h1 := FInv.prs (s' := ⟨m0, κ, s.ffi⟩) h (.refl _) hm
  obtain ⟨slot', B', K, nn', ty', N', ns', r1, r2, r3, r4, r5, r6, r7, r8⟩ := h1.node rfl h0 h27 (view_mono hv fun _ _ d => d.prs hm) hk hcn hp
  exact ⟨w, slot', B', K, nn', ty', N', ns', r1, r2, r3, r4, r5, fun N t d => r6 N t (d.prs hm), r7, fun q q1 q2 q3 q4 q5 q6 _ => (r8 q q2 (fun x => q3 x.1) q4 q5 q6).trans (hm q q1), hx⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.lnPost_finv
