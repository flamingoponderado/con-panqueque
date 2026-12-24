import ConPanqueque.NM.Reader

/-!
# NM/NodeRead: the readers of `is_proof` as walks of nodes and frames (PROOF-ARCH §21.3)

`readProofRb env v` (`NM/Reader.lean`) is con-leche's `proofPW` on the READBACK of the value.
The prototype does not build the readback: its `fast_class` walks the value, and for a thunk
or a λ-closure the node under the frame (`term_class_node`).  This file is that walk as a
pure function, and the equation with the reader on the readback:

* `nodePW env rd e i s k` — the head of the node `e`, `k` binders deep, under the level
  instance `i` and the slots `s`: a λ or `let` node to its body (`k + 1`), an application to
  its function, a bound variable below `k` unknown, a bound variable of the frame the reader
  `rd` on the slot's value, a constant (levels instantiated) / sort / `∀` / literal /
  projection node `headProofPW`;
* `valPW env n v` — `fast_class`: an application to its head, a thunk or λ-closure `nodePW`
  of its node, a constant `headProofPW`, a variable the type reader `typeSortV` of its type
  value, a sort / `∀`-closure / literal never a proof, a projection `headProofPW`;
* `nodePW_rb`, `valPW_rb` — **where the walk answers, its answer is `proofPW` of the
  readback** (the commuting of `proofPW` with `instantiateList` at depth `k`);
* `readProof_rb`, `readProof2_eq_rb` — the head reader of `NM/Reader.lean` agrees with the
  reader on the readback in BOTH answers, so `readProof2 = readProofRb` on good values;
* `readNode_rb`, `readNode_sound` — the node walk as a reader of `is_proof`.

No model: statements about pure functions.  The type side (`typeSortPW` of a variable's type
by a walk of the type VALUE beyond `typeSortV`'s three shapes) is not here; PROOF-ARCH §21.3
states it.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-- **The term reader on a node under a frame** (`term_class_node`), `k` binders deep; `rd`
reads a slot's value. -/
def nodePW (env : Env) (rd : Val → Option PropWhen) :
    Expr → Inst → List Val → Nat → Option PropWhen
  | .lam _ b, i, s, k => nodePW env rd b i s (k + 1)
  | .letE _ _ b, i, s, k => nodePW env rd b i s (k + 1)
  | .app f _, i, s, k => nodePW env rd f i s k
  | .bvar j, _, s, k =>
    if j < k then none
    else
      match s[j - k]? with
      | some v => rd v
      | none => none
  | .const c us, i, _, _ =>
    headProofPW env.find? env.findTable? ((Expr.const c us).instantiateLevelParams i.ps i.us)
  | .sort _, _, _, _ => some .never
  | .forallE _ _, _, _, _ => some .never
  | .lit _, _, _, _ => some .never
  | .proj S j _, _, _, _ => headProofPW env.find? env.findTable? (.proj S j (.sort .zero))
  | .fvar _ _, _, _, _ => none

/-- **The node walk commutes with the readback of the frame**: where it answers, the answer
is `proofPW` of the node instantiated by the slots' readbacks at depth `k`. -/
theorem nodePW_rb {env : Env} {rd : Val → Option PropWhen} {s : List Val} (hs : WFs s)
    (hrd : ∀ v ∈ s, ∀ pw, rd v = some pw →
      proofPW env.find? env.findTable? v.rb = some pw) :
    ∀ (e : Expr) (i : Inst) (k : Nat) (pw : PropWhen), nodePW env rd e i s k = some pw →
      proofPW env.find? env.findTable?
        ((e.instantiateLevelParams i.ps i.us).instantiateList (rbs s) k) = some pw := by
  intro e
  induction e with
  | lam ty b _ ihb =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW]
    exact ihb i (k + 1) pw h
  | letE ty v b _ _ ihb =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW]
    exact ihb i (k + 1) pw h
  | app f a ihf _ =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW]
    exact ihf i k pw h
  | bvar j =>
    intro i k pw h
    rw [nodePW] at h
    split at h
    · exact nomatch h
    · rename_i hjk
      split at h
      · rename_i v hv
        have hg : (rbs s)[j - k]? = some v.rb := by rw [rbs_getElem?, hv]; rfl
        have e1 : (Expr.bvar j).instantiateLevelParams i.ps i.us = .bvar j := by
          simp only [Expr.instantiateLevelParams]
        rw [e1, instantiateList_bvar_of_get (Nat.le_of_not_lt hjk) hg
          (rbs_closed _ hs _ (List.mem_of_getElem? hg))]
        exact hrd v (List.mem_of_getElem? hv) pw h
      · exact nomatch h
  | const c us =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW] at h ⊢
    exact h
  | sort u =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW, headProofPW]
    exact h
  | forallE ty b _ _ =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW, headProofPW]
    exact h
  | lit l =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW, headProofPW]
    exact h
  | proj S j e _ =>
    intro i k pw h
    rw [nodePW] at h
    simp only [Expr.instantiateLevelParams, Expr.instantiateList, proofPW, headProofPW] at h ⊢
    exact h
  | fvar l ty _ =>
    intro i k pw h
    rw [nodePW] at h
    exact nomatch h

/-- **The reader on a value, by its nodes and frames** (`fast_class`); the fuel bounds the
chain of heads and slots followed. -/
def valPW (env : Env) : Nat → Val → Option PropWhen
  | 0, _ => none
  | n + 1, .thunk e i s => nodePW env (valPW env n) e i s 0
  | n + 1, .lam _ b i s => nodePW env (valPW env n) b i s 1
  | n + 1, .app h _ => valPW env n h
  | _ + 1, .const c us => headProofPW env.find? env.findTable? (.const c us)
  | _ + 1, .var _ ty => typeSortV env ty
  | _ + 1, .sort _ => some .never
  | _ + 1, .pi _ _ _ _ => some .never
  | _ + 1, .lit _ => some .never
  | _ + 1, .proj s i _ => headProofPW env.find? env.findTable? (.proj s i (.sort .zero))
  | _ + 1, .dummy => none

/-- **Where the walk of the value answers, its answer is `proofPW` of the readback.** -/
theorem valPW_rb {env : Env} : ∀ (n : Nat) (v : Val), v.WF → v.Res env → v.Below d →
    ∀ pw, valPW env n v = some pw → proofPW env.find? env.findTable? v.rb = some pw
  | 0, _, _, _, _, _, h => by rw [valPW] at h; exact nomatch h
  | n + 1, v, hwf, hres, hbl, pw, h => by
    cases v with
    | dummy => rw [valPW] at h; exact nomatch h
    | thunk e i s =>
      rw [valPW] at h
      rw [Val.WF] at hwf
      rw [Val.Res] at hres
      rw [Val.Below] at hbl
      rw [Val.rb, clos]
      exact nodePW_rb hwf.2 (fun x hx pw' h' => valPW_rb n x (WFs_iff.mp hwf.2 x hx)
        (Ress_iff.mp hres.2 x hx) (Belows_iff.mp hbl.2 x hx) pw' h') e i 0 pw h
    | lam ty b i s =>
      rw [valPW] at h
      rw [Val.WF] at hwf
      rw [Val.Res] at hres
      rw [Val.Below] at hbl
      rw [Val.rb, clos_lam]
      simp only [proofPW]
      exact nodePW_rb hwf.2 (fun x hx pw' h' => valPW_rb n x (WFs_iff.mp hwf.2 x hx)
        (Ress_iff.mp hres.2 x hx) (Belows_iff.mp hbl.2 x hx) pw' h') b i 1 pw h
    | app hd args =>
      rw [valPW] at h
      rw [Val.WF] at hwf
      rw [Val.Res] at hres
      rw [Val.Below] at hbl
      rw [Val.rb, proofPW_mkAppN]
      exact valPW_rb n hd hwf.1.1 hres.1 hbl.1 pw h
    | const c us =>
      rw [valPW] at h
      rw [Val.rb]
      simpa only [proofPW] using h
    | var l ty =>
      rw [valPW] at h
      rw [Val.WF] at hwf
      rw [Val.Res] at hres
      rw [Val.Below] at hbl
      have hty : ty.GoodAt env l := ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2⟩
      rw [Val.rb]
      simpa only [proofPW, headProofPW] using typeSortV_sound hty h
    | sort u =>
      rw [valPW] at h
      rw [Val.rb]
      simpa only [proofPW, headProofPW] using h
    | pi ty b i s =>
      rw [valPW] at h
      rw [Val.rb, clos_forallE]
      simpa only [proofPW, headProofPW] using h
    | lit l =>
      rw [valPW] at h
      rw [Val.rb]
      simpa only [proofPW, headProofPW] using h
    | proj s i subj =>
      rw [valPW] at h
      rw [Val.rb]
      simp only [proofPW, headProofPW] at h ⊢
      exact h

/-- **The node-walk reader of `is_proof`** (`fast_class`). -/
def readNode (env : Env) (v : Val) : Option Bool := pwAns (valPW env readFuel v)

/-- **The node walk computes the reader on the readback** wherever it answers (both answers). -/
theorem readNode_rb {env : Env} {v : Val} (hv : v.GoodAt env d) {r : Bool}
    (h : readNode env v = some r) : readProofRb env v = some r := by
  unfold readNode at h
  unfold readProofRb
  cases hp : valPW env readFuel v with
  | none => rw [hp] at h; exact nomatch h
  | some pw => rw [hp] at h; rw [valPW_rb readFuel v hv.wf hv.res hv.below pw hp]; exact h

theorem readNode_sound {env : Env} (m : EnvModel V env) {v : Val} (hv : v.GoodAt env d)
    (h : readNode env v = some true) : PtAt m.M d v.rb :=
  readProofRb_sound m (readNode_rb hv h)

/-- **The head reader agrees with the reader on the readback, in both answers.** -/
theorem readProof_rb {env : Env} : ∀ (n : Nat) (v : Val), v.GoodAt env d → ∀ r : Bool,
    readProof env n v = some r → readProofRb env v = some r
  | 0, _, _, _, h => by rw [readProof] at h; exact nomatch h
  | n + 1, v, hv, r, h => by
    rw [readProof] at h
    split at h
    · rename_i hd args hs
      obtain ⟨hrb, hh, -⟩ := Val.spine?_good hv hs
      unfold readProofRb
      rw [hrb, proofPW_mkAppN]
      split at h
      · rw [Val.rb]; simpa only [proofPW] using h
      · rename_i l ty
        have hwf := hh.wf
        have hres := hh.res
        have hbl := hh.below
        rw [Val.WF] at hwf
        rw [Val.Res] at hres
        rw [Val.Below] at hbl
        have hty : ty.GoodAt env d :=
          ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩
        cases ht : typeSortV env ty with
        | none => rw [ht] at h; exact nomatch h
        | some pw =>
          rw [ht] at h
          rw [Val.rb]
          simp only [proofPW, headProofPW]
          rw [typeSortV_sound hty ht]; exact h
      · rw [Val.rb]
        simp only [proofPW, headProofPW] at h ⊢
        exact h
      · obtain rfl := Option.some.inj h
        rw [Val.rb]; rfl
      · obtain rfl := Option.some.inj h
        rw [Val.rb, clos_forallE]; rfl
      · obtain rfl := Option.some.inj h
        rw [Val.rb]; rfl
      · have := readProof_rb n _ hh r h
        unfold readProofRb at this
        exact this
      · have := readProof_rb n _ hh r h
        unfold readProofRb at this
        exact this
      · exact nomatch h
    · exact nomatch h

/-- **The readers of `is_proof` are the reader on the readback**: the head reader is a way to
compute it. -/
theorem readProof2_eq_rb {env : Env} {v : Val} (hv : v.GoodAt env d) :
    readProof2 env v = readProofRb env v := by
  unfold readProof2
  split
  · rename_i r hr
    exact (readProof_rb readFuel v hv r hr).symm
  · rfl

/-- The node walk is a way to compute `readProof2` where it answers. -/
theorem readNode_eq {env : Env} {v : Val} (hv : v.GoodAt env d) {r : Bool}
    (h : readNode env v = some r) : readProof2 env v = some r := by
  rw [readProof2_eq_rb hv]; exact readNode_rb hv h

end NM

#print axioms NM.valPW_rb
#print axioms NM.readProof2_eq_rb
#print axioms NM.readNode_eq
