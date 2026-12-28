import ConPanqueque.Lift.Trial.PinCv

/-!
# Trial: the comparisons with the pinned constants

`CtView`: what the rows of the table of constants say of the environment.  **`matches_wp`**, **`stored_wp`**: a nonzero answer of `px_matches` / `px_stored` is con-leche's
`ConstantVal.matchesPin` at the record / at the stored constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche ConLeche.Model
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN NodesOK CtOK CtOK' kindOf NR)

variable {σ : Type}

/-- The address of a constant's row. -/
abbrev RW' (w : W) : W := 94489280512 + w <<< (7 : Nat)

/-- What the row `w` says of the constant `ci`. -/
structure RowV (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn : Nat) (nl : Nat → List Name → Prop) (w : W) (ci : ConstantInfo) : Prop where
  lps : ∃ q, ld32 C m (RW' w + 12) = some (nw q) ∧ q < 2 ^ 32 ∧ nl q ci.toConstantVal.levelParams
  ty : ∃ t, t < nn ∧ ld32 C m (RW' w + 4) = some (I.N t) ∧ absN A ns t = ci.toConstantVal.type
  ctor : ∀ cv np nf ind, ci = .ctorInfo cv np nf ind → np < 2 ^ 32 ∧ nf < 2 ^ 32 ∧ ld32 C m (RW' w + 36) = some (nw np) ∧ ld32 C m (RW' w + 40) = some (nw nf)
  recr : ∀ cv mi rp k rs, ci = .recInfo cv mi rp k rs → mi < 2 ^ 32 ∧ rp < 2 ^ 32 ∧ ld32 C m (RW' w + 48) = some (nw mi) ∧ ld32 C m (RW' w + 52) = some (nw rp)
  nlps : ld32 C m (RW' w + 16) = some (nw ci.toConstantVal.levelParams.length) ∧ ci.toConstantVal.levelParams.length < 2 ^ 32

/-- **The table of constants, read.** -/
def CtView (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn : Nat) (env : Env) (nl : Nat → List Name → Prop) : Prop :=
  ∀ c, c < 2 ^ 27 → ∃ w, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C m (RW' w) = some (nw (kindOf (env.find? (A.name c)))) ∧
    ∀ ci, env.find? (A.name c) = some ci → RowV C m A ns I nn nl w ci

theorem kindOf_lt (o : Option ConstantInfo) : kindOf o < 8 := by
  cases o with
  | none => decide
  | some c => cases c <;> simp [kindOf]

/-- The view of the front end's table. -/
theorem ctView_of {C : Ctx} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {m : W → W} {I : IdMap} {A : Atoms} {ns : Array NEnt} {ct : CTab} {cfg : LitCfg} {env : Env}
    (h : CtTab C S Lp Rl nn m I A ct) (hc : CtOK' env ct cfg A ns) (hS : ∀ p ps, S p ps → p < 2 ^ 32) : CtView C m A ns I nn env S.nm := fun c hcn => by
  obtain ⟨w, w1, q⟩ := h c hcn
  refine ⟨w, w1, by rw [← hc.kind c]; exact q.kind.1, fun ci hci => ?_⟩
  obtain ⟨g1, g2, -, g4, -, -⟩ := hc.gen c ci hci
  have k := hc.kind c
  rw [hci] at k
  have k0 : (ct c).kind ≠ 0 := by rw [k]; cases ci <;> simp [kindOf]
  obtain ⟨-, -, t1, t2⟩ := q.gen k0
  refine ⟨⟨_, q.lps.1, hS _ _ q.lps.2, by rw [← g1]; exact q.lps.2⟩, ⟨_, t2, t1, g4⟩, ?_, ?_, by rw [← g2]; exact q.nlps⟩
  · rintro cv np nf ind rfl
    obtain ⟨e1, e2, -⟩ := hc.ctor c cv np nf ind hci
    have a := q.ctor k
    have b := q.ctnf k
    rw [e1] at a; rw [e2] at b
    exact ⟨a.1, b.1, a.2.2.1, b.2⟩
  · rintro cv mi rp k' rs rfl
    obtain ⟨-, -, e1, e2, -⟩ := hc.recr c cv mi rp k' rs hci
    have a := q.recu k
    rw [e1, e2] at a
    exact ⟨a.1, by have := a.2.1; have := a.1; omega, a.2.2.2.1, a.2.2.2.2.1⟩

theorem matchesPin_of {cv p : ConstantVal} (h1 : cv.name = p.name) (h2 : cv.levelParams = p.levelParams) (h3 : cv.type = p.type) : ConstantVal.matchesPin cv p = true := by
  unfold ConstantVal.matchesPin; rw [h1, h2, h3]; simp

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {ns : Array NEnt} {I : IdMap} {nn nnm : Nat} {nl : Nat → List Name → Prop} {s : St σ} {env : Env}

/-- A test that leaves the memory alone. -/
abbrev PureP (s : St σ) (P : W → Prop) (r : W) (s' : St σ) : Prop := s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ P r

/-- **`px_matches`.** -/
theorem matches_wp {k : W} {p cv : ConstantVal} {c tn : Nat} {lpp nlp : W} {L : List W} (hp : PinRow C s.mem A ns I nn nnm nl (300647841792 + k <<< (4 : Nat)) p)
    (hl : ∀ q ps, nl q ps → NmL C s.mem A q ps) (hbd : nnm ≤ 2 ^ 27) (hc : c < 2 ^ 27) (hn : A.name c = cv.name) (hL : IdA C s.mem lpp L) (hln : nlp.toNat = L.length)
    (hlps : nms A L = cv.levelParams) (hpl : p.levelParams.length < 2 ^ 32) (ht : tn < nn) (hty : absN A ns tn = cv.type) (hI : ∀ i j, i < nn → j < nn → I.N i = I.N j → i = j) :
    wp (Nm.l_px_matches C (nw c) lpp nlp (I.N tn) k) (PureP s fun r => r ≠ 0 → ConstantVal.matchesPin cv p = true) X s := by
  obtain ⟨⟨i, i1, i2, i3⟩, ⟨q, q1, q2, q3⟩, ⟨t, t1, t2, t3⟩, g⟩ := hp
  have hL64 : L.length < 2 ^ 64 := by have := hL.1; omega
  dsimp only [Nm.l_px_matches, Nm.s_px_matches]
  refine wp_ev i2 (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun h => absurd rfl h⟩) fun e1 => wp_ev g (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun h => absurd rfl h⟩) fun e2 => wp_ev q1 ?_))
  have e1 : c = i := nw_inj (by omega) (by omega) (Classical.byContradiction e1)
  have e2 : L.length = p.levelParams.length := by
    have e2 := Classical.byContradiction e2
    rw [← hln, e2, nw_toNat hpl]
  have lt : ∀ i, i ≤ L.length → (nw i < nlp ↔ i < L.length) := fun i hi => by rw [BitVec.lt_def, hln, nw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sc : ∀ i, nw i + 1 = nw (i + 1) := fun i => by unfold nw; bv_omega
  refine wp_retS (wp_seqS (wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j, j ≤ L.length ∧ vs = [nw j, nw q, nw c, lpp, nlp, I.N tn, k] ∧
    ∀ (x : Nat) (h : x < L.length), x < j → p.levelParams[x]? = some (A.name L[x].toNat)) ?_ ⟨rfl, rfl, 0, Nat.zero_le _, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩))
  rintro vs s1 ⟨m1, f1, j, hj, rfl, hin⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · nrm at z
    have hlt : ¬ j < L.length := fun h => by rw [ite_eq_left ((lt j hj).2 h)] at z; exact absurd z (by decide)
    refine wp_ev (a := I.N t) (by show ld32 C s1.mem _ = _; rw [m1]; exact t2) (wp_pure ⟨m1, f1, fun z => ?_⟩)
    have e3 : tn = t := hI _ _ ht t1 (Classical.byContradiction fun h => z (ite_eq_right h))
    refine matchesPin_of (by rw [← hn, e1, i3]) ?_ (by rw [← hty, e3, t3])
    rw [← hlps]
    refine List.ext_getElem? fun x => ?_
    by_cases hx : x < L.length
    · rw [hin x hx (by omega)]; simp [nms, hx]
    · rw [List.getElem?_eq_none (by simp [nms]; omega), List.getElem?_eq_none (by omega)]
  nrm at z
  have hlt : j < L.length := Classical.byContradiction fun h => z (ite_eq_right fun h' => h ((lt j hj).1 h'))
  nrm
  obtain ⟨-, ⟨-, e⟩ | ⟨-, k', k1, k2, -, k4, k5⟩⟩ := hl _ _ q3
  · rw [e] at e2; simp at e2; rw [e2] at hlt; simp at hlt
  have hk : j < k'.l.length := by rw [k5, List.length_map] at e2; omega
  have hkj := k1.el j _ (List.getElem?_eq_getElem hk)
  have h28 := k4 _ (List.getElem_mem hk)
  refine wp_ev (a := L[j]) (by show ld32 C s1.mem _ = _; rw [m1]; exact hL.2 j hlt) (wp_ev (a := nw k'.off) (by show ld32 C s1.mem _ = _; rw [m1]; exact k1.w0)
    (wp_ev (a := nw k'.l[j]) (by
      show ld32 C s1.mem _ = _
      rw [m1, show nw k'.off + nw j = nw (k'.off + j) by unfold nw; bv_omega]; exact hkj.1)
    (wp_ite (fun _ => wp_pure ⟨m1, f1, fun h => absurd rfl h⟩) fun e => wp_pure ⟨m1, f1, j + 1, hlt, by rw [← sc], fun x hx h => ?_⟩)))
  by_cases ex : x = j
  · subst ex
    rw [Classical.byContradiction e, nw_toNat (by omega), k5, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  · exact hin x hx (by omega)

/-- **`px_stored`.** -/
theorem stored_wp {a k kd : W} {p : ConstantVal} (hp : PinRow C s.mem A ns I nn nnm nl (300647841792 + k <<< (4 : Nat)) p) (hv : CtView C s.mem A ns I nn env nl)
    (hcell : ∃ i, i < nnm ∧ ld64 C s.mem a = some (nw i) ∧ A.name i = p.name) (hu : ∀ q ps ps', nl q ps → nl q ps' → ps = ps') (hbd : nnm ≤ 2 ^ 27)
    (hkd : kd ≠ 0) (hN : ∀ n ci, env.find? n = some ci → ci.toConstantVal.name = n) (hI : ∀ i j, i < nn → j < nn → I.N i = I.N j → i = j) :
    wp (Nm.l_px_stored C a kd k) (PureP s fun r => r ≠ 0 → ∃ ci w i, env.find? p.name = some ci ∧ nw (kindOf (some ci)) = kd ∧ ConstantVal.matchesPin ci.toConstantVal p = true ∧
      ld64 C s.mem a = some (nw i) ∧ ld32 C s.mem (98784247808 + nw i <<< (2 : Nat)) = some w ∧ RowV C s.mem A ns I nn nl w ci) X s := by
  obtain ⟨⟨i, i1, i2, i3⟩, ⟨q, q1, q2, q3⟩, ⟨t, t1, t2, t3⟩, -⟩ := hp
  obtain ⟨c, c1, c2, c3⟩ := hcell
  obtain ⟨w, w1, w2, w3⟩ := hv c (by omega)
  dsimp only [Nm.l_px_stored, Nm.s_px_stored]
  refine wp_ev c2 (wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun h => absurd rfl h⟩) fun e1 => wp_ev i2 (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun h => absurd rfl h⟩) fun e2 => ?_))))
  have e1 := Classical.byContradiction e1
  rw [c3] at e1 w3
  cases hf : env.find? p.name with
  | none => rw [hf] at e1; exact absurd e1.symm hkd
  | some ci =>
    rw [hf] at e1
    have r := w3 ci hf
    obtain ⟨l, l1, l2, l3⟩ := r.lps
    obtain ⟨u, u1, u2, u3⟩ := r.ty
    refine wp_ev w1 (wp_ev l1 (wp_ev q1 (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun h => absurd rfl h⟩) fun e3 => wp_ev w1 (wp_ev u2 (wp_ev t2 (wp_pure ⟨rfl, rfl, fun z => ?_⟩))))))
    have e3 : l = q := nw_inj (by omega) (by omega) (Classical.byContradiction e3)
    have e4 : u = t := hI _ _ u1 t1 (Classical.byContradiction fun h => z (ite_eq_right h))
    exact ⟨ci, w, c, rfl, e1, matchesPin_of (hN _ _ hf) (hu l _ _ l3 (e3 ▸ q3)) (by rw [← u3, e4, t3]), c2, w1, r⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.matches_wp
#print axioms ConPanqueque.Lift.Front.stored_wp
#print axioms ConPanqueque.Lift.Front.ctView_of
