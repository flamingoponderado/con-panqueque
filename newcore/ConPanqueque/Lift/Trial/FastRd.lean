import ConPanqueque.Lift.Trial.FastStb
import ConPanqueque.Lift.Trial.CertsTop

/-!
# Trial: reading classes: the node loops, `head_type_class` and `var_applied_class`

`CRes P x s'`: the class `x` (0 no answer, 1 a proof, 2 no proof) of a reader whose answer in the model satisfies `P`.  **`head_wp`** and
**`var_wp`**: the two readers that end in a level.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State M NRec VRec NEnt FRec nodeRow rowD frLookup peelN sortOf peelSort stripPi stripApp domAt mbind atomM
  zcl2 headTC2 varTC2 resAt finst rowD_of VOK)

variable {σ : Type}

/-! ### Tags of nodes -/

def tagN : NRec → Nat
  | .bvar _ => 1
  | .sort _ => 2
  | .const _ _ => 3
  | .app _ _ _ => 4
  | .lam _ _ => 5
  | .pi _ _ => 6
  | .letE _ _ _ => 7
  | .lit k _ => k + 6
  | .proj _ _ _ => 12

theorem NRow.tg {C : Ctx} {m : W → W} {I : IdMap} {nn : Nat} {N : W} {r : NRec} (h : NRow C m I nn N r) :
    ld8 C m (N <<< (4 : Nat) + 12) = some (nw (tagN r)) ∧ tagN r < 13 ∧ ∀ k x, r = .lit k x → 2 ≤ k ∧ k ≤ 5 := by
  cases r with
  | lit k x => exact ⟨h.1, by have := h.2.2.1; show k + 6 < 13; omega, fun k' x' e => by injection e with e1 _; subst e1; exact ⟨h.2.1, h.2.2.1⟩⟩
  | _ => exact ⟨h.1, by simp only [tagN]; decide, fun _ _ e => nomatch e⟩

theorem nw_lit {a b : Nat} (ha : a < 13) (hb : b < 13) : nw a = nw b ↔ a = b := ⟨fun q => nw_inj (by omega) (by omega) q, fun q => by rw [q]⟩

/-- The class of an answer. -/
def tri : Option Bool → W
  | none => 0
  | some true => 1
  | some false => 2

theorem tri_inj {a b : Option Bool} (h : tri a = tri b) : a = b := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> first | rfl | exact absurd h (by decide)

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

theorem EPre.nsz (h : EPre L T nn ty b s I fs) : fs.nodes.size = nn ∧ nn ≤ 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  exact ⟨hp.evm.nod.sz, hp.evm.nod.cap⟩

/-- A node: its row, and the words of it. -/
theorem EPre.node (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : ∃ e, fs.nodes[n]? = some e ∧ nodeRow fs n = some e.row ∧
    NRow C s.mem I nn (I.N n) e.row ∧ (∀ m ∈ e.row.kids, m < n) ∧ e.row.AtomsOK fs.atoms := by
  obtain ⟨e, he⟩ := NM.L2.get_of_lt (xs := fs.nodes) (i := n) (by rw [h.nsz.1]; exact hn)
  exact ⟨e, he, by unfold NM.L2.nodeRow; rw [he]; rfl, h.nrow he, h.wf.nodes.kids n e he, h.wf.nodes.atoms n e he⟩

/-! ### The loops -/

/-- `while NTAG(t) == N_PI { t = NB(t); d = d + 1 }` -/
theorem strip_pi_wp (h : EPre L T nn ty b s I fs) {n d : Nat} (hn : n < nn) (K : W → W → List W) {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hc : ∀ N D s, cond (K N D) s = (ld8 C s.mem (N <<< (4 : Nat) + 12)).bind fun x => some (if x = 6 then 1 else 0))
    (hb : ∀ N D, body (K N D) = PM.ev (fun s => ld32 C s.mem (N <<< (4 : Nat) + 4)) fun v => PM.pure (.norm (K v (D + 1)))) {Q : SR → St σ → Prop}
    (hQ : ∀ s' n' d', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → stripPi fs (n + 1) n d = (n', d') → n' ≤ n → d' ≤ d + n → Q (.norm (K (I.N n') (nw d'))) s') :
    wp (PM.while cond body (K (I.N n) (nw d))) Q X s := by
  refine wp_while (fun vs s' => ∃ k n1 d1, vs = K (I.N n1) (nw d1) ∧ n1 < k ∧ n1 ≤ n ∧ n1 + d1 ≤ n + d ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧
    stripPi fs k n1 d1 = stripPi fs (n + 1) n d) ?_ ⟨n + 1, n, d, rfl, Nat.lt_succ_self _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, Nat.le_refl _, rfl⟩
  rintro _ s1 ⟨k, n1, d1, rfl, hk, hle, hsum, m1, f1, c1, e⟩
  obtain ⟨en, -, hr, hw, hkid, -⟩ := h.node (n := n1) (by omega)
  obtain ⟨t1, t2, t3⟩ := hw.tg
  rw [← m1] at t1 hw
  refine ⟨if nw (tagN en.row) = 6 then 1 else 0, by rw [hc, t1]; rfl, fun q => ?_, fun q => ?_⟩
  · have ne : ∀ a b, en.row ≠ .pi a b := fun a b e => by rw [e] at q; exact absurd (show (1 : W) = 0 from q) (by decide)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine hQ s1 n1 d1 m1 f1 c1 ?_ hle (by omega)
    rw [← e, stripPi, hr]
    split
    · rename_i q; injection q with q; exact absurd q (ne _ _)
    · rfl
  · have q : nw (tagN en.row) = nw 6 := Decidable.byContradiction fun q2 => q (ite_eq_right q2)
    have q := (nw_lit t2 (by decide)).mp q
    obtain ⟨a, b', er⟩ : ∃ a b, en.row = .pi a b := by
      cases z : en.row with
      | pi a b => exact ⟨a, b, rfl⟩
      | lit k x => rw [z] at q; have := t3 k x z; simp only [tagN] at q; omega
      | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
    rw [er] at hw hkid hr
    have hb' := hkid b' (by simp [NM.L2.NRec.kids])
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hb]
    refine wp_ev (a := I.N b') (by exact hw.2.2.1) (wp_pure ⟨k, b', d1 + 1, by rw [show nw d1 + 1 = nw (d1 + 1) from (BitVec.ofNat_add _ _).symm], by omega, by omega, by omega, m1, f1,
      Nat.le_trans (Nat.sub_le _ _) c1, ?_⟩)
    rw [← e, stripPi.eq_2 fs n1 d1 k, hr]

/-- `while NTAG(h) == N_APP { h = NA(h); n = n + 1 }` -/
theorem strip_app_wp (h : EPre L T nn ty b s I fs) {n d : Nat} (hn : n < nn) (K : W → W → List W) {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hc : ∀ N D s, cond (K N D) s = (ld8 C s.mem (N <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then 1 else 0))
    (hb : ∀ N D, body (K N D) = PM.ev (fun s => ld32 C s.mem (N <<< (4 : Nat))) fun v => PM.pure (.norm (K v (D + 1)))) {Q : SR → St σ → Prop}
    (hQ : ∀ s' n' d', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → stripApp fs (n + 1) n d = (n', d') → n' ≤ n → d' ≤ d + n → Q (.norm (K (I.N n') (nw d'))) s') :
    wp (PM.while cond body (K (I.N n) (nw d))) Q X s := by
  refine wp_while (fun vs s' => ∃ k n1 d1, vs = K (I.N n1) (nw d1) ∧ n1 < k ∧ n1 ≤ n ∧ n1 + d1 ≤ n + d ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧
    stripApp fs k n1 d1 = stripApp fs (n + 1) n d) ?_ ⟨n + 1, n, d, rfl, Nat.lt_succ_self _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, Nat.le_refl _, rfl⟩
  rintro _ s1 ⟨k, n1, d1, rfl, hk, hle, hsum, m1, f1, c1, e⟩
  obtain ⟨en, -, hr, hw, hkid, -⟩ := h.node (n := n1) (by omega)
  obtain ⟨t1, t2, t3⟩ := hw.tg
  rw [← m1] at t1 hw
  refine ⟨if nw (tagN en.row) = 4 then 1 else 0, by rw [hc, t1]; rfl, fun q => ?_, fun q => ?_⟩
  · have ne : ∀ a b c, en.row ≠ .app a b c := fun a b c e => by rw [e] at q; exact absurd (show (1 : W) = 0 from q) (by decide)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine hQ s1 n1 d1 m1 f1 c1 ?_ hle (by omega)
    rw [← e, stripApp, hr]
    split
    · rename_i q; injection q with q; exact absurd q (ne _ _ _)
    · rfl
  · have q : nw (tagN en.row) = nw 4 := Decidable.byContradiction fun q2 => q (ite_eq_right q2)
    have q := (nw_lit t2 (by decide)).mp q
    obtain ⟨a, b', c', er⟩ : ∃ a b c, en.row = .app a b c := by
      cases z : en.row with
      | app a b c => exact ⟨a, b, c, rfl⟩
      | lit k x => rw [z] at q; have := t3 k x z; simp only [tagN] at q; omega
      | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
    rw [er] at hw hkid hr
    have hb' := hkid a (by simp [NM.L2.NRec.kids])
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hb]
    refine wp_ev (a := I.N a) (by exact hw.2.1) (wp_pure ⟨k, a, d1 + 1, by rw [show nw d1 + 1 = nw (d1 + 1) from (BitVec.ofNat_add _ _).symm], by omega, by omega, by omega, m1, f1,
      Nat.le_trans (Nat.sub_le _ _) c1, ?_⟩)
    rw [← e, stripApp.eq_2 fs n1 d1 k, hr]

theorem nwi {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : nw a = nw b) : a = b := by
  have h := congrArg BitVec.toNat h
  simp only [nw, BitVec.toNat_ofNat] at h; omega

theorem nw_pred {n : Nat} (_h : n + 1 < 2 ^ 64) : nw (n + 1) - 1 = nw n := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega

/-- `while n { if NTAG(t) != N_PI { return 0; } t = NB(t); n = n - 1; }` -/
theorem peelPi_wp (h : EPre L T nn ty b s I fs) {t n : Nat} (ht : t < nn) (hn : n < 2 ^ 33) (K : W → W → List W) {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hc : ∀ N D s, cond (K N D) s = some D)
    (hb : ∀ N D, body (K N D) = PM.ev (fun s => ld8 C s.mem (N <<< (4 : Nat) + 12)) fun v => if v ≠ 6 then PM.pure (.retv 0) else
      PM.ev (fun s => ld32 C s.mem (N <<< (4 : Nat) + 4)) fun v => PM.pure (.norm (K v (D - 1)))) {Q : SR → St σ → Prop}
    (hQ : ∀ s' t', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → peelN fs n t = some t' → t' < nn → Q (.norm (K (I.N t') 0)) s')
    (hQ0 : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → peelN fs n t = none → Q (.retv 0) s') :
    wp (PM.while cond body (K (I.N t) (nw n))) Q X s := by
  refine wp_while (fun vs s' => ∃ k t1, vs = K (I.N t1) (nw k) ∧ k ≤ n ∧ t1 < nn ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧
    peelN fs k t1 = peelN fs n t) ?_ ⟨n, t, rfl, Nat.le_refl _, ht, rfl, rfl, Nat.le_refl _, rfl⟩
  rintro _ s1 ⟨k, t1, rfl, hk, hlt, m1, f1, c1, e⟩
  refine ⟨nw k, hc _ _ _, fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = 0 := nwi (by omega) (by decide) q
    exact hQ s1 t1 m1 f1 c1 e.symm hlt
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    have : k ≠ 0 := fun e => q (by rw [e]; rfl)
    omega⟩
  obtain ⟨en, -, hr, hw, hkid, -⟩ := h.node hlt
  obtain ⟨u1, u2, u3⟩ := hw.tg
  rw [← m1] at u1 hw
  rw [hb]
  refine wp_ev (a := nw (tagN en.row)) (by exact u1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · refine hQ0 _ m1 f1 (Nat.le_trans (Nat.sub_le _ _) c1) ?_
    rw [← e, peelN, hr]
    split
    · rename_i z; injection z with z; rw [z] at q; exact absurd rfl q
    · rfl
  · have q := (nw_lit u2 (by decide)).mp (show nw (tagN en.row) = nw 6 from Decidable.byContradiction q)
    obtain ⟨a, b', er⟩ : ∃ a b, en.row = .pi a b := by
      cases z : en.row with
      | pi a b => exact ⟨a, b, rfl⟩
      | lit k x => rw [z] at q; have := u3 k x z; simp only [tagN] at q; omega
      | _ => rw [z] at q; exact absurd q (by simp only [tagN]; decide)
    rw [er] at hw hkid hr
    have hb' := hkid b' (by simp [NM.L2.NRec.kids])
    refine wp_ev (a := I.N b') (by exact hw.2.2.1) (wp_pure ⟨k, b', by rw [nw_pred (by omega)], by omega, by omega, m1, f1, Nat.le_trans (Nat.sub_le _ _) c1, ?_⟩)
    rw [← e, peelN.eq_2, hr]

/-! ### The end in a level -/

/-- The class of a level: the flag of its row. -/
def ZclAt (L : LvlSvc σ C ops X) (cmp : LvlCmp) : Prop :=
  ∀ (m : W → W) (a : Atoms) (l : Nat), L.Rep m a → l < a.nl → ∃ y, ld8 C m (86973087744 + nw l <<< (4 : Nat) + 9) = some y ∧
    2 - (y >>> (1 : Nat) &&& 1) = tri (some (cmp.zero a l))

/-- What a reader of classes gives. -/
def CRes (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (P : Option Bool → State → Prop) (x : W) (s' : St σ) : Prop :=
  ERes L T nn ty b s.mem s.ffi I fs (fun r fs' _ => P r fs' ∧ x = tri r) s'

theorem CRes.now (h : EPre L T nn ty b s I fs) {P : Option Bool → State → Prop} {r : Option Bool} (hP : P r fs) {s' : St σ} (hm : s'.mem = s.mem) (hf : s'.ffi = s.ffi) :
    CRes L T nn ty b s I fs P (tri r) s' := ⟨r, fs, I, ty, ⟨hP, rfl⟩, (EStep.refl h).at hm hf⟩

theorem mbind_eq {α β : Type} {m : M α} {f : α → M β} {s s1 : State} {a : α} (h : m s = .ok (a, s1)) : mbind m f s = f a s1 := by unfold mbind; rw [h]
theorem atomM_eq {f : Atoms → Except NM.L2.Err (Nat × Atoms)} {s : State} {l : Nat} {a' : Atoms} (h : f s.atoms = .ok (l, a')) :
    atomM f s = .ok (l, { s with atoms := a' }) := by unfold atomM; rw [h]

/-- `return ZCLASS(linst(u, i))` -/
theorem zcl_wp (hops : ops.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (h : EPre L T nn ty b s I fs) {u i : Nat} (hu : u < fs.atoms.nl) (hi : i < fs.atoms.nin)
    {P : Option Bool → State → Prop} (hP : ∀ r fs', zcl2 ops cmp u i fs = .ok (r, fs') → P r fs') {Q : SR → St σ → Prop}
    (hQ : ∀ x s', CRes L T nn ty b s I fs P x s' → Q (.retv x) s') :
    wp ((Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [nw u, nw i]).call (fun w => PM.ev (fun s => ld8 C s.mem (86973087744 + w <<< (4 : Nat) + 9)) fun y =>
      PM.pure (.retv (2 - (y >>> (1 : Nat) &&& 1)))) PM.throw) Q X s := by
  refine wp_callC (N := s.clock) (Nat.le_refl _) (fun _ => linst_eng hops hV h.dec hu hi) ?_
  rintro _ s1 - ⟨l, a1, ty1, y1, rfl, y2, y3, y4, y5⟩
  have y5 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I { fs with atoms := a1 } := y5
  obtain ⟨y, z1, z2⟩ := hZ _ _ l y5.pre.lrep y4
  refine wp_ev (a := y) (by exact z1) (wp_pure (hQ _ _ ⟨some (cmp.zero a1 l), _, I, ty1, ⟨hP _ _ ?_, z2⟩, y5⟩))
  unfold zcl2; exact mbind_eq (atomM_eq y1)

/-! ### `head_type_class` -/

/-- **The row of any constant.** -/
def GenRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind ≠ 0 →
    ∃ w p, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw (fs.ct c).nlps) ∧
      (fs.ct c).nlps < 2 ^ 32 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some (nw p) ∧ (∀ ls, ls < fs.atoms.nls → IP s.mem fs.atoms p (fs.ct c).lps ls) ∧
      ((fs.ct c).res = none → ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 24) = some 4294967295) ∧
      (∀ rs, (fs.ct c).res = some rs → ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < fs.atoms.nl) ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some (I.N (fs.ct c).ty) ∧ (fs.ct c).ty < nn

/-- The stored arity counts leading `∀`s of the type. -/
def ArOK (fs : State) : Prop := ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → ∀ n, n ≤ (fs.ct c).arity → ∃ t, peelN fs n (fs.ct c).ty = some t

theorem peelN_step {fs : State} : ∀ k n t, peelN fs (k + 1) n = some t → ∃ a b, nodeRow fs n = some (.pi a b) ∧ peelN fs k b = some t := fun k n t h => by
  rw [peelN] at h
  split at h
  · rename_i a b e; exact ⟨a, b, e, h⟩
  · exact nomatch h

theorem sort_node (h : EPre L T nn ty b s I fs) {t : Nat} (ht : t < nn) : ∃ en : NEnt, nodeRow fs t = some en.row ∧ ld8 C s.mem (I.N t <<< (4 : Nat) + 12) = some (nw (tagN en.row)) ∧
    ((nw (tagN en.row) ≠ 2 ∧ sortOf fs t = none) ∨ ∃ u, nw (tagN en.row) = 2 ∧ sortOf fs t = some u ∧ ld32 C s.mem (I.N t <<< (4 : Nat)) = some (nw u) ∧ u < fs.atoms.nl) := by
  obtain ⟨en, -, hr, hw, -, ha⟩ := h.node ht
  obtain ⟨u1, u2, u3⟩ := hw.tg
  refine ⟨en, hr, u1, ?_⟩
  unfold NM.L2.sortOf
  rw [hr]
  cases z : en.row with
  | sort u => rw [z] at hw ha; exact .inr ⟨u, rfl, rfl, hw.2.1, ha⟩
  | lit k x => have := u3 k x z; exact .inl ⟨fun q => by have := (nw_lit (b := 2) (by simp only [tagN]; omega) (by decide)).mp q; simp only [tagN] at this; omega, rfl⟩
  | _ => exact .inl ⟨by simp only [tagN]; decide, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`head_type_class`** is `headTC2`. -/
theorem head_wp (hops : ops.OK) (hio : io.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (hCt : CtRd L T nn) (hG : GenRd L T nn IP) (hIn : InstAt L io IP)
    (h : EPre L T nn ty b s I fs) (hAr : ArOK fs) {c ls n : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hn : n < 2 ^ 33) :
    wp (Nm.l_head_type_class C (nw c) (nw ls) (nw n)) (CRes L T nn ty b s I fs fun r fs' => headTC2 ops io cmp c ls n fs = .ok (r, fs')) X s := by
  dsimp only [Nm.l_head_type_class, Nm.s_head_type_class]
  obtain ⟨w, w1, w2, w3, w4, w5, -⟩ := hCt.row ty b s I fs c h hc
  obtain ⟨n1, n2⟩ := hCt.len ty b s I fs ls h hls
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact w2) (wp_ite (fun q => wp_pure (CRes.now (r := none) h ?_ rfl rfl)) fun q => ?_))
  · unfold headTC2; rw [ite_eq_left (nw_inj (by omega) (by decide) q)]
  have k0 : (fs.ct c).kind ≠ 0 := fun e => q (by rw [e]; rfl)
  clear q
  obtain ⟨w', p, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hG ty b s I fs c h hc k0
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans v1)
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).arity) (by exact w4) (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact n1)
    (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).nlps) (by exact v2) (wp_ite (fun q => wp_pure (CRes.now (r := none) h ?_ rfl rfl)) fun q => ?_)))))
  · unfold headTC2; rw [ite_eq_right k0, ite_eq_right fun e => q (by rw [e])]
  have k1 : (fs.atoms.lvls ls).length = (fs.ct c).nlps := nw_inj n2 v3 (Decidable.byContradiction q)
  clear q
  have lt : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 33 → (nw x < nw y ↔ x < y) := fun hx hy => by
    show (nw _).toNat < (nw _).toNat ↔ _; simp only [nw, BitVec.toNat_ofNat]; omega
  refine wp_ite (fun q => wp_pure (CRes.now (r := none) h ?_ rfl rfl)) fun q => ?_
  · have q := (lt w5 hn).mp q
    unfold headTC2; rw [ite_eq_right k0, ite_eq_left k1, ite_eq_right (by omega)]
  have k2 : n ≤ (fs.ct c).arity := Nat.le_of_not_lt fun e => q ((lt w5 hn).mpr e)
  clear q
  have none_ : resAt fs c n = none → headTC2 ops io cmp c ls n fs = .ok (none, fs) := fun e => by
    unfold headTC2; rw [ite_eq_right k0, ite_eq_left k1, ite_eq_left k2, e]
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ u z, vs = [nw u, nw (fs.ct c).arity, nw c, nw ls, z] ∧ resAt fs c n = some u ∧ u < fs.atoms.nl) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : n = (fs.ct c).arity := nwi (by omega) (by omega) q
      have e : resAt fs c n = (fs.ct c).res := ite_eq_left q
      refine wp_ev (a := w) (by exact w1) ?_
      cases z : (fs.ct c).res with
      | none => exact wp_ev (a := 4294967295) (by exact v6 z) (wp_ite (fun _ => wp_pure (CRes.now (r := none) h (none_ (e.trans z)) rfl rfl)) fun q => absurd rfl q)
      | some rs =>
        obtain ⟨r1, r2, r3⟩ := v7 rs z
        exact wp_ev (a := nw rs) (by exact r1) (wp_ite (fun q => absurd (nw_inj (b := 4294967295) (by omega) (by decide) q) (by omega)) fun _ =>
          wp_pure ⟨rfl, rfl, rs, _, rfl, e.trans z, r3⟩)
    · have q : n ≠ (fs.ct c).arity := fun e => q (by rw [e])
      have e : resAt fs c n = peelSort fs n (fs.ct c).ty := ite_eq_right q
      refine wp_ev (a := w) (by exact w1) (wp_ev (a := I.N (fs.ct c).ty) (by exact v8) (wp_popS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ t,
        vs = [I.N t, 0, nw (fs.ct c).arity, nw c, nw ls, 0] ∧ peelN fs n (fs.ct c).ty = some t ∧ t < nn) ?_ ?_)))
      · obtain ⟨t0, ht0⟩ := hAr c hc k0 n k2
        refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ k t, vs = [I.N t, 0, nw (fs.ct c).arity, nw c, nw ls, nw k] ∧ k ≤ n ∧ t < nn ∧ peelN fs k t = some t0) ?_
          ⟨rfl, rfl, n, _, rfl, Nat.le_refl _, v9, ht0⟩
        rintro _ s1 ⟨m1, f1, k, t, rfl, hk, ht, hp⟩
        refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
        · obtain rfl : k = 0 := nwi (by omega) (by decide) q
          exact ⟨m1, f1, t, rfl, by rw [ht0]; exact hp.symm, ht⟩
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
          have : k ≠ 0 := fun e => q (by rw [e]; rfl)
          omega⟩
        obtain ⟨a, b', e1, e2⟩ := peelN_step k t t0 hp
        obtain ⟨en, -, hr, hw, hkid, -⟩ := h.node ht
        rw [e1] at hr
        rw [← Option.some.inj hr] at hw hkid
        have hb' := hkid b' (by simp [NM.L2.NRec.kids])
        refine wp_ev (a := I.N b') (by show ld32 C s1.mem _ = _; rw [m1]; exact hw.2.2.1) (wp_pure ⟨m1, f1, k, b', ?_, by omega, by omega, e2⟩)
        show [_, _, _, _, _, nw (k + 1) - 1] = _
        rw [nw_pred (by omega)]
      rintro _ s1 ⟨m1, f1, t, rfl, hp, ht⟩
      obtain ⟨en, -, g1, g2⟩ := sort_node h ht
      have ep : peelSort fs n (fs.ct c).ty = sortOf fs t := by unfold NM.L2.peelSort; rw [hp]
      refine wp_ev (a := nw (tagN en.row)) (by show ld8 C s1.mem _ = _; rw [m1]; exact g1) ?_
      rcases g2 with ⟨g3, g4⟩ | ⟨u, g3, g4, g5, g6⟩
      · exact wp_ite (fun _ => wp_pure (CRes.now (r := none) h (none_ (e.trans (ep.trans g4))) m1 f1)) fun q => absurd g3 q
      · exact wp_ite (fun q => absurd g3 q) fun _ => wp_ev (a := nw u) (by show ld32 C s1.mem _ = _; rw [m1]; exact g5) (wp_pure ⟨m1, f1, u, _, rfl, e.trans (ep.trans g4), g6⟩)
  rintro _ s1 ⟨m1, f1, u, z, rfl, hu, hul⟩
  have h1 : EPre L T nn ty b s1 I fs := h.at m1 f1
  refine wp_ev (a := w) (by show ld32 C s1.mem _ = _; rw [m1]; exact w1) (wp_ev (a := nw p) (by show ld32 C s1.mem _ = _; rw [m1]; exact v4) ?_)
  refine wp_callC (N := s1.clock) (Nat.le_refl _) (fun _ => inst_eng hio hV hIn h1.dec hls (by show IP s1.mem _ _ _ _; rw [m1]; exact v5 ls hls)) ?_
  rintro _ s2 - ⟨i, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
  have z5 : EStep L T nn ty b s1.mem s1.ffi I1 fs ty1 s2 I1 { fs with atoms := a1 } := z5
  rw [m1, f1] at z5
  refine wp_popS (zcl_wp hops hV hZ z5.pre (u := u) (i := i) (Nat.lt_of_lt_of_le hul z5.le.atoms.nl) z2 (P := fun r fs' => headTC2 ops io cmp c ls n fs = .ok (r, fs')) (fun r fs' q => ?_)
    fun x s' q => ERes.after z5 q)
  unfold headTC2; rw [ite_eq_right k0, ite_eq_left k1, ite_eq_left k2, hu]
  exact (mbind_eq (atomM_eq z3)).trans q

/-! ### `var_applied_class` -/

/-- **`var_applied_class`** is `varTC2`. -/
theorem var_wp (hops : ops.OK) (hV : EnvN L) (hZ : ZclAt L cmp) (h : EPre L T nn ty b s I fs) {v n : Nat} (hv : VOK fs v) (hn : n < 2 ^ 33) :
    wp (Nm.l_var_applied_class C (I.V v) (nw n)) (CRes L T nn ty b s I fs fun r fs' => varTC2 ops cmp v n fs = .ok (r, fs')) X s := by
  dsimp only [Nm.l_var_applied_class, Nm.s_var_applied_class]
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨t1, t2⟩ := h.vtag hv.1 hr
  have hok := h.wf.rows v r hr
  have hD := rowD_of hr
  refine wp_ev (a := tagW r) (by exact t1) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = [tagW r, I.V v, nw n] ∧ ∀ l, r = .sort l → n ≠ 0) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun l e => absurd (by rw [e]; rfl) q⟩
    obtain ⟨l, rfl⟩ := tagW_sort t2 q
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun _ _ e => q (by rw [e]; rfl)⟩
    obtain rfl : n = 0 := nwi (by omega) (by decide) q
    obtain ⟨r1, -, -⟩ := h.vrow hv.1 hr rfl
    obtain ⟨y, z1, z2⟩ := hZ _ _ l h.lrep hok
    refine wp_ev (a := nw l) (by exact r1) (wp_ev (a := y) (by exact z1) (wp_pure ?_))
    show CRes L T nn ty b s I fs _ (2 - (y >>> (1 : Nat) &&& 1)) s
    rw [z2]
    refine CRes.now h ?_ rfl rfl
    unfold varTC2; rw [hD]; rfl
  rintro _ _ ⟨rfl, rfl, hns⟩
  refine wp_ite (fun q => wp_pure (CRes.now (r := none) h ?_ rfl rfl)) fun q => ?_
  · unfold varTC2; rw [hD]
    cases r with
    | sort l => dsimp only; rw [ite_eq_right (hns l rfl)]
    | pi a f => exact absurd rfl q
    | _ => rfl
  obtain ⟨nd, f, rfl⟩ := tagW_pi t2 (Decidable.byContradiction q)
  obtain ⟨-, fr, hf, -⟩ := hok
  obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
  have e0 : varTC2 ops cmp v n fs = (match peelSort fs n nd with | some u => zcl2 ops cmp u (finst fs f) fs | none => .ok (none, fs)) := by
    unfold varTC2; rw [hD]; rfl
  have hnd : nd < nn := t2.1
  refine wp_ev (a := I.N nd) (by exact r1) (wp_popS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ t, vs = [I.N t, tagW (.pi nd f), I.V v, 0] ∧ peelN fs n nd = some t ∧ t < nn) ?_ ?_))
  · refine peelPi_wp h hnd hn (fun N D => [N, tagW (.pi nd f), I.V v, D]) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun s' t' m1 f1 _ e ht => ⟨m1, f1, t', rfl, e, ht⟩) fun s' m1 f1 _ e =>
      CRes.now (r := none) h (e0.trans (by unfold NM.L2.peelSort; rw [e])) m1 f1
  rintro _ s1 ⟨m1, f1, t, rfl, hp, ht⟩
  obtain ⟨en, -, g1, g2⟩ := sort_node h ht
  have ep : peelSort fs n nd = sortOf fs t := by unfold NM.L2.peelSort; rw [hp]
  refine wp_ev (a := nw (tagN en.row)) (by show ld8 C s1.mem _ = _; rw [m1]; exact g1) ?_
  rcases g2 with ⟨g3, g4⟩ | ⟨u, g3, g4, g5, g6⟩
  · exact wp_ite (fun _ => wp_pure (CRes.now (r := none) h (e0.trans (by rw [ep, g4])) m1 f1)) fun q => absurd g3 q
  refine wp_ite (fun q => absurd g3 q) fun _ => ?_
  have h1 : EPre L T nn ty b s1 I fs := h.at m1 f1
  obtain ⟨cells, hq, -⟩ := h1.far
  obtain ⟨i1, -⟩ := hq.evm.inst hf
  refine wp_ev (a := nw u) (by show ld32 C s1.mem _ = _; rw [m1]; exact g5) (wp_ev (a := I.F f) (by show ld32 C s1.mem _ = _; rw [m1]; exact r2) (wp_ev (a := nw fr.inst) (by exact i1) ?_))
  refine zcl_wp hops hV hZ h1 g6 (h.wf.frames f fr hf).1 (P := fun r fs' => varTC2 ops cmp v n fs = .ok (r, fs')) (fun r fs' q => ?_) fun x s' q => ?_
  · rw [e0, ep, g4, NM.L2.finst_of hf]; exact q
  · unfold CRes at q; rw [m1, f1] at q; exact q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.head_wp
#print axioms ConPanqueque.Lift.Stores.var_wp
