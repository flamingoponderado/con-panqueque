import ConPanqueque.Lift.Trial.McStab
import ConPanqueque.Lift.Trial.McNum

/-!
# Trial: `m_memo`

The memo at an unfolding: the arguments on the stack are made stable (and, where the constant's type says `Nat`, evaluated), and the row of the state is looked up or made.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr Env)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo uses Val natBinder)

variable {σ : Type}

/-! ## The type of the constant, below its first binders -/

/-- **`e` is the type of the constant `M` behind `j` binders**, as far as binders of type `Nat` go. -/
def TyAt (fs : State) (M : Name) (nl j : Nat) (e : Expr) : Prop :=
  ∀ env, EnvAt env fs → ∃ ci, env.find? M = some ci ∧ nl = ci.toConstantVal.levelParams.length ∧ ∀ i, natBinder (j + i) ci.toConstantVal.type = natBinder i e

theorem TyAt.later {fs fs' : State} {M : Name} {nl j : Nat} {e : Expr} (h : TyAt fs M nl j e) (hl : Later fs fs') : TyAt fs' M nl j e := fun env q => h env (q.back hl)

theorem TyAt.zero {fs : State} (hwf : fs.WF) {c : Nat} (hk : (fs.ct c).kind ≠ 0) (hty : (fs.ct c).ty < fs.nodes.size) : TyAt fs (fs.atoms.name c) (fs.ct c).nlps 0 (absN fs.atoms fs.nodes (fs.ct c).ty) := by
  rintro env ⟨t, hl, hwt, hc⟩
  have e1 := hl.ct c (.inl hk)
  have h1 := hc.kind c
  rw [e1, hl.atoms.name] at h1
  cases hf : env.find? (fs.atoms.name c) with
  | none => rw [hf] at h1; exact absurd h1 hk
  | some ci =>
    obtain ⟨-, a2, a3, a4, -⟩ := hc.gen c ci (by rw [hl.atoms.name]; exact hf)
    rw [e1] at a2 a3 a4
    rw [hl.absN hwf hty] at a4
    exact ⟨ci, rfl, a2, fun i => by rw [Nat.zero_add, a4]⟩

theorem TyAt.succ {fs : State} {M : Name} {nl j : Nat} {A B : Expr} (h : TyAt fs M nl j (.forallE A B)) : TyAt fs M nl (j + 1) B := fun env q => by
  obtain ⟨ci, a1, a2, a3⟩ := h env q
  exact ⟨ci, a1, a2, fun i => by rw [show j + 1 + i = j + (i + 1) by omega, a3]; rfl⟩

/-- **An argument of type `Nat` is evaluated.** -/
theorem TyAt.arg {fs : State} {M : Name} {us : List ConLeche.Level} {B : Expr} {pre post : List Val} {x y : Val} (h : TyAt fs M us.length pre.length (.forallE (.const ConLeche.natName []) B)) (hn : fs.cfg.natLit = true) (hf : Fact fs x y) :
    Fact fs (.app (.const M us) (pre ++ x :: post)) (.app (.const M us) (pre ++ y :: post)) := fun env q => by
  obtain ⟨ci, a1, a2, a3⟩ := h env q
  exact .arg pre post a1 a2 (q.nat hn) (by have := a3 0; rw [Nat.add_zero] at this; rw [this]; simp [natBinder]) (hf env q)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

theorem NRow.tag6 {m : W → W} {N : W} {r : NRec} (h : NRow C m I nn N r) : ∃ t, ld8 C m (N <<< (4 : Nat) + 12) = some t ∧ (t = 6 → ∃ x y, r = .pi x y) := by
  cases r with
  | pi x y => exact ⟨_, h.1, fun _ => ⟨x, y, rfl⟩⟩
  | lit k x => exact ⟨_, h.1, fun q => absurd (congrArg BitVec.toNat q) (by rw [nw_toNat (by have := h.2.2.1; omega), show (6 : W).toNat = 6 from rfl]; have := h.2.1; omega)⟩
  | _ => exact ⟨_, h.1, fun q => absurd q (by decide)⟩

/-- **The cell `G_MX` is written.** -/
theorem MPre.mx (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (x : W) :
    C.dom MXc = true ∧ ∀ s' : St σ, s'.mem = upd1 s.mem MXc x → s'.ffi = s.ffi → ld64 C s'.mem MXc = some x ∧ ∃ ty', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs := by
  have g := MXc_nat
  have hd : C.dom MXc = true := H.dom _ (by omega) (by omega) (by omega)
  refine ⟨hd, fun s' e1 e2 => ⟨by rw [ld64, ite_eq_left hd, e1, upd1_self], ?_⟩⟩
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hf : ∀ q, q ≠ MXc → s'.mem q = s.mem q := fun q hq => by rw [e1]; exact upd1_ne _ _ hq
  exact ⟨_, h.own H.env H.ma (by rw [e2]; exact .refl _) (fun q hq => hf q (by rintro rfl; exact hq (MFreeW.own (mp := mp) (.inr (.inr rfl))))) (hW.frame h.pre.wf fun q hq => hf q (by
    rintro rfl; exact MFreeW.not_use (mp := mp) (.inr (.inr rfl)) hq hW.hi)) (by unfold ld64 at hmp ⊢; rw [hf MPc (ne_of_toNat (by have := MPc_nat; omega))]; exact hmp) hle⟩

/-- The top with `j` words taken off. -/
def mdn (b : W) (j : Nat) : W := BitVec.ofNat 64 (b.toNat - 4 * j)
theorem mdn_toNat {b : W} {j : Nat} : (mdn b j).toNat = b.toNat - 4 * j := by unfold mdn; rw [BitVec.toNat_ofNat]; have := b.isLt; omega
theorem dn_zero {b : W} : mdn b 0 = b := BitVec.eq_of_toNat_eq (by rw [mdn_toNat]; omega)
theorem dn_stA {b : W} {j : Nat} (h : 4 * (j + 1) ≤ b.toNat) : mdn b j - 4 = stA b j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, mdn_toNat, stA_toNat h, show (4 : W).toNat = 4 from rfl]; have := b.isLt; omega
theorem stA_dn {b : W} {j : Nat} : stA b j = mdn b (j + 1) := rfl

/-- **The key words are copied** from the stack, the first argument first, and their hash is made. -/
theorem memo_copy (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) {mp : Nat} (hmp : mp + 64 ≤ 520093696) (hb : TopOK b) {R : List W} (hR : R.length ≤ 63)
    (hS : Stk C s.mem b R) (h0 q0 : W) (rest : List W) {Q : SR → St σ → Prop}
    (hQ : ∀ (h' d' e' : W) (s' : St σ), s'.ffi = s.ffi → s'.clock ≤ s.clock → WordsM C s'.mem mp 5 R → (∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → s'.mem q = s.mem q) → Q (.norm (h' :: d' :: q0 :: mdn b R.length :: e' :: rest)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 4 0 ≠ x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s : St σ => ld32 C s.mem ((x.set 4 (x.getD 4 0 - 4)).getD 4 0)) fun v => PM.upd (fun m => st32 C m (x.getD 1 0) v)
        (PM.pure (SR.norm (((x.set 4 (x.getD 4 0 - 4)).set 1 (x.getD 1 0 + 4)).set 0 ((x.getD 0 0 ^^^ v) * 14029467366897019727)))))
      (h0 :: MA mp 5 :: q0 :: mdn b R.length :: b :: rest)) Q X s := by
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hbl := hb.lo; have hba := hb.al; have hbh := hb.hi
  have hlen := hS.len
  refine wp_while (fun xs s1 => ∃ (j : Nat) (h' : W), xs = h' :: MA mp (5 + j) :: q0 :: mdn b R.length :: mdn b j :: rest ∧ j ≤ R.length ∧ s1.ffi = s.ffi ∧ s1.clock ≤ s.clock ∧
    WordsM C s1.mem mp 5 (R.take j) ∧ ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → s1.mem q = s.mem q) ?_
    ⟨0, h0, by rw [dn_zero], Nat.zero_le _, rfl, Nat.le_refl _, fun t w q => by simp at q, fun _ _ => rfl⟩
  rintro xs s1 ⟨j, h', rfl, hj, hf, hc, hw, hs⟩
  refine ⟨if mdn b j ≠ mdn b R.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have e : mdn b j = mdn b R.length := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    have e := congrArg BitVec.toNat e
    rw [mdn_toNat, mdn_toNat] at e
    obtain rfl : j = R.length := by omega
    rw [List.take_length] at hw
    exact hQ h' _ _ s1 hf hc hw hs
  · have hj' : j < R.length := by
      rcases Nat.lt_or_ge j R.length with c | c
      · exact c
      · obtain rfl : j = R.length := by omega
        rw [ite_eq_right (fun c => c rfl)] at q; exact absurd rfl q
    have hx : R[j]? = some R[j] := List.getElem?_eq_getElem hj'
    have ha := stA_toNat (sp := b) (j := j) (by omega)
    have hr : ld32 C s1.mem (stA b j) = some R[j] := by
      rw [← hS.rd j _ hx]
      exact ld32_congr (by omega) (hs _ (by rw [Memo.align8_toNat]; omega))
    obtain ⟨m', g1, g2, g3, g4⟩ := st32_obj (m := s1.mem) hdom (i := mp) (k := 5 + j) (z := 64) (by omega) (by omega) (by omega) R[j]
    refine wp_ev (a := R[j]) (by show ld32 C s1.mem (mdn b j - 4) = _; rw [dn_stA (by omega)]; exact hr) (wp_upd (by exact g1) (wp_pure (?_ : ∃ _, _)))
    refine ⟨j + 1, (h' ^^^ R[j]) * 14029467366897019727, ?_, hj', hf, Nat.le_trans (Nat.sub_le _ _) hc, fun t w qt => ?_, fun q hq => ?_⟩
    · show (h' ^^^ R[j]) * 14029467366897019727 :: (MA mp (5 + j) + 4) :: q0 :: mdn b R.length :: (mdn b j - 4) :: rest = _
      rw [dn_stA (by omega), stA_dn, show MA mp (5 + j) + 4 = MA mp (5 + (j + 1)) from MA_add (d := 1) (by omega)]
    · have ht := (List.getElem?_eq_some_iff.mp qt).1
      rw [List.length_take] at ht
      rw [List.getElem?_take_of_lt (by omega)] at qt
      by_cases c : t = j
      · subst c
        obtain rfl := Option.some.inj (hx.symm.trans qt)
        rw [show ld32 C ({ s1 with mem := m' } : St σ).mem _ = _ from g2, lo32_small (ld32_lt (by omega) hr)]
      · rw [show ld32 C ({ s1 with mem := m' } : St σ).mem _ = _ from g3 (5 + t) (by omega) (by omega)]
        exact hw t w (by rw [List.getElem?_take_of_lt (by omega)]; exact qt)
    · exact (g4 q fun c => hq ⟨c.1, by omega⟩).trans (hs q hq)

/-- A node that may be a `∀`. -/
theorem pi_rd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {t : Nat} (ht : t < fs.nodes.size) : ∃ tg, ld8 C s.mem (I.N t <<< (4 : Nat) + 12) = some tg ∧
    (tg = 6 → ∃ x y, ld32 C s.mem (I.N t <<< (4 : Nat)) = some (I.N x) ∧ ld32 C s.mem (I.N t <<< (4 : Nat) + 4) = some (I.N y) ∧ x < fs.nodes.size ∧ y < fs.nodes.size ∧
      absN fs.atoms fs.nodes t = .forallE (absN fs.atoms fs.nodes x) (absN fs.atoms fs.nodes y)) := by
  obtain ⟨r, hrow, hab, -, -, -⟩ := h.nodeR ht
  obtain ⟨tg, h1, h2⟩ := hrow.tag6
  refine ⟨tg, h1, fun q => ?_⟩
  obtain ⟨x, y, rfl⟩ := h2 q
  obtain ⟨-, a1, a2, a3, a4⟩ := hrow
  exact ⟨x, y, a1, a2, by rw [h.nsz.1]; exact a3, by rw [h.nsz.1]; exact a4, hab⟩

/-- A node that may be the constant `Nat`. -/
theorem const_rd (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {t : Nat} (ht : t < fs.nodes.size) : ∃ tg, ld8 C s.mem (I.N t <<< (4 : Nat) + 12) = some tg ∧
    (tg = 3 → ∃ c ls, ld32 C s.mem (I.N t <<< (4 : Nat)) = some (nw c) ∧ ld32 C s.mem (I.N t <<< (4 : Nat) + 4) = some (nw ls) ∧ (nw c = nw fs.cfg.natTy → nw ls = 0 → absN fs.atoms fs.nodes t = .const ConLeche.natName [])) := by
  obtain ⟨r, hrow, hab, -, -, -⟩ := h.nodeR ht
  obtain ⟨tg, h1, -, -, h2⟩ := hrow.tags
  refine ⟨tg, h1, fun q => ?_⟩
  obtain ⟨c, ls, rfl⟩ := h2 q
  obtain ⟨-, a1, a2, a3, a4⟩ := hrow
  refine ⟨c, ls, a1, a2, fun e1 e2 => ?_⟩
  have hc := H.cfg h.tab
  have := hc.nat.2
  obtain rfl := nw_inj (by omega) (by omega) e1
  have e2 : ls = 0 := nw_inj a4 (by decide) e2
  subst e2
  rw [hab]
  show Expr.const _ _ = _
  rw [hc.natN, h.wf.atoms.lvls0]

/-- **`m_npf`** says that a binder's type is `Nat`. -/
theorem npf_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {t : Nat} (ht : t < fs.nodes.size) :
    wp (Nm.l_m_npf C (I.N t)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ absN fs.atoms fs.nodes t = .const ConLeche.natName [] ∧ fs.cfg.natLit = true)) X s := by
  obtain ⟨tg, h1, h2⟩ := const_rd H h ht
  have hc := H.cfg h.tab
  obtain ⟨fl, f1, f2⟩ := hc.natLit
  unfold Nm.l_m_npf
  show wp (Nm.s_m_npf C _).1 _ _ _
  dsimp only [Nm.s_m_npf]
  have no : ∀ x : List W, wp (PM.pure (SR.norm x)) (seqQ (fun _ : List W => (PM.pure (SR.retv 0) : PM σ SR)) (retQ fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ absN fs.atoms fs.nodes t = .const ConLeche.natName [] ∧ fs.cfg.natLit = true)) X) X s :=
    fun x => wp_pure (wp_pure ⟨rfl, rfl, .inl rfl⟩)
  refine wp_ev (by exact h1) (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun _ => no _)))
  obtain ⟨c, ls, a1, a2, a3⟩ := h2 q
  refine wp_ev (by exact a1) (wp_ev (by exact hc.nat.1) (wp_ite (fun q1 => wp_ev (by exact a2) (wp_ite (fun q2 => wp_ev (by exact f1) (wp_ite (fun _ => no _) fun q3 => wp_pure ⟨rfl, rfl, .inr ⟨a3 q1 q2, ?_⟩⟩)) fun _ => no _)) fun _ => no _))
  cases hn : fs.cfg.natLit with
  | true => rfl
  | false => exact absurd (f2.mpr hn) q3

theorem Stk.set {m m' : W → W} {ws : List W} (h : Stk C m b ws) (hal : b.toNat % 4 = 0) {j : Nat} (hj : j < ws.length) {w : W} (h1 : ld32 C m' (stA b j) = some w) (h2 : ∀ c : W, c.toNat % 4 = 0 → c ≠ stA b j → ld32 C m' c = ld32 C m c) :
    Stk C m' b (ws.set j w) := by
  have hl := h.len
  refine ⟨by rw [List.length_set]; exact hl, fun t x q => ?_⟩
  have ht := (List.getElem?_eq_some_iff.mp q).1
  rw [List.length_set] at ht
  have e1 := stA_toNat (sp := b) (j := j) (by omega)
  have e2 := stA_toNat (sp := b) (j := t) (by omega)
  by_cases c : j = t
  · subst c
    rw [List.getElem?_set_self hj] at q
    obtain rfl := Option.some.inj q
    exact h1
  · rw [List.getElem?_set_ne c] at q
    rw [h2 _ (by omega) (ne_of_toNat (by omega))]; exact h.rd t x q

theorem RefsM.set {p : MSt} {ws : List W} {Vs : List Val} (h : RefsM p I fs ws Vs) {j : Nat} {w : W} {V : Val} (q : RefM p I fs w V) : RefsM p I fs (ws.set j w) (Vs.set j V) := by
  refine ⟨by rw [List.length_set, List.length_set]; exact h.1, fun t w' V' a c => ?_⟩
  by_cases e : j = t
  · subst e
    have h1 := (List.getElem?_eq_some_iff.mp a).1
    have h2 := (List.getElem?_eq_some_iff.mp c).1
    rw [List.length_set] at h1 h2
    rw [List.getElem?_set_self h1] at a
    rw [List.getElem?_set_self h2] at c
    obtain rfl := Option.some.inj a
    obtain rfl := Option.some.inj c
    exact q
  · rw [List.getElem?_set_ne e] at a c
    exact h.2 t w' V' a c

theorem RefsM.take {p : MSt} {ws : List W} {Vs : List Val} (h : RefsM p I fs ws Vs) (k : Nat) : RefsM p I fs (ws.take k) (Vs.take k) := by
  refine ⟨by rw [List.length_take, List.length_take, h.1], fun t w' V' a c => ?_⟩
  rw [List.getElem?_take] at a c
  split at a
  · rename_i q
    rw [ite_eq_left q] at c
    exact h.2 t w' V' a c
  · exact nomatch a

/-- **The row of a state that has the key**: its result is the state's. -/
theorem row_det (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {p : MSt} {m : W → W} {i : Nat} {E : MEnt} (ho : ObjOK C p m I fs i E) (hk : (∃ S tr, E.obj = .row S tr) ∨ ∃ V, E.obj = .crow V)
    {c ls : Nat} {w tr' : W} {as : List W} {Ds : List Val} (hc : c < 2 ^ 27) (hls : ls < 2 ^ 32) (hl : as.length < 2 ^ 32) (hw : RowW C m i w tr' (nw c) (nw ls) as) (hR : RefsM p I fs as Ds) (hz : E.sz < 2 ^ 31) (h0 : w ≠ 0) :
    ∃ R, RefM p I fs w R ∧ Fact fs (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds) R := by
  obtain ⟨o, z⟩ := E
  rcases hk with ⟨S, tr, rfl⟩ | ⟨V, rfl⟩
  · obtain ⟨c', ls', r, as', Ds', a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, rfl, b4⟩ := ho
    obtain rfl := nw_inj (by omega) (by omega) (Option.some.inj (a3.symm.trans hw.r2))
    obtain rfl := nw_inj a9 hls (Option.some.inj (a4.symm.trans hw.r3))
    have hz : z < 2 ^ 31 := hz
    have hl' : as'.length = as.length := nw_inj (by omega) hl (Option.some.inj (a5.symm.trans hw.r4))
    have he : as' = as := by
      refine List.ext_getElem? fun j => ?_
      by_cases c : j < as'.length
      · have x1 : as'[j]? = some as'[j] := List.getElem?_eq_getElem c
        have x2 : as[j]? = some (as[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [x1, x2]; exact (a6 j _ x1).symm.trans (hw.r5 j _ x2)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst he
    obtain rfl := Option.some.inj (a1.symm.trans hw.r0)
    obtain rfl := h.refs_det b2 hR
    exact b4.resolve_left h0
  · obtain ⟨n, ii', l', r, as', a1, a3, a4, a5, a6, a7, -⟩ := ho
    have := congrArg BitVec.toNat (Option.some.inj (a3.symm.trans hw.r2))
    have hNl : 2 ^ 31 ≤ (I.N n).toNat := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.nod.lo n (by rw [← hp.evm.nod.sz]; exact a7)
    rw [nw_toNat (by omega)] at this; omega

/-- What the kind of a cell says about the word 3. -/
theorem follow_rd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {p : MSt} {mp : Nat} {ep sh : W} {m : W → W} (hW : MW C p mp ep sh m I fs) {a : W} {V : Val} (hr : RefM p I fs a V) (ha : a >>> (30 : Nat) = 1) :
    ∃ k, ld32 C m (265214230528 + (a &&& 1073741823) <<< (3 : Nat)) = some k ∧ (k = 5 → ∃ r, ld32 C m (265214230528 + (a &&& 1073741823) <<< (3 : Nat) + 12) = some r ∧ RefM p I fs r V) ∧
      (k &&& 3 = 3 → ∃ r R, ld32 C m (265214230528 + (a &&& 1073741823) <<< (3 : Nat) + 12) = some r ∧ RefM p I fs r R ∧ Fact fs V R) := by
  have q1 := is_cell.mp ha
  cases hr with
  | lit h1 h2 => omega
  | val hv hx => have := h.v28 hv; subst hx; omega
  | @cell i _ z hi hx hσ =>
    subst hx
    rw [madr hi, MA12 hi]
    rcases (hW.at hσ).1 with ⟨-, k, x, y', r0, n, ii', l', b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ | ⟨c, ls, r0, as, Ds, b0, -⟩
    · refine ⟨k, b0, fun e => ⟨r0, b3, ?_⟩, fun e => ?_⟩
      · subst e
        rcases b8 with ⟨c | c, -⟩ | ⟨-, c⟩ | ⟨c | c | c, -⟩
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact c
        · exact absurd c (by decide)
        · exact absurd c (by decide)
        · exact absurd c (by decide)
      · rcases b8 with ⟨-, R, c1, c2⟩ | ⟨c, -⟩ | ⟨c | c | c, -⟩
        · exact ⟨r0, R, b3, c1, c2⟩
        · subst c; exact absurd e (by decide)
        · subst c; exact absurd e (by decide)
        · subst c; exact absurd e (by decide)
        · subst c; exact absurd e (by decide)
    · exact ⟨2, b0, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩

/-- **`m_memo`.** -/
theorem memo_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hv0 : VOK fs v0) (hN : s.clock ≤ N)
    {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hls' : ls < 2 ^ 32) (hk : (fs.ct c).kind ≠ 0) (hlen : (fs.ct c).nlps = (fs.atoms.lvls ls).length) {ws : List W} {Ds : List Val}
    (hS : Stk C s.mem b ws) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) (hrea : Rea v0 fs (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds)) {na : Nat} (hna : na ≤ ws.length) (hna' : na < 2 ^ 32) {tr : W} (htr : tr.toNat < 2 ^ 32)
    {kb : W} (hkb : kb.toNat + 4 * na = b.toNat) :
    wp (Nm.l_m_memo C (nw c) (nw ls) (nw na) tr) (fun w s' => ∃ ty' I' fs' ws' Ds' x, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s.mem s.ffi I fs ty' b s' I' fs' ∧ Stk C s'.mem b ws' ∧ ws'.length = ws.length ∧
      RefsM ty'.pool.ms.at_ I' fs' ws' Ds' ∧ Fact fs' (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds) (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) Ds') ∧ ld64 C s'.mem MXc = some x ∧
      ((w ≠ 0 ∧ x = 0 ∧ ∃ R, RefM ty'.pool.ms.at_ I' fs' w R ∧ Fact fs' (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) (Ds'.take na)) R) ∨
        (w = 0 ∧ (x = 0 ∨ ∃ j z, j < 2 ^ 29 ∧ x = cref j ∧ ty'.pool.ms.at_ j = some ⟨.row (.app (.const (fs.atoms.name c) (fs.atoms.lvls ls)) (Ds'.take na)) tr, z⟩)))) X s := by
  have hwf := h.pre.wf
  have hP := h.pre
  have hb := hP.top
  have ho := hP.ss
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hSl := hS.len
  have gn := GSS_nat
  generalize hK : Val.const (fs.atoms.name c) (fs.atoms.lvls ls) = K at hrea ⊢
  obtain ⟨w, w1, q⟩ := H.ct ty _ _ _ _ hP.tab c hc
  obtain ⟨-, -, t1, t2⟩ := q.gen hk
  have t2 : (fs.ct c).ty < fs.nodes.size := by rw [hP.nsz.1]; exact t2
  have hmo : ld64 C s.mem 68719479400 = some (s.mem 68719479400) := by rw [ld64, ite_eq_left (H.dom _ (by decide) (by decide) (by decide))]
  unfold Nm.l_m_memo
  show wp (Nm.s_m_memo C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_m_memo]
  refine wp_ev (by exact w1) (wp_ev (by exact t1) (wp_ev (by exact hmo) (wp_retS (wp_seqI (fun ys s1 => s1 = s ∧ ∃ fo, ys = [fo, I.N (fs.ct c).ty, nw c, nw ls, nw na, tr]) ?_ ?_))))
  · refine wp_ite (fun _ => wp_ev (by exact w1) (wp_ev (by exact q.kind.1) (wp_ite (fun _ => wp_pure ⟨rfl, _, rfl⟩) fun _ => wp_pure ⟨rfl, _, rfl⟩))) fun _ => wp_pure ⟨rfl, _, rfl⟩
  rintro ys s0 ⟨rfl, fo, rfl⟩
  obtain ⟨dX, hmx⟩ := h.mx (Sx := Sx) (v0 := v0) H 0
  refine wp_ev (by exact ho.1) (wp_st64 (by exact dX) ?_)
  obtain ⟨x0, ty0, hm0⟩ := hmx ⟨upd1 s0.mem MXc 0, s0.clock, s0.ffi⟩ rfl rfl
  have hm0 := hm0.low (kb := kb) (by omega)
  have hS0 : Stk C (upd1 s0.mem MXc 0) b ws := hS.keep hba (hmx ⟨upd1 s0.mem MXc 0, s0.clock, s0.ffi⟩ rfl rfl).2.choose_spec.keep (Nat.le_refl _)
  have hR0 := hm0.refs hwf hR
  refine wp_ite (fun _ => wp_pure ⟨ty0, I, fs, ws, Ds, 0, hm0, hS0, rfl, hR0, .refl _ _, x0, .inr ⟨rfl, .inl rfl⟩⟩) fun q16 => ?_
  have hna16 : na ≤ 16 := by
    have q16 : ¬ (16 : W) < nw na := q16
    rw [BitVec.lt_def, nw_toNat hna', show (16 : W).toNat = 16 from rfl] at q16; omega
  refine wp_popS (wp_seqS ?_)
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have ebase : b - nw na <<< (2 : Nat) = mdn b na := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, mdn_toNat, BitVec.toNat_shiftLeft, nw_toNat hna', Nat.shiftLeft_eq]; have := b.isLt; omega
  rw [ebase]
  -- the walk
  refine wp_while (fun xs s1 => ∃ (j : Nat) (ws' : List W) (Ds' : List Val) (tyw : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), xs = [mdn b j, mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] ∧ j ≤ na ∧ s1.clock ≤ N ∧
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s0.mem s0.ffi I fs ty1 b s1 I1 fs1 ∧ Stk C s1.mem b ws' ∧ ws'.length = ws.length ∧ RefsM ty1.pool.ms.at_ I1 fs1 ws' Ds' ∧ Fact fs1 (.app K Ds) (.app K Ds') ∧
    (tyw = 0 ∨ ∃ t, t < fs.nodes.size ∧ tyw = I.N t ∧ TyAt fs (fs.atoms.name c) (fs.ct c).nlps j (absN fs.atoms fs.nodes t))) ?_
    ⟨0, ws, Ds, I.N (fs.ct c).ty, ty0, I, fs, by rw [dn_zero], Nat.zero_le _, hN, hm0, hS0, rfl, hR0, .refl _ _, .inr ⟨_, t2, rfl, TyAt.zero hwf hk t2⟩⟩
  rintro xs s1 ⟨j, ws', Ds', tyw, ty1, I1, fs1, rfl, hj, hc1, hm1, hS1, hl1, hR1, hF1, hT⟩
  have hwf1 := hm1.pre.pre.wf
  have h1 := hm1.pre
  have hlt := hm1.later
  have eN : I1.N = I.N := hm1.ext.N
  have eNs : fs1.nodes = fs.nodes := hm1.nodes
  have eab : ∀ t, t < fs.nodes.size → absN fs1.atoms fs1.nodes t = absN fs.atoms fs.nodes t := fun t ht => hlt.absN hwf ht
  have eM : fs1.atoms.name c = fs.atoms.name c := by rw [hlt.atoms.name]
  have eL : fs1.atoms.lvls ls = fs.atoms.lvls ls := hlt.atoms.lvls ls hls
  refine ⟨if mdn b j ≠ mdn b na then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · -- the key is copied, the row is looked up
    have e : mdn b j = mdn b na := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    have e := congrArg BitVec.toNat e
    rw [mdn_toNat, mdn_toNat] at e
    obtain rfl : j = na := by omega
    obtain ⟨p1, mp1, ep1, sh1, hle1, hW1, hmp1⟩ := h1.open H.ma
    have hhi := hW1.hi
    have hmp1' : (nw mp1).toNat = mp1 := nw_toNat (by omega)
    have hRl : (ws'.take j).length = j := by rw [List.length_take]; omega
    refine wp_ev (by exact hmp1) (wp_ite (fun _ => wp_throw (hX _)) fun qm => wp_ev (by exact hmp1) (wp_popS (wp_seqS ?_)))
    have hm64 : mp1 + 64 ≤ 520093696 := by
      have qm : ¬ (520093696 : W) < nw mp1 + 64 := qm
      rw [BitVec.lt_def, BitVec.toNat_add, hmp1', show (520093696 : W).toNat = 520093696 from rfl, show (64 : W).toNat = 64 from rfl] at qm; omega
    have eD : (265214230528 : W) + nw mp1 <<< (3 : Nat) + 20 = MA mp1 5 := by rw [MA_zero (by omega), MA20 (by omega)]
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [eD]
    have hcp := fun Q : SR → St σ → Prop => memo_copy (X := X) (Q := Q) (s := s1) (b := b) (R := ws'.take j) (mp := mp1) H.dom hm64 hb (by omega) (hS1.take j) ((nw c <<< (32 : Nat) ||| nw ls) * 11400714819323198485) (mdn b j) [fo, tyw, nw c, nw ls, nw j, tr]
    rw [hRl] at hcp
    refine hcp _ fun h' d' e' s2 f2 c2 hw2 hs2 => ?_
    have hW2 : MW C p1 mp1 ep1 sh1 s2.mem I1 fs1 := hW1.frame hwf1 fun q hq => hs2 q (fun c => MFreeW.not_use (.inl c) hq hhi)
    have hmp2 : ld64 C s2.mem MPc = some (nw mp1) := by
      unfold ld64 at hmp1 ⊢; rw [hs2 MPc (by have := MPc_nat; omega)]; exact hmp1
    have hkeep : KeepOk s2.ffi hugeName := by rw [f2]; obtain ⟨cells, hp, -⟩ := h1.pre.far; exact hp.evm.hint.hint.2
    have hR1' : RefsM p1 I1 fs1 (ws'.take j) (Ds'.take j) := (hR1.mono hle1 (fun _ _ => rfl) (.refl _) hwf1).take j
    have eK : .const (fs1.atoms.name c) (fs1.atoms.lvls ls) = K := by rw [eM, eL]; exact hK
    have hrow := mrow_wp (X := X) (s := s2.dec) (E := ⟨.row (.app K (Ds'.take j)) tr, (27 + 4 * (ws'.take j).length) / 8⟩) H.dom hwf1 hW2 hkeep hmp2 hm64 (as := ws'.take j) (by omega) hw2 (c := nw c) (e := nw ls)
      (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat hls']; exact hls') h' tr rfl (.inl ⟨_, _, rfl⟩) fun m' hr' =>
      ⟨c, ls, 0, ws'.take j, Ds'.take j, hr'.r0, hr'.r1.trans (by rw [lo32_small htr]), hr'.r2, hr'.r3, hr'.r4, hr'.r5, hc, Nat.lt_of_lt_of_le hls hlt.atoms.nls, hls', by show 5 + (ws'.take j).length ≤ 2 * ((27 + 4 * (ws'.take j).length) / 8); omega,
        hR1'.mono (hW2.leSet _) (fun _ _ => rfl) (.refl _) hwf1, by rw [eK], .inl rfl⟩
    rw [hRl] at hrow
    refine wp_call (hrow.imp ?_ fun _ _ _ x => wp_throw x)
    have l64 : ∀ {m m' : W → W} {a : W}, m' a = m a → ld64 C m' a = ld64 C m a := fun e => by unfold ld64; rw [e]
    have nGP : ¬ GrowW MPc := by
      have e1 := MPc_nat; have e2 := MSHc_nat
      rintro (c | c)
      · omega
      · have c := congrArg BitVec.toNat c; omega
    have nG : ∀ q, ¬ MaOwn q → ¬ GrowW q := fun q h1 c => h1 (by
      unfold MaOwn; rcases c with c | rfl
      · omega
      · have := MSHc_nat; omega)
    have fin : ∀ (s' : St σ) (p' : MSt) (mp' : Nat) (ep' sh' : W), p1.Le p' → MW C p' mp' ep' sh' s'.mem I1 fs1 → ld64 C s'.mem MPc = some (nw mp') → (∀ q, ¬ MaOwn q → s'.mem q = s2.mem q) → SameF s2.ffi s'.ffi →
        MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 (ty1.mpin ⟨p', true⟩) b s' I1 fs1 := fun s' p' mp' ep' sh' l1 l2 l3 l4 l5 =>
      h1.own H.env H.ma (by have f2 : s2.ffi = s1.ffi := f2; rw [← f2]; exact l5) (fun q hq => (l4 q hq).trans (hs2 q fun c => hq (MFreeW.own (.inl c)))) l2 l3 (hle1.trans l1)
    rintro w s3 ⟨hφ3, ⟨hw0, i, E', tr', hi, hpi, hki, hrw, hW3, hs3⟩ | ⟨rfl, sh3, hW3, hmp3, hx3, hs3⟩⟩
    · have hat := hW2.at hpi
      obtain ⟨R, hRR, hRF⟩ := row_det h1.pre hat.1 hki hc hls' (by omega) hrw hR1' (by have := hat.2.2.2; omega) hw0
      rw [eK] at hRF
      have hm3 := fin s3 p1 mp1 _ _ (.refl _) hW3 ((l64 (hs3 MPc nGP)).trans hmp2) (fun q hq => hs3 q (nG q hq)) hφ3
      obtain ⟨-, hmx3⟩ := hm3.pre.mx (Sx := Sx) (v0 := v0) H 0
      obtain ⟨x4, ty4, hm4⟩ := hmx3 ⟨upd1 s3.mem MXc 0, s3.clock, s3.ffi⟩ rfl rfl
      have hm34 := hm3.trans hm4 (Nat.le_refl _)
      refine wp_popS (wp_seqS (wp_ite (fun c => absurd c hw0) fun _ => wp_st64 (by exact dX) (wp_pure (wp_pure ?_))))
      exact ⟨ty4, I1, fs1, ws', Ds', 0, hm1.trans hm34 (by omega), hS1.keep hba hm34.keep (Nat.le_refl _), hl1, hm34.refs hwf1 hR1, hF1, x4, .inl ⟨hw0, rfl, R, hm4.ref hwf1 hRR, hRF⟩⟩
    · have hm3 := fin s3 _ _ _ _ (hW2.leSet _) hW3 (by rw [ld64, ite_eq_left (H.dom _ (by decide) (by decide) (by decide)), hmp3]) (fun q hq => hs3 q (nG q hq) fun c => hq c.own) hφ3
      refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (wp_pure ?_)) fun c => absurd rfl c))
      exact ⟨_, I1, fs1, ws', Ds', cref mp1, hm1.trans hm3 (by omega), hS1.keep hba hm3.keep (Nat.le_refl _), hl1, hm3.refs hwf1 hR1, hF1, by rw [ld64, ite_eq_left dX, hx3], .inr ⟨rfl, .inr ⟨mp1, _, by omega, rfl, MSt.set_self _ _ _⟩⟩⟩
  · -- one argument
    have hj' : j < na := by
      rcases Nat.lt_or_ge j na with c | c
      · exact c
      · obtain rfl : j = na := by omega
        rw [ite_eq_right (fun c => c rfl)] at q; exact absurd rfl q
    have hja : j < ws'.length := by omega
    have hjD : j < Ds'.length := by rw [← hR1.1]; exact hja
    have hxa : ws'[j]? = some ws'[j] := List.getElem?_eq_getElem hja
    have hxV : Ds'[j]? = some Ds'[j] := List.getElem?_eq_getElem hjD
    have hV := hR1.2 j _ _ hxa hxV
    have ha := stA_toNat (sp := b) (j := j) (by omega)
    have had := hS1.rd j _ hxa
    have hreaV : Rea v0 fs1 Ds'[j] := ((hm1.rea hwf hv0 hrea).fact hF1).arg (List.getElem_mem hjD)
    generalize ws'[j] = a at hxa hV had
    generalize hVe : Ds'[j] = V at hxV hV hreaV
    have hset : ∀ V', Ds'.set j V' = Ds'.take j ++ V' :: Ds'.drop (j + 1) := fun V' => by rw [List.set_eq_take_append_cons_drop, ite_eq_left hjD]
    have hself : Ds'.set j V = Ds' := by rw [← hVe]; exact List.set_getElem_self hjD
    have rdT : tyw ≠ 0 → ∀ {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : State}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s0.mem s0.ffi I fs ty' b s' I' fs' → ∃ tg, ld8 C s'.mem (tyw <<< (4 : Nat) + 12) = some tg ∧
        (tg = 6 → ∃ x y, ld32 C s'.mem (tyw <<< (4 : Nat)) = some (I'.N x) ∧ ld32 C s'.mem (tyw <<< (4 : Nat) + 4) = some (I'.N y) ∧ x < fs.nodes.size ∧ y < fs.nodes.size ∧ I'.N = I.N ∧
          TyAt fs (fs.atoms.name c) (fs.ct c).nlps j (.forallE (absN fs.atoms fs.nodes x) (absN fs.atoms fs.nodes y))) := fun h0 {ty' s' I' fs'} hm => by
      obtain ⟨t, ht, rfl, hTy⟩ := hT.resolve_left h0
      have en : I'.N = I.N := hm.ext.N
      have es : fs'.nodes = fs.nodes := hm.nodes
      obtain ⟨tg, g1, g2⟩ := pi_rd hm.pre.pre (t := t) (by rw [es]; exact ht)
      rw [en] at g1 g2
      refine ⟨tg, g1, fun q => ?_⟩
      obtain ⟨x, y, k1, k2, k3, k4, k5⟩ := g2 q
      rw [es] at k3 k4
      rw [hm.later.absN hwf ht, hm.later.absN hwf k3, hm.later.absN hwf k4] at k5
      exact ⟨x, y, by rw [en]; exact k1, by rw [en]; exact k2, k3, k4, en, by rw [← k5]; exact hTy⟩
    have hmd : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 ty1 b s1.dec I1 fs1 := h1.same (Sx := Sx) (v0 := v0) b rfl rfl
    have hcd : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
    refine wp_ev (a := a) (by show ld32 C s1.mem (mdn b j - 4) = _; rw [dn_stA (by omega)]; exact had) ?_
    have edn : mdn b j - 4 = mdn b (j + 1) := (dn_stA (by omega)).trans stA_dn
    dsimp only [List.set, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [edn]
    refine wp_popS (wp_seqI (fun ys s2 => ∃ a' ws2 Ds2 ty2 I2 fs2, ys = [a', mdn b (j + 1), mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] ∧ s2.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s0.mem s0.ffi I fs ty2 b s2 I2 fs2 ∧
      Stk C s2.mem b ws2 ∧ ws2.length = ws.length ∧ RefsM ty2.pool.ms.at_ I2 fs2 ws2 Ds2 ∧ Fact fs2 (.app K Ds) (.app K Ds2)) ?_ ?_)
    · refine wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨a, ws', Ds', ty1, I1, fs1, rfl, hcd, hm1.trans hmd (by omega), hS1, hl1, hR1, hF1⟩
      -- an argument of type `Nat` may be evaluated first
      refine wp_seqI (fun ys s2 => ys = [a, mdn b (j + 1), mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] ∧ s2.clock ≤ N ∧ ∃ ty2 I2 fs2, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 ty2 b s2 I2 fs2) ?_ ?_
      · have no : s1.dec.clock ≤ N ∧ ∃ ty2 I2 fs2, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 ty2 b s1.dec I2 fs2 := ⟨hcd, ty1, I1, fs1, hmd⟩
        refine wp_ite (fun _ => wp_pure ⟨rfl, no⟩) fun _ => wp_ite (fun _ => wp_pure ⟨rfl, no⟩) fun q2 => ?_
        obtain ⟨tg, g1, g2⟩ := rdT q2 hm1
        refine wp_ev (by exact g1) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨rfl, no⟩)
        obtain ⟨x, y, k1, -, k3, -, k5, -⟩ := g2 q3
        obtain ⟨tg', f1, f2⟩ := const_rd H h1.pre (t := x) (by rw [eNs]; exact k3)
        refine wp_ev (by exact k1) (wp_ev (by exact f1) (wp_ite (fun q4 => ?_) fun _ => wp_pure ⟨rfl, no⟩))
        obtain ⟨c', ls', r1, -, -⟩ := f2 q4
        refine wp_ev (by exact r1) (wp_ev (by exact (H.cfg h1.pre.tab).nat.1) (wp_ite (fun _ => wp_popS ?_) fun _ => wp_pure ⟨rfl, no⟩))
        show wp ((Fd C Nm.prog _ [a]).call _ _) _ _ _
        rw [Fd_mforce hctx]
        refine wp_callC hcd (fun hc => M.force v0 _ _ _ _ _ a _ ⟨hc, hmd.pre.dec, hm1.vok hv0⟩ hV hreaV) fun w s2 hc2 hw => wp_pure ?_
        obtain ⟨ty2, I2, fs2, hm2, -⟩ := hw
        exact ⟨rfl, hc2, ty2, I2, fs2, hmd.trans hm2 (Nat.le_refl _)⟩
      rintro ys s2 ⟨rfl, hc2, ty2, I2, fs2, hm2⟩
      have hwf2 := hm2.pre.pre.wf
      have hm02 := hm1.trans hm2 (by omega)
      obtain ⟨p2, mp2, ep2, sh2, hle2, hW2, hmp2⟩ := hm2.pre.open H.ma
      have hV2 : RefM p2 I2 fs2 a V := (hm2.ref hwf1 hV).mono hle2 (fun _ _ => rfl) (.refl _) hwf2
      have hF2 := hm2.fact hwf1 hF1
      have hS2 := hS1.keep hba hm2.keep (Nat.le_refl _)
      -- a cell that stands for another reference
      refine wp_seqI (fun ys s3 => s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ N ∧ ∃ a2, ys = [a2, mdn b (j + 1), mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] ∧ RefM p2 I2 fs2 a2 V) ?_ ?_
      · refine wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨rfl, rfl, hc2, a, rfl, hV2⟩
        obtain ⟨k, k1, k2, -⟩ := follow_rd hm2.pre.pre hW2 hV2 q2
        refine wp_ev (by exact k1) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨rfl, rfl, hc2, a, rfl, hV2⟩)
        obtain ⟨r, r1, r2⟩ := k2 q3
        exact wp_ev (by exact r1) (wp_pure ⟨rfl, rfl, hc2, r, rfl, r2⟩)
      rintro ys s3 ⟨e1, e2, hc3, a2, rfl, hV3⟩
      have hm3 := hm2.pre.pin (Sx := Sx) (v0 := v0) (s' := s3) H.env H.ma hle2 hW2 hmp2 e1 e2
      have hm03 := hm02.trans hm3 (by omega)
      -- the result, where the type says `Nat`
      refine wp_seqI (fun ys s4 => s4.mem = s3.mem ∧ s4.ffi = s3.ffi ∧ s4.clock ≤ N ∧ ∃ a3 V3, ys = [a3, mdn b (j + 1), mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] ∧ RefM p2 I2 fs2 a3 V3 ∧ Fact fs2 (.app K Ds') (.app K (Ds'.set j V3))) ?_ ?_
      · have no : ∀ s4 : St σ, s4.mem = s3.mem → s4.ffi = s3.ffi → s4.clock ≤ N → (s4.mem = s3.mem ∧ s4.ffi = s3.ffi ∧ s4.clock ≤ N ∧ ∃ a3 V3, [a2, mdn b (j + 1), mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] = [a3, mdn b (j + 1), mdn b na, b, fo, tyw, nw c, nw ls, nw na, tr] ∧
            RefM p2 I2 fs2 a3 V3 ∧ Fact fs2 (.app K Ds') (.app K (Ds'.set j V3))) := fun s4 a b c => ⟨a, b, c, a2, V, rfl, hV3, by rw [hself]; exact .refl _ _⟩
        refine wp_ite (fun q2 => ?_) fun _ => wp_pure (no _ rfl rfl hc3)
        obtain ⟨k, k1, -, k2⟩ := follow_rd hm2.pre.pre hW2 hV3 q2
        rw [← e1] at k1 k2
        refine wp_ev (by exact k1) (wp_ite (fun q3 => wp_ite (fun _ => wp_pure (no _ rfl rfl hc3)) fun q4 => ?_) fun _ => wp_pure (no _ rfl rfl hc3))
        obtain ⟨r, R, r1, r2, r3⟩ := k2 q3
        obtain ⟨tg, g1, g2⟩ := rdT q4 hm03
        refine wp_ev (by exact g1) (wp_ite (fun q5 => ?_) fun _ => wp_pure (no _ rfl rfl hc3))
        obtain ⟨x, y, x1, -, x3, x4, x5, x6⟩ := g2 q5
        refine wp_ev (by exact x1) (wp_popS (wp_callC hc3 (fun _ => npf_wp H hm3.pre.pre.dec (t := x) (by rw [hm03.nodes]; exact x3)) fun w s4 hc4 hw => ?_))
        obtain ⟨u1, u2, u3⟩ := hw
        refine wp_ite (fun _ => wp_pure (no _ u1 u2 hc4)) fun q6 => wp_ev (by show ld32 C s4.mem _ = _; rw [u1]; exact r1) (wp_pure ⟨u1, u2, hc4, r, R, rfl, r2, ?_⟩)
        obtain ⟨u4, u5⟩ := u3.resolve_left q6
        rw [hm03.later.absN hwf x3] at u4
        rw [u4] at x6
        have hAt := TyAt.arg (us := fs.atoms.lvls ls) (pre := Ds'.take j) (post := Ds'.drop (j + 1)) (by rw [List.length_take, Nat.min_eq_left (by omega), ← hlen]; exact x6.later hm03.later) u5 r3
        rw [hK, ← hset, ← hset, hself] at hAt
        exact hAt
      rintro ys s4 ⟨e3, e4, hc4, a3, V3, rfl, hV4, hF4⟩
      have hm4 := hm3.trans (hm3.pre.same (Sx := Sx) (v0 := v0) b (s' := s4) e3 e4) (Nat.le_refl _)
      have hm04 := hm02.trans hm4 (by omega)
      -- made stable
      refine wp_seqS ?_
      rw [Fd_mstab hctx]
      refine wp_callC hc4 (fun hc => M.stab v0 _ _ _ _ _ a3 V3 ⟨hc, hm4.pre.dec, hm04.vok hv0⟩ hV4) fun w s5 hc5 hw => wp_pure ?_
      obtain ⟨ty5, I5, fs5, hm5, hw⟩ := hw
      have hm45 := hm4.trans hm5 (Nat.le_refl _)
      have hm05 := hm02.trans hm45 (by omega)
      have hS5 := hS2.keep hba hm45.keep (Nat.le_refl _)
      have hR5 := hm45.refs hwf2 (hm2.refs hwf1 hR1)
      have hF5 := hm45.fact hwf2 hF2
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · obtain ⟨-, hmx5⟩ := hm5.pre.mx (Sx := Sx) (v0 := v0) H 0
        obtain ⟨x6, ty6, hm6⟩ := hmx5 ⟨upd1 s5.mem MXc 0, s5.clock, s5.ffi⟩ rfl rfl
        refine wp_st64 (by exact dX) (wp_pure ?_)
        exact ⟨ty6, I5, fs5, ws', Ds', 0, hm05.trans hm6 (by omega), hS5.keep hba hm6.keep (Nat.le_refl _), hl1, hm6.refs hm5.pre.pre.wf hR5, hF5, x6, .inr ⟨rfl, .inl rfl⟩⟩
      · have hw := hw.resolve_left q2
        have h32 := (hm5.pre.pre.ref32 hw).1
        obtain ⟨m', g1, g2, g3, -, g5⟩ := hm5.pre.push (Sx := Sx) (v0 := v0) (kb := kb) (a := stA b j) H.env (by omega) (by omega) (by omega) (by omega) w
        rw [lo32_small h32] at g2
        have hm6 := g5 ⟨m', s5.clock, s5.ffi⟩ rfl rfl
        refine wp_upd (by exact g1) (wp_pure ?_)
        exact ⟨w, ws'.set j w, Ds'.set j V3, ty5, I5, fs5, rfl, hc5, hm05.trans hm6 (Nat.le_refl _), hS5.set hba hja g2 g3, by rw [List.length_set]; exact hl1, RefsM.set (hR5) hw, hF5.trans (hm45.fact hwf2 hF4)⟩
    rintro ys s6 ⟨a', ws2, Ds2, ty2, I2, fs2, rfl, hc2, hm2, hS2, hl2, hR2, hF2⟩
    refine wp_ite (fun q2 => wp_pure ?_) fun q2 => ?_
    · exact ⟨j + 1, ws2, Ds2, tyw, ty2, I2, fs2, rfl, hj', hc2, hm2, hS2, hl2, hR2, hF2, .inl q2⟩
    obtain ⟨tg, g1, g2⟩ := rdT q2 hm2
    refine wp_ev (by exact g1) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨j + 1, ws2, Ds2, 0, ty2, I2, fs2, rfl, hj', hc2, hm2, hS2, hl2, hR2, hF2, .inl rfl⟩)
    obtain ⟨x, y, -, k2, -, k4, k5, k6⟩ := g2 q3
    exact wp_ev (by exact k2) (wp_pure ⟨j + 1, ws2, Ds2, I2.N y, ty2, I2, fs2, rfl, hj', hc2, hm2, hS2, hl2, hR2, hF2, .inr ⟨y, k4, by rw [k5], k6.succ⟩⟩)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.memo_wp
