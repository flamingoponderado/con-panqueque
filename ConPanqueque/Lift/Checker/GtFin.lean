import ConPanqueque.Lift.Checker.GtIn
import ConPanqueque.Lift.Checker.PkVal
import ConPanqueque.Lift.Checker.QrRec

/-!
# the end of `pk_value` at a gated name

The constant's row is written, with its rank, and the flags of the literals are computed anew: **`gtTl_wp`**.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM (hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN CtOK CtOK' kindOf NR hintReg)

variable {σ : Type}

section
variable {C : Ctx} {S : SPar} {fs : State} {I : IdMap} {m m1 m2 : W → W} {c tn i pl k n : Nat} {kw fl vw : W} {xs : List Nat} {a' : Atoms} {env : Env} {ci : ConstantInfo}

/-- After the store the kinds are those of the new environment. -/
theorem _root_.ConPanqueque.Lift.Stores.InstQ.kinds (hq : InstQ C S fs I m c kw fl vw tn xs i pl k n a' m1) (hK : Kinds C m fs.atoms env) (hc : c < 2 ^ 27) (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) (hn : fs.atoms.name c = ci.name) (hk : kw ≠ 0)
    (hm : ∀ q : W, q ≠ rowA i + 56 → m2 q = m1 q) : Kinds C m2 fs.atoms (env.consC ci) := by
  have iB := hq.lt
  have r0 := rowA_nat iB
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  intro c' hc'
  have eN := cxC_nat hc'
  have a4 := align8_toNat (cxC c')
  have cx : ld32 C m2 (cxC c') = ld32 C m1 (cxC c') := ld32_congr (by rw [eN]; omega) (hm _ (ne_of_toNat (by rw [a4, eN, r56]; omega)))
  have fnd : (env.consC ci).find? (fs.atoms.name c') = if ci.name = fs.atoms.name c' then some ci else env.find? (fs.atoms.name c') := Env.find?_cons
  by_cases e : c' = c
  · subst e
    have r8 := align8_toNat (rowA i)
    refine ⟨nw i, kw, cx.trans hq.own, ?_, ⟨fun _ => by rw [fnd, ite_eq_left hn.symm]; rfl, fun _ => hk⟩, ?_, ?_⟩
    · exact (ld8_congr (hm (align8 (rowA i)) (ne_of_toNat (by omega)))).trans hq.row.kd
    · show (rowA i).toNat < _; omega
    · show _ ≤ (rowA i).toNat; omega
  · obtain ⟨w, kk, w1, w2, w3, w4, w5⟩ := hK c' hc'
    have w32 : w.toNat < 2 ^ 32 := ld32_lt (by show (cxC c').toNat % 4 = 0; omega) w1
    have ew : (94489280512 + w <<< (7 : Nat) : W).toNat = 94489280512 + 128 * w.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (94489280512 : W).toNat = 94489280512 from rfl]; omega
    have hj : w.toNat < 2 ^ 25 := by omega
    have e' : nw w.toNat = w := by simp [nw]
    obtain ⟨o1, o2⟩ := hq.oth c' hc' e
    have ne := o2 w.toNat hj (by rw [e']; exact w1)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat))
    refine ⟨w, kk, cx.trans (o1.trans w1), ?_, ?_, w4, w5⟩
    · refine (ld8_congr ((hm _ (ne_of_toNat (by omega))).trans (hq.out _ (by omega) (by omega) (by omega) (fun x => ?_) (by omega)))).trans w2
      have := (show LvA _ from .inr (.inl x.ls)).num; omega
    · rw [fnd, ite_eq_right fun x => e (hinj _ _ (x.symm.trans hn.symm))]; exact w3

/-- The flags, still those of the old environment, are right at the new one. -/
theorem LitI.grow {A : Atoms} (h : LitI m A env) (hfr : env.find? ci.name = none) (hm : ∀ q : W, 68719476792 ≤ q.toNat → q.toNat < 68719477496 → q.toNat ≠ 68719476848 → m2 q = m q) : LitO m2 A (env.consC ci) :=
  ⟨fun x => natLit_mono hfr (h.fN.1 (by rw [← hm _ (by decide) (by decide) (by decide)]; exact x)), fun x => byteLit_mono hfr (h.fB.1 (by rw [← hm _ (by decide) (by decide) (by decide)]; exact x)),
    fun x => strLit_mono hfr (h.fS.1 (by rw [← hm _ (by decide) (by decide) (by decide)]; exact x)), fun p N hp => by have := litCells_num hp; rw [hm _ (by omega) (by omega) (by omega)]; exact h.cell p N hp⟩
end

/-- The end of `pk_value`; the locals: the answer of the tests, the engine's kind, the gate, `c`, `ty`, `vl`, the kind, the names and their number, the rank, the flags. -/
noncomputable def gtTl (C : Ctx) (x : List W) : PM σ SR :=
  PM.popS List.tail
    ((if x.getD 7 0 = 2 then PM.pure (SR.norm (x.getD 6 0 :: x)) else PM.pure (SR.norm (0 :: x))).seqS fun x =>
      ((Nm.l_fe_inst C (x.getD 5 0) (x.getD 2 0) (x.getD 12 0) (x.getD 6 0) (x.getD 0 0) (x.getD 9 0) (x.getD 10 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        ((Nm.l_c_row C (x.getD 5 0)).call (fun w => PM.upd (fun x_1 => st64 C x_1 (w + 56) (x.getD 11 0)) (PM.pure (SR.norm x))) PM.throw).seqS fun x =>
          (if x.getD 4 0 = 0 then PM.pure (SR.norm x) else (Nm.l_fe_lits_upd C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun _ => PM.pure (SR.retv 0))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

set_option maxRecDepth 8000 in
theorem gtTl_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} {w ek gt kd lpp rk fl : W} {xs : List Nat} {ci : ConstantInfo} {rank : Option Nat} {reg : Bool} {Q : SR → St σ → Prop}
    (hcn : c < 2 ^ 27) (c00 : c ≠ 0) (hgt : gt ≠ 0) (hek : ek = nw (kindOf (some ci))) (hkd : kd = 2 ↔ kindOf (some ci) = 2) (args : ArgsAt C s.mem lpp (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 27) (hlen : xs.length < 2 ^ 28)
    (p1 : 104152956928 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 148176371712) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0) (hcname : fs.atoms.name c = ci.name) (hfr : env.find? ci.name = none)
    (hpl : NM.L2.PlainC ci) (hwf : EnvWF (env.consC ci)) (ho : OfI (env.consC ci)) (ht : tn < nn) (hvn : vn < nn) (hty : NR fs tn ci.toConstantVal.type) (hlps : ci.toConstantVal.levelParams = xs.map fs.atoms.name)
    (hv : kindOf (some ci) = 2 → rk = rkW rank ∧ (∀ r, rank = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ reg = false))
    (hd : ∀ cv value hint, ci = .defnInfo cv value hint → NR fs vn value ∧ rank = hintRank hint ∧ reg = hintReg hint)
    (hQ : ∀ s' S' Lp' fs', SameF s.ffi s'.ffi → (∀ q, ¬ InW q → ¬ LlOwn q → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s'.mem q = s.mem q) → FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty b s' I fs' g l c0 →
      fs'.nodes = fs.nodes → fs'.atoms.name = fs.atoms.name → (∀ p ps, S p ps → S' p ps) → (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) → Q (.retv 0) s') :
    wp (gtTl C [w, ek, ek, gt, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl]) Q X s := by
  have kd4 : 0 < kindOf (some ci) ∧ kindOf (some ci) < 4 := by
    cases ci <;> first | exact (hpl : False).elim | exact ⟨by simp [kindOf], by simp [kindOf]⟩
  obtain ⟨cells8, hp8, -⟩ := h.pre.far
  have hB := h.bN
  have hh8 : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 := fun n q => by have := h.hi n q; omega
  unfold gtTl
  refine wp_popS (wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, ek, gt, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s)
    (wp_ite (fun q => wp_pure ⟨by rw [ite_eq_left (show kd = 2 from q)]; rfl, rfl⟩) fun q => wp_pure ⟨by rw [ite_eq_right (show ¬ kd = 2 from q)], rfl⟩) ?_)
  rintro vs s ⟨rfl, rfl⟩
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, ek, gt, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ SameF s.ffi s'.ffi ∧
      ∃ i pl k n a', InstQ C S fs I s.mem c ek fl (if kd = 2 then I.N vn else 0) tn xs i pl k n a' s'.mem)
    (wp_call ((show wp (Nm.l_fe_inst C (nw c) ek fl (I.N tn) (if kd = 2 then I.N vn else 0) lpp (nw xs.length)) _ _ _ from
      (fe_inst_wp (s := s.dec) hA hA.domL hX (hE 14) hp8.evm.lvl hp8.evm.nod hh8 h.pre.wf h.drop h.room h.cin hcn (by rw [hek, nw_toNat (by omega)]; omega) hfl
        (by split; (exact hh8 vn hvn); decide) ht args (fun x hx => by have := hxs x hx; omega) hlen p1 (.inl p2)).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x))) ?_
  rintro vs s9 ⟨rfl, f9, i, pl, k, n, a', hq⟩
  have iB := hq.lt
  have r0 := rowA_nat iB
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, ek, gt, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s'.ffi = s9.ffi ∧ s'.mem = upd1 s9.mem (rowA i + 56) rk)
    (wp_call ((c_row_wp hctx (s := s9.dec) (c := nw c) hq.own fun e => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun x s' ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)) ?_
  · subst e3
    refine wp_upd (m := upd1 s9.mem (rowA i + 56) rk) ?_ (wp_pure ⟨rfl, e2, rfl⟩)
    rw [e1]; exact st64_dom (hA _ (by show (rowA i + 56).toNat % 8 = 0; omega) (by show _ ≤ (rowA i + 56).toNat; omega) (by show (rowA i + 56).toNat < _; omega))
  rintro vs s10 ⟨rfl, f10, m10⟩
  have o10 : ∀ q : W, q ≠ rowA i + 56 → s10.mem q = s9.mem q := fun q hq' => by rw [m10, upd1_ne _ _ hq']
  have out : ∀ q, ¬ InW q → ¬ LlOwn q → s10.mem q = s.mem q := fun q a1 a2 => by
    unfold InW at a1
    exact (o10 q (ne_of_toNat (by omega))).trans (hq.out q (by omega) (by omega) (by omega) a2 (by omega))
  have k10 : Kinds C s10.mem fs.atoms (env.consC ci) := hq.kinds h.fr.dep.kinds hcn h.inj.name hcname (by rw [hek]; intro e; have := nw_inj (a := kindOf (some ci)) (b := 0) (by omega) (by decide) e; omega) o10
  have l10 : LitO s10.mem fs.atoms (env.consC ci) := h.fr.dep.lits.grow hfr fun q q1 q2 q3 => out q (by unfold InW; omega) fun x => by have := (show LvA _ from .inr (.inl x.ls)).num; omega
  refine wp_seqI (fun _ s' => s'.ffi = s10.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s10.mem q) ∧ LitI s'.mem fs.atoms (env.consC ci)) (wp_ite (fun q => absurd q hgt) fun _ =>
    wp_call ((lits_upd_wp hA (s := s10.dec) k10 l10).imp (fun _ s' ⟨e1, e2, e3, e4⟩ => wp_pure ⟨e1, e2, e3.toI e4⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro vs s11 ⟨f11, o11, l11⟩
  have nl : ∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → ¬ LitC q := fun q hq' x => hq' (by rcases x with rfl | rfl | rfl <;> decide)
  have f : SameF s.ffi s11.ffi := by rw [f11, f10]; exact f9
  subst hek
  obtain ⟨S2, Lp2, fs2, h1, h2, h3, h4, h5⟩ := h.installF (s' := s11) (i := i) (pl := pl) (k := k) (n := n) (tn := tn) (vn := vn) (rk := rk) (m1 := s9.mem) (a' := a') f hcn c00 hq
    (fun q q1 q2 => (o11 q (nl q q2)).trans (o10 q q1)) (by
      rw [ld64_congr' (o11 _ (nl _ (by omega))), m10, ld64_dom (hA _ (by omega) (by omega) (by omega)), upd1_self])
    hf hf8 hlen hcname hfr hpl hwf ht hty hlps (fun e => ⟨by rw [ite_eq_left (hkd.2 e)], hvn, hv e⟩) hd l11 ho
  exact wp_pure (hQ s11 S2 Lp2 fs2 f (fun q a1 a2 a3 => (o11 q (nl q a3)).trans (out q a1 a2)) h1 h2 h3 h4 h5)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gtTl_wp
