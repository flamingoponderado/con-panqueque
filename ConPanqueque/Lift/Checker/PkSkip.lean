import ConPanqueque.Lift.Checker.PkVal

/-!
# a theorem or a definition that another process checks

**`pk_skip_wp`**: with `RK_OTHER` set, `pk_value` stores the constant of a name that con-leche does not treat specially, and checks nothing.  The driver's invariant holds at the environment with the constant if the declaration has its guards
(what its owner finds).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (thmC defnC)
open NM (envWF_thm envWF_defn envWF_axiom hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK kindOf Bnd NR PlainC Carry EnvLe hintReg Rec2 recStart Snap)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

set_option maxRecDepth 8000 in
/-- **`pk_other`**: the constant of a record that another process checks. -/
theorem pk_other_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn) (hv : vn < nn)
    {kd lpp rk fl : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (hlen : xs.length < 2 ^ 28) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296)
    (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    {cv : ConstantVal} {value : Expr} {ci : ConstantInfo} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hval : value = absN fs.atoms fs.nodes vn)
    (hci : (kd = 3 ∧ ci = thmC cv) ∨ (kd = 7 ∧ ci = .axiomInfo cv) ∨ ∃ hint, kd = 2 ∧ ci = defnC cv value hint ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false))
    (hsp : NM.L2.special (fs.atoms.name c) = false) (hG : NM.HeaderGuards env cv) (hV : NM.ValueGuards env cv value) :
    wp (Nm.l_pk_other C (nw c) (I.N tn) (I.N vn) kd lpp (nw xs.length) rk fl) (fun _ s' => SameF s.ffi s'.ffi ∧ KStep s.mem s'.mem ∧ ∃ S' Lp' fs', fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) ∧ FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty b s' I fs' g l c0) X s := by
  have hB := h.bN
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  obtain ⟨ek, hek⟩ : ∃ ek : W, ek = if kd = 7 then 1 else kd := ⟨_, rfl⟩
  show wp (Nm.s_pk_other C _ _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_other]
  refine wp_retS ?_
  refine wp_seqI (fun vs s' => vs = [0, ek, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s)
    (wp_ite (fun q => wp_pure ⟨by rw [hek, ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [hek, ite_eq_right q], rfl⟩) ?_
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, ek, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s)
    (wp_ite (fun q => wp_pure ⟨by rw [ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [ite_eq_right q], rfl⟩) ?_
  rintro vs s ⟨rfl, rfl⟩
  nrm
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 := fun n q => by have := h.hi n q; omega
  have nr : ∀ n, n < nn → NR fs n (absN fs.atoms fs.nodes n) := fun n hn => ⟨by rw [hp.evm.nod.sz]; exact hn, rfl⟩
  have args : ArgsAt C s.mem lpp (xs.map nw) := by
    refine ⟨hL.al, hL.ids.1, fun j x hj => ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have e : slot4 lpp j = ad4 lpp j := by unfold slot4 ad4 nw; bv_omega
    rw [e]
    refine (hL.ids.2 j hj').trans ?_
    rw [← hj, List.getElem?_eq_getElem hj']
  have kk : ek = nw (kindOf (some ci)) ∧ PlainC ci ∧ ci.name = fs.atoms.name c ∧ ci.toConstantVal = cv := by
    rcases hci with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hint, rfl, rfl, -⟩ <;> exact ⟨by rw [hek]; rfl, trivial, by rw [hcv]; rfl, rfl⟩
  obtain ⟨kk1, kk2, kk3, kk4⟩ := kk
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, ek, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ SameF s.ffi s'.ffi ∧
      ∃ i pl k n a', InstQ C S fs I s.mem c ek fl (if kd = 2 then I.N vn else 0) tn xs i pl k n a' s'.mem)
    (wp_call ((show wp (Nm.l_fe_inst C (nw c) ek fl (I.N tn) (if kd = 2 then I.N vn else 0) lpp (nw xs.length)) _ _ _ from
      (fe_inst_wp (s := s.dec) hA hA.domL hX (hE 14) hp.evm.lvl hp.evm.nod hh h.pre.wf h.drop h.room h.cin hcn (by rw [hek]; rcases hci with ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩ <;> rw [e] <;> decide) hfl
        (by split; (exact hh vn hv); decide) ht args (fun x hx => by have := hxs' x hx; omega) hlen (by omega) (by omega))).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro vs s9 ⟨rfl, f9, i, pl, k, n, a', hq⟩
  nrm
  have iB := hq.lt
  have r0 := rowA_nat iB
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  refine wp_call ((c_row_wp hctx (s := s9.dec) (c := nw c) hq.own fun e => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun x s1 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
  subst e3
  have e1 : s1.mem = s9.mem := e1
  have e2 : s1.ffi = s9.ffi := e2
  refine wp_upd (m := upd1 s9.mem (rowA i + 56) rk) (by rw [e1]; exact st64_dom (gl _ (by show (rowA i + 56).toNat % 8 = 0; omega) (by show _ ≤ (rowA i + 56).toNat; omega) (by show (rowA i + 56).toNat < _; omega))) ?_
  -- the constant is stored
  obtain ⟨S2, Lp2, fs2, h10, j1, j2, j3, j4⟩ : ∃ S2 Lp2 fs2, (FInv hctx hA hX slot cmp B nnm (env.consC ci) S2 Lp2 Rl nn ty b (⟨upd1 s9.mem (rowA i + 56) rk, s1.clock, s1.ffi⟩ : St σ) I fs2 g l c0 ∧ fs2.nodes = fs.nodes ∧ fs2.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S2 p ps) ∧ ∀ n, n < nn → absN fs2.atoms fs.nodes n = absN fs.atoms fs.nodes n) := by
    have hsp : NM.L2.special ci.name = false := by rw [kk3]; exact hsp
    subst kk1
    refine h.install (s' := ⟨upd1 s9.mem (rowA i + 56) rk, s1.clock, s1.ffi⟩) (i := i) (pl := pl) (k := k) (n := n) (tn := tn) (vn := vn) (rk := rk) (m1 := s9.mem) (a' := a') (by show SameF s.ffi s1.ffi; rw [e2]; exact f9) hcn c00 hq
      (fun q hq' => upd1_ne _ _ hq') (by
        show ld64 C (upd1 s9.mem (rowA i + 56) rk) _ = _
        rw [ld64_dom (gl _ (by omega) (by omega) (by omega)), upd1_self])
      hf hf8 hlen (by rw [kk3]) (by have := hG.fresh; rw [hcv] at this; rw [kk3]; exact this) (NM.L2.special_lit hsp) kk2 ?_ ht (by rw [kk4, hcv]; exact nr tn ht) (by rw [kk4, hcv])
      (rank := match ci with | .defnInfo _ _ hint => hintRank hint | _ => none) (reg := match ci with | .defnInfo _ _ hint => hintReg hint | _ => false) ?_ ?_
    · rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, -, rfl, -⟩
      · exact envWF_thm h.ct.wf hG.toHeaderG
      · exact envWF_axiom h.ct.wf hG.toHeaderG
      · exact envWF_defn h.ct.wf hint hG.toHeaderG hV
    · intro e
      rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, g0, rfl, g1, g2, g3⟩
      · exact absurd e (by simp [kindOf])
      · exact absurd e (by simp [kindOf])
      · exact ⟨by rw [ite_eq_left g0], hv, g1, g2, g3⟩
    · intro cv' value' hint' e
      rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, -, rfl, -⟩
      · exact nomatch e
      · exact nomatch e
      · obtain ⟨-, rfl, rfl⟩ := ConstantInfo.defnInfo.inj e
        exact ⟨by rw [hval]; exact nr vn hv, rfl, rfl⟩
  have out : ∀ q : W, AreaG q → ¬ ChgP q → q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → upd1 s9.mem (rowA i + 56) rk q = s.mem q := fun q q1 q2 q3 q4 q5 => by
    have e : ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) ∧ ¬ LlOwn q := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · unfold AreaG at q1; omega
      · have := (show LvA q from .inr (.inl x.ls)).num; unfold AreaG at q1; omega
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), hq.out q q3 q4 q5 e.2 (by omega)]
  have fin0 : SameF s.ffi s1.ffi := by rw [e2]; exact f9
  exact wp_pure ⟨fin0, out, S2, Lp2, fs2, j1, j2, j3, j4, h10⟩

set_option maxRecDepth 8000 in
/-- **`pk_value`**, for a record of another process. -/
theorem pk_skip_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn) (hv : vn < nn)
    {kd lpp rk fl : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (hlen : xs.length < 2 ^ 28) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296)
    (hrk : s.mem 68719484768 ≠ 0) (hwt : ∃ pw, ld64 C s.mem (115964116992 + nw c <<< (4 : Nat) + 8) = some pw ∧ pw >>> (48 : Nat) = 0) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    {cv : ConstantVal} {value : Expr} {ci : ConstantInfo} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hval : value = absN fs.atoms fs.nodes vn)
    (hci : (kd = 3 ∧ ci = thmC cv) ∨ (kd = 7 ∧ ci = .axiomInfo cv) ∨ ∃ hint, kd = 2 ∧ ci = defnC cv value hint ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false))
    (hsp : NM.L2.special (fs.atoms.name c) = false) (hG : NM.HeaderGuards env cv) (hV : NM.ValueGuards env cv value) :
    wp (Nm.l_pk_value C (nw c) (I.N tn) (I.N vn) kd lpp (nw xs.length) rk fl) (fun _ s' => SameF s.ffi s'.ffi ∧ KStep s.mem s'.mem ∧ ∃ S' Lp' fs', fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) ∧ FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty b s' I fs' g l c0) X s := by
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  obtain ⟨pw, w1, w2⟩ := hwt
  show wp (Nm.s_pk_value C _ _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_value]
  refine wp_ev (a := s.mem 68719484768) (ld64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  refine wp_retS ?_
  refine wp_seqS (wp_ite (fun _ => wp_ev w1 (wp_ite (fun _ => ?_) fun e => absurd w2 e)) fun q => absurd hrk q)
  exact wp_seqS (wp_call ((pk_other_wp (s := s.dec) hE { h with pre := h.pre.dec } hc c00 ht hv hL hxs hlen p1 p2 hfl hf hf8 hcv hval hci hsp hG hV).imp (fun _ _ q => wp_pure (wp_pure q)) fun _ _ _ x => wp_throw x))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_other_wp
#print axioms ConPanqueque.Lift.Front.pk_skip_wp
