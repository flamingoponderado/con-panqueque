import ConPanqueque.Lift.Checker.PkMid

/-!
# a theorem or a definition

**`pk_value_wp`**: `pk_value`, for a name that con-leche does not treat specially, returns only if the record is one that the model accepts (`Rec2`, from a state that `Bnd` allows
behind the chain's); and it leaves the driver's invariant at the environment with the new constant.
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

section
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- What a record may write in the front end's memory. -/
def KStep (m m' : W → W) : Prop := ∀ q, AreaG q → ¬ ChgP q → q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → m' q = m q

universe w
set_option maxRecDepth 8000 in
/-- **`pk_value`**, at a name without a gate. -/
theorem pk_value_wp (V : Type w) [ConLeche.SetTheory V] (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : cmp.OK)
    (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn) (hv : vn < nn)
    {kd lpp rk fl : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296)
    (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) (hng : (kd = 2 → natOpName (fs.atoms.name c) = false) ∧ (kd = 7 → fs.atoms.name c ∉ reduceOpNames)) (hrk : s.mem 68719484768 = 0 ∨ ∃ pw, ld64 C s.mem (115964116992 + nw c <<< (4 : Nat) + 8) = some pw ∧ pw >>> (48 : Nat) ≠ 0) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    {cv : ConstantVal} {value : Expr} {ci : ConstantInfo} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hval : value = absN fs.atoms fs.nodes vn)
    (hci : (kd = 3 ∧ ci = thmC cv) ∨ (kd = 7 ∧ ci = .axiomInfo cv) ∨ ∃ hint, kd = 2 ∧ ci = defnC cv value hint ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false)) :
    wp (Nm.l_pk_value C (nw c) (I.N tn) (I.N vn) kd lpp (nw xs.length) rk fl) (fun _ s' => SameF s.ffi s'.ffi ∧ KStep s.mem s'.mem ∧ (fs.atoms.name c ≠ sorryAxName ∧ fs.atoms.name c ∉ reduceOpNames) ∧ NM.HeaderGuards env cv ∧ NM.ValueGuards env cv value ∧ ∃ g', NM.L2.ValQ V env g g' cv value (decide (kd = 3)) ∧
      ∃ S' Lp' ty' b' I' fs' c', I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧ (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) ∧
        FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty' b' s' I' fs' g' [] c') X s := by
  have hB := h.bN
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have ec : (nw c).toNat = c := nw_toNat (by omega)
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have wn := watch_nat hcn
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  obtain ⟨ek, hek⟩ : ∃ ek : W, ek = if kd = 7 then 1 else kd := ⟨_, rfl⟩
  have ek3 : (ek = 3) = (kd = 3) := by rw [hek]; rcases hci with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ <;> decide
  show wp (Nm.s_pk_value C _ _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_value]
  refine wp_ev (a := s.mem 68719484768) (ld64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  refine wp_retS ?_
  refine wp_seqI (fun vs s' => vs = [nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · obtain ⟨pw, w1, w2⟩ := hrk.resolve_left q
    exact wp_ev w1 (wp_ite (fun e => absurd e w2) fun _ => wp_pure ⟨rfl, rfl⟩)
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_call ((pk_names_wp (s := s.dec) hctx hA hE (hP.cellK h.nam hc) h.nam hc).imp (fun al s1 h1 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨⟨m1, f1⟩, hR⟩ := h1
  have m1 : s1.mem = s.mem := m1
  have f1 : s1.ffi = s.ffi := f1
  obtain ⟨rfl, hsp, nsy, nrd⟩ : al = 0 ∧ NM.L2.special (fs.atoms.name c) = false ∧ fs.atoms.name c ≠ sorryAxName ∧ fs.atoms.name c ∉ reduceOpNames := by
    rcases hR with h | ⟨h0, ⟨-, h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact h
    · exact absurd h2 (hng.2 h1)
    · have h3 := hng.1 h1
      simp only [natOpName, Bool.or_eq_false_iff] at h3
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
      rcases h2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h h0
      · rw [h4] at h; exact nomatch h
      · rw [h5] at h; exact nomatch h
      · rw [h6] at h; exact nomatch h
      · rw [h7] at h; exact nomatch h
  have k1 : Kst C fs.atoms B env s s1 := by
    have e : ∀ q, ¬ Scr q → s1.mem q = s.mem q := fun q _ => by rw [m1]
    exact ⟨by rw [f1]; exact .refl _, .scr e, h.fr.scr hA hB e, fun q _ => by rw [m1]⟩
  clear f1 hR
  have hL1 : LpA C s1.mem lpp (nw xs.length) (xs.map nw) := by rw [m1]; exact hL
  refine wp_popS (wp_seqI (fun vs s' => vs = [ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s1) (wp_ite (fun q => wp_pure ⟨by rw [hek, ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [hek, ite_eq_right q], rfl⟩) ?_)
  rintro vs s1 ⟨rfl, rfl⟩
  nrm
  -- the check
  refine wp_popS (checked_wp (ek := ek) hcmp hz hE (h.step k1.sf k1.st k1.fr) hc ht hv hL1 hxs p1 p2 fun w s8 R L => ?_)
  obtain ⟨f7, m7, S', ty', b', I', fs', g', l', c', h8, a12, a9, an, sn, nr, eg, rfl, ck⟩ := L
  obtain rfl : fs' = g' := eg.symm
  have hH : NM.headerB env cv = true := by rw [hcv]; exact header_of R.fresh hsp R.nodup R.ty
  have hV : NM.valueB env cv value = true := by rw [hcv, hval]; exact value_of (cv := ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) R.vl
  have sn : S'.nm = S.nm := sn
  rw [show decide (ek = 3) = decide (kd = 3) from decide_eq_decide.mpr (iff_of_eq ek3), ← hval] at ck
  have vq := (ck.val (V := V) (by rw [hcv]) hcmp (NM.headerB_sound hH).toHeaderG (NM.valueB_sound hV) h.car).1
  -- the front end's memory so far
  have so : ∀ q : W, AreaG q → ¬ ChgP q → s8.mem q = s.mem q := fun q q1 q2 => (m7 q q1 q2).trans (by rw [m1])
  refine wp_seqI (fun vs s' => vs = [w, ek, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s8) (wp_pure ⟨rfl, rfl⟩) ?_
  rintro vs s8 ⟨rfl, rfl⟩
  try nrm
  refine wp_popS (wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s8)
    (wp_ite (fun q => wp_pure ⟨by rw [ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [ite_eq_right q], rfl⟩) ?_)
  rintro vs s8 ⟨rfl, rfl⟩
  try nrm
  -- the constant is stored
  obtain ⟨cells8, hp8, -⟩ := h8.pre.far
  have hh8 : ∀ n, n < nn → (I'.N n).toNat < 2 ^ 32 := fun n q => by have := h8.hi n q; omega
  have hlen : xs.length < 2 ^ 28 := by
    have nd : Name.nodup cv.levelParams = true := by
      simp only [NM.headerB, NM.headerGB, Bool.and_eq_true] at hH; exact hH.1.1.1.1.1.1.1.2
    have := nodup_len (f := fs.atoms.name) (by rw [hcv] at nd; exact nd) hxs
    have := h.nam.bd
    omega
  have args : ArgsAt C s8.mem lpp (xs.map nw) := by
    refine ⟨hL.al, hL.ids.1, fun j x hj => ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have e : slot4 lpp j = ad4 lpp j := by unfold slot4 ad4 nw; bv_omega
    have e2 := ad4_toNat (p := lpp) (i := j) (by have := hL.ids.1; omega)
    have hj2 : j < xs.length := by rwa [List.length_map] at hj'
    have := hL.al
    rw [e]
    refine (ld32_congr (by omega) (so _ (by unfold AreaG; rw [align8_toNat]; omega) fun x => by have := x.num; rw [align8_toNat] at this; omega)).trans ((hL.ids.2 j hj').trans ?_)
    rw [← hj, List.getElem?_eq_getElem hj']
  have kk : ek = nw (kindOf (some ci)) ∧ PlainC ci ∧ ci.name = fs.atoms.name c ∧ ci.toConstantVal = cv := by
    rcases hci with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hint, rfl, rfl, -⟩ <;> exact ⟨by rw [hek]; rfl, trivial, by rw [hcv]; rfl, rfl⟩
  obtain ⟨kk1, kk2, kk3, kk4⟩ := kk
  have hG := NM.headerB_sound hH
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ SameF s8.ffi s'.ffi ∧
      ∃ i pl k n a', InstQ C S' fs' I' s8.mem c ek fl (if kd = 2 then I.N vn else 0) tn xs i pl k n a' s'.mem)
    (wp_call ((show wp (Nm.l_fe_inst C (nw c) ek fl (I.N tn) (if kd = 2 then I.N vn else 0) lpp (nw xs.length)) _ _ _ by
      rw [← a12]
      exact (fe_inst_wp (s := s8.dec) hA hA.domL hX (hE 14) hp8.evm.lvl hp8.evm.nod hh8 h8.pre.wf h8.drop h8.room h8.cin hcn (by rw [hek]; rcases hci with ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩ <;> rw [e] <;> decide) hfl
        (by split; (exact hh8 vn hv); decide) ht args (fun x hx => by have := hxs' x hx; omega) hlen (by omega) (by omega)).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x))) ?_
  rintro vs s9 ⟨rfl, f9, i, pl, k, n, a', hq⟩
  try nrm
  have iB := hq.lt
  have r0 := rowA_nat iB
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s'.ffi = s9.ffi ∧ s'.mem = upd1 s9.mem (rowA i + 56) rk)
    (wp_call ((c_row_wp hctx (s := s9.dec) (c := nw c) hq.own fun e => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun x s' ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)) ?_
  · subst e3
    refine wp_upd (m := upd1 s9.mem (rowA i + 56) rk) ?_ (wp_pure ⟨rfl, e2, rfl⟩)
    rw [e1]; exact st64_dom (gl _ (by show (rowA i + 56).toNat % 8 = 0; omega) (by show _ ≤ (rowA i + 56).toNat; omega) (by show (rowA i + 56).toNat < _; omega))
  rintro vs s10 ⟨rfl, f10, m10⟩
  try nrm
  refine wp_seqI (fun _ s' => s' = s10) (wp_pure rfl) ?_
  rintro vs s11 e11
  have e11 := e11.symm
  subst e11
  have hfr : env.find? ci.name = none := by have := hG.fresh; rw [hcv] at this; rw [kk3]; exact this
  have hsp : NM.L2.special ci.name = false := by rw [kk3]; exact hsp
  obtain ⟨S2, Lp2, fs2, h10⟩ : ∃ S2 Lp2 fs2, (FInv hctx hA hX slot cmp B nnm (env.consC ci) S2 Lp2 Rl nn ty' b' s10 I' fs2 fs' [] c' ∧ fs2.nodes = fs'.nodes ∧ fs2.atoms.name = fs'.atoms.name ∧ (∀ p ps, S' p ps → S2 p ps) ∧ ∀ n, n < nn → absN fs2.atoms fs'.nodes n = absN fs'.atoms fs'.nodes n) := by
    subst kk1
    refine h8.install (s' := s10) (i := i) (pl := pl) (k := k) (n := n) (tn := tn) (vn := vn) (rk := rk) (m1 := s9.mem) (a' := a') (by show SameF s8.ffi s10.ffi; rw [f10]; exact f9) hcn c00 hq
      (fun q hq' => by show s10.mem q = _; rw [m10, upd1_ne _ _ hq']) (by
        show ld64 C s10.mem _ = _
        rw [m10, ld64_dom (gl _ (by omega) (by omega) (by omega)), upd1_self])
      hf hf8 hlen (by rw [an, kk3]) hfr (NM.L2.special_lit hsp) kk2 ?_ ht (by rw [kk4, hcv]; exact nr tn ht) (by rw [kk4, hcv, an])
      (rank := match ci with | .defnInfo _ _ hint => hintRank hint | _ => none) (reg := match ci with | .defnInfo _ _ hint => hintReg hint | _ => false) ?_ ?_
    · rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, -, rfl, -⟩
      · exact envWF_thm h.ct.wf hG.toHeaderG
      · exact envWF_axiom h.ct.wf hG.toHeaderG
      · exact envWF_defn h.ct.wf hint hG.toHeaderG (NM.valueB_sound hV)
    · intro e
      rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, g0, rfl, g1, g2, g3⟩
      · exact absurd e (by simp [kindOf])
      · exact absurd e (by simp [kindOf])
      · exact ⟨by rw [ite_eq_left g0, a12], hv, g1, g2, g3⟩
    · intro cv' value' hint' e
      rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, -, rfl, -⟩
      · exact nomatch e
      · exact nomatch e
      · obtain ⟨-, rfl, rfl⟩ := ConstantInfo.defnInfo.inj e
        exact ⟨by rw [hval]; exact nr vn hv, rfl, rfl⟩
  refine wp_pure ⟨?_, fun q q1 q2 q3 q4 q5 => ?_, ⟨nsy, nrd⟩, hG, NM.valueB_sound hV, fs', vq, S2, Lp2, ty', b', I', fs2, c', a12, h10.2.1.trans a9, h10.2.2.1.trans an, fun p ps q => h10.2.2.2.1 p ps (by show S'.nm p ps; rw [sn]; exact q), fun n hn => by
    have := h10.2.2.2.2 n hn; rw [a9] at this; rw [this]; have := (nr n hn).2; rw [a9] at this; exact this, h10.1⟩
  · show SameF s.ffi s10.ffi; rw [f10]; exact (k1.sf.trans f7).trans f9
  · show s10.mem q = _
    have e : ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) ∧ ¬ LlOwn q := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · unfold AreaG at q1; omega
      · have := (show LvA q from .inr (.inl x.ls)).num; unfold AreaG at q1; omega
    rw [m10, upd1_ne _ _ (ne_of_toNat (by omega)), hq.out q q3 q4 q5 e.2 (by omega)]
    exact so q q1 q2
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_value_wp
