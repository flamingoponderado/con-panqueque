import ConPanqueque.Lift.Checker.GtMid

/-!
# `pk_value` at a gated name

**`pk_gated_wp`**: a definition or an opaque constant whose name con-leche treats specially.  The engine's run is that of the same record at a numeric name; the gate adds what the name asks for, and both together are the
semantic step `Oth2`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (defnC)
open NM (ValueRows)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN CtOK kindOf Bnd NR recStart QP2 Oth2)

variable {σ : Type}

theorem gt_special {n : Name} (h : natOpName n = true) : NM.L2.special n = true := by
  have k : ∀ n ∈ gtNm, NM.L2.special n = true := by decide +kernel
  exact k _ (gtNm_mem h)

universe w
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {V : Type w} [ConLeche.SetTheory V]
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pk_value`**, at a name with a gate. -/
theorem pk_gated_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : cmp.OK)
    (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (h : FInv hctx hA (hE 11) slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn) (hv : vn < nn)
    {kd lpp rk fl : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 133143986176 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 133211095040)
    (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) (hEv : Ev3 C env s.mem) (hng : (kd = 2 ∧ natOpName (fs.atoms.name c) = true) ∨ (kd = 7 ∧ fs.atoms.name c ∈ reduceOpNames)) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    {cv : ConstantVal} {value : Expr} {D : Declaration} {ci : ConstantInfo} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hval : value = absN fs.atoms fs.nodes vn)
    (hD : ∀ gt, gt ≠ 0 → NamesR (fs.atoms.name c) kd gt → GtC cv value kd gt rk fl D ci) :
    wp (Nm.l_pk_value C (nw c) (I.N tn) (I.N vn) kd lpp (nw xs.length) rk fl) (fun _ s' => env.find? cv.name = none ∧ ∃ g' L, Oth2 V env g D (env.consC ci) g' L ∧ SameF s.ffi s'.ffi ∧
      (∀ q, AreaG q → ¬ ChgP q → ¬ QuW q → ¬ GtWr q → ¬ InW q → s'.mem q = s.mem q) ∧ ∃ Q : Bst (⟨hctx, hA, hE, cmp, nnm, env.consC ci⟩ : Gx σ C X) g' s', nn ≤ Q.nn ∧ (∀ n, n < nn → Q.I.N n = I.N n) ∧ Q.fs.atoms.name = fs.atoms.name ∧
        (∀ n, n < nn → absN Q.fs.atoms Q.fs.nodes n = absN fs.atoms fs.nodes n) ∧ PinC C s'.mem Q.fs.atoms Q.fs.nodes Q.I Q.nn nnm Q.S.nm ∧ Ev3 C (env.consC ci) s'.mem) X s := by
  have hB := h.bN
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have ec : (nw c).toNat = c := nw_toNat (by omega)
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have wn := watch_nat hcn
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  obtain ⟨ek, hek⟩ : ∃ ek : W, ek = if kd = 7 then 1 else kd := ⟨_, rfl⟩
  have ek3 : ek ≠ 3 := by rw [hek]; rcases hng with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  show wp (Nm.s_pk_value C _ _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_value]
  refine wp_ev (a := s.mem 68719484768) (ld64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  refine wp_retS ?_
  refine wp_seqI (fun vs s' => vs = [nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · -- a gated name is watched: its owner's check is done here too
    obtain ⟨pw, w1, w2⟩ := h.nam.watch c hc
    refine wp_ev w1 (wp_ite (fun e => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    obtain ⟨e1, e2⟩ := w2 e
    rcases hng with ⟨-, g⟩ | ⟨-, g⟩
    · simp [NM.L2.special, g] at e1
    · simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false] at g
      exact absurd (by rcases g with g | g <;> rw [g] <;> decide) e2
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_call ((pk_names_wp (s := s.dec) hctx hA hE (hP.cellK h.nam hc) h.nam hc).imp (fun al s1 h1 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨⟨m1, f1⟩, hR⟩ := h1
  have m1 : s1.mem = s.mem := m1
  have f1 : s1.ffi = s.ffi := f1
  have al0 : al ≠ 0 := by
    rintro rfl
    rcases hR with ⟨-, h1, -, h3⟩ | ⟨h0, -⟩
    · rcases hng with ⟨-, h⟩ | ⟨-, h⟩
      · rw [gt_special h] at h1; exact nomatch h1
      · exact h3 h
    · exact h0 rfl
  have hC := hD al al0 hR
  have k1 : Kst C fs.atoms B env s s1 := by
    have e : ∀ q, ¬ Scr q → s1.mem q = s.mem q := fun q _ => by rw [m1]
    exact ⟨by rw [f1]; exact .refl _, .scr e, h.fr.scr hA hB e, fun q _ => by rw [m1]⟩
  clear f1
  have hL1 : LpA C s1.mem lpp (nw xs.length) (xs.map nw) := by rw [m1]; exact hL
  refine wp_popS (wp_seqI (fun vs s' => vs = [ek, al, nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s1) (wp_ite (fun q => wp_pure ⟨by rw [hek, ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [hek, ite_eq_right q], rfl⟩) ?_)
  rintro vs s1 ⟨rfl, rfl⟩
  nrm
  -- the check
  refine wp_popS (checked_wp (ek := ek) hcmp hz hE (h.step k1.sf k1.st k1.fr) hc ht hv hL1 hxs (by omega) (by omega) fun w s8 R L => ?_)
  obtain ⟨f7, m7, S', ty', b', I', fs', g', l', c', h8, a12, a9, an, sn, nr, eg, rfl, ck⟩ := L
  obtain rfl : fs' = g' := eg.symm
  have sn : S'.nm = S.nm := sn
  have hH : HdN env cv := by rw [hcv]; exact R.hdn
  have hV : NM.valueB env cv value = true := by rw [hcv, hval]; exact value_of (cv := ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) R.vl
  have gv := NM.valueB_sound hV
  obtain ⟨k0, hg0⟩ := hH.num
  rw [decide_eq_false ek3, ← hval] at ck
  obtain ⟨sg0, vq⟩ := (ck.val (V := V) (cv := ⟨NM.L2.numNm k0, cv.levelParams, cv.type⟩) (by rw [hcv]) hcmp hg0 ⟨gv.closed, gv.nofvar, gv.lps, gv.resolve⟩ h.car).1
  -- the front end's memory so far
  have so : ∀ q : W, AreaG q → ¬ ChgP q → s8.mem q = s.mem q := fun q q1 q2 => (m7 q q1 q2).trans (by rw [m1])
  have ab' : ∀ n, n < nn → absN fs'.atoms fs'.nodes n = absN fs.atoms fs.nodes n := fun n hn => (nr n hn).2
  have hP8 : PinC C s8.mem fs'.atoms fs'.nodes I' nn nnm S'.nm := hP.grow (fun q hq => so q (by unfold PinA at hq; unfold AreaG; omega) fun x => by have := x.num; unfold PinA at hq; omega) an (Nat.le_refl _) ab' (fun n _ => by rw [a12]) fun p ps x => by rw [sn]; exact x
  have hE8 : Ev3 C env s8.mem := hEv.keep hA hEv.of fun q hq => so q (by unfold AreaG; omega) fun x => by have := x.num; omega
  have hL8 : LpA C s8.mem lpp (nw xs.length) (xs.map nw) := by
    refine ⟨⟨hL.ids.1, fun i hi => ?_⟩, hL.len, hL.al, hL.lo, hL.hi⟩
    have e := ad4_toNat (p := lpp) (i := i) (by have := hL.ids.1; omega)
    have hi' : i < xs.length := by rwa [List.length_map] at hi
    have := hL.al
    exact (ld32_congr (by omega) (so _ (by unfold AreaG; rw [align8_toNat]; omega) fun x => by have := x.num; rw [align8_toNat] at this; omega)).trans (hL.ids.2 i hi)
  have hlen : xs.length < 2 ^ 28 := by omega
  let G : Gx σ C X := ⟨hctx, hA, hE, cmp, nnm, env⟩
  let Q0 : Bst G fs' s8 := ⟨slot, B, S', Lp, Rl, nn, ty', b', I', fs', [], c', h8⟩
  have key := gtMd_wp (V := V) (G := G) ⟨hcmp, hz, hXp⟩ Q0 (w := w) (tn := tn) (vn := vn) (c := c) (ek := ek) hP8 hE8 hL8 hcn c00 ht hv hxs' hlen p1 p2 hfl hf hf8 (by
    show cv = ⟨fs'.atoms.name c, xs.map fs'.atoms.name, absN fs'.atoms fs'.nodes tn⟩
    rw [an, ab' tn ht]; exact hcv) (by show value = absN fs'.atoms fs'.nodes vn; rw [ab' vn hv]; exact hval) hH gv hC hek
  rw [← a12]
  refine (show wp (gtMd C _) _ _ _ from key).imp (fun r s' hr => ?_) fun _ _ _ x => x
  cases r with
  | retv r0 =>
    obtain ⟨g', sg, P, q1, q2, q3, q4, Q, q5, q6, q7, q8, q9, q10⟩ := (show GtR V Q0 D cv value (env.consC ci) s' from hr)
    refine ⟨hH.fresh, g', _, ⟨_, (vq.seq q1).mono fun m _ x => ⟨x.1.1, x.2⟩, q2⟩, (k1.sf.trans f7).trans q3,
      fun q a1 a2 a3 a4 a5 => (q4 q a1 a3 a4 a5).trans (so q a1 a2), Q, q5, fun n hn => (q6 n hn).trans (by show I'.N n = _; rw [a12]), q7.trans an, fun n hn => (q8 n hn).trans (ab' n hn), q9, q10⟩
  | _ => exact hr.elim
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_gated_wp
