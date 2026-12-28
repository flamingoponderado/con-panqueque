import ConPanqueque.Lift.Trial.CvUnit

/-!
# Trial: `unit_rule`

**`unit_rule_wp`**: `unit_rule` is the model's `unitRule2`: at a known type the test of that type; otherwise the cheap type of a neutral left side is tested first, then its full type, and the
type of the right side is checked against it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec K VOK VRec T2 Pend2 TQ nodeRow rowD vdOf headArgs2 LvlCmp tyQ dropP2 unitLike2 neut2 unitRule2)

variable {σ : Type}

/-! ### The model's runs -/

section
variable {Ul : Nat × Nat → Nat → K Bool} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Ck : Nat × Nat → T2 → Nat → K Bool} {Io : Nat × Nat → Nat → K Nat} {fs fs1 fs2 fs3 fs4 fs' : State} {a b t : Nat} {r : Bool}

def urU (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool) (b ta : Nat) (k : Nat × Nat) : Bool → K Bool
  | true => dropP2 (InP k) b >>= fun Tb => Ck k Tb ta
  | false => pure false

def urQ (Ul : Nat × Nat → Nat → K Bool) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool) (b : Nat) (k : Nat × Nat) : TQ → K Bool
  | .val ta => Ul k ta >>= urU InP Ck b ta k
  | .lam _ _ _ => pure false
  | .bad => K.fail .internal

def urP (Ul : Nat × Nat → Nat → K Bool) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool) (a b : Nat) (k : Nat × Nat) : Bool → K Bool
  | false => pure false
  | true => dropP2 (InP k) a >>= fun Ta => K.read (fun s => tyQ s Ta) >>= urQ Ul InP Ck b k

/-- The test of the cheap type of a neutral value. -/
def urN (Ul : Nat × Nat → Nat → K Bool) (Io : Nat × Nat → Nat → K Nat) (nt : Bool) (a : Nat) (k : Nat × Nat) : K Bool :=
  if nt = true then Io k a >>= fun t => Ul k t else pure true

theorem runs_ur (h : Runs (fun k => urN Ul Io (neut2 fs a) a k >>= urP Ul InP Ck a b k) fs r fs') : Runs (fun k => unitRule2 (Ul k) (InP k) (Ck k) (Io k) a b none) fs r fs' := by
  unfold unitRule2
  refine runs_rd (g := fun s => neut2 s a) (h.eq fun k => ?_)
  refine congrArg (fun z => (urN Ul Io (neut2 fs a) a k >>= z) fs) (funext fun p => ?_)
  cases p with
  | false => rfl
  | true =>
    refine congrArg (fun z => dropP2 (InP k) a >>= z) (funext fun Ta => congrArg (fun z => K.read (fun s => tyQ s Ta) >>= z) (funext fun q => ?_))
    cases q with
    | val ta => exact congrArg (fun z => Ul k ta >>= z) (funext fun r => by cases r <;> rfl)
    | _ => rfl

theorem runs_urP_lam {n f : Nat} (h1 : Runs (fun k => dropP2 (InP k) a) fs (.lamTy n f) fs1) (hn : ∃ d b, nodeRow fs1 n = some (.lam d b)) :
    Runs (fun k => urP Ul InP Ck a b k true) fs false fs1 := by
  obtain ⟨d, b', hn⟩ := hn
  refine h1.bind (g := fun k Ta => K.read (fun s => tyQ s Ta) >>= urQ Ul InP Ck b k) (runs_rd (g := fun s => tyQ s (.lamTy n f)) ?_)
  have e : tyQ fs1 (.lamTy n f) = .lam d b' f := by simp only [tyQ, hn]
  rw [e]; exact Runs.pure _ _

theorem runs_urP_val {ta : Nat} (h1 : Runs (fun k => dropP2 (InP k) a) fs (.val ta) fs1) (h2 : Runs (fun k => Ul k ta >>= urU InP Ck b ta k) fs1 r fs') :
    Runs (fun k => urP Ul InP Ck a b k true) fs r fs' :=
  h1.bind (g := fun k Ta => K.read (fun s => tyQ s Ta) >>= urQ Ul InP Ck b k) (runs_rd (g := fun s => tyQ s (.val ta)) h2)

theorem runs_urU {ta : Nat} {Tb : T2} (h1 : Runs (fun k => Ul k ta) fs true fs1) (h2 : Runs (fun k => dropP2 (InP k) b) fs1 Tb fs2) (h3 : Runs (fun k => Ck k Tb ta) fs2 r fs') :
    Runs (fun k => Ul k ta >>= urU InP Ck b ta k) fs r fs' := h1.bind (g := fun k => urU InP Ck b ta k) (h2.bind h3)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Tw : W → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {c : Lsp}
  {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Ul : Nat × Nat → Nat → K Bool} {Ck : Nat × Nat → T2 → Nat → K Bool} {Io : Nat × Nat → Nat → K Nat}
  {Cv0 : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2}

theorem noApp : ∀ {r : VRec}, r.isApp = false → r.kind ≠ 7 := fun {r} h => by
  cases r <;> first | (simp [VRec.kind]; done) | exact nomatch h

/-- The tags of the heads that are not neutral. -/
theorem neut_tag (h : EPre (lvlSvc hctx hD hX slot S) (Tw 0) nn ty b s I fs) {u : Nat} {r rh : VRec} (hr : fs.vals[u]? = some r) (hrh : fs.vals[(headArgs2 fs u).1]? = some rh)
    (g : Rng fs.vals.size fs.frames.size nn r) (gh : Rng fs.vals.size fs.frames.size nn rh) :
    neut2 fs u = if tagW r = 8 ∨ tagW r = 13 then false else if tagW r = 11 then (if tagW rh = 8 ∨ tagW rh = 13 ∨ tagW rh = 9 then false else true) else true := by
  obtain ⟨k1, k2, k3, -⟩ := tagW_kind g
  obtain ⟨j1, j2, j3, -⟩ := tagW_kind gh
  have j4 := (tagW_sp gh).2
  unfold neut2
  rw [NM.L2.rowD_of hr, NM.L2.rowD_of hrh]
  simp only [k1, k2, k3, j1, j2, j4]
  by_cases e1 : r.kind = 5 ∨ r.kind = 9
  · rw [ite_eq_left e1, ite_eq_left e1]
  rw [ite_eq_right e1, ite_eq_right e1]
  by_cases e2 : r.kind = 7
  · rw [ite_eq_left e2, ite_eq_left e2]
    have e3 : rh.kind ≠ 7 := by
      cases r with
      | app hd as =>
        obtain ⟨-, -, rh', q1, q2⟩ := h.wf.rows _ _ hr
        have : (headArgs2 fs u).1 = hd := by unfold headArgs2; rw [NM.L2.rowD_of hr]
        rw [this, q1] at hrh
        obtain rfl := Option.some.inj hrh
        exact noApp q2
      | _ => exact absurd e2 (by simp [VRec.kind])
    by_cases e4 : rh.kind = 5 ∨ rh.kind = 9 ∨ rh.kind = 6
    · rw [ite_eq_left e4]; exact decide_eq_false (by omega)
    · rw [ite_eq_right e4]; refine decide_eq_true ?_
      have k09 : 1 ≤ rh.kind ∧ rh.kind ≤ 9 := by cases rh <;> first | exact gh.elim | simp [VRec.kind]
      have e4 : ¬ (rh.kind = 5 ∨ rh.kind = 9 ∨ rh.kind = 6) := e4
      omega
  · rw [ite_eq_right e2, ite_eq_right e2]

/-- The tables without a cheap grade, as `infer_val_io` finds them. -/
theorem infer_val_io_sw (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tw) (hIo : IoVAt (lvlSvc hctx hD hX slot S) (Tw 1) Io nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (Tw 0) nn ty b s I fs) {v : Nat} (hv : VOK fs v) {g : List W → List W} {f : W → PM σ SR} {Q : SR → St σ → Prop}
    (hQ : ∀ (s' : St σ) (r : Nat) (fs' : State) (I' : IdMap) (ty' : Gh), s'.clock ≤ N → Runs (fun i => Io i v) fs r fs' → VOK fs' r → EStep (lvlSvc hctx hD hX slot S) (Tw 0) nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      wp (f (I'.V r)) (popQ g Q) X s') :
    wp (PM.upd (fun m => st64 C m 68719477808 1) (PM.popS g ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 105, 111]) [I.V v]).call (fun w => PM.upd (fun m => st64 C m 68719477808 0) (f w)) PM.throw))) Q X s := by
  obtain ⟨g1, g2⟩ := h.grade hV hTy 1
  refine wp_upd (m := upd1 s.mem GCHP 1) (by exact g1) (wp_popS (wp_callC (N := N) (by exact hN) (fun hc => hIo _ _ _ _ _ v hc g2.pre.dec hv) ?_))
  rintro _ s1 hc1 ⟨r, fs1, I1, ty1, ⟨r1, hr, rfl⟩, st1⟩
  obtain ⟨g3, g4⟩ := st1.pre.grade hV hTy 0
  exact wp_upd (m := upd1 s1.mem GCHP 0) (by exact g3) (hQ _ r fs1 I1 ty1 (by exact hc1) r1 hr ((g2.trans' st1).trans' g4))

set_option maxHeartbeats 4000000 in
/-- **`unit_rule`** is the model's `unitRule2`. -/
theorem unit_rule_wp (H : ChkCtx hctx hD hX slot S (Tw 0) nn Cv0 In Ck N) (hTy : TyIn C Tw) (hG : ∀ {g m φ I fs}, (Tw 0).J g m φ I fs → ld64 C m 68719477808 = some 0)
    (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tw 0) InP nn N) (hIo : IoVAt (lvlSvc hctx hD hX slot S) ((Tw 1).withLsp c) Io nn N)
    (hU : UlAt hctx hD hX slot S ((Tw 0).withLsp c) Ul nn N 64) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty b s I fs)
    {u v : Nat} {A : Option Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) :
    wp (Fd C Nm.prog (nm [117, 110, 105, 116, 95, 114, 117, 108, 101]) [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => unitRule2 (Ul k) (InP k) (Ck k) (Io k) u v A) fs r fs' ∧ x = bw r) s') X s := by
  have hV := H.env
  have hTc : TyIn C (fun ch => (Tw ch).withLsp c) := hTy.withLsp
  unfold Fd; rw [Nm.F_unit_rule hctx]
  show wp (Nm.l_unit_rule C _ _ _) _ _ _
  dsimp only [Nm.l_unit_rule, Nm.s_unit_rule]
  cases A with
  | some t =>
    have ht := hA t rfl
    refine wp_ite (fun q => absurd q (h.V_ne ht)) fun _ => wp_retS (wp_callC (N := N) hN (fun _ => hU _ _ _ _ _ t (Nat.le_trans (Nat.sub_le _ _) hN) h.dec ht) ?_)
    rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
    exact wp_pure ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
  | none =>
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨g1, g2⟩ := h.vtag hu.1 hru
  obtain ⟨rh, hrh, ah, g3, g4, -⟩ := h.headRow hu
  have hnt := neut_tag (Tw := fun ch => (Tw ch).withLsp c) h hru hrh g2 g4
  have t10 := tagW_ne10 g2
  have u10 := tagW_ne10 g4
  -- is the left side neutral
  refine wp_ev (a := tagW ru) (by exact g1) (wp_retS (wp_seqM (fun vs s' => s' = s ∧ vs = [bw (if tagW ru = 8 ∨ tagW ru = 13 then false else true), tagW ru, I.V u, I.V v, 0]) ?_ ?_))
  · rw [ite_eq_right t10]
    by_cases e1 : tagW ru = 8
    · rw [ite_eq_left e1]; refine wp_ite (fun q => absurd q ?_) fun _ => wp_pure ⟨rfl, by rw [ite_eq_left (Or.inl e1)]; rfl⟩
      split <;> decide
    by_cases e2 : tagW ru = 13
    · rw [ite_eq_right e1, ite_eq_left e2]; exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, by rw [ite_eq_left (Or.inr e2)]; rfl⟩
    rw [ite_eq_right e1, ite_eq_right e2]
    exact wp_ite (fun _ => wp_pure ⟨rfl, by rw [ite_eq_right (fun z => z.elim e1 e2)]; rfl⟩) fun q => absurd rfl q
  rintro _ s ⟨rfl, rfl⟩
  refine wp_seqM (fun vs s' => s' = s ∧ vs = [bw (neut2 fs u), tagW ru, I.V u, I.V v, 0]) ?_ ?_
  · refine wp_ite (fun e11 => ?_) fun e11 => ?_
    · have e11 : tagW ru = 11 := e11
      have hw : ld32 C s.mem (I.V u <<< (5 : Nat) + 8) = some (I.V (headArgs2 fs u).1) := by
        obtain ⟨hd, t, e, -, z1, z2⟩ := h.headArgs hu
        obtain rfl : t = tagW ru := Option.some.inj (z1.symm.trans g1)
        rw [e]; exact (z2.resolve_right fun q => q.1 e11).2
      have e0 : ¬ (tagW ru = 8 ∨ tagW ru = 13) := by rw [e11]; decide
      rw [ite_eq_right e0, ite_eq_left e11] at hnt
      refine wp_ev (by exact hw) (wp_ev (a := tagW rh) (by exact g3) ?_)
      rw [ite_eq_right u10, hnt, ite_eq_right e0]
      by_cases f1 : tagW rh = 8
      · rw [ite_eq_left f1, ite_eq_left (Or.inl f1 : tagW rh = 8 ∨ tagW rh = 13 ∨ tagW rh = 9)]
        refine wp_ite (fun q => absurd q ?_) fun _ => wp_pure ⟨rfl, rfl⟩
        split <;> split <;> decide
      by_cases f2 : tagW rh = 13
      · rw [ite_eq_right f1, ite_eq_left f2, ite_eq_left (Or.inr (.inl f2) : tagW rh = 8 ∨ tagW rh = 13 ∨ tagW rh = 9)]
        refine wp_ite (fun q => absurd q ?_) fun _ => wp_pure ⟨rfl, rfl⟩
        split <;> decide
      by_cases f3 : tagW rh = 9
      · rw [ite_eq_right f1, ite_eq_right f2, ite_eq_left f3, ite_eq_left (Or.inr (.inr f3) : tagW rh = 8 ∨ tagW rh = 13 ∨ tagW rh = 9)]
        exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩
      rw [ite_eq_right f1, ite_eq_right f2, ite_eq_right f3, ite_eq_right (fun z : tagW rh = 8 ∨ tagW rh = 13 ∨ tagW rh = 9 => z.elim f1 fun z => z.elim f2 f3)]
      exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q
    · have e11 : tagW ru ≠ 11 := e11
      refine wp_pure ⟨rfl, ?_⟩
      rw [hnt, ite_eq_right e11]
  rintro _ s ⟨rfl, rfl⟩
  -- the cheap type
  have no : ∀ {fs1 fs' : State} {I' : IdMap} {ty' : Gh} {s' : St σ} {p : Bool}, Runs (fun k => urN Ul Io (neut2 fs u) u k) fs p fs1 → Runs (fun k => urP Ul InP Ck u v k p) fs1 false fs' →
      EStep (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      ERes (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => unitRule2 (Ul k) (InP k) (Ck k) (Io k) u v none) fs r fs' ∧ (0 : W) = bw r) s' :=
    fun p1 p2 st => ⟨false, _, _, _, ⟨runs_ur (p1.bind (g := fun k => urP Ul InP Ck u v k) p2), rfl⟩, st⟩
  refine wp_seqI (fun vs s1 => ∃ x fs1 I1 ty1, vs = [x, tagW ru, I.V u, I.V v, 0] ∧ s1.clock ≤ N ∧ Runs (fun k => urN Ul Io (neut2 fs u) u k) fs true fs1 ∧
    EStep (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ?_
  · cases hq : neut2 fs u with
    | false => exact wp_ite (fun _ => wp_pure ⟨_, fs, I, ty, rfl, hN, Runs.pure _ _, .refl h⟩) fun q => absurd rfl q
    | true =>
      refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
      refine wp_ev (a := 0) (by exact hG h.tab.1) ?_
      refine infer_val_io_sw (Tw := fun ch => (Tw ch).withLsp c) hV hTc hIo hN h hu ?_
      intro s1 t fs1 I1 ty1 c1 a1 ht st1
      obtain ⟨tg, z1, z2⟩ := st1.pre.tagLt ht
      refine wp_ev (a := tg) (by exact z1) (wp_ite (fun q => absurd q z2) fun _ => wp_popS (wp_callC (N := N) c1 (fun _ => hU _ _ _ _ _ t (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec ht) ?_))
      rintro _ s2 c2 ⟨r, fs2, I2, ty2, ⟨a2, rfl⟩, st2⟩
      have run : Runs (fun k => urN Ul Io true u k) fs r fs2 := a1.bind a2
      cases r with
      | false => exact wp_ite (fun _ => wp_pure (no (by rw [hq]; exact run) (Runs.pure _ _) (st1.trans st2))) fun q => absurd rfl q
      | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨_, fs2, I2, ty2, rfl, c2, run, st1.trans st2⟩
  rintro _ s1 ⟨x, fs1, I1, ty1, rfl, c1, p1, st1⟩
  -- the full type of the left side
  have hu1 := vokUp st1.le hu
  refine wp_callC (N := N) c1 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 (fun t fs' I' => Runs (fun k => dropP2 (InP k) u) fs1 t fs' ∧ TyR I' fs' t ∧ x = tyW I' t) s')
    (fun _ => by rw [← st1.ext.V u hu.2]; exact infer_full_wp (s := s1.dec) hG hIn (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec hu1) ?_
  rintro _ s2 c2 ⟨Ta, fs2, I2, ty2, ⟨a1, a2, rfl⟩, st2'⟩
  have st2 := st1.trans st2'
  cases Ta with
  | lamTy n f =>
    obtain ⟨t1, d1, b1, hn1⟩ := a2
    exact wp_ev (a := 10) (by exact (st2.pre.lmRd t1 hn1).tag) (wp_ite (fun _ => wp_pure (no p1 (runs_urP_lam a1 ⟨d1, b1, hn1⟩) st2)) fun q => absurd rfl q)
  | val ta =>
  have hta : VOK fs2 ta := a2
  obtain ⟨tg, z1, z2⟩ := st2.pre.tagLt hta
  refine wp_ev (a := tg) (by exact z1) (wp_ite (fun q => absurd q z2) fun _ => wp_popS (wp_seqI (fun vs s3 => ∃ fs3 I3 ty3, vs = [I2.V ta, x, tagW ru, I.V u, I.V v, 0] ∧ s3.clock ≤ N ∧
    Runs (fun k => Ul k ta) fs2 true fs3 ∧ EStep (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3) ?_ ?_))
  · refine wp_callC (N := N) c2 (fun _ => hU _ _ _ _ _ ta (Nat.le_trans (Nat.sub_le _ _) c2) st2.pre.dec hta) ?_
    rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨a3, rfl⟩, st3⟩
    cases r with
    | false => exact wp_ite (fun _ => wp_pure (no p1 (runs_urP_val a1 (a3.bind (g := fun k => urU InP Ck v ta k) (Runs.pure _ _))) (st2.trans st3))) fun q => absurd rfl q
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨fs3, I3, ty3, rfl, c3, a3, st3⟩
  rintro _ s3 ⟨fs3, I3, ty3, rfl, c3, a3, st3'⟩
  have st3 := st2.trans st3'
  -- the right side
  have hv3 := vokUp st3.le hv
  refine wp_callC (N := N) c3 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 (fun t fs' I' => Runs (fun k => dropP2 (InP k) v) fs3 t fs' ∧ TyR I' fs' t ∧ x = tyW I' t) s')
    (fun _ => by rw [← st3.ext.V v hv.2]; exact infer_full_wp (s := s3.dec) hG hIn (Nat.le_trans (Nat.sub_le _ _) c3) st3.pre.dec hv3) ?_
  rintro _ s4 c4 ⟨Tb, fs4, I4, ty4, ⟨a4, a5, rfl⟩, st4'⟩
  have st4' : EStep (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4'
  have st4 := st3.trans st4'
  have st24 := st3'.trans st4'
  obtain ⟨dv, -⟩ := st4.pre.vdep (vokUp st4.le hv)
  rw [st4.ext.V v hv.2] at dv
  refine wp_ev (by exact dv) (wp_popS (wp_callC (N := N) c4 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw 0).withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4 (fun r fs' _ => Runs (fun k => Ck k Tb ta) fs4 r fs' ∧ x = bw r) s')
    (fun _ => by rw [← st24.ext.V ta hta.2]; exact check_ty_wp (s := s4.dec) H (Nat.le_trans (Nat.sub_le _ _) c4) st4.pre.dec a5 (vokUp st24.le hta)) ?_))
  rintro _ s5 c5 ⟨r, fs5, I5, ty5, ⟨a6, rfl⟩, st5⟩
  exact wp_pure ⟨r, fs5, I5, ty5, ⟨runs_ur (p1.bind (g := fun k => urP Ul InP Ck u v k) (runs_urP_val a1 (runs_urU a3 a4 a6))), rfl⟩, st4.trans st5⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.unit_rule_wp
