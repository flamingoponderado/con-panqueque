import ConPanqueque.Lift.Trial.InferAtom
import ConPanqueque.Lift.Trial.CertsWalk

/-!
# Trial: `tel_apply`

`evalN_eng`: `eval_n` in the engine.  `ensure_pi_wp`: `ensure_pi`.  `tpeel_wp`: the loop over the binders of one telescope is the model's `telGo`.
**`tel_apply_wp`**: `tel_apply` is the model's `walkGo`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell FRec AtomOps VRec NRec NEnt K VOK piCod2 piKids evalN walkGo telGo telN ovfN snapsThen whnf2 rowD nodeRow)

variable {σ : Type}

/-! ### The model's side -/

section
variable {ops : AtomOps} {Wh : Nat × Nat → Nat → K Nat} {fs fs1 fs2 fs3 fs4 : NM.L2.State}

/-- `ensure_pi` in the model. -/
def ensPi (Wh : Nat → K Nat) (t : Nat) : K Nat := K.read (fun s => (rowD s t).kind) >>= fun kd => if kd = 6 then pure t else Wh t

theorem runs_snaps {α : Type} {f : Nat × Nat → K α} {r : α} (h : Runs f fs r fs1) : ∀ j, Runs (fun i => snapsThen j (f i)) fs r fs1
  | 0 => h
  | j + 1 => (runs_snap fs).bind (g := fun i _ => snapsThen j (f i)) (runs_snaps h j)

theorem runs_go {m t w a pd pb pf : Nat} {as : List Nat} {r : Nat} (h1 : Runs (fun i => ensPi (Wh i) t) fs w fs1) (hk : piKids fs1 w = some (pd, pb, pf))
    (h2 : Runs (fun i => if (telN fs1 w (as.length + 1)).2 = 0 then piCod2 ops i.1 pb pf a >>= fun t' => K.snap >>= fun _ => walkGo ops i.1 (Wh i) m t' as
      else K.lift (evalN ops false i.1 (telN fs1 w (as.length + 1)).1 pf ((a :: as).take (telN fs1 w (as.length + 1)).2)) >>= fun t' =>
        snapsThen (telN fs1 w (as.length + 1)).2 (walkGo ops i.1 (Wh i) m t' ((a :: as).drop (telN fs1 w (as.length + 1)).2))) fs1 r fs2) :
    Runs (fun i => walkGo ops i.1 (Wh i) (m + 1) t (a :: as)) fs r fs2 := by
  have h3 := h1.bind (g := fun i w => K.read (fun s => (piKids s w, telN s w (as.length + 1))) >>= fun q =>
          match q.1 with
          | some (_, pb, pf) =>
            if q.2.2 = 0 then piCod2 ops i.1 pb pf a >>= fun t' => K.snap >>= fun _ => walkGo ops i.1 (Wh i) m t' as
            else K.lift (evalN ops false i.1 q.2.1 pf ((a :: as).take q.2.2)) >>= fun t' =>
              snapsThen q.2.2 (walkGo ops i.1 (Wh i) m t' ((a :: as).drop q.2.2))
          | none => K.fail .internal) (fs2 := fs2) (c := r) ((Runs.read (fun s => (piKids s w, telN s w (as.length + 1))) fs1).bind (g := fun i q => _) (by
      dsimp only; rw [hk]; exact h2))
  refine Runs.assoc (g := fun i kd => if kd = 6 then pure t else Wh i t) h3 |>.eq fun i => by rw [walkGo]; rfl
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`eval_n`** in the engine. -/
theorem evalN_eng (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {n src : Nat} {fr : FRec} {P : List Nat} {p : W} (hn : n < nn) (hf : fs.frames[src]? = some fr)
    (hA : ArgSrc C ty.sp b s.mem I p P) (hP : ∀ x ∈ P, VOK fs x) :
    wp (Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110]) [I.N n, I.F src, p, nw P.length]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Runs (fun i => K.lift (evalN ops false i.1 n src P)) fs v fs' ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  have e : Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 95, 110]) [I.N n, I.F src, p, nw P.length] = lEvalN C false (I.N n) (I.F src) p (BitVec.ofNat 64 P.length) := by
    unfold Fd; rw [Nm.F_eval_n hctx]; rfl
  rw [e]
  obtain ⟨sp, hpool, hsp⟩ := h.pool
  have hb := h.top.hi
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hle := hpool.le
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  have hlt : ∀ x ∈ P, x < fs.vals.size := fun x hx => (hP x hx).2
  have hpa : PendAt C s.mem I fs.vals.size p P := ⟨hlt, by have := hA.loc; omega, hA.at_, by have := hA.loc; omega⟩
  refine (evalN_wp hctx hops hV (fun wr cells N => hE wr cells ty N) _ cells s I fs n src fr P p (Nat.lt_succ_self _) hp hT hn hf hpa).imp ?_ fun _ _ _ x => x
  intro x s' hr
  refine (ResG.eng hV.fuel hCo hJ hp.evc hp.top hr ?_).imp ?_
  · rintro v fs' I' ⟨⟨K0, q1⟩, -⟩
    obtain ⟨c1, c2, c3, -, -, -, c7⟩ := NM.L2.evalN_sim hops hp.wf hp.cok hf hlt (q1 K0 (Nat.le_refl _))
    exact ⟨c1, c2, c3, c7.t⟩
  · rintro v fs' I' ⟨⟨K0, q1⟩, q2⟩
    obtain ⟨-, -, -, c4, c5, -, -⟩ := NM.L2.evalN_sim hops hp.wf hp.cok hf hlt (q1 K0 (Nat.le_refl _))
    exact ⟨runs_lift q1, ⟨c4, c5⟩, q2⟩

/-- **`ensure_pi`**. -/
theorem ensure_pi_wp (hctx : CtxOK C Nm.prog Nm.exns) {N : Nat} (hWn : WnAt L T Sx nn N) {Wh : Nat × Nat → Nat → K Nat} (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {t : Nat} (ht : VOK fs t) :
    wp (Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105]) [I.V t]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun w fs' I' => Runs (fun i => ensPi (Wh i) t) fs w fs' ∧ VOK fs' w ∧ (∃ n f, fs'.vals[w]? = some (.pi n f)) ∧ x = I'.V w) s') X s := by
  have hX : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  have e : Fd (σ := σ) C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105]) [I.V t] = Nm.l_ensure_pi C (I.V t) := by unfold Fd; rw [Nm.F_ensure_pi hctx]; rfl
  rw [e]
  dsimp only [Nm.l_ensure_pi, Nm.s_ensure_pi]
  have hrw : fs.vals[t]? = some (fs.vals[t]'ht.2) := Array.getElem?_eq_getElem ht.2
  generalize fs.vals[t]'ht.2 = r at hrw
  obtain ⟨t1, t2⟩ := h.vtag ht.1 hrw
  refine wp_ev (a := tagW r) (by exact t1) (wp_ite (fun q => wp_pure ?_) fun q => wp_ite (fun q => absurd q (tagW_ne10 t2)) fun _ => wp_retS ?_)
  · obtain ⟨n, f, rfl⟩ := tagW_pi t2 q
    refine ⟨t, fs, I, ty, ⟨?_, ht, ⟨n, f, hrw⟩, rfl⟩, .refl h⟩
    refine Runs.eq ((Runs.read (fun s => (rowD s t).kind) fs).bind (g := fun i kd => if kd = 6 then pure t else Wh i t) ?_) fun _ => rfl
    rw [NM.L2.rowD_of hrw]; exact Runs.pure _ _
  have hk : r.kind ≠ 6 := fun e => q (by obtain ⟨n, f, rfl⟩ := NM.L2.row_pi_of_kind e; rfl)
  have e : Fd (σ := σ) C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105, 95, 115, 108, 111, 119]) [I.V t] = Nm.l_ensure_pi_slow C (I.V t) := by
    unfold Fd; rw [Nm.F_ensure_pi_slow hctx]; rfl
  rw [e]
  refine wp_call ((?_ : wp (Nm.l_ensure_pi_slow C (I.V t)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun w fs' I' => Runs (fun i => ensPi (Wh i) t) fs w fs' ∧ VOK fs' w ∧ (∃ n f, fs'.vals[w]? = some (.pi n f)) ∧ x = I'.V w) s') X s.dec).imp
    (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)
  dsimp only [Nm.l_ensure_pi_slow, Nm.s_ensure_pi_slow]
  rw [Fd_whnf hctx]
  refine wp_retS (wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hlt => hWn ty b s.dec.dec I fs t hlt h.dec.dec ht) ?_)
  rintro _ s1 hc1 ⟨w, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
  have a3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := a3
  have hrw' : fs1.vals[w]? = some (fs1.vals[w]'a2.2) := Array.getElem?_eq_getElem a2.2
  generalize fs1.vals[w]'a2.2 = r' at hrw'
  obtain ⟨u1, u2⟩ := a3.pre.vtag a2.1 hrw'
  refine wp_ev (a := tagW r') (by exact u1) (wp_ite (fun q => wp_pure ?_) fun q => wp_ite (fun q => absurd q (tagW_ne10 u2)) fun _ => wp_throw (hX _ _))
  obtain ⟨n, f, rfl⟩ := tagW_pi u2 q
  refine ⟨w, fs1, I1, ty1, ⟨?_, a2, ⟨n, f, hrw'⟩, rfl⟩, a3⟩
  refine Runs.eq ((Runs.read (fun s => (rowD s t).kind) fs).bind (g := fun i kd => if kd = 6 then pure t else Wh i t) ?_) fun _ => rfl
  rw [NM.L2.rowD_of hrw]
  exact a1.eq fun i => by rw [ite_eq_right hk, hWh]

/-- The overflow bit, as the program reads it. -/
theorem ovf_rd (hnod : NodeRep C s.mem I nn fs.nodes) {n : Nat} (hn : n < nn) :
    ∃ w, ld32 C s.mem (I.N n <<< (2 : Nat)) = some w ∧ (w >>> (30 : Nat) = 3 ↔ ovfN fs n = true) := by
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hnod.sz]; exact hn)⟩
  obtain ⟨w, h1, h2, -⟩ := hnod.ovf n e he
  exact ⟨w, h1, by unfold ovfN; rw [he]; exact h2⟩

/-- **The binders of one telescope**: the loop ends where `telGo` ends. -/
theorem tpeel_wp {Q : SR → St σ → Prop} {N pn k m n : Nat} {w x4 x5 : W} (hN : s.clock ≤ N) (hnod : NodeRep C s.mem I nn fs.nodes) (hb : pn < nn)
    (hm : k + m = n) (hn : n < 2 ^ 32)
    (hQ : ∀ (s' : St σ) (c j : Nat), s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ N → c < nn → telGo fs m pn = (c, j) → j ≤ m →
      Q (.norm [I.N c, nw j, w, nw k, x4, x5, nw n]) s') :
    wp (PM.while (fun _ _ => some 1)
      (fun x => PM.ev (fun s => ld8 C s.mem (x.getD 0 0 <<< (4 : Nat) + 12)) fun v =>
        (if v ≠ 6 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
          (if x.getD 6 0 ≤ x.getD 3 0 + x.getD 1 0 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
            PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (2 : Nat))) fun v =>
              (if v >>> (30 : Nat) = 3 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
                PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 0 v).set 1 (x.getD 1 0 + 1))))
      [I.N pn, 0, w, nw k, x4, x5, nw n]) Q X s := by
  refine wp_while (fun vs s' => ∃ (c j l : Nat), vs = [I.N c, nw j, w, nw k, x4, x5, nw n] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
    s'.clock ≤ N ∧ c < nn ∧ j + l = m ∧ telGo fs m pn = ((telGo fs l c).1, (telGo fs l c).2 + j)) ?_
    ⟨pn, 0, m, rfl, rfl, rfl, hN, hb, Nat.zero_add _, rfl⟩
  rintro vs s' ⟨c, j, l, rfl, e1, e2, e3, e4, e5, e6⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  have e3' : s'.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) e3
  have stop : telGo fs l c = (c, 0) → Q (.norm [I.N c, nw j, w, nw k, x4, x5, nw n]) s'.dec := fun q =>
    hQ s'.dec c j e1 e2 e3' e4 (by rw [e6, q]; simp) (by omega)
  obtain ⟨e, hn'⟩ : ∃ e, fs.nodes[c]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hnod.sz]; exact e4)⟩
  have hrow := (hnod.row c e hn').row
  have hnr : nodeRow fs c = some e.row := by unfold nodeRow; rw [hn']; rfl
  have tg : ∃ t, ld8 C s.mem (I.N c <<< (4 : Nat) + 12) = some t ∧ (t = 6 ↔ ∃ ty b', e.row = .pi ty b') := by
    cases hr : e.row with
    | pi ty b' => rw [hr] at hrow; exact ⟨6, hrow.1, fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩
    | lit k x =>
      rw [hr] at hrow; refine ⟨_, hrow.1, fun q => ?_, fun ⟨_, _, q⟩ => nomatch q⟩
      have q := congrArg BitVec.toNat q
      rw [nw_toNat (by have := hrow.2.2.1; omega), show (6 : W).toNat = 6 from rfl] at q; have := hrow.2.1; have := hrow.2.2.1; omega
    | _ => rw [hr] at hrow; exact ⟨_, hrow.1, fun q => absurd q (by decide), fun ⟨_, _, q⟩ => nomatch q⟩
  obtain ⟨t, t1, t2⟩ := tg
  refine wp_ev (a := t) (by show ld8 C s'.mem _ = _; rw [e1]; exact t1) (wp_seqI (fun vs s'' => s'' = s'.dec ∧ vs = [I.N c, nw j, w, nw k, x4, x5, nw n] ∧ t = 6)
    (wp_ite (fun ht => wp_pure (stop ?_)) fun ht => wp_pure ⟨rfl, rfl, Decidable.byContradiction ht⟩) ?_)
  · cases l with
    | zero => rfl
    | succ l =>
      rw [telGo, hnr]
      cases hr : e.row with
      | pi ty b' => exact absurd (t2.mpr ⟨ty, b', hr⟩) ht
      | _ => rfl
  rintro _ _ ⟨rfl, rfl, ht⟩
  obtain ⟨dn, bn, hr⟩ := t2.mp ht
  rw [hr] at hrow hnr
  obtain ⟨-, -, r3, -, r5⟩ := hrow
  have ekj : nw k + nw j = nw (k + j) := (BitVec.ofNat_add _ _).symm
  refine wp_seqI (fun vs s'' => s'' = s'.dec ∧ vs = [I.N c, nw j, w, nw k, x4, x5, nw n] ∧ 0 < l) (wp_ite (fun q => wp_pure (stop ?_)) fun q => wp_pure ⟨rfl, rfl, ?_⟩) ?_
  · have q : nw n ≤ nw k + nw j := q
    rw [ekj, BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    obtain rfl : l = 0 := by omega
    rfl
  · have q : ¬ nw n ≤ nw k + nw j := q
    rw [ekj, BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    omega
  rintro _ _ ⟨rfl, rfl, hl⟩
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  obtain ⟨ov, o1, o2⟩ := ovf_rd hnod r5
  refine wp_ev (a := I.N bn) (by show ld32 C s'.mem _ = _; rw [e1]; exact r3) (wp_ev (a := ov) (by show ld32 C s'.mem _ = _; rw [e1]; exact o1)
    (wp_seqI (fun vs s'' => s'' = s'.dec ∧ vs = [I.N c, nw j, w, nw k, x4, x5, nw n] ∧ ¬ ovfN fs bn = true)
      (wp_ite (fun q => wp_pure (stop ?_)) fun q => wp_pure ⟨rfl, rfl, fun e => q (o2.mpr e)⟩) ?_))
  · rw [telGo, hnr]; dsimp only; rw [ite_eq_left (o2.mp q)]
  rintro _ _ ⟨rfl, rfl, ho⟩
  refine wp_ev (a := I.N bn) (by show ld32 C s'.mem _ = _; rw [e1]; exact r3) (wp_pure ⟨bn, j + 1, l, ?_, e1, e2, e3', r5, by omega, ?_⟩)
  · rw [show nw (j + 1) = nw j + 1 from BitVec.ofNat_add _ _]; rfl
  · rw [e6, telGo, hnr]; dsimp only; rw [ite_eq_right ho]; congr 1; omega

set_option maxHeartbeats 2000000 in
/-- **`tel_apply`** is the model's walk. -/
theorem tel_apply_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hWn : WnAt L T Sx nn N) {Wh : Nat × Nat → Nat → K Nat} (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {t0 : Nat} (ht : VOK fs t0) {as : List Nat} {ap : W} (hA : ArgSrc C ty.sp b s.mem I ap as) (has : ∀ x ∈ as, VOK fs x) :
    wp (Nm.l_tel_apply C (I.V t0) ap (nw as.length)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun t fs' I' => Runs (fun i => NM.L2.walkIO2 ops i.1 (Wh i) t0 as) fs t fs' ∧ VOK fs' t ∧ x = I'.V t) s') X s := by
  obtain ⟨sp0, hpool, hsp⟩ := h.pool
  have hlen : as.length < 2 ^ 32 := by
    have := hA.loc; have := hpool.le; have := h.top.hi
    have hs2 : SSE = 148176367616 := rfl
    have hs1 : SSBn = 143881404416 := rfl
    omega
  dsimp only [Nm.l_tel_apply, Nm.s_tel_apply]
  refine wp_retS (wp_seqI (fun vs s' => ∃ t fs' I' ty', vs.getD 1 0 = I'.V t ∧ Runs (fun i => walkGo ops i.1 (Wh i) as.length t0 as) fs t fs' ∧ VOK fs' t ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs')
    (wp_while (fun vs s' => ∃ k m t I1 fs1 ty1, k ≤ as.length ∧ as.length - k ≤ m ∧ vs = [nw k, I1.V t, ap, nw as.length] ∧ s'.clock ≤ N ∧ VOK fs1 t ∧
      EStep L T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧
      ∀ r fs', Runs (fun i => walkGo ops i.1 (Wh i) m t (as.drop k)) fs1 r fs' → Runs (fun i => walkGo ops i.1 (Wh i) as.length t0 as) fs r fs') ?_
      ⟨0, as.length, t0, I, fs, ty, Nat.zero_le _, Nat.le_refl _, rfl, hN, ht, .refl h, fun _ _ q => q⟩) ?_)
  rotate_left
  · rintro vs s' ⟨t, fs', I', ty', e, h1, h2, h3⟩
    exact wp_pure ⟨t, fs', I', ty', ⟨h1, h2, e⟩, h3⟩
  rintro _ s1 ⟨k, m, t, I1, fs1, ty1, hk, hm, rfl, hc1, hv1, st, run⟩
  have lt : nw k < nw as.length ↔ k < as.length := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have c : (if nw k < nw as.length then (1 : W) else 0) = 0 := c
    have hk' : ¬ k < as.length := fun q => by rw [ite_eq_left (lt.mpr q)] at c; exact absurd c (by decide)
    obtain rfl : k = as.length := by omega
    refine ⟨t, fs1, I1, ty1, rfl, run _ _ ?_, hv1, st⟩
    rw [List.drop_eq_nil_of_le (Nat.le_refl _)]
    exact (Runs.pure _ _).eq fun i => by cases m <;> rfl
  have c : ¬ (if nw k < nw as.length then (1 : W) else 0) = 0 := c
  have hk' : k < as.length := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (lt.mp e))
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hd : as.drop k = as[k] :: as.drop (k + 1) := List.drop_eq_getElem_cons hk'
  have hrl : (as.drop (k + 1)).length + 1 = as.length - k := by rw [List.length_drop]; omega
  have va := has _ (List.getElem_mem hk')
  have hget : as[k]? = some as[k] := List.getElem?_eq_getElem hk'
  generalize as[k] = a at hd va hget
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  -- the type is a `∀`
  show wp ((Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105]) [I1.V t]).call _ _) _ _ _
  refine wp_callC (N := N) hc1' (fun hlt => ensure_pi_wp hctx hWn hWh (Nat.le_of_lt hlt) st.pre.dec.dec hv1) ?_
  rintro _ s2 hc2 ⟨w, fs2, I2, ty2, ⟨a1, a2, ⟨pn, pf, hrw⟩, rfl⟩, a3⟩
  have a3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := a3
  have st2 := st.trans a3
  obtain ⟨pd, pb, hP⟩ := a3.pre.piRd a2 hrw
  have hA2 : ArgSrc C ty2.sp b s2.mem I2 ap as := hA.step (fun x hx => (has x hx).2) hpool st2
  have has2 : ∀ x ∈ as, VOK fs2 x := fun x hx => ⟨(has x hx).1, st2.le.vlt (has x hx).2⟩
  have mdl := fun (r : Nat) (fs' : NM.L2.State) => runs_go (ops := ops) (Wh := Wh) (m := m) (a := a) (as := as.drop (k + 1)) (r := r) (fs2 := fs') a1 hP.kids
  rw [hrl, ← hd] at mdl
  obtain ⟨⟨en, pd', pb', hen, henr⟩, -⟩ := a3.pre.wf.rows w _ hrw
  have hnod : NodeRep C s2.mem I2 nn fs2.nodes := by obtain ⟨cells, hp, -⟩ := a3.pre.far; exact hp.evm.nod
  have hpn : pn < nn := by rw [← hnod.sz]; exact NM.L2.lt_of_get hen
  obtain ⟨r1, -, -⟩ := a3.pre.vrow a2.1 hrw rfl
  have r1 : ld32 C s2.mem (I2.V w <<< (5 : Nat)) = some (I2.N pn) := r1
  obtain ⟨ov, o1, o2⟩ := ovf_rd hnod hpn
  have etel : telN fs2 w (as.length - k) = if ovfN fs2 pn = true then (pn, 0) else telGo fs2 (as.length - k) pn := by unfold telN; rw [NM.L2.rowD_of hrw]
  refine wp_ev (a := 9) (by exact hP.tag) (wp_popS (wp_seqI (fun vs s' => s'.clock ≤ N ∧ ((s'.mem = s2.mem ∧ s'.ffi = s2.ffi ∧ vs = [0, I2.V w, nw k, I1.V t, ap, nw as.length] ∧
      (telN fs2 w (as.length - k)).2 = 0) ∨ ∃ j t' fs3 I3 ty3, 0 < j ∧ k + j ≤ as.length ∧ vs = [nw j, I2.V w, nw (k + j), I3.V t', ap, nw as.length] ∧ VOK fs3 t' ∧
        EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s' I3 fs3 ∧ (telN fs2 w (as.length - k)).2 = j ∧
        Runs (fun i => K.lift (evalN ops false i.1 (telN fs2 w (as.length - k)).1 pf ((as.drop k).take j))) fs2 t' fs3)) ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    refine wp_ev (a := I2.N pn) (by exact r1) (wp_ev (a := ov) (by exact o1) (wp_ite (fun q => wp_pure ?_) fun q => wp_popS ?_))
    · exact ⟨hc2, .inl ⟨rfl, rfl, rfl, by rw [etel, ite_eq_left (o2.mp q)]⟩⟩
    have ho : ¬ ovfN fs2 pn = true := fun e => q (o2.mpr e)
    rw [ite_eq_right ho] at etel
    refine wp_seqI (fun vs s' => ∃ c j, vs = [I2.N c, nw j, I2.V w, nw k, I1.V t, ap, nw as.length] ∧ s'.mem = s2.mem ∧ s'.ffi = s2.ffi ∧ s'.clock ≤ N ∧ c < nn ∧
        telGo fs2 (as.length - k) pn = (c, j) ∧ j ≤ as.length - k)
      (tpeel_wp (m := as.length - k) hc2 hnod hpn (by omega) (by omega) fun s' c j q1 q2 q3 q4 q5 q6 => ⟨c, j, rfl, q1, q2, q3, q4, q5, q6⟩) ?_
    rintro _ s3 ⟨c, j, rfl, m1, m2, hc3, hcn, htel, hj⟩
    rw [htel] at etel
    by_cases hj0 : j = 0
    · subst hj0
      refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
      exact ⟨hc3, .inl ⟨m1, m2, rfl, by rw [etel]⟩⟩
    refine wp_ite (fun q => absurd (nw_inj (by omega) (by decide) q) hj0) fun _ => ?_
    have pre3 : EPre L T nn ty2 b s3 I2 fs2 := a3.pre.at m1 m2
    refine wp_ev (a := I2.F pf) (by show ld32 C s3.mem _ = _; rw [m1]; exact hP.wf) ?_
    have hP' : (as.drop k).take j ≠ [] := by rw [hd]; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩; simp
    have hPl : ((as.drop k).take j).length = j := by rw [List.length_take, List.length_drop]; omega
    obtain ⟨fr, hfr⟩ := hP.fr
    have hA3 : ArgSrc C ty2.sp b s3.mem I2 (slot4 ap k) ((as.drop k).take j) := by rw [m1]; exact (hA2.drop hk).take j
    have ev := evalN_eng (s := s3.dec) hctx hops hV hE pre3.dec hcn hfr hA3 fun x hx => has2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    rw [hPl, ← slot4_shl] at ev
    refine wp_seqI (fun vs s' => s'.clock ≤ N ∧ ∃ t' fs3 I3 ty3, vs = [I2.N c, nw j, I2.V w, nw k, I3.V t', ap, nw as.length] ∧ VOK fs3 t' ∧
        EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s' I3 fs3 ∧ Runs (fun i => K.lift (evalN ops false i.1 c pf ((as.drop k).take j))) fs2 t' fs3) ?_ ?_
    · show wp ((Fd C Nm.prog (nm [101, 118, 97, 108, 95, 110]) [I2.N c, I2.F pf, ap + nw k <<< (2 : Nat), nw j]).call _ _) _ _ _
      refine wp_callC (N := N) hc3 (fun _ => ev) ?_
      rintro _ s4 hc4 ⟨t', fs3, I3, ty3, ⟨b1, b2, rfl⟩, b3⟩
      have b3 : EStep L T nn ty2 b s3.mem s3.ffi I2 fs2 ty3 s4 I3 fs3 := b3
      rw [m1, m2] at b3
      exact wp_pure ⟨hc4, t', fs3, I3, ty3, rfl, b2, b3, b1⟩
    rintro _ s4 ⟨hc4, t', fs3, I3, ty3, rfl, b2, b3, b1⟩
    refine wp_pure ⟨hc4, .inr ⟨j, t', fs3, I3, ty3, by omega, by omega, ?_, b2, b3, by rw [etel], by rw [etel]; exact b1⟩⟩
    rw [show nw (k + j) = nw k + nw j from BitVec.ofNat_add _ _]; rfl
  rintro _ s3 ⟨hc3, ⟨m1, m2, rfl, h0⟩ | ⟨j, t', fs3, I3, ty3, hj, hkj, rfl, b2, b3, h1, b1⟩⟩
  · -- one binder alone
    refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    have pre3 : EPre L T nn ty2 b s3 I2 fs2 := a3.pre.at m1 m2
    have rd := hA2.at_.rd k (I2.V a) (by rw [List.getElem?_map, hget]; rfl)
    rw [← slot4_shl] at rd
    refine wp_ev (a := I2.V a) (by show ld32 C s3.mem _ = _; rw [m1]; exact rd) ?_
    refine wp_seqI (fun vs s' => s'.clock ≤ N ∧ ∃ t' fs3 I3 ty3, vs = [0, I2.V w, nw k, I3.V t', ap, nw as.length] ∧ VOK fs3 t' ∧
        EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s' I3 fs3 ∧ Runs (fun i => piCod2 ops i.1 pb pf a) fs2 t' fs3) ?_ ?_
    · show wp ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I2.V w, I2.V a]).call _ _) _ _ _
      refine wp_callC (N := N) hc3 (fun _ => pi_cod_wp hctx hops hV hE pre3.dec ⟨va.1, st2.le.vlt va.2⟩ (by
        have q := hP; exact ⟨q.kids, by show ld8 C s3.mem _ = _; rw [m1]; exact q.tag, by show ld32 C s3.mem _ = _; rw [m1]; exact q.wf,
          by show ∃ N, ld32 C s3.mem _ = _ ∧ ld32 C s3.mem _ = _ ∧ ld32 C s3.mem _ = _; rw [m1]; exact q.wd, q.dlt, q.blt, q.fr⟩)) ?_
      rintro _ s4 hc4 ⟨t', fs3, I3, ty3, ⟨b1, b2, rfl⟩, b3⟩
      have b3 : EStep L T nn ty2 b s3.mem s3.ffi I2 fs2 ty3 s4 I3 fs3 := b3
      rw [m1, m2] at b3
      exact wp_pure ⟨hc4, t', fs3, I3, ty3, rfl, b2, b3, b1⟩
    rintro _ s4 ⟨hc4, t', fs3, I3, ty3, rfl, b2, b3, b1⟩
    refine wp_pure ⟨k + 1, m, t', I3, fs3, ty3, hk', by omega, ?_, hc4, b2, st2.trans b3, fun r fs' q => run r fs' (mdl r fs' ?_)⟩
    · rw [show nw (k + 1) = nw k + 1 from BitVec.ofNat_add _ _]; rfl
    · refine Runs.eq (b1.bind (g := fun i t' => K.snap >>= fun _ => walkGo ops i.1 (Wh i) m t' (as.drop (k + 1))) ((runs_snap fs3).bind (g := fun i _ => walkGo ops i.1 (Wh i) m t' (as.drop (k + 1))) q)) fun i => ?_
      rw [ite_eq_left h0]
  · -- a telescope
    refine wp_ite (fun q => absurd (nw_inj (by omega) (by decide) q) (Nat.ne_of_gt hj)) fun _ => wp_pure ?_
    refine ⟨k + j, m, t', I3, fs3, ty3, hkj, by omega, rfl, hc3, b2, st2.trans b3, fun r fs' q => run r fs' (mdl r fs' ?_)⟩
    rw [h1]
    refine Runs.eq (b1.bind (g := fun i t' => snapsThen j (walkGo ops i.1 (Wh i) m t' ((as.drop k).drop j))) (runs_snaps (by rw [List.drop_drop]; exact q) j)) fun i => ?_
    rw [ite_eq_right (Nat.ne_of_gt hj)]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.tel_apply_wp
