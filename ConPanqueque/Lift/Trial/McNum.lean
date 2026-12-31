import ConPanqueque.Lift.Trial.McStack

/-!
# Trial: numbers

What `nat_op` leaves, as a step of the machine (**`op_step`**), and **`num_wp`** (`m_num`): the number that a reference denotes.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (natOpResult natZeroName natSuccName natAddName Name natLitStored)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF CtOK CtOK' Atoms AtomOps Inv LvlCmp VR absRow rowD frLookup K LitOps rawNat2 natRes2 mkNatK mkNatM kindOf)
open NM (MRed Eqv clo slot uses natResult)

variable {σ : Type}

/-! ## What an operation leaves -/

theorem lift_ok {α : Type} {x : NM.L2.M α} {s s2 : State} {h : List NM.L2.Hint} {a : α} {seg : List NM.L2.Snap} (e : K.lift x s h = .ok a s2 seg) : x s = .ok (a, s2) := by
  unfold NM.L2.K.lift at e
  split at e
  · rename_i a' s' q; injection e with e1 e2; subst e1; subst e2; exact q
  · exact nomatch e

/-- A state that has only more atoms and values that are no closures. -/
structure PlainS (fs fs' : State) : Prop where
  le : fs.Le fs'
  wf : fs'.WF
  cok : fs'.COK
  mv : Mv fs fs'

theorem mkNat_plain {m v : Nat} {fs fs' : State} (hwf : fs.WF) (hc : fs.COK) (h : mkNatM litOps m fs = .ok (v, fs')) : PlainS fs fs' ∧ VOK fs' v ∧ absV fs' v = .lit (.natVal m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := NM.L2.mkNatM_spec litOps_ok hwf hc h
  exact ⟨⟨h1, h2, h3, .plain h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) (NM.L2.mkNatM_plain h)⟩, h6, h7⟩

/-- **The result of an operation**, as a value, in every environment that fits. -/
theorem res_plain {o : Option ConLeche.Expr} {v : Nat} {fs fs' : State} (hwf : fs.WF) (hc : fs.COK) (h : Runs (fun _ => natRes2 litOps o) fs (some v) fs') :
    PlainS fs fs' ∧ ∀ env, EnvAt env fs' → natResult env o = some (absV fs' v) := by
  obtain ⟨N, seg, hh, -, h⟩ := h
  have h := h (N, N) (Nat.le_refl _) (Nat.le_refl _) []
  dsimp only at h
  unfold natRes2 at h
  split at h
  · rename_i m
    unfold mkNatK at h
    obtain ⟨v', s1, _, _, _, h1, h2⟩ := kbind_ok h
    obtain ⟨e, rfl⟩ := kpure_ok h2
    obtain rfl := Option.some.inj e
    obtain ⟨a1, -, a3⟩ := mkNat_plain hwf hc (lift_ok h1)
    exact ⟨a1, fun env _ => by rw [a3]; rfl⟩
  · exact nomatch h
  · rename_i k _
    rw [NM.L2.K.read_bind] at h
    generalize hid : (if k = fs.atoms.name fs.cfg.boolTrue then some fs.cfg.boolTrue else if k = fs.atoms.name fs.cfg.boolFalse then some fs.cfg.boolFalse else none) = o at h
    cases o with
    | none => exact nomatch h
    | some id =>
      dsimp only at h
      rw [NM.L2.K.read_bind] at h
      split at h
      · exact nomatch (kpure_ok h).1
      · rename_i hk
        obtain ⟨v', s1, _, _, _, h1, h2⟩ := kbind_ok h
        obtain ⟨e, rfl⟩ := kpure_ok h2
        obtain rfl := Option.some.inj e
        have h1 := lift_ok h1
        obtain ⟨g, -, g3⟩ := NM.L2.constG hwf hc hwf.atoms.nls h1
        have hidn : k = fs.atoms.name id := by
          split at hid
          · rename_i q; obtain rfl := Option.some.inj hid; exact q
          · split at hid
            · rename_i q; obtain rfl := Option.some.inj hid; exact q
            · exact nomatch hid
        refine ⟨⟨g.le, g.wf, g.cok, .intern (r := .const id 0) hwf hc hwf.atoms.nls rfl (by intro q; exact nomatch q) h1⟩, fun env he => ?_⟩
        obtain ⟨t, t1, -, t3⟩ := he.back (.of_le g.le)
        have t3 : CtOK' env t.ct t.cfg t.atoms t.nodes := t3
        have q := t3.kind id
        rw [t1.ct id (.inl hk), t1.atoms.name, ← hidn] at q
        have q2 : (env.find? k).isSome = true := by
          cases c : env.find? k with
          | none => rw [c] at q; exact absurd q hk
          | some _ => rfl
        show (if (env.find? k).isSome = true then some (NM.Val.const k []) else none) = _
        rw [ite_eq_left q2, g3, hwf.atoms.lvls0, hidn]
  · exact nomatch (kpure_ok h).1

theorem raw_val {fs : State} (hwf : fs.WF) {v n : Nat} (hv : VOK fs v) (h : rawNat2 fs v = some n) : (absV fs v).rawNat? = some n := by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  rw [hwf.absV_eq hr]
  unfold rawNat2 at h; rw [NM.L2.rowD_of hr] at h
  generalize fs.vals[v]'hv.2 = r at h
  cases r with
  | lit k x =>
    dsimp only at h
    show (NM.Val.lit (fs.atoms.lit k x)).rawNat? = _
    cases c : fs.atoms.lit k x <;> rw [c] at h <;> first | exact h | exact nomatch h
  | const c ls =>
    dsimp only at h
    split at h
    · rename_i q
      show (NM.Val.const (fs.atoms.name c) (fs.atoms.lvls ls)).rawNat? = _
      rw [q.2, hwf.atoms.lvls0]; unfold NM.Val.rawNat?; rw [ite_eq_left q.1]; exact h
    · exact nomatch h
  | _ => exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 base kb kb' : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {Lp : Nat → Nat} {Rl : Nat → W}

theorem num32 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x : Nat} (hx : x < 2 ^ 32) : NumL fs.atoms (nw x) x := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e0, c1, c2, c3⟩ := h.rep.2.2
  exact ⟨2, x, .inl ⟨rfl, rfl, hx⟩, (c3.nat x).mpr hx, c3.natV x hx⟩

theorem NumL.lt {a : Atoms} {w : W} {n : Nat} (h : NumL a w n) : w.toNat < 2 ^ 33 := by
  obtain ⟨k, x, h1, -, -⟩ := h
  rcases h1 with ⟨-, rfl, hx⟩ | ⟨-, rfl, hx⟩
  · rw [nw_toNat (by omega)]; omega
  · rw [BitVec.toNat_or, nw_toNat (by omega)]
    exact Nat.or_lt_two_pow (by decide) (by omega)

/-- A small word is its number. -/
theorem NumL.small (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {w : W} {n : Nat} (hn : NumL fs.atoms w n) (hw : w.toNat < 2 ^ 32) : n = w.toNat := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e0, c1, c2, c3⟩ := h.rep.2.2
  obtain ⟨k, x, h1, h2, h3⟩ := hn
  rcases h1 with ⟨rfl, rfl, hx⟩ | ⟨-, rfl, hx⟩
  · rw [c3.natV x hx] at h3; injection h3 with h3; rw [nw_toNat (by omega)]; exact h3.symm
  · rw [BitVec.toNat_or, show (4294967296 : W).toNat = 2 ^ 32 * 1 from rfl, nw_toNat (by omega), ← Nat.two_pow_add_eq_or_of_lt (by omega)] at hw; omega

/-- **What `nat_op` leaves**, as a step of the machine. -/
theorem op_step (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {M : Name} {a c : Nat} {z : W} {s' : St σ} (e : ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (OpP fs M a c z) s') :
    MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (fun z' _ I' fs' => ∃ v, VOK fs' v ∧ z' = I'.V v ∧ ∀ env, EnvAt env fs' → natResult env (natOpResult M a c) = some (absV fs' v)) z s' := by
  obtain ⟨v, fs', I', ty', ⟨h1, h2, h3⟩, h4⟩ := e
  obtain ⟨p, q⟩ := res_plain h.pre.wf h.pre.cok h1
  exact ⟨ty', I', fs', .eng h h4 (.move p.mv), v, h2, h3, q⟩

/-- The number that a reference to `V` stands for, or none. -/
def NumR (V : NM.Val) (w : W) (_ : MSt) (_ : IdMap) (fs : State) : Prop := w = 18446744073709551615 ∨ ∃ R n, Fact fs V R ∧ R.rawNat? = some n ∧ NumL fs.atoms w n

/-- `V` is `k` successors of `D`: a number that `D` has gives one that `V` has. -/
def SuccC (fs : State) (V D : NM.Val) (k : Nat) : Prop :=
  (k = 0 ∧ D = V) ∨ (0 < k ∧ ∀ t, Later fs t → ∀ env, EnvAt env t → ∀ w n, MRed env (rowsA t) D w → w.rawNat? = some n → MRed env (rowsA t) V (.lit (.natVal (n + k))))

theorem SuccC.later {fs t : State} {V D : NM.Val} {k : Nat} (h : SuccC fs V D k) (hl : Later fs t) : SuccC t V D k :=
  h.imp_right fun ⟨a, b⟩ => ⟨a, fun u hu => b u (hl.trans hu)⟩

/-- The number of the end is the number of the start. -/
theorem SuccC.fact {fs : State} {V D R : NM.Val} {k n : Nat} (h : SuccC fs V D k) (hf : Fact fs D R) (hr : R.rawNat? = some n) : ∃ R', Fact fs V R' ∧ R'.rawNat? = some (n + k) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
  · exact ⟨R, hf, hr⟩
  · exact ⟨_, fun env he => h fs (.refl fs) env he R n (hf env he) hr, rfl⟩

/-- One successor more. -/
theorem SuccC.step {fs : State} (hwf : fs.WF) {V D x : NM.Val} {k : Nat} (h : SuccC fs V D k) (hf : Fact fs D (.app (.const natSuccName []) [x])) (hl : fs.cfg.natLit = true) : SuccC fs V x (k + 1) := by
  refine .inr ⟨Nat.succ_pos k, fun t ht env he w n hw hn => ?_⟩
  have e1 : MRed env (rowsA t) D (.lit (.natVal (n + 1))) := (hf.later ht hwf env he).trans (.natSucc hw hn ((he.back ht).nat hl))
  rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
  · exact e1
  · have := h t ht env he _ _ e1 rfl
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

/-- **`m_num`** -/
theorem num_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) (hnl : ∀ fs', Later fs fs' → fs'.cfg.natLit = true)
    {r : W} {V : NM.Val} (hr : RefM ty.pool.ms.at_ I fs r V) (hrea : Rea v0 fs V) :
    wp (Nm.l_m_num C r) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (NumR V)) X s := by
  have hN : s.clock ≤ N := Nat.le_of_lt h.clk
  have hwf := h.wf
  have eM : (2147483647 : W).toNat = 2 ^ 31 - 1 := rfl
  have hsh : ∀ x : W, (x >>> (31 : Nat) = 0 ↔ x.toNat < 2 ^ 31) := fun x => by
    have q : (x >>> (31 : Nat)).toNat = x.toNat / 2 ^ 31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    constructor
    · intro e; rw [e, show (0 : W).toNat = 0 from rfl] at q; omega
    · intro e; exact BitVec.eq_of_toNat_eq (by rw [q, show (0 : W).toNat = 0 from rfl]; omega)
  unfold Nm.l_m_num
  show wp (Nm.s_m_num C _).1 _ _ _
  dsimp only [Nm.s_m_num]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s2 => ∃ (f : W) (k : Nat) (D : NM.Val) (ty2 : Gh) (I2 : IdMap) (fs2 : State), vs = [f, nw k, r] ∧ k < 2 ^ 30 ∧ s2.clock ≤ N ∧
      MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty2 b s2 I2 fs2 ∧ RefM ty2.pool.ms.at_ I2 fs2 f D ∧ Rea v0 fs2 D ∧ SuccC fs2 V D k) ?_
    ⟨r, 0, V, ty, I, fs, rfl, by decide, hN, h.pre.refl b, hr, hrea, .inl ⟨rfl, rfl⟩⟩
  rintro vs s2 ⟨f, k, D, ty2, I2, fs2, rfl, hk, hc2, hm2, hf, hDr, hS⟩
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  have hk0 : nw k = 0 ↔ k = 0 := ⟨fun q => by have := congrArg BitVec.toNat q; rw [hkn] at this; exact this, fun q => by rw [q]; rfl⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  rw [Fd_mforce hctx]
  refine wp_seqS (wp_callC (Nat.le_trans (Nat.sub_le _ _) hc2) (fun hc => M.force v0 _ _ _ I2 fs2 f D ⟨hc, hm2.pre.dec.dec, hm2.vok h.v0⟩ hf hDr) fun f' s3 hc3 hw => wp_pure ?_)
  obtain ⟨ty3, I3, fs3, hm23, R, hR, hfR⟩ := hw
  have hm3 := hm2.trans hm23 (Nat.le_refl _)
  have hS3 := hS.later hm23.later
  have hwf3 := hm3.pre.pre.wf
  have hf32 := (hm3.pre.pre.ref32 hR).1
  have hD3 := hm23.rea hm2.pre.pre.wf (hm2.vok h.v0) hDr
  -- a number of the evaluated end
  refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  rotate_left
  · -- a literal
    have hlo : 2 ^ 31 ≤ f'.toNat := by have := mt (hsh f').mpr q; omega
    have ex : (f' &&& 2147483647) + nw k = nw (f'.toNat - 2 ^ 31 + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_and, eM, Nat.and_two_pow_sub_one_eq_mod, hkn, nw_toNat (by omega)]; omega
    have hRn : R.rawNat? = some (f'.toNat - 2 ^ 31) := by
      cases hR with
      | lit => rfl
      | val hv hx => have := hm3.pre.pre.v28 hv; subst hx; omega
      | @cell i _ _ hi hx => have := cref_toNat (i := i) (by omega); subst hx; omega
    obtain ⟨R', hfV, hRV⟩ := hS3.fact hfR hRn
    show wp (PM.popS List.tail (PM.seqS (if nw k = 0 then _ else _) _)) _ _ _
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.set]
    simp only [ex]
    have hx32 : f'.toNat - 2 ^ 31 + k < 2 ^ 32 := by omega
    have fin : ∀ {s4 : St σ} {ty4 : Gh}, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty4 b s4 I3 fs3 →
        MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (NumR V) (nw (f'.toNat - 2 ^ 31 + k)) s4 := fun hm =>
      ⟨_, I3, fs3, hm, .inr ⟨R', _, hfV, hRV, num32 hm.pre.pre hx32⟩⟩
    refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (wp_pure (fin hm3))) fun kn => wp_ite (fun c1 => ?_) fun _ => wp_pure (wp_pure (fin hm3))))
    refine wp_ite (fun c2 => ?_) fun _ => wp_pure (wp_pure (fin hm3))
    rw [BitVec.lt_def, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 from rfl] at c2
    -- the start is a cell
    have hr3 := hm3.ref hwf hr
    cases hr3 with
    | lit g1 g2 =>
      have := congrArg BitVec.toNat c1
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 1 from rfl] at this; omega
    | val hv hx =>
      have := hm3.pre.pre.v28 hv
      have := congrArg BitVec.toNat c1
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 1 from rfl, hx] at this; omega
    | @cell i _ z hi hx hσ =>
      subst hx
      obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hm3.pre.open H.ma
      have hσ' := hle _ _ hσ
      obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ'
      have r2 : 0 < z := r2
      have r3 : i + z ≤ mp := r3
      have hhi := hW.hi
      rw [madr hi, MA12 hi]
      have hkk : ∃ kk, ld32 C s3.mem (MA i 0) = some kk ∧ (kk &&& 3 = 3 → z = 2) := by
        rcases hob with ⟨rfl, k1, x, y, r0, n, ii, l, a0, -⟩ | ⟨c, ls, r0, as, Ds, a0, -⟩
        · exact ⟨k1, a0, fun _ => rfl⟩
        · exact ⟨2, a0, fun q => absurd q (by decide)⟩
      obtain ⟨kk, a0, hz⟩ := hkk
      refine wp_ev (by exact a0) (wp_ite (fun c3 => ?_) fun _ => wp_pure (wp_pure (fin hm3)))
      obtain rfl := hz c3
      obtain ⟨m', g1, g2, g3, g4⟩ := st32_obj (m := s3.mem) H.dom hi (show 3 < 2 * 2 by decide) (by omega) (nw (f'.toNat - 2 ^ 31 + k) ||| 2147483648)
      have ew : (nw (f'.toNat - 2 ^ 31 + k) ||| 2147483648).toNat = f'.toNat - 2 ^ 31 + k + 2 ^ 31 := by
        rw [BitVec.toNat_or, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt c2]; omega
      rw [lo32_small (by omega)] at g2
      refine wp_upd (by exact g1) (wp_pure (wp_pure (fin (hm3.trans (hm3.pre.poke (Sx := Sx) (v0 := v0) (s' := { s3 with mem := m' }) H.env H.ma hle hW hmp hσ' rfl g4 ?_) (Nat.le_refl _)))))
      have hR' : R' = .lit (.natVal (f'.toNat - 2 ^ 31 + k)) ∨ True := .inr trivial
      have k31 : 3 ||| kk = kk := by
        have : kk &&& 3 = 3 := c3
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have q := congrArg (fun w : W => w.getLsbD j) this
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at q ⊢
        cases e1 : kk.getLsbD j <;> cases e2 : (3 : W).getLsbD j <;> rw [e1, e2] at q <;> first | rfl | exact nomatch q
      refine hob.evald (R := .lit (.natVal (f'.toNat - 2 ^ 31 + k))) a0 (by rw [g3 0 (by decide) (by decide), a0, k31]) (g3 1 (by decide) (by decide)) (g3 2 (by decide) (by decide)) g2 ?_ ?_
      · have := RefM.lit (σ := σm) (I := I3) (s := fs3) (r := nw (f'.toNat - 2 ^ 31 + k) ||| 2147483648) (by omega) (by omega)
        rwa [ew, Nat.add_sub_cancel] at this
      · rcases hS3 with ⟨c, -⟩ | ⟨-, c⟩
        · exact absurd (hk0.mpr c) kn
        · exact fun env he => c fs3 (.refl _) env he R _ (hfR env he) hRn
  · -- no literal
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.set]
    refine wp_seqS (wp_ite (fun q2 => ?_) fun q2 => wp_pure ?_)
    all_goals simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at q2 ⊢
    · -- a value
      cases hR with
      | lit g1 g2 => have := (hsh f').mp q; omega
      | @cell i _ _ hi hx => have := cref_toNat (i := i) (by omega); subst hx; rw [BitVec.lt_def, this, show (268435456 : W).toNat = 2 ^ 28 from rfl] at q2; omega
      | @val v hv hx =>
      subst hx
      refine wp_callC hc3 (fun _ => nat_num_eng (s := s3.dec) H.cfg H.ct.mj hm3.pre.pre.dec hv) fun x s4 hc4 hw => ?_
      obtain ⟨rfl, hw⟩ := hw
      have hm3d : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty3 b s3.dec I3 fs3 := hm3.trans (hm3.pre.dec.refl b) (Nat.le_refl _)
      refine wp_ite (fun c => wp_pure ⟨ty3, I3, fs3, hm3d, .inl c⟩) fun c => ?_
      cases hq : rawNat2 fs3 v with
      | none => rw [hq] at hw; exact absurd hw c
      | some n =>
      rw [hq] at hw
      obtain ⟨-, hx⟩ := hw
      have hRn := raw_val hwf3 hv hq
      obtain ⟨R', hfV, hRV⟩ := hS3.fact hfR hRn
      refine wp_ite (fun c0 => wp_pure ⟨ty3, I3, fs3, hm3d, .inr ⟨R', _, hfV, hRV, ?_⟩⟩) fun kn => ?_
      · rw [hk0.mp c0]; exact hx
      refine wp_ite (fun c1 => wp_pure ⟨ty3, I3, fs3, hm3d, .inr ⟨R', _, hfV, hRV, ?_⟩⟩) fun c1 => ?_
      · have hx31 : x.toNat < 2 ^ 31 := by
          rw [BitVec.lt_def, BitVec.toNat_or, show (2147483648 : W).toNat = 2 ^ 31 from rfl] at c1
          exact Nat.lt_of_le_of_lt Nat.left_le_or c1
        have en := NumL.small hm3.pre.pre hx (by omega)
        have : x + nw k = nw (n + k) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hkn, nw_toNat (by omega)]; omega
        rw [this]; exact num32 hm3.pre.pre (by omega)
      · refine wp_popS ?_
        show wp ((Fd C Nm.prog _ [0, x, nw k]).call _ _) _ _ _
        rw [show Fd (σ := σ) C Nm.prog (nm [110, 97, 116, 95, 111, 112]) [0, x, nw k] = Nm.l_nat_op C (nw 0) x (nw k) by unfold Fd; rw [Nm.F_nat_op hctx]; rfl]
        refine wp_callC hc4 (fun _ => nat_op_wp (s := s3.dec.dec) (op := 0) H.env H.cfg H.dB H.dS hm3d.pre.pre.dec rfl hx (num32 hm3.pre.pre (by omega)) (fun q => by omega)) fun z s5 hc5 hw => ?_
        obtain ⟨ty4, I4, fs4, hm34, v', hv', rfl, hv2⟩ := op_step (Sx := Sx) (v0 := v0) hm3d.pre.dec hw
        have hm4 := hm3d.trans ((hm3d.pre.dec.refl b).trans hm34 (Nat.le_refl _)) (Nat.le_refl _)
        refine wp_popS (wp_seqS (wp_callC hc5 (fun _ => nat_num_eng (s := s5.dec) H.cfg H.ct.mj hm4.pre.pre.dec hv') fun y s6 _ hw => ?_))
        obtain ⟨rfl, hw⟩ := hw
        have hm4d : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty4 b s5.dec I4 fs4 := hm4.trans (hm4.pre.dec.refl b) (Nat.le_refl _)
        refine wp_pure (wp_pure ⟨ty4, I4, fs4, hm4d, ?_⟩)
        cases hq' : rawNat2 fs4 v' with
        | none => rw [hq'] at hw; exact .inl hw
        | some n' =>
          rw [hq'] at hw
          have hr' := raw_val hm4.pre.pre.wf hv' hq'
          refine .inr ⟨absV fs4 v', n', fun env he => ?_, hr', hw.2⟩
          have e1 := hv2 env he
          have e2 : natResult env (natOpResult natAddName n k) = some (.lit (.natVal (n + k))) := rfl
          rw [e2] at e1
          have e1 := Option.some.inj e1
          have hS4 := hS3.later hm34.later
          rcases hS4 with ⟨c, -⟩ | ⟨-, c⟩
          · exact absurd (hk0.mpr c) kn
          · rw [← e1]; exact c fs4 (.refl _) env he _ n (hfR.later hm34.later hwf3 env he) hRn
    · -- a cell
      cases hR with
      | lit g1 g2 => have := (hsh f').mp q; omega
      | val hv hx => have := (hm3.pre.pre.v28 hv).2; subst hx; exact absurd (show _ < (268435456 : W).toNat from this) q2
      | @cell i _ z hi hx hσ =>
      subst hx
      obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hm3.pre.open H.ma
      have hσ' := hle _ _ hσ
      obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ'
      have none' : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (NumR V) 18446744073709551615 s3 := ⟨ty3, I3, fs3, hm3, .inl rfl⟩
      dsimp only [seqQ]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [madr hi, MA4 hi, MA8 hi, MA16 hi, MA20 hi]
      rcases hob with ⟨rfl, k1, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨c, ls, r0, as, Ds, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩
      · refine wp_ev (by exact a0) (wp_ite (fun _ => wp_pure none') fun c => absurd c ?_)
        have : k1 = 2 := Decidable.byContradiction c
        subst this
        rcases a8 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q | q | q, -⟩ <;> exact absurd q (by decide)
      · obtain ⟨⟨es1, es2⟩, es3⟩ := (H.cfg hm3.pre.pre.tab).succ
        refine wp_ev (by exact a0) (wp_ite (fun q => absurd rfl q) fun _ => wp_ev (by exact a1) (wp_ev (by exact es1) (wp_ite (fun _ => wp_pure none') fun cc =>
          wp_ev (by exact a2) (wp_ite (fun _ => wp_pure none') fun cz => wp_ev (by exact a4) (wp_ite (fun _ => wp_pure none') fun cl => ?_)))))
        have r3 : i + z ≤ mp := r3
        have hhi := hW.hi
        have ec : c = fs3.cfg.natSucc := nw_inj (by omega) (by omega) (Decidable.byContradiction cc)
        have el : as.length = 1 := nw_inj (by omega) (by decide) (Decidable.byContradiction cl)
        have hj1 : as[0]? = some as[0] := List.getElem?_eq_getElem (by omega)
        have hd0 : 0 < Ds.length := by rw [← b1.1, el]; exact Nat.one_pos
        have hj2 : Ds[0]? = some Ds[0] := List.getElem?_eq_getElem hd0
        refine wp_ev (by exact a5 0 _ hj1) (wp_ite (fun c => wp_throw (hX _)) fun ck => wp_pure ?_)
        have eD : Ds = [Ds[0]] := by
          have : Ds.length = 1 := b1.1.symm.trans el
          obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp this; rfl
        have eL : ls = 0 := nw_inj (by omega) (by decide) (Decidable.byContradiction cz)
        have ek : nw k + 1 = nw (k + 1) := (BitVec.ofNat_add _ _).symm
        have hk' : k + 1 < 2 ^ 30 := by
          rcases Nat.lt_or_ge (k + 1) (2 ^ 30) with q | q
          · exact q
          · refine absurd ?_ ck
            show nw k + 1 = _
            rw [ek, show k + 1 = 2 ^ 30 by omega]; rfl
        have hp4 := hm3.pre.pin (Sx := Sx) (v0 := v0) (s' := s3) H.env H.ma hle hW hmp rfl rfl
        have hb2 : R = .app (.const natSuccName []) [Ds[0]] := by
          rw [b2, ec, es3, eL, hwf3.atoms.lvls0, ← eD]
        rw [hb2] at hfR
        refine ⟨as[0], k + 1, Ds[0], _, I3, fs3, by show [as[0], nw k + 1, r] = _; rw [ek], hk', hc3, hm3.trans hp4 (Nat.le_refl _), b1.2 0 _ _ hj1 hj2, ?_, hS3.step hwf3 hfR (hnl _ hm3.later)⟩
        exact (hD3.fact hfR).arg (List.mem_singleton.mpr rfl)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.num_wp
