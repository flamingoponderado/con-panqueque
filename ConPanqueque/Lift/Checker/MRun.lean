import ConPanqueque.Lift.Checker.ColW
import ConPanqueque.Lift.Checker.MStore

/-!
# a run of the head machine, as `whnf` sees it

**`MR`**: the model follows the machine from one state of the stores to another, by the steps that the machine leaves to the general engine (`machRun2`).  **`MwAt`** is the contract of
`m_whnf`: such a run, and a result that the machine's rules derive.  `runs_wn_mach`: then `whnf` of the model takes the hint.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK VR rowD applyAll2 whnfCore2 whnf2 setT Sub absV HCmd machRun2 mach2 Met Done)

variable {σ : Type}

/-- `whnf` of the model. -/
noncomputable def wnR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K Nat := whnf2 ops (St i.1) i.2 v

/-- The entry `r` for the ids of `P`, in the table `w`. -/
def putsW (P : List Nat) (r : Nat) (t : NM.L2.Tabs) : NM.L2.Tabs := { t with w := P.map (fun v => (v, r)) ++ t.w }

section
variable {ops : AtomOps} {St : Nat → NM.L2.Steps} {fs fs1 fs2 fs3 : NM.L2.State} {v v0 r x : Nat}

/-- **The model follows the machine**, which runs for the value `v0`. -/
def MR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v0 : Nat) (fs fs' : NM.L2.State) : Prop :=
  ∃ cs : List HCmd, Runs (fun i => machRun2 (whnf2 ops (St i.1) i.2) v0 cs) fs () fs'

theorem MR.refl : MR ops St v0 fs fs := ⟨[], Runs.pure () fs⟩

theorem machRun2_append (wh : Nat → K Nat) (cs cs' : List HCmd) : machRun2 wh v0 (cs ++ cs') = (machRun2 wh v0 cs >>= fun _ => machRun2 wh v0 cs' : K Unit) := by
  induction cs with
  | nil => exact funext fun s => (pure_bind' _ _ s).symm
  | cons c cs ih =>
    rw [List.cons_append, machRun2, machRun2, ih]
    exact funext fun s => (bind_assoc' _ _ _ s).symm

theorem MR.trans (h : MR ops St v0 fs fs1) (h' : MR ops St v0 fs1 fs2) : MR ops St v0 fs fs2 := by
  obtain ⟨cs, h⟩ := h; obtain ⟨cs', h'⟩ := h'
  exact ⟨cs ++ cs', (h.bind (g := fun i _ => machRun2 (whnf2 ops (St i.1) i.2) v0 cs') h').eq fun i => by rw [machRun2_append]⟩

theorem MR.one {c : HCmd} (h : Runs (fun i => c.run (whnf2 ops (St i.1) i.2) v0) fs () fs1) : MR ops St v0 fs fs1 :=
  ⟨[c], h.bind (g := fun i _ => machRun2 (whnf2 ops (St i.1) i.2) v0 []) (Runs.pure () _)⟩

theorem runs_guard {p : NM.L2.State → Prop} (h : p fs) : Runs (fun _ => NM.L2.guard2K p) fs () fs :=
  Runs.mk0 0 [] fun _ _ _ t => by unfold NM.L2.guard2K; exact ite_eq_left h

/-- The stores grow. -/
theorem MR.move (h : ∀ env, NM.L2.CtOK env fs → NM.L2.Inv fs → NM.L2.Later fs fs1) : MR ops St v0 fs fs1 :=
  .one (c := .move fs1) (Runs.mk0 0 [] fun _ _ _ t => by show NM.L2.move2 fs1 fs t = _; unfold NM.L2.move2; exact ite_eq_left h)

/-- A value is recorded as its own weak-head normal form. -/
theorem MR.mark {X : NM.Val} (h : Met v0 x X fs) (hf : NM.assoc x fs.c.t.w = none ∨ NM.assoc x fs.c.t.w = some x) : MR ops St v0 fs (setT (putsW [x] x) fs) :=
  .one (c := .mark x X) ((runs_guard h).bind (g := fun _ _ => NM.L2.putW2 x x) (Runs.mk0 0 [NM.L2.absOrg fs] fun _ _ _ t => by
    show NM.L2.putW2 x x fs t = _; unfold NM.L2.putW2; exact ite_eq_left hf))

/-- A closure is evaluated: the stores grow, and its origins may be recorded. -/
theorem MR.org {e : ConLeche.Expr} {i : NM.Inst} {l : List NM.Val}
    (h : ∀ env, NM.L2.CtOK env fs → NM.L2.Inv fs → NM.L2.LaterO fs fs1 (NM.orgsOf e ⟨i, l⟩) ∧ NM.Reach env (NM.L2.rows2 fs) (absV fs v0) (.thunk e i l)) : MR ops St v0 fs fs1 :=
  .one (c := .org fs1 e i l) (Runs.mk0 0 [NM.L2.absOrg fs1] fun _ _ _ t => by show NM.L2.org2 v0 fs1 e i l fs t = _; unfold NM.L2.org2; exact ite_eq_left h)

/-- A value is reduced by the general engine. -/
theorem MR.red {X : NM.Val} (h : Met v0 x X fs) (h' : Runs (wnR ops St x) fs r fs1) : MR ops St v0 fs fs1 :=
  .one (c := .red x X) ((runs_guard h).bind (g := fun i _ => whnf2 ops (St i.1) i.2 x >>= fun _ => (Pure.pure () : K Unit))
    (h'.bind (g := fun _ _ => (Pure.pure () : K Unit)) (Runs.pure () _)))

/-- **The hint is taken.** -/
theorem runs_mach_some {Y : NM.Val} (h : MR ops St v fs fs1) (hd : Done v r Y fs1) : Runs (fun i => mach2 (whnf2 ops (St i.1) i.2) v) fs (some r) fs1 := by
  obtain ⟨cs, h⟩ := h
  have h0 : Runs (fun _ => K.hint) fs (some (cs, r, Y)) fs := ⟨0, [.mach (NM.L2.Hint.ev (some (cs, r, Y)))], [some (cs, r, Y)], rfl, fun _ _ _ _ => rfl⟩
  exact h0.bind (g := fun i h => match h with
    | none => (Pure.pure none : K (Option Nat))
    | some (cs, r, Y) => machRun2 (whnf2 ops (St i.1) i.2) v cs >>= fun _ => NM.L2.guard2K (Done v r Y) >>= fun _ => Pure.pure (some r))
    (h.bind (g := fun _ _ => NM.L2.guard2K (Done v r Y) >>= fun _ => (Pure.pure (some r) : K (Option Nat)))
      ((runs_guard hd).bind (g := fun _ _ => (Pure.pure (some r) : K (Option Nat))) (Runs.pure _ _)))

/-- **`whnf` of the model after a run of the machine**: an entry that was made meanwhile stays. -/
theorem runs_wn_mach {Y : NM.Val} (h : NM.L2.whnfK (rowD fs v).kind = false) (ha : NM.assoc v fs.c.t.w = none) (hm : MR ops St v fs fs1) (hd : Done v r Y fs1) :
    (∀ q, NM.assoc v fs1.c.t.w = some q → Runs (wnR ops St v) fs q fs1) ∧ (NM.assoc v fs1.c.t.w = none → Runs (wnR ops St v) fs r (setT (putsW [v] r) fs1)) := by
  have go : ∀ {q : Nat} {fs2 : NM.L2.State}, Runs (fun _ => NM.L2.memo2 (NM.L2.getW2 v) (NM.L2.putW2 v) (Pure.pure r)) fs1 q fs2 → Runs (wnR ops St v) fs q fs2 := fun {q fs2} g => by
    refine Runs.succ (((runs_mach_some hm hd).bind (g := fun i o => match o with
      | some r => NM.L2.memo2 (NM.L2.getW2 v) (NM.L2.putW2 v) (Pure.pure r)
      | none => (whnfCore2 ops (St i.1) i.2 false v >>= fun e1 =>
            if e1 ≠ v then whnf2 ops (St i.1) i.2 e1
            else (St i.1).lit (whnf2 ops (St i.1) i.2) v >>= fun o => match o with
                | some e2 => whnf2 ops (St i.1) i.2 e2
                | none => (St i.1).unf v >>= fun u => match u with
                    | false => Pure.pure v
                    | true => NM.L2.memo2 (NM.L2.getRed2 v) (NM.L2.putRed2 v) ((St i.1).delta v >>= fun p => applyAll2 ops (St i.1) i.2 p.1 p.2) >>= fun e2 => whnf2 ops (St i.1) i.2 e2) >>= fun r => NM.L2.putW2 v r >>= fun _ => Pure.pure r) g).eq fun i => ?_)
    show whnf2 ops (St i.1) (i.2 + 1) v fs = _
    rw [whnf2, read_bind]
    simp only [h, Bool.false_eq_true, ite_false]
    unfold NM.L2.memoM2
    unfold NM.L2.getW2
    rw [read_bind, ha]
    show NM.L2.K.bind _ _ fs = NM.L2.K.bind _ _ fs
    congr 1
    funext o
    cases o <;> rfl
  refine ⟨fun q hq => go (Runs.mk0 0 [] fun i _ _ t => ?_), fun hn => go (Runs.mk0 0 [NM.L2.absOrg fs1] fun i _ _ t => ?_)⟩
  · unfold NM.L2.memo2 NM.L2.getW2
    rw [read_bind, hq]; rfl
  · unfold NM.L2.memo2 NM.L2.getW2
    rw [read_bind, hn]
    refine (congrFun (pure_bind' r (fun r => NM.L2.putW2 v r >>= fun _ => (Pure.pure r : K Nat)) fs1) t).trans ?_
    show K.bind (NM.L2.putW2 v r) _ fs1 t = _
    unfold NM.L2.putW2 K.bind
    dsimp only
    rw [ite_eq_left (Or.inl hn)]; rfl
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-! ### Which values the machine takes -/

theorem or_ne {a j k : W} (h1 : a ≠ j) (h2 : a ≠ k) : ((if a = j then 1 else 0) ||| if a = k then 1 else 0 : W) = 0 := by
  rw [ite_eq_right h1, ite_eq_right h2]; rfl

/-- A head that the machine takes. -/
def FitsH (fs : NM.L2.State) : VRec → Prop
  | .const c _ => (fs.ct c).kind = 2 ∨ (fs.ct c).kind = 6
  | _ => False

/-- The values that the machine takes. -/
def FitsV (fs : NM.L2.State) : VRec → Prop
  | .thunk _ _ => True
  | .proj _ _ _ => True
  | .app h _ => match rowD fs h with
    | .thunk _ _ => True
    | .lam _ _ => True
    | .proj _ _ _ => True
    | r => FitsH fs r
  | r => FitsH fs r

theorem EPre.const_kind (hK : KindRd L T nn) (h : EPre L T nn ty b s I fs) {h' : Nat} (hh : VOK fs h') {Q : W → St σ → Prop} {M0 M1 : PM σ SR}
    (h0 : wp M0 (retQ Q) X s) (h1 : FitsH fs (rowD fs h') → wp M1 (retQ Q) X s) :
    wp (PM.ev (fun s => ld8 C s.mem (I.V h' <<< (5 : Nat) + 20)) fun v => if v ≠ 6 then M0 else
      PM.ev (fun s => ld32 C s.mem (I.V h' <<< (5 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (98784247808 + y <<< (2 : Nat))) fun y =>
        PM.ev (fun s => ld8 C s.mem (94489280512 + y <<< (7 : Nat))) fun v => if v = 2 then M1 else if v = 6 then M1 else M0) (retQ Q) X s := by
  have hr : fs.vals[h']? = some (fs.vals[h']'hh.2) := Array.getElem?_eq_getElem hh.2
  rw [NM.L2.rowD_of hr] at h1
  generalize fs.vals[h']'hh.2 = r at hr h1
  obtain ⟨t1, t2⟩ := h.vtag hh.1 hr
  refine wp_ev (a := tagW r) (by exact t1) (wp_ite (fun _ => h0) fun q => ?_)
  obtain ⟨c, ls, rfl⟩ : ∃ c ls, r = .const c ls := by
    have q := Decidable.byContradiction q
    cases r with
    | const c ls => exact ⟨c, ls, rfl⟩
    | lit k x =>
      have h1 := t2.2.1
      have q := congrArg BitVec.toNat q
      rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at q; omega
    | none => exact t2.elim
    | _ => simp only [tagW] at q; exact absurd q (by decide)
  obtain ⟨r1, -, -⟩ := h.vrow hh.1 hr rfl
  obtain ⟨w, w1, w2, w3⟩ := hK ty b s I fs h' c ls h hr
  refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact w2) ?_))
  have k : ∀ j, j < 256 → nw (fs.ct c).kind = nw j → (fs.ct c).kind = j := fun j hj e => nw_inj (by omega) (by omega) e
  exact wp_ite (fun q => h1 (.inl (k 2 (by decide) q))) fun _ => wp_ite (fun q => h1 (.inr (k 6 (by decide) q))) fun _ => h0

/-- **`m_fits`** -/
theorem m_fits_wp (hK : KindRd L T nn) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_m_fits C (I.V v)) (fun w s' => s' = s ∧ (w ≠ 0 → FitsV fs (rowD fs v))) X s := by
  show wp (Nm.s_m_fits C _).1 _ _ _
  dsimp only [Nm.s_m_fits]
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  have eD := NM.L2.rowD_of hr
  rw [eD]
  generalize fs.vals[v]'hv.2 = r at hr eD
  obtain ⟨t1, t2⟩ := h.vtag hv.1 hr
  have zero : ∀ {P : Prop}, ((0 : W) ≠ 0 → P) := fun q => absurd rfl q
  refine wp_ev (a := tagW r) (by exact t1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, fun _ => ?_⟩)
  rotate_left
  · cases r with
    | thunk => trivial
    | proj => trivial
    | none => exact t2.elim
    | lit k x =>
      refine absurd ?_ q
      have h1 := t2.2.1
      have e : (nw k).toNat = k := nw_toNat (by omega)
      rw [show tagW (.lit k x) = nw k from rfl, ite_eq_right fun q => ?_, ite_eq_right fun q => ?_]
      · rfl
      · have := congrArg BitVec.toNat q; rw [e, show (12 : W).toNat = 12 from rfl] at this; omega
      · have := congrArg BitVec.toNat q; rw [e, show (13 : W).toNat = 13 from rfl] at this; omega
    | _ => exact absurd (or_ne (by simp only [tagW]; decide) (by simp only [tagW]; decide)) q
  refine wp_retS (wp_seqI (fun vs s' => s' = s ∧ ∃ h' x y, vs = [I.V h', x, y] ∧ VOK fs h' ∧ (FitsH fs (rowD fs h') → FitsV fs r)) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, v, _, _, rfl, hv, fun a => ?_⟩
    · obtain ⟨hd, as, rfl⟩ : ∃ hd as, r = .app hd as := by
        have q : tagW r = 11 := q
        cases r with
        | app hd as => exact ⟨hd, as, rfl⟩
        | none => exact t2.elim
        | lit k x =>
          have h1 := t2.2.1
          have q := congrArg BitVec.toNat q
          rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (11 : W).toNat = 11 from rfl] at q; omega
        | _ => simp only [tagW] at q; exact absurd q (by decide)
      have hhd : VOK fs hd := t2.1
      have hr2 : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
      have eD2 := NM.L2.rowD_of hr2
      generalize fs.vals[hd]'hhd.2 = r2 at hr2 eD2
      obtain ⟨u1, u2⟩ := h.vtag hhd.1 hr2
      have big : ∀ (j : W), 5 < j.toNat → tagW r2 = j → (∀ k x, r2 ≠ .lit k x) := fun j hj e k x c => by
        subst c
        have h1 := u2.2.1
        have e := congrArg BitVec.toNat e
        rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega)] at e; omega
      refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_ev (a := tagW r2) (by exact u1) (wp_ite (fun q => wp_pure ⟨rfl, fun _ => ?_⟩) fun q1 =>
        wp_ite (fun q2 => wp_pure ⟨rfl, hd, _, _, rfl, hhd, fun a => ?_⟩) fun q2 => wp_pure ⟨rfl, fun _ => ?_⟩))
      · have l := big _ (by decide) q
        show FitsV fs (.app hd as)
        unfold FitsV; dsimp only; rw [eD2]
        cases r2 with
        | thunk => trivial
        | none => exact u2.elim
        | lit k x => exact absurd rfl (l k x)
        | _ => exact absurd (show tagW _ = 13 from q) (by simp only [tagW]; decide)
      · rw [eD2] at a
        unfold FitsV; dsimp only; rw [eD2]
        cases r2 <;> first | exact a | trivial
      · unfold FitsV; dsimp only; rw [eD2]
        cases r2 with
        | lam => trivial
        | proj => trivial
        | thunk => trivial
        | none => exact u2.elim
        | lit k x =>
          refine absurd ?_ q2
          have h1 := u2.2.1
          have e : (nw k).toNat = k := nw_toNat (by omega)
          rw [show tagW (.lit k x) = nw k from rfl, ite_eq_right fun q => ?_, ite_eq_right fun q => ?_]
          · rfl
          · have := congrArg BitVec.toNat q; rw [e, show (12 : W).toNat = 12 from rfl] at this; omega
          · have := congrArg BitVec.toNat q; rw [e, show (8 : W).toNat = 8 from rfl] at this; omega
        | _ => exact absurd (or_ne (by simp only [tagW]; decide) (by simp only [tagW]; decide)) q2
    · rw [eD] at a
      cases r <;> first | exact a | exact a.elim
  rintro vs s' ⟨rfl, h', x, y, rfl, hh', hF⟩
  exact h.const_kind hK hh' (wp_pure ⟨rfl, zero⟩) fun a => wp_pure ⟨rfl, fun _ => hF a⟩

/-! ### The contracts -/

theorem Fd_mstep {σ : Type} {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 115, 116, 101, 112]) [a] = Nm.l_m_step C a := by unfold Fd; rw [Nm.F_m_step h]; rfl

/-- A head that unfolds. -/
theorem unfRow_of_head {fs : NM.L2.State} {v : Nat} (h : NM.L2.unfHead2 fs v ≠ none) : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true := by
  unfold NM.L2.unfHead2 at h
  cases hr : rowD fs (NM.L2.headArgs2 fs v).1 with
  | const c ls =>
    rw [hr] at h
    by_cases q : (fs.ct c).kind = 2 ∧ (fs.ct c).nlps = (fs.atoms.lvls ls).length
    · unfold NM.L2.unfRow; simp [q.1, q.2]
    · exact absurd (ite_eq_right q) h
  | _ => rw [hr] at h; exact absurd rfl h


/-- **What `m_whnf` does**: the model follows it, and the machine's rules lead from the value to the result. -/
def MwAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → WedV fs v → FitsV fs (rowD fs v) →
    wp (Nm.l_m_whnf C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => MR ops Sx v fs fs' ∧ VOK fs' r ∧ Fact fs' (absV fs' v) (absV fs' r) ∧ x = I'.V r) s') X s

/-- What `whnf_g` does: `whnf`, and the result is a fixed point. -/
def WgAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Nm.l_whnf_g C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (Runs (wnR ops Sx v) fs r fs' ∧ NM.L2.FixW fs' r) ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- **What `m_step` does**, at a value whose head unfolds: the model's step of conversion. -/
def StAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v → NM.L2.unfHead2 fs v ≠ none →
    wp (Nm.l_m_step C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => NM.L2.stepM2 ops (Sx i.1) i.2 v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- `whnf`, with a fixed point as its result. -/
def WfAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Nm.l_whnf C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (Runs (wnR ops Sx v) fs r fs' ∧ NM.L2.FixW fs' r) ∧ VOK fs' r ∧ x = I'.V r) s') X s

theorem WfAt.wn {N : Nat} (h : WfAt L T Sx nn N) : WnAt L T Sx nn N := fun ty b s I fs v hl hp hv =>
  (h ty b s I fs v hl hp hv).imp (fun _ _ ⟨r, fs', I', ty', ⟨⟨a, _⟩, b, c⟩, d⟩ => ⟨r, fs', I', ty', ⟨a, b, c⟩, d⟩) fun _ _ _ x => x
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.runs_wn_mach
#print axioms ConPanqueque.Lift.Stores.m_fits_wp
