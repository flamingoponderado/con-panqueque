import ConPanqueque.Lift.Trial.BkNc

/-!
# Trial: the stored inductives as containers

**`Kx.rowK`**: the row of a constant, read.  **`Kx.container`**: `nest_container` is `nestContainer`.
**`Kx.ctorDescs`**: `nest_ctor_descs` writes the constructors out.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms kindOf)
open NM (piCount)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The reference -/

theorem stripPis_cnt : ∀ (e : Expr), ∃ ps, e.stripPis (piCount e) = some (ps, e.piResult) := by
  intro e
  induction e with
  | forallE t b _ ih =>
    obtain ⟨ps, h⟩ := ih
    exact ⟨t :: ps, by rw [piCount, Expr.stripPis, h]; rfl⟩
  | _ => exact ⟨[], rfl⟩

/-- A telescope cut short ends in a `∀`. -/
theorem stripPis_short : ∀ (e : Expr) (n : Nat) {ps : List Expr} {r : Expr}, n ≠ piCount e → e.stripPis n = some (ps, r) → ∃ a b, r = .forallE a b := by
  intro e
  induction e with
  | forallE t b _ ih =>
    intro n ps r hn h
    cases n with
    | zero => obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨_, _, rfl⟩
    | succ n =>
      rw [Expr.stripPis] at h
      cases h1 : b.stripPis n with
      | none => rw [h1] at h; exact nomatch h
      | some q =>
        rw [h1] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ih n (fun e => hn (by rw [piCount, e])) h1
  | _ =>
    intro n ps r hn h
    cases n with
    | zero => exact absurd rfl hn
    | succ n => exact nomatch h

/-- The lookup of the walk: the stored constants, and else formers alone. -/
def FndX (env : Env) (f : Name → Option ConstantInfo) : Prop := (∀ n ci, env.find? n = some ci → f n = some ci) ∧ ∀ n, env.find? n = none → ∀ ci, f n = some ci → ∃ cv caps, ci = .indInfo cv caps

/-- A listed constructor of the family `I`. -/
def entC (f : Name → Option ConstantInfo) (I n : Name) : Option (ConstantVal × Nat × Nat) := (f n).bind (nestCtorEntry I)

theorem entC_some {env : Env} {f : Name → Option ConstantInfo} (hf : FndX env f) (wf : EnvWF env) {n : Name} {cv : ConstantVal} {np nf : Nat} {T : Name} (h : env.find? n = some (.ctorInfo cv np nf T)) (hp : piCount cv.type = np + nf) :
    entC f T n = some (cv, np, nf) := by
  obtain ⟨us, hT⟩ := wf.ctors _ (Env.find?_mem h) cv np nf T rfl
  obtain ⟨ps, h1⟩ := stripPis_cnt cv.type
  rw [hp] at h1
  simp only [entC, hf.1 _ _ h, Option.bind_some, nestCtorEntry, h1, hT, beq_self_eq_true, ite_true]

theorem entC_oth {env : Env} {f : Name → Option ConstantInfo} (hf : FndX env f) (wf : EnvWF env) {I n : Name} {cv : ConstantVal} {np nf : Nat} {T : Name} (h : env.find? n = some (.ctorInfo cv np nf T)) (hT : T ≠ I) : entC f I n = none := by
  obtain ⟨us, hu⟩ := wf.ctors _ (Env.find?_mem h) cv np nf T rfl
  simp only [entC, hf.1 _ _ h, Option.bind_some, nestCtorEntry]
  cases h1 : cv.type.stripPis (np + nf) with
  | none => rfl
  | some q =>
    obtain ⟨ps, r⟩ := q
    dsimp only
    by_cases hc : np + nf = piCount cv.type
    · obtain ⟨ps', h2⟩ := stripPis_cnt cv.type
      rw [hc, h2] at h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      rw [hu]
      dsimp only
      rw [show (T == I) = false from beq_eq_false_iff_ne.2 hT]; rfl
    · obtain ⟨a, b, rfl⟩ := stripPis_short _ _ hc h1
      rfl

theorem entC_no {env : Env} {f : Name → Option ConstantInfo} (hf : FndX env f) {I n : Name} (h : ∀ cv np nf T, env.find? n ≠ some (.ctorInfo cv np nf T)) : entC f I n = none := by
  unfold entC
  cases h1 : f n with
  | none => rfl
  | some ci =>
    cases h2 : env.find? n with
    | none => obtain ⟨cv, caps, rfl⟩ := hf.2 n h2 ci h1; rfl
    | some c =>
      have := hf.1 n c h2
      rw [h1] at this
      obtain rfl := Option.some.inj this
      cases ci <;> first | rfl | exact absurd h2 (h _ _ _ _)

/-- The parameter count of a container, from its constructors. -/
def npO (d : Nat) : List (ConstantVal × Nat × Nat) → Nat
  | [] => d
  | (_, n, _) :: _ => n

theorem npO_app (d : Nat) (l : List (ConstantVal × Nat × Nat)) (c : ConstantVal × Nat × Nat) : npO d (l ++ [c]) = if l.length = 0 then c.2.1 else npO d l := by
  cases l <;> rfl

theorem container_some {ctx : NestCtx} {I : Name} {cv : ConstantVal} {caps : IndCaps} (h : ctx.find? I = some (.indInfo cv caps)) :
    nestContainer ctx I = some (npO caps.nparams (caps.ctors.filterMap (entC ctx.find? I)), (caps.ctors.filterMap (entC ctx.find? I)).map fun c => (c.1, c.2.2)) := by
  unfold nestContainer
  rw [h]
  dsimp only
  show (match caps.ctors.filterMap (entC ctx.find? I) with | [] => some (caps.nparams, []) | (_, nPc, _) :: _ => some (nPc, (caps.ctors.filterMap (entC ctx.find? I)).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2))) = _
  generalize caps.ctors.filterMap (entC ctx.find? I) = l
  cases l <;> rfl

theorem filterMap_take {α β : Type} {f : α → Option β} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) : (l.take (k + 1)).filterMap f = (l.take k).filterMap f ++ (f a).toList := by
  rw [List.take_add_one, List.filterMap_append, h]
  cases hf : f a <;> simp [hf]

/-! ### The rows -/

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- The row of a constant. -/
theorem Kx.rowK (x : Kx V G g0 s) {c : Nat} (hc : c < 2 ^ 27) : ∃ w, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some (nw (kindOf (G.env.find? (x.Q.fs.atoms.name c)))) ∧
    kindOf (G.env.find? (x.Q.fs.atoms.name c)) < 256 ∧
    (∀ cv np nf T, G.env.find? (x.Q.fs.atoms.name c) = some (.ctorInfo cv np nf T) → ∃ (j : Nat) (n q : W), ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 44) = some (nw j) ∧ j < 2 ^ 27 ∧ x.Q.fs.atoms.name j = T ∧
      (ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 36) = some (nw np) ∧ np < 2 ^ 32) ∧ (ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 40) = some (nw nf) ∧ nf < 2 ^ 32) ∧
      (ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 20) = some (nw (NM.piCount cv.type)) ∧ NM.piCount cv.type < 2 ^ 32) ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some n ∧ x.D n cv.type ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧ x.Nms q cv.levelParams) ∧
    ∀ cv caps, G.env.find? (x.Q.fs.atoms.name c) = some (.indInfo cv caps) → ∃ (n q : W), ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 28) = some (nw caps.nparams) ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 32) = some (nw caps.nIdx) ∧ caps.nparams + caps.nIdx < 2 ^ 32 ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 4) = some n ∧ x.D n cv.type ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧ x.Nms q cv.levelParams ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw cv.levelParams.length) ∧ cv.levelParams.length < 2 ^ 32 ∧
      ∃ off, ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 64) = some (nw off) ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 68) = some (nw caps.ctors.length) ∧ off + caps.ctors.length < 2 ^ 28 ∧
        ∀ (k : Nat) n, caps.ctors[k]? = some n → ∃ j, ld32 C s.mem (103079215104 + nw (off + k) <<< (2 : Nat)) = some (nw j) ∧ j < 2 ^ 27 ∧ x.Q.fs.atoms.name j = n := by
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := x.Q.inv.pre.tab
  obtain ⟨w, w1, r⟩ := hct c hc
  have hk := x.Q.inv.ct.kind c
  refine ⟨w, w1, hk ▸ r.kind.1, hk ▸ r.kind.2, fun cv np nf T h => ?_, fun cv caps h => ?_⟩
  · have k : (x.Q.fs.ct c).kind = 5 := by rw [hk, h]; rfl
    obtain ⟨c1, c2, -⟩ := x.Q.inv.ct.ctor c cv np nf T h
    obtain ⟨g1, -, g3, g4, g5, -⟩ := x.Q.inv.ct.gen c _ h
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := r.ctor k
    obtain ⟨u1, u2⟩ := r.ctnf k
    exact ⟨_, _, _, v4, v2, x.Q.inv.ct.induct c cv np nf T h, ⟨c1 ▸ v3, c1 ▸ v1⟩, ⟨c2 ▸ u2, c2 ▸ u1⟩, g5 ▸ r.arity, v5, g4 ▸ x.Q.dn v6, r.lps.1, ⟨_, rfl, g1 ▸ r.lps.2⟩⟩
  · have k : (x.Q.fs.ct c).kind = 4 := by rw [hk, h]; rfl
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := x.Q.inv.ct.gen c _ h
    obtain ⟨-, -, -, v1, v2, v3, v4, v5⟩ := r.ind k
    obtain ⟨c1, c2, c3⟩ := x.Q.inv.ct.icaps c cv caps h
    obtain ⟨off, o1, o2, o3, o4⟩ := r.cts k
    have el : (x.Q.fs.ct c).cts.length = caps.ctors.length := by rw [← c3, List.length_map]
    refine ⟨_, _, c1 ▸ v3, c2 ▸ v4, c1 ▸ c2 ▸ v5, v1, g4 ▸ x.Q.dn v2, r.lps.1, ⟨_, rfl, g1 ▸ r.lps.2⟩, g2 ▸ r.nlps.1, g2 ▸ r.nlps.2, off, o1, el ▸ o2, el ▸ o3, fun k n hn => ?_⟩
    rw [← c3, List.getElem?_map] at hn
    obtain ⟨j, h1, h2⟩ := Option.map_eq_some_iff.1 hn
    exact ⟨j, (o4 k j h1).1, (o4 k j h1).2, h2⟩

/-- **Constructors, written out**: 16 bytes each, the name, the type, the number of fields and the level parameters. -/
def Kx.Dsc (x : Kx V G g0 s) (p : W) (l : List (ConstantVal × Nat)) : Prop := ∀ (k : Nat) c, l[k]? = some c → ∃ n t q : W, ld32 C s.mem (p + nw k <<< (4 : Nat)) = some n ∧ x.Nm n c.1.name ∧ ld32 C s.mem (p + nw k <<< (4 : Nat) + 4) = some t ∧ x.D t c.1.type ∧
  ld32 C s.mem (p + nw k <<< (4 : Nat) + 8) = some (nw c.2) ∧ c.2 < 2 ^ 32 ∧ ld32 C s.mem (p + nw k <<< (4 : Nat) + 12) = some q ∧ x.Nms q c.1.levelParams

/-- The cells of the results. -/
theorem Kx.rcel (x : Kx V G g0 s) {a : W} (v : W) (h8 : a.toNat % 8 = 0) (ha : 68719478576 ≤ a.toNat ∧ a.toNat < 68719478592) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k NoW y) ∧ y.top = x.top := by
  have hp : ¬ Pst a := by unfold Pst; omega
  have hq := fun k => x.st64 (Z := NoW) (k := k) (v := v) h8 (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun x => absurd x hp
  obtain ⟨e, z, z1, z2, -⟩ := hq x.top
  exact ⟨e, z, fun k => { z1 with ar := fun q q1 _ => upd1_ne _ _ fun e => by subst e; unfold Arn at q1; omega }, z2⟩

theorem kindOf_ind {o : Option ConstantInfo} (h : nw (kindOf o) = 4) : ∃ cv caps, o = some (.indInfo cv caps) := by
  cases o with
  | none => exact absurd h (by decide)
  | some ci => cases ci <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by simp only [kindOf]; decide)

theorem kindOf_ctor {o : Option ConstantInfo} (h : nw (kindOf o) = 5) : ∃ cv np nf T, o = some (.ctorInfo cv np nf T) := by
  cases o with
  | none => exact absurd h (by decide)
  | some ci => cases ci <;> first | exact ⟨_, _, _, _, rfl⟩ | exact absurd h (by simp only [kindOf]; decide)

/-- The listed constructors of `I` have as many binders as their rows say. -/
def ArOk (env : Env) (I : Name) : Prop := ∀ cv caps, env.find? I = some (.indInfo cv caps) → ∀ n ∈ caps.ctors, ∀ cvc np nf, env.find? n = some (.ctorInfo cvc np nf I) → np + nf = NM.piCount cvc.type

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`nest_container`** is `nestContainer`. -/
theorem Kx.container (x : Kx V G g0 s) {ctx : NestCtx} (hf : FndX G.env ctx.find?) {c : W} {I : Name} (hc : x.Nm c I) :
    wp (Nm.l_nest_container C c) (fun w s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ (w = 0 ∨ w = 1 ∧ ∃ (np : Nat) (cs : List (ConstantVal × Nat)), nestContainer ctx I = some (np, cs) ∧ np < 2 ^ 32 ∧ cs.length < 2 ^ 28 ∧
      s'.mem 68719478576 = nw np ∧ s'.mem 68719478584 = nw cs.length ∧ (∃ cv caps, G.env.find? I = some (.indInfo cv caps)) ∧ ArOk G.env I)) X s := by
  obtain ⟨j, rfl, hj, rfl⟩ := hc
  obtain ⟨w, w1, w2, -, -, w5⟩ := x.rowK hj
  have wf : EnvWF G.env := x.Q.inv.ct.wf
  dsimp only [Nm.l_nest_container, Nm.s_nest_container]
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨x, fun _ => .refl _, rfl, .inl rfl⟩) fun k4 => ?_))
  obtain ⟨cv, caps, hI⟩ := kindOf_ind (Classical.byContradiction k4)
  obtain ⟨n, q, r1, -, r3, -, -, -, -, -, -, off, o1, o2, o3, o4⟩ := w5 cv caps hI
  refine wp_ev w1 (wp_ev o2 (wp_ev w1 (wp_ev o1 (wp_ev w1 (wp_ev r1 (wp_retS (wp_seqS ?_)))))))
  obtain ⟨Fl, hFl⟩ : ∃ Fl : Nat → List (ConstantVal × Nat × Nat), ∀ k, Fl k = (caps.ctors.take k).filterMap (entC ctx.find? (x.Q.fs.atoms.name j)) := ⟨_, fun _ => rfl⟩
  have hlen : ∀ k, (Fl k).length ≤ k := fun k => by
    rw [hFl]; exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_take]; omega)
  obtain ⟨Ar, hAr⟩ : ∃ Ar : Nat → Prop, ∀ k, Ar k = ∀ i, i < k → ∀ n, caps.ctors[i]? = some n → ∀ cvc np nf, G.env.find? n = some (.ctorInfo cvc np nf (x.Q.fs.atoms.name j)) → np + nf = NM.piCount cvc.type := ⟨_, fun _ => rfl⟩
  refine wp_count (a := 2) (b := 4) (n := caps.ctors.length) (by omega) (fun k vs s2 => k ≤ caps.ctors.length ∧ (s2.mem = s.mem ∧ s2.ffi = s.ffi) ∧ vs = [nw (npO caps.nparams (Fl k)), nw (Fl k).length, nw k, nw off, nw caps.ctors.length, nw j] ∧ npO caps.nparams (Fl k) < 2 ^ 32 ∧ Ar k)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, ⟨rfl, rfl⟩, by rw [hFl]; rfl, by rw [hFl]; show caps.nparams < _; omega, by rw [hAr]; exact fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro k vs s2 hk ⟨-, ⟨m1, f1⟩, rfl, hnp, har⟩
    have hkn : caps.ctors[k]? = some caps.ctors[k] := List.getElem?_eq_getElem hk
    generalize caps.ctors[k] = nm at hkn
    obtain ⟨t, t1, t2, t3⟩ := o4 k nm hkn
    obtain ⟨v, v1, v2, -, v4, -⟩ := x.rowK t2
    have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
    have hF : Fl (k + 1) = Fl k ++ (entC ctx.find? (x.Q.fs.atoms.name j) nm).toList := by rw [hFl, hFl]; exact filterMap_take hkn
    have hL := hlen k
    rw [← m1] at t1 v1 v2 v4
    refine wp_ev (a := nw t) (by show ld32 C s2.mem (103079215104 + (nw off + nw k) <<< (2 : Nat)) = _; rw [nwA]; exact t1) (wp_ev v1 (wp_ev v2 (wp_popS (wp_seqS ?_))))
    refine wp.imp (Q := fun r s3 => (s3.mem = s.mem ∧ s3.ffi = s.ffi) ∧ r = .norm [nw t, nw (npO caps.nparams (Fl (k + 1))), nw (Fl (k + 1)).length, nw k, nw off, nw caps.ctors.length, nw j] ∧ npO caps.nparams (Fl (k + 1)) < 2 ^ 32 ∧ Ar (k + 1)) ?_ (fun r s3 h => ?_) fun _ _ _ q => q
    · have har1 : (∀ cvc np nf, G.env.find? nm = some (.ctorInfo cvc np nf (x.Q.fs.atoms.name j)) → np + nf = NM.piCount cvc.type) → Ar (k + 1) := fun q => by
        rw [hAr] at har ⊢
        intro i hi n hn
        by_cases c : i = k
        · subst c; obtain rfl := Option.some.inj (hkn.symm.trans hn); exact q
        · exact har i (by omega) n hn
      have skip : (∀ cvc np nf, G.env.find? nm = some (.ctorInfo cvc np nf (x.Q.fs.atoms.name j)) → np + nf = NM.piCount cvc.type) → entC ctx.find? (x.Q.fs.atoms.name j) nm = none → (s2.mem = s.mem ∧ s2.ffi = s.ffi) ∧ SR.norm [nw t, nw (npO caps.nparams (Fl k)), nw (Fl k).length, nw k, nw off, nw caps.ctors.length, nw j] =
          .norm [nw t, nw (npO caps.nparams (Fl (k + 1))), nw (Fl (k + 1)).length, nw k, nw off, nw caps.ctors.length, nw j] ∧ npO caps.nparams (Fl (k + 1)) < 2 ^ 32 ∧ Ar (k + 1) := fun q e => by
        refine ⟨⟨m1, f1⟩, ?_, ?_, har1 q⟩ <;> rw [hF, e, Option.toList_none, List.append_nil]; exact hnp
      refine wp_ite (fun k5 => ?_) fun k5 => wp_pure (skip (fun _ _ _ q => absurd (by rw [t3, q]; rfl) k5) (entC_no hf fun cv np nf T q => k5 (by rw [t3, q]; rfl)))
      obtain ⟨cvc, np, nf, T, hct⟩ := kindOf_ctor k5
      obtain ⟨i, tn, lq, i1, i2, i3, ⟨i4, i4'⟩, ⟨i5, i5'⟩, ⟨i6, i6'⟩, -⟩ := v4 cvc np nf T hct
      rw [t3] at hct
      refine wp_ev v1 (wp_ev i1 (wp_ite (fun q => ?_) fun q => wp_pure (skip (fun _ _ _ q2 => absurd (congrArg nw (x.Q.inv.inj.name i j (i3.trans (by rw [hct] at q2; cases q2; rfl)))) q) (entC_oth hf wf hct fun e => q ?_))))
      · have q : i = j := nw_inj (by omega) (by omega) q
        subst q
        refine wp_ev v1 (wp_ev i6 (wp_ev v1 (wp_ev i4 (wp_ev v1 (wp_ev i5 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun ar => ?_))))))
        have ar : nw (NM.piCount cvc.type) = nw np + nw nf := Classical.byContradiction ar
        have har2 : NM.piCount cvc.type = np + nf := by
          rw [nwA] at ar
          have := congrArg BitVec.toNat ar
          rw [nw_toNat i6', show (nw (np + nf)).toNat = np + nf by unfold nw; rw [BitVec.toNat_ofNat]; omega] at this; exact this
        have hE := entC_some hf wf hct har2
        have har3 := har1 fun _ _ _ q2 => by rw [hct] at q2; cases q2; exact har2.symm
        rw [i3, hE] at hF
        have hF : Fl (k + 1) = Fl k ++ [(cvc, np, nf)] := hF
        have hn1 : npO caps.nparams (Fl (k + 1)) = if (Fl k).length = 0 then np else npO caps.nparams (Fl k) := by rw [hF, npO_app]
        have hl1 : (Fl (k + 1)).length = (Fl k).length + 1 := by rw [hF]; simp
        rw [hn1, hl1, ← e1]
        refine wp_seqS (wp_ite (fun q => ?_) fun q => ?_)
        · have q : (Fl k).length = 0 := nw_inj (by omega) (by decide) q
          rw [ite_eq_left q]
          exact wp_ev v1 (wp_ev i4 (wp_pure (wp_pure ⟨⟨m1, f1⟩, rfl, i4', har3⟩)))
        · have q : ¬ (Fl k).length = 0 := fun e => q (by show nw (Fl k).length = 0; rw [e]; rfl)
          rw [ite_eq_right q]
          exact wp_pure (wp_pure ⟨⟨m1, f1⟩, rfl, hnp, har3⟩)
      · show nw i = nw j
        rw [x.Q.inv.inj.name i j (i3.trans e)]
    · obtain ⟨m3, rfl, h3⟩ := h
      exact wp_pure ⟨hk, m3, by show [_, _, nw k + 1, _, _, _] = _; rw [e1], h3⟩
  rintro vs s2 ⟨-, ⟨m1, f1⟩, rfl, hnp, har⟩
  have hL := hlen caps.ctors.length
  have hC := container_some (ctx := ctx) (hf.1 _ _ hI)
  rw [show caps.ctors.filterMap (entC ctx.find? (x.Q.fs.atoms.name j)) = Fl caps.ctors.length by rw [hFl, List.take_length]] at hC
  obtain ⟨y, xy⟩ : ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top := ⟨x.still m1 f1, fun k => x.le_still m1 f1, rfl⟩
  obtain ⟨e1, z, z1, z2⟩ := y.rcel (a := 68719478576) (nw (npO caps.nparams (Fl caps.ctors.length))) (by decide) (by decide)
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2⟩ := z.rcel (a := 68719478584) (nw (Fl caps.ctors.length).length) (by decide) (by decide)
  refine wp_upd e2 (wp_pure ⟨u, fun k => ((xy.1 k).trans (z1 k) (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _), u2.trans (z2.trans xy.2), .inr ⟨rfl, _, _, hC, hnp, by rw [List.length_map]; omega, ?_, ?_, ⟨cv, caps, hI⟩, fun cv' caps' h n hn => ?_⟩⟩)
  · show upd1 (upd1 s2.mem 68719478576 (nw (npO caps.nparams (Fl caps.ctors.length)))) 68719478584 (nw ((Fl caps.ctors.length).map fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)).length) 68719478576 = _
    rw [upd1_ne _ _ (by decide)]; exact upd1_self s2.mem 68719478576 (nw (npO caps.nparams (Fl caps.ctors.length)))
  · rw [List.length_map]; exact upd1_self (upd1 s2.mem 68719478576 (nw (npO caps.nparams (Fl caps.ctors.length)))) 68719478584 (nw (Fl caps.ctors.length).length)
  · rw [hI] at h; cases h
    obtain ⟨i, h1, h2⟩ := List.getElem_of_mem hn
    rw [hAr] at har
    exact har i h1 n (by rw [List.getElem?_eq_getElem h1, h2])
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.container
