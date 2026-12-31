import ConPanqueque.NM.L2.RecRows
import ConPanqueque.NM.L2.Guard
import ConPanqueque.NM.S.Ctx

/-!
# NM/L2/Ctx: `nm_ctx` (`14_cv.pk`) on ids

* `ctxWalk2`, `ctxEnd2`, `ctx2`: the walk below two λ-telescopes and what is asked at its end.
* **`sim_ctx`**: they simulate L1's `ctxS`, for every node walk, reduction, conversion and check
  that simulate, at closed terms.
* `Ctx2`: one accepted run of `nm_ctx` over the tower; **`QP2.ctx`**: it establishes `CtxRows`.
-/

namespace NM.L2
open ConLeche ConLeche.Model SetTheory

/-- The walk of `nm_ctx`: a domain is typed under the first frame, its type reduced to a sort, and
both bodies are opened with one variable at the COUNTER. -/
def ctxWalk2 (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K (T2 × Pend2)) (wh2 : Nat → K Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → K (List Nat × (Nat × Nat) × (Nat × Nat))
  | 0, _, a, b, fa, fb => pure ([], (a, fa), (b, fb))
  | n + 1, i, a, b, fa, fb =>
    K.read (fun s => (nodeRow s a, nodeRow s b)) >>= fun q =>
      match q.1, q.2 with
      | some (.lam dn a'), some (.lam dn' b') =>
        if dn' = dn then
          (dropN2 inf2 dn fa >>= ensureSortT2 wh2) >>= fun u =>
            K.lift (eval ops false k dn fa) >>= fun d =>
              K.lift (fresh2 i d) >>= fun x =>
                K.lift (frMake fa a' [x]) >>= fun fa' =>
                  K.lift (frMake fb b' [x]) >>= fun fb' =>
                    ctxWalk2 ops k inf2 wh2 n (i + 1) a' b' fa' fb' >>= fun r =>
                      pure (u :: r.1, r.2)
        else K.fail .internal
      | _, _ => K.fail .internal

/-- What `nm_ctx` asks at the end of the walk. -/
def ctxEnd2 (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K (T2 × Pend2)) (wh2 : Nat → K Nat)
    (cv2 : Nat → Nat → K Bool) (chk2 : T2 → Nat → K Bool) (mode a fa b fb : Nat) : K Bool :=
  dropN2 inf2 a fa >>= fun Ta =>
    if mode = 0 then pure true
    else
      dropN2 inf2 b fb >>= fun Tb =>
        if mode = 1 then
          K.lift (eval ops false k a fa) >>= fun va =>
            K.lift (eval ops false k b fb) >>= fun vb => cv2 va vb
        else
          ensureSortT2 wh2 Tb >>= fun _ =>
            K.lift (eval ops false k b fb) >>= fun vb => chk2 Ta vb

/-- **`nm_ctx`** after its boundary. -/
def ctx2 (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K (T2 × Pend2)) (wh2 : Nat → K Nat)
    (cv2 : Nat → Nat → K Bool) (chk2 : T2 → Nat → K Bool) (n a b mode : Nat) : K (List Nat × Bool) :=
  K.lift rootF0 >>= fun f0 =>
    ctxWalk2 ops k inf2 wh2 n 0 a b f0 f0 >>= fun r =>
      ctxEnd2 ops k inf2 wh2 cv2 chk2 mode r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 >>= fun q =>
        pure (r.1, q)

/-- A list of level ids denotes a list of levels. -/
def LvsR (s : State) (ls : List Nat) (us : List Level) : Prop :=
  (∀ l ∈ ls, l < s.atoms.nl) ∧ ls.map s.atoms.lvl = us

theorem LvsR.mono {s s' : State} {ls : List Nat} {us : List Level} (hle : s.Le s')
    (h : LvsR s ls us) : LvsR s' ls us :=
  ⟨fun l hl => Nat.lt_of_lt_of_le (h.1 l hl) hle.atoms.nl, by
    rw [List.map_congr_left fun l hl => hle.atoms.lvl l (h.1 l hl)]; exact h.2⟩

/-- A λ node: its row, its domain and its body. -/
theorem NR.lamRow {s : State} (hI : Inv s) {a dn bn : Nat} {A : Expr} (h : NR s a A)
    (hr : nodeRow s a = some (.lam dn bn)) :
    ∃ ty b, A = .lam ty b ∧ NR s dn ty ∧ NR s bn b := by
  obtain ⟨en, hen⟩ := get_of_lt h.1
  have hrow : en.row = .lam dn bn := by
    have : nodeRow s a = some en.row := by simp [nodeRow, hen]
    rw [this] at hr; exact Option.some.inj hr
  have hkids := hI.wf.nodes.kids a en hen
  have habs := absN_eq (a := s.atoms) hkids hen
  rw [h.2, hrow] at habs
  rw [hrow] at hkids
  exact ⟨_, _, habs, ⟨Nat.lt_trans (hkids dn (by simp [NRec.kids])) h.1, rfl⟩,
    ⟨Nat.lt_trans (hkids bn (by simp [NRec.kids])) h.1, rfl⟩⟩

section
variable {env : Env} {tr : Nat → Option Snap} {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj)
  {k : Nat} {inf2 : Nat → Nat → K (T2 × Pend2)} {infS : Expr → Frame → NM.M St (TVal × Pend)}
  (hinf : InfNSim env tr inf2 infS) {O : OracleS St} {m : Nat} {wh2 : Nat → K Nat}
  (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
include hops hk hinf hwh

/-- One node of the walk under its frame. -/
def WR (s : State) (i a fa : Nat) (A : Expr) (F : Frame) : Prop :=
  NR s a A ∧ FR s fa F ∧ Covers A F.slots ∧ vds F.slots ≤ i

theorem sim_ctxWalk : ∀ (n i a b fa fb : Nat) (A B : Expr) (Fa Fb : Frame),
    Sim env tr (fun s => WR s i a fa A Fa ∧ WR s i b fb B Fb) (ctxWalk2 ops k inf2 wh2 n i a b fa fb)
      (ctxWalkS infS (whnfS (Policy.trace tr) O env m) n i A B Fa Fb) fun s r R =>
        LvsR s r.1 R.1 ∧ WR s (i + n) r.2.1.1 r.2.1.2 R.2.1.1 R.2.1.2 ∧
          WR s (i + n) r.2.2.1 r.2.2.2 R.2.2.1 R.2.2.2
  | 0, i, a, b, fa, fb, A, B, Fa, Fb => by
    unfold ctxWalk2 ctxWalkS
    exact Sim.pure fun s _ h => ⟨⟨fun _ h => (nomatch h), rfl⟩, h.1, h.2⟩
  | n + 1, i, a, b, fa, fb, A, B, Fa, Fb => by
    unfold ctxWalk2
    refine Sim.readL fun s0 hI0 ⟨⟨hna, hfa, hca, hva⟩, ⟨hnb, hfb, hcb, hvb⟩⟩ => ?_
    split
    · rename_i dn a' dn' b' h1 h2
      split
      · rename_i e
        subst e
        obtain ⟨ty, A', rfl, hd, ha'⟩ := NR.lamRow hI0 hna h1
        obtain ⟨ty', B', rfl, hd', hb'⟩ := NR.lamRow hI0 hnb h2
        obtain rfl : ty' = ty := by rw [← hd'.2, hd.2]
        have hF : ty'.hasFvar = false := by rw [← hd.2]; exact absN_noFvar hI0.wf.nodes _
        have hcd : Covers ty' Fa.slots := hca.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
        obtain ⟨dom, hdom⟩ := eval_total (fr := Fa) hcd hF
        have hdv : dom.vd ≤ i := Nat.le_trans (eval_vd hdom) hva
        have hca' : Covers A' (fresh i dom :: Fa.slots) :=
          Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hca rfl
        have hcb' : Covers B' (fresh i dom :: Fb.slots) :=
          Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcb rfl
        have bnd : ∀ {E : Expr} {F : Frame}, vds F.slots ≤ i →
            vds (trimFor E ⟨F.inst, fresh i dom :: F.slots⟩).slots ≤ i + 1 := fun h => by
          refine Nat.le_trans (vds_trimFor_le _ _) ?_
          show vds (fresh i dom :: _) ≤ i + 1
          rw [vds, fresh_vd]
          exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_succ_of_le h⟩
        unfold ctxWalkS
        rw [ite_eq_left rfl, hdom]
        dsimp only
        refine Sim.bindF (Sim.bind ((hinf.drop dn' fa ty' Fa dom hcd).pre (by
          rintro s - rfl; exact ⟨hd, hfa⟩)) fun T X =>
            (sim_ensureSortT hwh T X).pre fun s _ hp => hp.1) fun u U s1 hI1 hle1 hu => ?_
        refine Sim.bindLF (b := dom) (R := VR) ((sim_evalP hops hk hcd hdom).pre (by
          rintro s - rfl; exact ⟨hd.mono hI0.wf hle1, hfa.mono hI0.wf hle1⟩))
          fun d s2 hI2 hle2 hdd => ?_
        have hle02 := hle1.trans hle2
        refine Sim.bindLF (R := VR) ((sim_fresh2 (l := i) (D := dom)).pre (by
          rintro s - rfl; exact hdd)) fun x s3 hI3 hle3 hx => ?_
        rw [Nat.max_eq_left hdv] at hx
        have hle03 := hle02.trans hle3
        refine Sim.bindLF (b := trimFor A' ⟨Fa.inst, fresh i dom :: Fa.slots⟩) (R := FR)
          ((sim_frOpen (fr := Fa)).pre (by
            rintro s - rfl; exact ⟨ha'.mono hI0.wf hle03, hfa.mono hI0.wf hle03, hx⟩))
          fun fa' s4 hI4 hle4 hfa' => ?_
        have hle04 := hle03.trans hle4
        refine Sim.bindLF (b := trimFor B' ⟨Fb.inst, fresh i dom :: Fb.slots⟩) (R := FR)
          ((sim_frOpen (fr := Fb)).pre (by
            rintro s - rfl
            exact ⟨hb'.mono hI0.wf hle04, hfb.mono hI0.wf hle04, hx.mono hI3.wf hle4⟩))
          fun fb' s5 hI5 hle5 hfb' => ?_
        have hle05 := hle04.trans hle5
        refine Sim.bindF ((sim_ctxWalk n (i + 1) a' b' fa' fb' A' B' _ _).pre (by
          rintro s - rfl
          exact ⟨⟨ha'.mono hI0.wf hle05, hfa'.mono hI4.wf hle5, trimFor_covers hca', bnd hva⟩,
            ⟨hb'.mono hI0.wf hle05, hfb', trimFor_covers hcb', bnd hvb⟩⟩))
          fun r R s6 hI6 hle6 ⟨r1, r2, r3⟩ => ?_
        refine Sim.pure fun s _ hs => ?_
        subst hs
        have hu6 : LvR s u U := hu.mono (hle2.trans (hle3.trans (hle4.trans (hle5.trans hle6))))
        rw [show i + (n + 1) = i + 1 + n by omega]
        refine ⟨⟨fun l hl => ?_, ?_⟩, r2, r3⟩
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact hu6.1
          · exact r1.1 l hl
        · show s.atoms.lvl u :: r.1.map s.atoms.lvl = _
          rw [hu6.2, r1.2]
      · exact Sim.fail
    · exact Sim.fail

theorem sim_ctxEnd {cv2 : Nat → Nat → K Bool} {cvS : Val → Val → NM.M St Bool}
    (hcv : CvSim env tr cv2 cvS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    (mode i a fa b fb : Nat) (A B : Expr) (Fa Fb : Frame) :
    Sim env tr (fun s => WR s i a fa A Fa ∧ WR s i b fb B Fb)
      (ctxEnd2 ops k inf2 wh2 cv2 chk2 mode a fa b fb)
      (ctxEndS infS (whnfS (Policy.trace tr) O env m) cvS chkS mode A Fa B Fb)
      fun _ r r' => r' = r := by
  refine Sim.fix fun s0 hI0 ⟨⟨hna, hfa, hca, _⟩, ⟨hnb, hfb, hcb, _⟩⟩ => ?_
  have hFa : A.hasFvar = false := by rw [← hna.2]; exact absN_noFvar hI0.wf.nodes _
  have hFb : B.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI0.wf.nodes _
  obtain ⟨va, hva⟩ := eval_total hca hFa
  obtain ⟨vb, hvb⟩ := eval_total hcb hFb
  unfold ctxEnd2 ctxEndS
  rw [hva, hvb]
  dsimp only
  refine Sim.bindF ((hinf.drop a fa A Fa va hca).pre (by rintro s - rfl; exact ⟨hna, hfa⟩))
    fun Ta TA s1 hI1 hle1 hTa => ?_
  split
  · exact Sim.pure fun _ _ _ => rfl
  refine Sim.bindF ((hinf.drop b fb B Fb vb hcb).pre (by
    rintro s - rfl; exact ⟨hnb.mono hI0.wf hle1, hfb.mono hI0.wf hle1⟩))
    fun Tb TB s2 hI2 hle2 hTb => ?_
  have hle02 := hle1.trans hle2
  split
  · refine Sim.bindLF (b := va) (R := VR) ((sim_evalP hops hk hca hva).pre (by
      rintro s - rfl; exact ⟨hna.mono hI0.wf hle02, hfa.mono hI0.wf hle02⟩))
      fun x s3 hI3 hle3 hx => ?_
    have hle03 := hle02.trans hle3
    refine Sim.bindLF (b := vb) (R := VR) ((sim_evalP hops hk hcb hvb).pre (by
      rintro s - rfl; exact ⟨hnb.mono hI0.wf hle03, hfb.mono hI0.wf hle03⟩))
      fun y s4 hI4 hle4 hy => ?_
    exact (hcv x y va vb).pre (by rintro s - rfl; exact ⟨hx.mono hI3.wf hle4, hy⟩)
  · refine Sim.bindF ((sim_ensureSortT hwh Tb TB).pre (by rintro s - rfl; exact hTb))
      fun u U s3 hI3 hle3 _ => ?_
    have hle03 := hle02.trans hle3
    refine Sim.bindLF (b := vb) (R := VR) ((sim_evalP hops hk hcb hvb).pre (by
      rintro s - rfl; exact ⟨hnb.mono hI0.wf hle03, hfb.mono hI0.wf hle03⟩))
      fun y s4 hI4 hle4 hy => ?_
    exact (hchk Ta y va TA vb).pre (by
      rintro s - rfl; exact ⟨hTa.mono hI1.wf (hle2.trans (hle3.trans hle4)), hy⟩)

/-- **`nm_ctx` on ids is L1's `ctxS`**, at closed terms. -/
theorem sim_ctx {cv2 : Nat → Nat → K Bool} {cvS : Val → Val → NM.M St Bool}
    (hcv : CvSim env tr cv2 cvS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {A B : Expr} (hA : A.looseBVarsBounded 0 = true) (hB : B.looseBVarsBounded 0 = true)
    (n a b mode : Nat) :
    Sim env tr (fun s => NR s a A ∧ NR s b B) (ctx2 ops k inf2 wh2 cv2 chk2 n a b mode)
      (ctxS infS (whnfS (Policy.trace tr) O env m) cvS chkS n A B mode)
      fun s r R => LvsR s r.1 R.1 ∧ R.2 = r.2 := by
  refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
  unfold ctx2 ctxS
  refine Sim.bindLF (R := FR) (sim_rootF0.pre fun _ _ _ => trivial) fun f0 s1 hI1 hle1 hf0 => ?_
  refine Sim.bindF ((sim_ctxWalk hops hk hinf hwh n 0 a b f0 f0 A B _ _).pre (by
    rintro s - rfl
    exact ⟨⟨ha.mono hI0.wf hle1, hf0, Covers.of_closed hA _, Nat.zero_le _⟩,
      ⟨hb.mono hI0.wf hle1, hf0, Covers.of_closed hB _, Nat.zero_le _⟩⟩))
    fun r R s2 hI2 hle2 ⟨r1, r2, r3⟩ => ?_
  refine Sim.bindF ((sim_ctxEnd hops hk hinf hwh hcv hchk mode _ _ _ _ _ _ _ _ _).pre (by
    rintro s - rfl; exact ⟨r2, r3⟩)) fun q q' s3 hI3 hle3 hq => ?_
  exact Sim.pure fun s _ hs => by subst hs; exact ⟨r1.mono hle3, hq⟩
end

/-! ## A run over the tower -/

section Top
universe w
variable {V : Type w} [SetTheory V] {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps}
  {cmp : LvlCmp}

/-- **A judgement below two telescopes accepted by the flat machine**, with the ids of the sorts of
the domains. -/
def Ctx2 (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (env : Env)
    (s s' : State) (n : Nat) (A B : Expr) (mode : Nat) (ls : List Nat) (seg : List Snap) : Prop :=
  tyB env A = true ∧ tyB env B = true ∧
    ∃ (an bn k j f : Nat) (hh : List Hint), CtOK env s ∧ NR s an A ∧ NR s bn B ∧
      ctx2 ops k
        (infer2 ops lo (leaf2 ops lo)
          (orcOf ops io li (partsOf ops io li lo cmp k) k
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
          ((partsOf ops io li lo cmp k).arms
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k f)
        (whnf2 ops
          (steps ops io li
            ((partsOf ops io li lo cmp k).sub
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) f)
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j).conv
        (check2 ops lo (leaf2 ops lo)
          (orcOf ops io li (partsOf ops io li lo cmp k) k
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
          ((partsOf ops io li lo cmp k).arms
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k (f + 1))
        n an bn mode (recStart s) hh = .ok (ls, true) s' seg

/-- **An accepted judgement establishes its rows**, at the levels its ids denote. -/
theorem QP2.ctx (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {env : Env} {s s' : State} {n mode : Nat} {A B : Expr} {ls : List Nat}
    {seg : List Snap} (h : Ctx2 ops io li lo cmp env s s' n A B mode ls seg) :
    QP2 V env s s' [seg] fun m => CtxRows m.M n A B mode (ls.map s'.atoms.lvl) := by
  obtain ⟨gA, gB, an, bn, k, j, f, hh, hct, ha, hb, hrun⟩ := h
  refine QP2.qry (Qs := fun _ m (r : List Level × Bool) => (r.2 = true ∨ mode = 0) → CtxRows m.M n A B mode r.1)
    (cS := fun tr => engineCtxS (Policy.trace tr) env j f n A B mode)
    (R := fun s r R => LvsR s r.1 R.1 ∧ R.2 = r.2) hct (fun tr => ?_)
    (fun _ m hoff => engineCtxS_sound m hoff gA gB) hrun fun _ _ b _ e q => ?_
  · have hPP := partsOf_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hcmp
    have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hPP j
    have hSb := hPP.sub _ _ ho
    exact (sim_ctx (env := env) (tr := tr) hops hk (k := k)
      (knot2_tower (k := k) hops hk hio hli hlo hPP j f).1
      (knot_simF' hops hk hio hli hSb k f).2.2.red ho.conv
      (knot2_tower (k := k) hops hk hio hli hlo hPP j (f + 1)).2 (tyB_sound gA).1 (tyB_sound gB).1
      n an bn mode).pre fun x _ (hx : x = _) => by subst hx; exact ⟨ha, hb⟩
  · rw [e.1.2]; exact q (.inl e.2)
end Top

#print axioms NM.L2.sim_ctx
#print axioms NM.L2.QP2.ctx
end NM.L2
