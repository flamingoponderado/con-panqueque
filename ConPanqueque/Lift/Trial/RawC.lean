import ConPanqueque.Lift.Trial.RawB

/-!
# Trial: constructors, recursors and tables of the abstract block are stored

**`Kx.instCt`**, **`Kx.instRc`**, **`Kx.instTb`**.
-/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf NR)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}


theorem NRs_of {a : Atoms} {n : Array NM.L2.NEnt} : ∀ {l : List Nat} {ts : List Expr}, l.length = ts.length → (∀ (k : Nat) v (_ : l[k]? = some v), ∃ hk : k < ts.length, v < n.size ∧ NM.L2.absN a n v = ts[k]) → NM.L2.NRs a n l ts
  | [], [], _, _ => trivial
  | v :: l, t :: ts, h, q => by
    refine ⟨by obtain ⟨_, q1, q2⟩ := q 0 v rfl; exact ⟨q1, q2⟩, NRs_of (by simpa using h) fun k u hu => ?_⟩
    obtain ⟨hk, q1, q2⟩ := q (k + 1) u hu
    exact ⟨by simpa using hk, q1, q2⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem RulesR_of {a : Atoms} {n : Array NM.L2.NEnt} {rP : Nat} : ∀ {l : List NM.L2.RuleEnt} {rs : List RecRule}, l.length = rs.length → (∀ (k : Nat) re (_ : l[k]? = some re), ∃ hk : k < rs.length, a.name re.ctor = rs[k].ctor ∧ re.nfields = rs[k].nfields ∧ re.body < n.size ∧
      NM.L2.absN a n re.body = rs[k].rhs.lamBody (rP + rs[k].nfields) ∧ NM.L2.FireR a n re rs[k]) → NM.L2.RulesR a n rP l rs
  | [], [], _, _ => trivial
  | v :: l, t :: ts, h, q => by
    refine ⟨by obtain ⟨_, q1⟩ := q 0 v rfl; exact q1, RulesR_of (by simpa using h) fun k u hu => ?_⟩
    obtain ⟨hk, q1⟩ := q (k + 1) u hu
    exact ⟨by simpa using hk, q1⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-! ### Terms without free variables -/

theorem fv_inst1 {v : Expr} (hv : v.hasFvar = false) : ∀ (e : Expr) (d : Nat), e.hasFvar = false → (e.instantiate1 v d).hasFvar = false := by
  intro e
  induction e with
  | bvar i => intro d _; unfold Expr.instantiate1; split
              · exact hv
              · split <;> rfl
  | fvar i t => intro d h; exact nomatch h
  | sort u => intro d _; rfl
  | const n us => intro d _; rfl
  | lit l => intro d _; rfl
  | app f a h1 h2 =>
    intro d h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.hasFvar, Bool.or_eq_false_iff]; exact ⟨h1 d h.1, h2 d h.2⟩
  | lam t b h1 h2 =>
    intro d h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.hasFvar, Bool.or_eq_false_iff]; exact ⟨h1 d h.1, h2 _ h.2⟩
  | forallE t b h1 h2 =>
    intro d h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.hasFvar, Bool.or_eq_false_iff]; exact ⟨h1 d h.1, h2 _ h.2⟩
  | letE t v' b h1 h2 h3 =>
    intro d h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.hasFvar, Bool.or_eq_false_iff]; exact ⟨⟨h1 d h.1.1, h2 d h.1.2⟩, h3 _ h.2⟩
  | proj s i e h1 => intro d h; exact h1 d h

theorem fv_drop : ∀ (n : Nat) (e : Expr), e.hasFvar = false → (e.dropVars n).hasFvar = false
  | 0, _, h => h
  | n + 1, e, h => fv_drop n _ (fv_inst1 rfl e 0 h)

theorem fv_strip : ∀ (n : Nat) (e : Expr) {bs : List Expr} {b : Expr}, e.stripPis n = some (bs, b) → e.hasFvar = false → b.hasFvar = false
  | 0, _, _, _, h, hf => by simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hf
  | n + 1, .forallE t e, bs, b, h, hf => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', b'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    rw [← h2.2]; exact fv_strip n e h1 hf.2
  | n + 1, .bvar _, _, _, h, _ | n + 1, .fvar .., _, _, h, _ | n + 1, .sort _, _, _, h, _ | n + 1, .const .., _, _, h, _ | n + 1, .lit _, _, _, h, _ | n + 1, .app .., _, _, h, _ | n + 1, .lam .., _, _, h, _ | n + 1, .letE .., _, _, h, _ | n + 1, .proj .., _, _, h, _ => nomatch h

theorem fv_args : ∀ (e : Expr), e.hasFvar = false → ∀ x ∈ e.getAppArgs, x.hasFvar = false
  | .app f a, h, x, hx => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact fv_args f h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar .., _, _, hx | .sort _, _, _, hx | .const .., _, _, hx | .lit _, _, _, hx | .lam .., _, _, hx | .forallE .., _, _, hx | .letE .., _, _, hx | .proj .., _, _, hx => by simp [Expr.getAppArgs] at hx

/-- The pins of a nested rule are closed. -/
theorem fv_fire {P : BlockShape} {rc : RecShape} (h : rc.cvR.type.hasFvar = false) {us : List Level} {ps : List Expr} (e : recFire P rc = .nested us ps) : ∀ p ∈ ps, p.hasFvar = false := by
  unfold recFire at e
  split at e
  · exact nomatch e
  · split at e
    · rename_i bs dom b q
      split at e
      · simp only [RecRuleFire.nested.injEq] at e
        obtain ⟨-, rfl⟩ := e
        have := fv_strip _ _ q h
        simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this
        intro p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        exact fv_drop _ _ (fv_args dom this.1 a (List.mem_of_mem_take ha))
      · exact nomatch e
    · exact nomatch e

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

/-- The constructor `j` of the former `t` as it is stored. -/
def iC (B : BlE) (t j : Nat) : ConstantInfo := .ctorInfo (B.ctv j).1 B.np (B.ctv j).2 (B.tv t).name

theorem Kx.ctNum {x : Kx V G g0 s} (h : x.Phb pl B ns) {j : Nat} (hj : j < B.cts.length) (hnew : G.env.find? (B.ctv j).1.name = none) (hf : (B.ctv j).1.type.hasFvar = false) :
    ∃ tn xs, CtRd C x.Q.I s.mem j (numAt C s.mem (rwC j + 0)) tn (B.ctv j).2 xs ∧ ∀ ci : ConstantInfo, ci.toConstantVal = (B.ctv j).1 → NewC x.Q.fs x.Q.nn (numAt C s.mem (rwC j + 0)) tn xs ci := by
  have hT := h.tab
  have hnc := hT.ncl; have hpll := hT.pll
  obtain ⟨w, w1, w2, w0⟩ := (hT.ct j hj).nm
  obtain ⟨wt, t1, t2⟩ := (hT.ct j hj).ty
  obtain ⟨o, n, p1, p2, p3⟩ := (hT.ct j hj).lp
  obtain ⟨k, xs, rfl, rfl, k1, k2, k3, k4⟩ := p3.nums hT.pll
  have e1 := BlE.ctv_at hj
  have key : ∀ ci : ConstantInfo, ci.toConstantVal = (B.ctv j).1 → ∃ tn, x.Q.I.N tn = wt ∧ NewC x.Q.fs x.Q.nn (numAt C s.mem (rwC j + 0)) tn xs ci := fun ci hc => by
    refine x.newC w1 (by rw [show ci.name = ci.toConstantVal.name from rfl, hc, e1]; exact w2) w0 (by rw [show ci.name = ci.toConstantVal.name from rfl, hc]; exact hnew) (by rw [hc, e1]; exact t2) (by rw [hc]; exact hf) (by rw [hc, e1, k2]; rfl) k3 (by omega)
  obtain ⟨tn, tn1, hN⟩ := key (.axiomInfo (B.ctv j).1) rfl
  refine ⟨tn, xs, ⟨by omega, w1.trans (congrArg some (x.numA w1 w2).1), t1.trans (congrArg some tn1.symm), ?_, p2, ⟨k, p1, by omega, k4⟩, ?_⟩, fun ci hc => ?_⟩
  · rw [e1]; exact (hT.ct j hj).nf.1
  · rw [e1]; have := (hT.ct j hj).nf.2; show B.cts[j].nf < _; omega
  · obtain ⟨tn', a1, a2⟩ := key ci hc
    exact { hN with ty := by rw [hc]; exact hN.ty, lps := by rw [hc]; exact hN.lps }

/-- **The constructors of the block are stored.** -/
theorem Kx.instCt {x : Kx V G g0 s} (h : x.Phb pl B ns) (hnew : ∀ t j, t < B.tys.length → j ∈ gpu B.gm B.cts.length t → G.env.find? (B.ctv j).1.name = none ∧ (B.ctv j).1.type.hasFvar = false)
    {S0 : SPar} {D : List (Nat × ConstantInfo)} {s1 : St σ} (hQ : InsQ C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi D s1)
    (hD : ((D ++ ctL (fun j => numAt C s.mem (rwC j + 0)) (iC B) 0 ((List.range B.tys.length).map (gpu B.gm B.cts.length))).map (·.1)).Nodup) :
    wp (Nm.l_ind_inst_ctors C) (fun _ s2 => InsQ C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi (D ++ ctL (fun j => numAt C s.mem (rwC j + 0)) (iC B) 0 ((List.range B.tys.length).map (gpu B.gm B.cts.length))) s2) X s1 := by
  have hT := h.tab
  have hnt := hT.ntl; have hnc := hT.ncl; have hbd := h.bd; have hnp := hT.npl
  have dm := x.dm s.mem
  obtain ⟨tnC, h1⟩ := Classical.skolem.1 fun j => show ∃ tn : Nat, ∃ xs : List Nat, (∃ t, t < B.tys.length ∧ j ∈ gpu B.gm B.cts.length t) → CtRd C x.Q.I s.mem j (numAt C s.mem (rwC j + 0)) tn (B.ctv j).2 xs ∧ ∀ ci : ConstantInfo, ci.toConstantVal = (B.ctv j).1 → NewC x.Q.fs x.Q.nn (numAt C s.mem (rwC j + 0)) tn xs ci from by
    by_cases hj : ∃ t, t < B.tys.length ∧ j ∈ gpu B.gm B.cts.length t
    · obtain ⟨t, h1, h2⟩ := hj
      obtain ⟨tn, xs, a⟩ := x.ctNum h (gpu_mlt h2) (hnew t j h1 h2).1 (hnew t j h1 h2).2; exact ⟨tn, xs, fun _ => a⟩
    · exact ⟨0, [], fun q => absurd q hj⟩
  obtain ⟨xsC, h2⟩ := Classical.skolem.1 h1
  have gl : ((List.range B.tys.length).map (gpu B.gm B.cts.length)).length = B.tys.length := by rw [List.length_map, List.length_range]
  refine inst_ctors_wp G.hctx G.hA G.hE hQ x.insF (np := B.np) (nmT := fun t => numAt C s.mem (rwT t + 0)) (tnC := tnC) (nfC := fun j => (B.ctv j).2) (xsC := xsC) (by rw [gl]; omega) (by omega) ((dm _ (by decide)).trans (by rw [gl, hT.nt])) ((dm _ (by decide)).trans (congrArg some hT.np)) (fun t g hg => ?_) hD
  have ht : t < B.tys.length := by have := (List.getElem?_eq_some_iff.1 hg).1; rwa [gl] at this
  rw [List.getElem?_map, List.getElem?_range ht] at hg
  obtain rfl : gpu B.gm B.cts.length t = g := Option.some.inj hg
  have gl := gpu_len (f := B.gm) (n := B.cts.length) (m := t)
  have go := gpo_ltG (f := B.gm) (n := B.cts.length) ht
  have gt : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  obtain ⟨w, w1, w2, -⟩ := (hT.ty t ht).nm
  obtain ⟨n1, n2, n3⟩ := x.numA w1 w2
  refine ⟨n2, w1.trans (congrArg some n1), h.ln t ht, pl + gpo B.gm B.cts.length t, h.of t ht, by omega, fun k j hk => ?_⟩
  obtain ⟨hk', hj⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨c1, c2⟩ := h2 j ⟨t, ht, hj ▸ List.getElem_mem hk'⟩
  refine ⟨?_, c1, c2 _ rfl, (B.ctv j).1, ?_⟩
  · rw [show (292326211584 + nw (pl + gpo B.gm B.cts.length t) <<< (2 : Nat) + nw k <<< (2 : Nat) : W) = plP (pl + gpo B.gm B.cts.length t + k) from pl_add (by omega), h.pg t ht k hk', hj]
  · show iC B t j = _
    unfold iC; rw [show x.Q.fs.atoms.name (numAt C s.mem (rwT t + 0)) = (B.tv t).name from n3.trans (by rw [B.tv_at ht]; rfl)]

/-- The recursor `r` as it is stored. -/
def iR (B : BlE) (P : BlockShape) (r : Nat) : ConstantInfo :=
  .recInfo ⟨(B.rcD r).nm, (B.rcD r).lps, (B.rcD r).ty⟩ (B.rcD r).mi (B.rcD r).rp (B.rcD r).k ((B.rcD r).rules.map ({ · with fire := recFire P (B.rsh (B.rcD r)) }))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **A recursor of the block is stored.** -/
theorem Kx.instRc {x : Kx V G g0 s} (h : x.Phb pl B ns) {P : BlockShape} {ir : Bool} (hP : x.PrS B ns cv P ir) {r : Nat} (hr : r < B.rcs.length) (hnew : G.env.find? (B.rcD r).nm = none) (hf : (B.rcD r).ty.hasFvar = false)
    (hfr : ∀ ru ∈ (B.rcD r).rules, ru.rhs.hasFvar = false)
    {S0 : SPar} {D : List (Nat × ConstantInfo)} {s1 : St σ} (hQ : InsQ C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi D s1) (hD : numAt C s.mem (rwR r + 0) ∉ D.map (·.1)) :
    wp (Nm.l_ind_inst_rec C (nw r)) (fun _ s2 => InsQ C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi (D ++ [(numAt C s.mem (rwR r + 0), iR B P r)]) s2) X s1 := by
  have hT := h.tab
  have hnr := hT.nrl; have hpll := hT.pll
  have eD := BlE.rcD_eq hr
  have hR := hT.rc r hr
  rw [← eD] at hR
  obtain ⟨w, w1, w2, w0⟩ := hR.nm
  obtain ⟨wt, t1, t2⟩ := hR.ty
  obtain ⟨o, n, p1, p2, p3⟩ := hR.lp
  obtain ⟨k, xs, rfl, rfl, k1, k2, k3, k4⟩ := p3.nums hT.pll
  obtain ⟨r0, r1, r2, r3, r4⟩ := hR.ru
  obtain ⟨wk, wk1, rfl⟩ := hR.k
  obtain ⟨hb, hfi⟩ := hP.rc r hr
  rw [← eD] at hb hfi
  obtain ⟨tn, tn1, hN⟩ := x.newC (ci := iR B P r) (xs := xs) w1 w2 w0 hnew t2 hf k2 k3 (by omega)
  obtain ⟨bs, bl, hbs⟩ := hb.nums (fun t ht => by
    obtain ⟨ru, hru, rfl⟩ := List.mem_map.1 ht
    exact Expr.hasFvar_lamBody _ (hfr ru hru))
  rw [List.length_map] at bl
  have npb := hR.np.2; have mob := hR.mo.2; have mib := hR.mi.2; have nib := hR.ni.2
  have cell : ∀ {o : W}, o.toNat < 64 → o.toNat % 8 = 0 → ld64 C s.mem (prR r + o) = some (s.mem (prR r + o)) := fun {o} h1 h2 => by
    have a := prR_at (r := r) (by omega) h1
    exact ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hfp : ∀ us ps, recFire P (B.rsh (B.rcD r)) = .nested us ps → ∀ p ∈ ps, p.hasFvar = false := fun us ps e => fv_fire (rc := B.rsh (B.rcD r)) hf e
  have hiR : iR B P r = .recInfo ⟨(B.rcD r).nm, (B.rcD r).lps, (B.rcD r).ty⟩ (B.rcD r).mi (B.rcD r).rp (B.rcD r).k ((B.rcD r).rules.map ({ · with fire := recFire P (B.rsh (B.rcD r)) })) := rfl
  generalize hfe : recFire P (B.rsh (B.rcD r)) = fe at hfi hfp hiR
  -- how the rules fire
  have hF : ∃ (f : Nat) (ps : List Nat), f ≤ 1 ∧ s.mem (prR r + 8) = nw f ∧ (f = 1 → s.mem (prR r + 24) = nw ps.length ∧ ps.length ≤ 2 ^ 30 ∧ (lo32 (s.mem (prR r + 32))).toNat < x.Q.fs.atoms.nls ∧
      ∀ (j : Nat) pn, ps[j]? = some pn → pn < x.Q.nn ∧ (s.mem (prR r + 16) + nw j <<< (2 : Nat)).toNat % 4 = 0 ∧ 171798691840 ≤ (s.mem (prR r + 16) + nw j <<< (2 : Nat)).toNat ∧ ld32 C s.mem (s.mem (prR r + 16) + nw j <<< (2 : Nat)) = some (x.Q.I.N pn)) ∧
      ∀ c n b (rl : RecRule), rl.fire = fe → NM.L2.FireR x.Q.fs.atoms x.Q.fs.nodes ⟨c, n, b, f, (lo32 (s.mem (prR r + 32))).toNat, ps⟩ rl := by
    rcases hfi with ⟨f1, rfl⟩ | ⟨f1, us, ts, rfl, f2, f3, f4, j, f5, f6, f7⟩
    · exact ⟨0, [], by omega, f1, fun q => absurd q (by decide), fun c n b rl e => by unfold NM.L2.FireR; rw [e]⟩
    · obtain ⟨ps, p1, p2⟩ := f2.nums (hfp us ts rfl)
      have e32 : (lo32 (s.mem (prR r + 32))).toNat = j := by
        have := x.Q.inv.pre.rep.1.n26
        rw [f5, Nd.lo32_of (by rw [nw_toNat (by omega)]; omega), nw_toNat (by omega)]
      refine ⟨1, ps, by omega, f1, fun _ => ⟨by rw [p1]; exact f3, ?_, by rw [e32]; exact f6, fun k pn hk => ?_⟩, fun c n b rl e => ?_⟩
      · obtain ⟨ws, a1, a2, -⟩ := f2
        by_cases c : ts.length = 0
        · omega
        · obtain ⟨⟨-, a3, a4⟩, -⟩ := a1 0 (by omega)
          have := x.th; omega
      · obtain ⟨hk', q1, q2, q3, q4, q5⟩ := p2 k pn hk
        exact ⟨q1, q3, q4, q5⟩
      · unfold NM.L2.FireR; rw [e]
        refine ⟨rfl, ⟨by show (lo32 _).toNat < _; rw [e32]; exact f6, by show x.Q.fs.atoms.lvls (lo32 _).toNat = _; rw [e32]; exact f7⟩, NRs_of p1 fun k v hk => ?_⟩
        obtain ⟨hk', q1, q2, -⟩ := p2 k v hk
        exact ⟨hk', q2⟩
  obtain ⟨f, ps, g1, g2, g3, g4⟩ := hF
  -- the rules' entries
  obtain ⟨ru, hru⟩ : ∃ ru : List NM.L2.RuleEnt, ru = (List.range (B.rcD r).rules.length).map fun k => ⟨numAt C s.mem (rwU (r0 + k) + 0), ((B.rcD r).rules.getD k default).nfields, bs.getD k 0, f, (lo32 (s.mem (prR r + 32))).toNat, ps⟩ := ⟨_, rfl⟩
  have hrl : ru.length = (B.rcD r).rules.length := by simp [hru]
  have hrg : ∀ {k re}, ru[k]? = some re → ∃ hk : k < (B.rcD r).rules.length, re = ⟨numAt C s.mem (rwU (r0 + k) + 0), (B.rcD r).rules[k].nfields, bs[k]'(by omega), f, (lo32 (s.mem (prR r + 32))).toNat, ps⟩ := fun {k re} h => by
    have hk : k < (B.rcD r).rules.length := by have := (List.getElem?_eq_some_iff.1 h).1; omega
    refine ⟨hk, ?_⟩
    rw [hru, List.getElem?_map, List.getElem?_range hk] at h
    refine (Option.some.inj h).symm.trans ?_
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  clear hru
  have a0 : (prR r).toNat = 293936824320 + 64 * r := by
    have := prR_at (r := r) (o := 0) (by omega) (by decide)
    rw [show prR r + 0 = prR r from BitVec.add_zero _] at this; exact this
  have z0 : ld64 C s.mem (prR r) = some (s.mem (prR r)) := ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hbl : ∀ {k n}, bs[k]? = some n → _ := fun {k n} h => hbs k n h
  rw [hiR]
  refine inst_rec_wp G.hctx G.hA G.hE hQ x.insF (x := r) (tn := tn) (xs := xs) (ru := ru) (f := f) (ps := ps) (lv := s.mem (prR r + 32)) (np := (B.rcD r).np) (nmo := (B.rcD r).nmo) (nmi := (B.rcD r).nmi) (ni := (B.rcD r).ni) (k := (B.rcD r).k)
    ⟨by omega, w1.trans (congrArg some (x.numA w1 w2).1), t1.trans (congrArg some tn1.symm), hR.np.1, hR.mo.1, hR.mi.1, hR.ni.1, p2, by rw [hrl]; exact r2, wk1, ⟨k, p1, by omega, k4⟩, by omega, by omega, g1,
      (cell (by decide) (by decide)).trans (congrArg some g2), cell (by decide) (by decide), fun e => ?_, ⟨r0, s.mem (prR r), r1, by omega, z0, fun j re hj => ?_⟩⟩ (hiR ▸ hN) hD ?_
  · obtain ⟨q1, q2, q3, q4⟩ := g3 e
    exact ⟨(cell (by decide) (by decide)).trans (congrArg some q1), q2, q3, s.mem (prR r + 16), cell (by decide) (by decide), q4⟩
  · obtain ⟨hk, rfl⟩ := hrg hj
    obtain ⟨wc, c1, c2, -⟩ := (r4 j hk).nm
    obtain ⟨n1, n2, n3⟩ := x.numA c1 c2
    obtain ⟨m1, m2⟩ := (r4 j hk).nf
    obtain ⟨-, b1, -, b2, b3, b4⟩ := hbs j _ (List.getElem?_eq_getElem (by omega))
    refine ⟨?_, m1, n2, Nat.lt_trans m2 (by decide), b1, b2, b3, b4, rfl, rfl, fun _ => rfl⟩
    rw [show (292074553344 + nw (r0 + j) <<< (4 : Nat) : W) = rwU (r0 + j) + 0 from (BitVec.add_zero _).symm]
    exact c1.trans (congrArg some n1)
  · refine RulesR_of (by rw [hrl, List.length_map]) fun j re hj => ?_
    obtain ⟨hk, rfl⟩ := hrg hj
    obtain ⟨wc, c1, c2, -⟩ := (r4 j hk).nm
    obtain ⟨n1, n2, n3⟩ := x.numA c1 c2
    obtain ⟨hk2, -, b1, -⟩ := hbs j _ (List.getElem?_eq_getElem (by omega))
    refine ⟨by rw [List.length_map]; exact hk, ?_⟩
    simp only [List.getElem_map]
    refine ⟨n3, trivial, b1.1, ?_, g4 _ _ _ _ rfl⟩
    have := b1.2
    simp only [List.getElem_map] at this
    exact this

/-- The projection table of the former `i`. -/
def tbO (B : BlE) (ns : List Nat) (cv : List Expr) (P : BlockShape) (i : Nat) : Option ProjTable :=
  if (P.flagsAt i).hasProjections = true then
    match (B.mbr ns i (cvZ cv i)).structCtor? with
    | some c => (structProjBodies (B.tv i).name P.nP c.2 c.1.type).map fun bodies => ⟨(B.tv i).name, P.lps, P.nP, c.1.name, c.2, bodies⟩
    | none => none
  else none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **A former of the block gets its table.** -/
theorem Kx.instTb {x : Kx V G g0 s} (h : x.Phb pl B ns) {P : BlockShape} {ir : Bool} (hP : x.PrS B ns cv P ir) (hnp : P.nP = B.np) (hlp : P.lps = B.lps) {i : Nat} (hi : i < B.tys.length) (hnew : G.env.find? (B.tv i).name = none)
    (hfb : ∀ t, tbO B ns cv P i = some t → ∀ b ∈ t.bodies.toList, b.hasFvar = false) {S0 : SPar} {D : List (Nat × ConstantInfo)} (hD : (numAt C s.mem (rwT i + 0), iT B P ir i) ∈ D) :
    ∃ p, ld64 C s.mem (294003933184 + nw i <<< (4 : Nat)) = some p ∧ ((p = 0 ∧ tbO B ns cv P i = none) ∨ (p ≠ 0 ∧ ∃ t, tbO B ns cv P i = some t ∧ ∀ (T : Nat → Option ProjTable) (s1 : St σ), InsU C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi D T s1 → T (numAt C s.mem (rwT i + 0)) = none →
      wp (Nm.l_ind_inst_table C (nw i) p) (fun _ s2 => InsU C S0 x.Q.I x.Q.nn x.Q.fs s.mem s.ffi D (updN T (numAt C s.mem (rwT i + 0)) (some t)) s2) X s1)) := by
  have hT := h.tab
  have hnt := hT.ntl; have hnc := hT.ncl; have hbd := h.bd; have npl := hT.npl
  have a0 := prT_0 (i := i) (by omega)
  have z0 : ld64 C s.mem (prT i) = some (s.mem (prT i)) := ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  refine ⟨s.mem (prT i), z0, ?_⟩
  have eT := h.eT _ (List.getElem_mem hi)
  have e1 : B.tv i = B.tys[i].cv := B.tv_at hi
  rcases (hP.mb i hi).2 with ⟨p0, q⟩ | ⟨p0, q1, q2, j, hj, hi', bs, q3, q4, q5, q6⟩
  · refine .inl ⟨p0, ?_⟩
    unfold tbO
    rcases q with q | q
    · rw [q]; rfl
    · rw [q]; split <;> rfl
  · have ej := BlE.ctv_at hj
    have eg : (B.mbr ns i (cvZ cv i)).ctors = [B.ctv j] := by
      show (B.grp i).map B.ctv = _
      rw [BlE.grp_eq hi, q3]; rfl
    have es : (B.mbr ns i (cvZ cv i)).structCtor? = some (B.ctv j) := by
      unfold MemberShape.structCtor?; rw [eg, show (B.mbr ns i (cvZ cv i)).nIdx = 0 from q2]; rfl
    have et : tbO B ns cv P i = some ⟨(B.tv i).name, P.lps, P.nP, (B.ctv j).1.name, (B.ctv j).2, bs.toArray⟩ := by
      unfold tbO; rw [ite_eq_left q1, es]
      show (structProjBodies (B.tv i).name P.nP (B.ctv j).2 (B.ctv j).1.type).map _ = _
      rw [hnp, e1, ej]
      rw [show structProjBodies B.tys[i].cv.name B.np B.cts[j].cv.2 B.cts[j].cv.1.type = some bs.toArray from q4]; rfl
    refine .inr ⟨p0, _, et, fun T s1 hU hTc => ?_⟩
    obtain ⟨l, l1, l2⟩ := q6.nums fun b hb => hfb _ et b (by simpa using hb)
    obtain ⟨w, w1, w2, w0⟩ := (hT.ty i hi).nm
    obtain ⟨n1, n2, n3⟩ := x.numA w1 w2
    obtain ⟨c1, c2, c3⟩ := hT.ctN hj
    have go := gpo_ltG (f := B.gm) (n := B.cts.length) hi
    have gt : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
    have gl : (gpu B.gm B.cts.length i).length = 1 := by rw [q3]; rfl
    have nf := (hT.ct j hj).nf
    have hpg := h.pg i hi 0 (by omega)
    have llen : l.length = B.cts[j].nf := l1.trans q5
    refine inst_table_wp G.hctx G.hA G.hE hU x.Q.inv.sz (np := B.np) (cc := numAt C s.mem (rwC j + 0)) (bs := l)
      ⟨by omega, n2, c2, by omega, by have := nf.2; omega, w1.trans (congrArg some n1), (x.dm s.mem _ (by decide)).trans (congrArg some hT.np), ⟨pl + gpo B.gm B.cts.length i, j, by omega, by omega, h.of i hi, ?_, nf.1.trans (by rw [llen]), c1⟩, fun k bn hk => ?_⟩
      hD hTc ?_ c3 hnp.symm (llen.trans (by rw [ej]; rfl)) ?_ (by simpa using l1) (fun k bn hk => ?_)
    · refine hpg.trans ?_
      simp only [q3]; rfl
    · obtain ⟨_, b1, -, b2, b3, b4⟩ := l2 k bn hk
      exact ⟨b1, b2, b3, b4⟩
    · rw [x.Q.inv.ct.kind, n3, show B.tys[i].nm = (B.tv i).name from by rw [e1]; rfl, hnew]; rfl
    · rw [e1, hlp]; exact eT
    · obtain ⟨hk', -, b1, -⟩ := l2 k bn hk
      rw [b1.2]; simp [hk']
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.instCt
#print axioms ConPanqueque.Lift.Front.Kx.instRc
#print axioms ConPanqueque.Lift.Front.Kx.instTb
