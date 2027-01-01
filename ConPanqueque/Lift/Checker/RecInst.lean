import ConPanqueque.Lift.Checker.RecStep
import ConPanqueque.NM.L2.InstallG

/-!
# a stored constant extends the environment

**`FInv.install`**: after `fe_inst` and the store of the rank, the driver's invariant holds at the environment with the new constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM (typeLeaf headLeaf headLeafH piCount TLeaf hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK CtOK' kindOf Bnd NR RowOf PlainC typeLeaf2 TLR Carry EnvLe sortOf hintReg)

variable {σ : Type}

/-- The constant at the end of a type that resolves is stored. -/
theorem fn_res {env : Env} : ∀ {e : Expr}, e.constsResolve env = true → e.getAppFn.constsResolve env = true
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppFn]; exact fn_res h.1
  | .bvar _, h | .sort _, h | .const .., h | .lam .., h | .forallE .., h | .letE .., h | .lit _, h | .proj .., h | .fvar .., h => h

theorem leaf_res {env : Env} {e : Expr} (h : e.constsResolve env = true) {c : Name} {us : List Level} {n : Nat} (hl : typeLeaf e = .const c us n) : (env.find? c).isSome = true := by
  have hR := Expr.constsResolve_piResult h
  have key : ∀ R : Expr, R.constsResolve env = true → headLeaf e (piCount e) R = .const c us n → (env.find? c).isSome = true := fun R hR hl => by
    have hF := fn_res hR
    unfold headLeaf headLeafH at hl
    cases z : R.getAppFn with
    | const c' us' =>
      rw [z] at hl hF
      simp only [TLeaf.const.injEq] at hl
      obtain ⟨rfl, -, -⟩ := hl
      simpa only [Expr.constsResolve] using hF
    | bvar i =>
      rw [z] at hl; dsimp only at hl
      split at hl
      · split at hl <;> exact nomatch hl
      · exact nomatch hl
    | _ => rw [z] at hl; exact nomatch hl
  unfold typeLeaf at hl
  split at hl
  · exact nomatch hl
  · exact key _ hR hl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- **Storing a constant**, of any kind: `E` is its row's entry, `cfg'` the literals' configuration afterwards ; the flags may have changed, and are exact. -/
theorem FInv.installL (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hφ : SameF s.ffi s'.ffi) {c i pl k n tn : Nat} {fl vw kw r : W} {xs : List Nat}
    {m1 : W → W} {a' : Atoms} {ci : ConstantInfo} {E : NM.L2.CEnt} {cfg' : LitCfg} (hcn : c < 2 ^ 27) (c00 : c ≠ 0)
    (hq : InstQ C S fs I s.mem c kw fl vw tn xs i pl k n a' m1)
    (hm : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s'.mem q = m1 q)
    (hcl : ld8 C s'.mem (rowA i + 2) = some 0) (hrw : CtW C (S.add pl (xs.map fs.atoms.name) s'.mem) s'.mem I nn a' pl r (nw i) E)
    (hE2 : E.arity = k) (hE3 : E.ty = tn) (hcname : fs.atoms.name c = ci.name) (hfr : env.find? ci.name = none) (hwf : EnvWF (env.consC ci)) (hty : NR fs tn ci.toConstantVal.type)
    (hlps : ci.toConstantVal.levelParams = xs.map fs.atoms.name) (rowOf : NM.L2.RowG fs.atoms fs.nodes ci E)
    (hE6 : E.kind = 6 → ∃ r0, ld64 C s.mem 68719476824 = some (nw r0) ∧ r0 ≤ 2 ^ 25 ∧ r.toNat + E.rules.length ≤ r0)
    (hcfg1 : NM.L2.CfgIs (env.consC ci) cfg' fs.atoms) (hcfg2 : CfgTab C s'.mem s'.ffi a' cfg' (updN fs.ct c E))
    (hL : LitI s'.mem fs.atoms (env.consC ci)) :
    ∃ S' Lp' fs', FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' (updN Rl c r) nn ty b s' I fs' g l c0 ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := by
  have hw := h.pre.wf
  have hE0 : E.kind ≠ 0 := by rw [rowOf.kind]; cases ci <;> simp [kindOf]
  have hE4 : E.tbl = none := rowOf.tbl
  obtain ⟨r1, z1, z2, z3, z4⟩ := h.rul
  have hc0 : (fs.ct c).kind = 0 := by rw [h.ct.kind c, hcname, hfr]; rfl
  obtain ⟨hk0, hp⟩ := EPre.installedG (envN_of hA) h.pre hφ h.inj.name h.tbl0 h.tok hcn c00 hq hm hcl hrw hE0 (rowOf.lps.trans hlps) hE2 hE3 hE4
    (fun _ T np nf nl e => z4 T c np nf nl e hc0) hcfg2 fun q => by
      have q : natLitStored env = true := (CtOK'.natLit h.ct).symm.trans q
      refine hcfg1.natLit.trans ?_
      have k : ∀ n, (env.find? n).isSome = true → ((env.consC ci).find? n).isSome = true := fun n hn => by
        rw [show (env.consC ci).find? n = if ci.name = n then some ci else env.find? n from Env.find?_cons]; split
        · rfl
        · exact hn
      simp only [natLitStored, Bool.and_eq_true] at q ⊢
      exact ⟨⟨k _ q.1.1, k _ q.1.2⟩, k _ q.2⟩
  refine ⟨S.add pl (xs.map fs.atoms.name) s'.mem, updN Lp c pl, feSt (updN fs.ct c E) cfg' a' fs, ?_, rfl, hq.more.ext.name, fun _ _ x => .inl x, fun j hj => by
    obtain ⟨cells, hp0, -⟩ := h.pre.far
    obtain ⟨e, he⟩ : ∃ e, fs.nodes[j]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hp0.evm.nod.sz]; exact hj)⟩
    exact NM.L2.absN_ext hw.nodes hq.more.ext (fun _ _ x => x) j e he⟩
  have ct0 : CtOK' (env.consC ci) (updN fs.ct c E) cfg' fs.atoms fs.nodes := CtOK'.installG h.ct h.inj.name hcname hfr hwf hcfg1 rowOf
  have wf1 := hw.setCt (updN fs.ct c E) cfg'
  have ct1 : CtOK (env.consC ci) (feSt (updN fs.ct c E) cfg' a' fs) := CtOK.mono (s := NM.L2.setCt (updN fs.ct c E) cfg' fs) ct0 wf1 (wf1.setAtoms hq.more.ext).1
  have fnd : ∀ n, (env.consC ci).find? n = if ci.name = n then some ci else env.find? n := fun n => Env.find?_cons
  have hnm := hq.more.ext.name
  have le : ∀ {q : W}, LlOwn q → (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
      (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) := fun x => (show LvA _ from .inr (.inl x.ls)).num
  have iB := hq.lt
  have o : ∀ q : W, q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) → ¬ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) →
      ¬ (86973087744 ≤ q.toNat ∧ q.toNat < 99321118720) → ¬ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s'.mem q = s.mem q := fun q a1 a2 a3 a4 a5 a6 a7 =>
    (hm q (fun e => a5 (by omega)) a7).trans (hq.out q a1 a2 (by omega) (fun x => by have := le x; omega) (by omega))
  obtain ⟨cells, hp1, -⟩ := hp.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hp.tab
  have zz : ld8 C s'.mem ((2147483648 : W) <<< (4 : Nat) + 12) = some 0 :=
    (ld8_congr (o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.z
  have hK : Kinds C s'.mem fs.atoms (env.consC ci) := by
    have := kinds_of hct ct1.kind
    unfold Kinds at this ⊢; rw [show (feSt (updN fs.ct c E) cfg' a' fs).atoms.name = fs.atoms.name from hnm] at this; exact this
  have ek : ∀ k, (fs.ct k).kind ≠ 0 → (updN fs.ct c E k).kind ≠ 0 ∧ updN fs.ct c E k = fs.ct k := fun k hk => by
    have : k ≠ c := fun e => hk (by rw [e]; exact hk0)
    rw [updN_ne _ _ this]; exact ⟨hk, rfl⟩
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → s'.mem q = s.mem q := fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hden : Nd.DenC C s'.mem (cutN fs.atoms S.keep) B := fun N h1 h2 => (h.den N h1 h2).imp fun _ => Nd.den_mem mn
  have hxc : (cutN fs.atoms S.keep).Ext a' := (cutN_ext _ _).trans hq.more.ext
  have hbk : ∀ N t, Den C s'.mem a' B N t → Den C s'.mem fs.atoms B N t := fun _ _ => Nd.den_back2 zz hden (cutN_ext _ _) hxc
  have mn' : ∀ {N t}, Den C s'.mem fs.atoms B N t → Den C s.mem fs.atoms B N t := Nd.den_mem fun q q1 q2 => (mn q q1 q2).symm
  have hF : FrS C s'.mem a' B (env.consC ci) := by
    refine (h.fr.sameL hA h.bN (fun q hq' hn => ?_) hK (fun _ x => Expr.constsResolve_mono x) hL).atoms ?_ (fun _ _ => Nd.den_back2 zz hden hxc (cutN_ext _ _)) hnm
    · rcases hq' with x | x | x | x | x
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have := x.num
        have := Chg.num (.inr (.inl x))
        exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hbk
  exact {
    pre := hp
    fr := hF
    ct := ct1
    inj := hq.more.inj h.inj
    lt := h.lt
    nam := h.nam.move hnm fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    room := h.room.ext hq.more.ext
    cin := hq.cin.keep (hm _ (fun e => by have : (68719476848 : W).toNat = 68719476848 := rfl; omega) (by decide)) fun q q1 q2 => hm q (fun e => by omega) (by omega)
    tok := fun k hkn hk => by
      show TOk (updN fs.ct c E) (typeLeaf2 _ (updN fs.ct c E k).ty)
      rw [typeLeaf_nodes (s := fs) (t := feSt (updN fs.ct c E) cfg' a' fs) rfl]
      have up : ∀ {x}, TOk fs.ct x → TOk (updN fs.ct c E) x := fun {x} q => by
        cases x with
        | const c1 _ _ => exact (ek c1 q).1
        | _ => trivial
      by_cases e : k = c
      · subst e
        rw [updN_self, hE3]
        have hs := NM.L2.typeLeaf2_spec hw hty
        cases z : typeLeaf2 fs tn with
        | const c1 ls m =>
          rw [z] at hs
          cases z' : typeLeaf ci.toConstantVal.type with
          | const c2 us m' =>
            rw [z'] at hs
            obtain ⟨-, rfl, -⟩ := hs
            have q := leaf_res (hwf.consts ci (List.mem_cons_self ..)).2.2.1 z'
            show (updN fs.ct k E c1).kind ≠ 0
            rw [ct0.kind c1]
            cases z2 : (env.consC ci).find? (fs.atoms.name c1) with
            | none => rw [z2] at q; exact nomatch q
            | some cx => cases cx <;> simp [kindOf]
          | _ => rw [z'] at hs; exact hs.elim
        | _ => trivial
      · have hk : (updN fs.ct c E k).kind ≠ 0 := hk
        rw [updN_ne _ _ e] at hk ⊢
        exact up (h.tok k hkn hk)
    tbl0 := fun k hk => by
      have hk : (updN fs.ct c E k).kind = 0 := hk
      show (updN fs.ct c E k).tbl = none
      by_cases e : k = c
      · rw [e, updN_self] at hk; exact absurd hk hE0
      · rw [updN_ne _ _ e] at hk ⊢; exact h.tbl0 k hk
    bB := h.bB
    hi := h.hi
    mono := h.mono
    den := fun N h1 h2 => (hden N h1 h2).imp fun _ hd => hd.keep (Nd.cut_cut hxc) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    sur := fun N t hd => h.sur N t (mn' (hbk N t hd))
    nd := by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      have hx := hq.more.ext
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => by have := hq.num; exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (fun q q1 q2 => .inl (mn q q1 (by omega))) hnm ⟨hx.nl, hx.lvl⟩ ⟨hx.nls, hx.lvls⟩
        (fun N t hd => mn' (hbk N t hd)) hF.dep.ok fun _ x => Expr.constsResolve_mono x⟩
    z := zz
    cano := h.cano.mem mn
    near := ⟨h.near.atoms.trans hq.more.ext, h.near.nodes, h.near.vals, h.near.frames, h.near.c⟩
    car := h.car.imp fun t q => q.envLe (EnvLe.push (L := [ci]) (Q := []) fun x hx => by rw [List.mem_singleton.mp hx]; exact hfr)
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := h.xo.keep hA fun q hq => by unfold XoR at hq; exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    core := h.core.step (fun q hq => by unfold CoreW at hq; exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (NM.EnvLeT.push (L := [ci]) (Q := []) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hfr) fun t ht => nomatch ht)
      (.of hq.more.ext) (Nat.le_refl _) fun _ _ q => (Nd.den_mem mn q).keep hq.more.ext (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    rul := by
      refine ⟨r1, (ld64_congr' (o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans z1, z2, fun k k1 k2 => ?_, fun T tc np nf nl k1 k2 => ?_⟩
      · by_cases e : k = c
        · subst e
          have k2 : (updN fs.ct k E k).kind = 6 := k2
          show (updN Rl k r k).toNat + (updN fs.ct k E k).rules.length ≤ r1
          rw [updN_self] at k2 ⊢; rw [updN_self]
          obtain ⟨r2, y1, y2, y3⟩ := hE6 k2
          rw [nw_inj (by omega) (by omega) (Option.some.inj (z1.symm.trans y1))]; exact y3
        · have k2 : (updN fs.ct c E k).kind = 6 := k2
          show (updN Rl c r k).toNat + (updN fs.ct c E k).rules.length ≤ r1
          rw [updN_ne _ _ e] at k2 ⊢; rw [updN_ne _ _ e]; exact z3 k k1 k2
      · have k1 : (updN fs.ct c E T).tbl = some (tc, np, nf, nl) := k1
        have k2 : (updN fs.ct c E tc).kind = 0 := k2
        by_cases e : T = c
        · rw [e, updN_self, hE4] at k1; exact nomatch k1
        · rw [updN_ne _ _ e] at k1
          by_cases e' : tc = c
          · rw [e', updN_self] at k2; exact hE0 k2
          · rw [updN_ne _ _ e'] at k2; exact z4 T tc np nf nl k1 k2
    cxn := by rw [o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.cxn }
/-- **Storing a constant**, of any kind: `E` is its row's entry, `cfg'` the literals' configuration afterwards (their flags are as they were). -/
theorem FInv.installG (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hφ : SameF s.ffi s'.ffi) {c i pl k n tn : Nat} {fl vw kw r : W} {xs : List Nat}
    {m1 : W → W} {a' : Atoms} {ci : ConstantInfo} {E : NM.L2.CEnt} {cfg' : LitCfg} (hcn : c < 2 ^ 27) (c00 : c ≠ 0)
    (hq : InstQ C S fs I s.mem c kw fl vw tn xs i pl k n a' m1)
    (hm : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → s'.mem q = m1 q)
    (hcl : ld8 C s'.mem (rowA i + 2) = some 0) (hrw : CtW C (S.add pl (xs.map fs.atoms.name) s'.mem) s'.mem I nn a' pl r (nw i) E)
    (hE2 : E.arity = k) (hE3 : E.ty = tn) (hcname : fs.atoms.name c = ci.name) (hfr : env.find? ci.name = none) (hwf : EnvWF (env.consC ci)) (hty : NR fs tn ci.toConstantVal.type)
    (hlps : ci.toConstantVal.levelParams = xs.map fs.atoms.name) (rowOf : NM.L2.RowG fs.atoms fs.nodes ci E)
    (hE6 : E.kind = 6 → ∃ r0, ld64 C s.mem 68719476824 = some (nw r0) ∧ r0 ≤ 2 ^ 25 ∧ r.toNat + E.rules.length ≤ r0)
    (hcfg1 : NM.L2.CfgIs (env.consC ci) cfg' fs.atoms) (hcfg2 : CfgTab C s'.mem s'.ffi a' cfg' (updN fs.ct c E))
    (l1 : natLitStored (env.consC ci) = natLitStored env) (l2 : byteLitStored (env.consC ci) = byteLitStored env) (l3 : strLitStored (env.consC ci) = strLitStored env) :
    ∃ S' Lp' fs', FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' (updN Rl c r) nn ty b s' I fs' g l c0 ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := by
  refine h.installL hφ hcn c00 hq (fun q x _ => hm q x) hcl hrw hE2 hE3 hcname hfr hwf hty hlps rowOf hE6 hcfg1 hcfg2 ?_
  have iB := hq.lt
  have hl := h.fr.dep.lits
  have o : ∀ q : W, 68719476792 ≤ q.toNat → q.toNat < 68719477496 → q.toNat ≠ 68719476848 → s'.mem q = s.mem q := fun q q1 q2 q3 =>
    (hm q fun e => by omega).trans (hq.out q q3 (by omega) (by omega) (fun x => by have := (show LvA _ from .inr (.inl x.ls)).num; omega) (by omega))
  exact ⟨by rw [o _ (by decide) (by decide) (by decide), l1]; exact hl.fN, by rw [o _ (by decide) (by decide) (by decide), l2]; exact hl.fB, by rw [o _ (by decide) (by decide) (by decide), l3]; exact hl.fS,
    fun p N hp => by have := litCells_num hp; rw [o _ (by omega) (by omega) (by omega)]; exact hl.cell p N hp⟩

/-- **Storing a theorem, a definition or an axiom.** -/
theorem FInv.install (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hφ : SameF s.ffi s'.ffi) {c i pl k n tn vn : Nat} {fl vw rk : W} {xs : List Nat}
    {m1 : W → W} {a' : Atoms} {ci : ConstantInfo} {rank : Option Nat} {reg : Bool} (hcn : c < 2 ^ 27) (c00 : c ≠ 0)
    (hq : InstQ C S fs I s.mem c (nw (kindOf (some ci))) fl vw tn xs i pl k n a' m1) (hm : ∀ q : W, q ≠ rowA i + 56 → s'.mem q = m1 q) (hr : ld64 C s'.mem (rowA i + 56) = some rk)
    (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0) (hlen : xs.length < 2 ^ 28) (hcname : fs.atoms.name c = ci.name) (hfr : env.find? ci.name = none)
    (hsp : ci.name ∉ NM.L2.litNeeds) (hpl : PlainC ci) (hwf : EnvWF (env.consC ci)) (ht : tn < nn) (hty : NR fs tn ci.toConstantVal.type)
    (hlps : ci.toConstantVal.levelParams = xs.map fs.atoms.name) 
    (hv : kindOf (some ci) = 2 → vw = I.N vn ∧ vn < nn ∧ rk = rkW rank ∧ (∀ r, rank = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ reg = false))
    (hd : ∀ cv value hint, ci = .defnInfo cv value hint → NR fs vn value ∧ rank = hintRank hint ∧ reg = hintReg hint) :
    ∃ S' Lp' fs', FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty b s' I fs' g l c0 ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧
      ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := by
  have hw := h.pre.wf
  have iB := hq.lt
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  have kd : 0 < kindOf (some ci) ∧ kindOf (some ci) < 4 := by
    cases ci <;> first | exact (hpl : False).elim | exact ⟨by simp [kindOf], by simp [kindOf]⟩
  have hct := h.pre.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcfg⟩, -⟩, -⟩, -⟩, -⟩ := hct
  obtain ⟨d1, l1, l2, l3⟩ := (CtOK'.cfgIs h.ct).consC h.ct.wf hfr hsp
  have ne : ∀ {k : Nat} {N : Name}, fs.atoms.name k = N → N ∈ NM.L2.litNeeds → k ≠ c := fun e1 e2 e => hsp (by rw [← hcname, ← e, e1]; exact e2)
  have hl := h.ct.lits
  have hmo : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → s'.mem q = m1 q := fun q x => hm q fun e => x (by rw [e]; omega)
  have hrow := hq.row.keep (m' := s'.mem) iB fun q q1 q2 => hm q (ne_of_toNat (by omega))
  have hsort : ∀ rs, sortOf fs n = some rs → rs < fs.atoms.nl := fun rs e' => by
    unfold NM.L2.sortOf NM.L2.nodeRow at e'
    cases z : fs.nodes[n]? with
    | none => rw [z] at e'; exact nomatch e'
    | some x =>
      rw [z] at e'
      cases z' : x.row with
      | sort u =>
        simp only [Option.map_some, z'] at e'
        obtain rfl := Option.some.inj e'
        have := hw.nodes.atoms n x z; rw [z'] at this; exact this
      | _ => simp only [Option.map_some, z'] at e'; exact nomatch e'
  have hnl : a'.nl ≤ 2 ^ 28 := (hq.rep s'.mem).1.nl.1
  have hsz := (hq.rep s'.mem).1.nl
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have cap := hp0.evm.nod.cap
  have rowOf : NM.L2.RowG fs.atoms fs.nodes ci { kind := kindOf (some ci), lps := xs.map fs.atoms.name, nlps := (xs.map fs.atoms.name).length, ty := tn, val := vn, arity := k, res := sortOf fs n, rank := rank, reg := reg } :=
    { RowOf.mk' hw hq.pi.peel hq.pi.stop hty rfl hlps.symm (by rw [hlps]) rfl rfl rfl rfl hd with
      ctor := fun cv np nf ind e => by rw [e] at hpl; exact hpl.elim
      recr := fun cv mI rP isK rules e => by rw [e] at hpl; exact hpl.elim
      ind := fun cv caps e => by rw [e] at hpl; exact hpl.elim }
  have le : ∀ {q : W}, LlOwn q → LvA q := fun x => .inr (.inl x.ls)
  have key := h.installG hφ (r := Rl c) hcn c00 hq hmo hrow.cl
    (CtW.plain iB (by rw [List.length_map]; exact hrow) hr kd.1 kd.2 hf hf8 (by have := hq.pi.le; omega) (by rw [List.length_map]; omega) (.inr ⟨rfl, rfl⟩) ht hnl (fun rs e' => by rw [hq.more.nl]; exact hsort rs e') hv)
    rfl rfl hcname hfr hwf hty hlps rowOf (fun e => absurd (show kindOf (some ci) = 6 from e) (by omega)) d1
    (CfgTab.move hcfg.toCfgTab hφ hq.more.ext (fun q hq' => by
      unfold AreaCf at hq'
      exact (hmo q (by omega)).trans (hq.out q (by omega) (by omega) (by omega) (fun x => by have := (le x).num; omega) (by omega)))
      (updN_ne _ _ (ne hcfg.str.2 (by decide))) (updN_ne _ _ (ne hcfg.byt.2 (by decide))) (updN_ne _ _ (ne hcfg.strN (by decide))) (updN_ne _ _ (ne hl.2.2.1 (by decide))) (updN_ne _ _ (ne hl.2.1 (by decide)))) l1 l2 l3
  rw [show updN Rl c (Rl c) = Rl from funext fun x => by unfold updN; split <;> simp_all] at key
  exact key
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.installG
#print axioms ConPanqueque.Lift.Front.FInv.install
