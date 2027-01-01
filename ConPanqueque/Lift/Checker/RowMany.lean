import ConPanqueque.Lift.Checker.RecInst

/-!
# several constants stored at once

**`FInv.many`**: when a block's constants are stored, the invariant is asked for only at the end: the rows of all new constants are complete, and the environment has them all.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM (typeLeaf hintRank TLeaf)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN CtOK CtOK' kindOf NR RowOf sortOf hintReg typeLeaf2 Carry EnvLe)

variable {σ : Type}

/-- The words that the storing of a block's constants writes, besides the name lists. -/
def InsV (q : W) : Prop := q.toNat = 68719476848 ∨ q.toNat = 68719477984 ∨ q.toNat = 68719476816 ∨ q.toNat = 68719476824 ∨ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) ∨ (94489280512 ≤ q.toNat ∧ q.toNat < 105226698752)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env env' : Env} {S S' : SPar}
  {Lp Lp' : Nat → Nat} {Rl Rl' : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- **Storing several constants.** -/
theorem FInv.many (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hφ : SameF s.ffi s'.ffi) {a' : Atoms} {ct' : CTab} {cfg' : LitCfg}
    (hm : ∀ q, ¬ InsV q → ¬ LlOwn q → s'.mem q = s.mem q) (hmore : MoreLs fs.atoms a') (hR : RepsN C S' s'.mem a') (hSk : S'.keep = S.keep) (hSf : S'.fe = s'.mem)
    (hct : CtTab C S' Lp' Rl' nn s'.mem I a' ct') (hmo : CtMore Lp' ct') (hcn : CtNew C s.mem s'.mem fs ct') (ok : CtOK' env' ct' cfg' fs.atoms fs.nodes)
    (hcfg : CfgTab C s'.mem s'.ffi a' cfg' ct') (hL : LitI s'.mem fs.atoms env') (hcin : CinC C s'.mem) (hle : EnvLe env env') (hlt : NM.EnvLeT env env') (hrul : RulB C s'.mem Rl' ct') (hcxn : (s'.mem 68719476816).toNat ≤ 2 ^ 28) :
    FInv hctx hA hX slot cmp B nnm env' S' Lp' Rl' nn ty b s' I (feSt ct' cfg' a' fs) g l c0 := by
  have hw := h.pre.wf
  have le : ∀ {q : W}, LlOwn q → (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
      (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) := fun x => (show LvA _ from .inr (.inl x.ls)).num
  have o : ∀ q : W, q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → q.toNat ≠ 68719476824 → ¬ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) → ¬ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) →
      ¬ (86973087744 ≤ q.toNat ∧ q.toNat < 105226698752) → ¬ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) → ¬ (68719476792 ≤ q.toNat ∧ q.toNat ≤ 68719476816) → s'.mem q = s.mem q := fun q a1 a2 a0 a3 a4 a5 a6 a7 =>
    hm q (by unfold InsV; omega) (fun x => by have := le x; omega)
  have hp : EPre (lvlSvc hctx hA.domL hX slot S') (recSvc hctx hA hX slot S' Lp' Rl' nn cmp l c0) nn ty b s' I (feSt ct' cfg' a' fs) := by
    obtain ⟨cells, hp0, -⟩ := h.pre.far
    obtain ⟨Sv, F, hM⟩ := hp0.evm.mach
    have cap := hp0.evm.nod.cap
    refine EPre.front (envN_of hA) h.pre hφ (fun q q1 q2 q3 => ?_) (hp0.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun q hq' => ?_) hmore.ext hR hct ⟨hcfg, fun q _ => by rw [hSf]⟩ hmo hcn fun q => ?_
    · unfold AreaGc at q1; unfold AreaCt at q2
      exact hm q (by unfold InsV; omega) fun x => q3 (.inr (.inl x.ls))
    · unfold AreaN at hq'
      exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have q : natLitStored env = true := (CtOK'.natLit h.ct).symm.trans q
      refine ok.natLit.trans ?_
      have k : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true := fun n hn => by
        obtain ⟨ci, e⟩ := Option.isSome_iff_exists.1 hn
        rw [hle n ci e]; rfl
      simp only [natLitStored, Bool.and_eq_true] at q ⊢
      exact ⟨⟨k _ q.1.1, k _ q.1.2⟩, k _ q.2⟩
  obtain ⟨cells, hp1, -⟩ := hp.far
  have wf1 := hw.setCt ct' cfg'
  have ct1 : CtOK env' (feSt ct' cfg' a' fs) := CtOK.mono (s := NM.L2.setCt ct' cfg' fs) ok wf1 (wf1.setAtoms hmore.ext).1
  have hnm := hmore.ext.name
  have zz : ld8 C s'.mem ((2147483648 : W) <<< (4 : Nat) + 12) = some 0 :=
    (ld8_congr (o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.z
  have hK : Kinds C s'.mem fs.atoms env' := by
    have := kinds_of hct ct1.kind
    unfold Kinds at this ⊢; rw [hnm] at this; exact this
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → s'.mem q = s.mem q := fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hden : Nd.DenC C s'.mem (cutN fs.atoms S.keep) B := fun N h1 h2 => (h.den N h1 h2).imp fun _ => Nd.den_mem mn
  have hxc : (cutN fs.atoms S.keep).Ext a' := (cutN_ext _ _).trans hmore.ext
  have hbk : ∀ N t, Den C s'.mem a' B N t → Den C s'.mem fs.atoms B N t := fun _ _ => Nd.den_back2 zz hden (cutN_ext _ _) hxc
  have mn' : ∀ {N t}, Den C s'.mem fs.atoms B N t → Den C s.mem fs.atoms B N t := Nd.den_mem fun q q1 q2 => (mn q q1 q2).symm
  have hres : ∀ t : Expr, t.constsResolve env = true → t.constsResolve env' = true := fun _ x =>
    Expr.constsResolve_of_find (fun n hn => by cases e : env.find? n with | none => rw [e] at hn; exact nomatch hn | some ci => rw [hle n ci e]; rfl) x
  have hF : FrS C s'.mem a' B env' := by
    refine (h.fr.sameL hA h.bN (fun q hq' hn => ?_) hK hres hL).atoms ?_ (fun _ _ => Nd.den_back2 zz hden hxc (cutN_ext _ _)) hnm
    · rcases hq' with x | x | x | x | x
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have := x.num
        have := Chg.num (.inr (.inl x))
        exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hbk
  exact {
    pre := hp
    fr := hF
    ct := ct1
    inj := hmore.inj h.inj
    lt := by rw [hSk]; exact h.lt
    nam := h.nam.move hnm fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    room := h.room.ext hmore.ext
    cin := hcin
    tok := fun k hkn hk => by
      show TOk ct' (typeLeaf2 _ (ct' k).ty)
      rw [typeLeaf_nodes (s := fs) (t := feSt ct' cfg' a' fs) rfl]
      have hk : (ct' k).kind ≠ 0 := hk
      rw [ok.kind k] at hk
      cases hf : env'.find? (fs.atoms.name k) with
      | none => rw [hf] at hk; exact absurd rfl hk
      | some ci =>
        obtain ⟨-, -, g1, g2, -⟩ := ok.gen k ci hf
        have hs := NM.L2.typeLeaf2_spec hw (show NR fs (ct' k).ty ci.toConstantVal.type from ⟨g1, g2⟩)
        cases z : typeLeaf2 fs (ct' k).ty with
        | const c1 ls m =>
          rw [z] at hs
          cases z' : typeLeaf ci.toConstantVal.type with
          | const c2 us m' =>
            rw [z'] at hs
            obtain ⟨-, rfl, -⟩ := hs
            have q := leaf_res (ok.wf.consts ci (Env.find?_mem hf)).2.2.1 z'
            show (ct' c1).kind ≠ 0
            rw [ok.kind c1]
            cases z2 : env'.find? (fs.atoms.name c1) with
            | none => rw [z2] at q; exact nomatch q
            | some cx => cases cx <;> simp [kindOf]
          | _ => rw [z'] at hs; exact hs.elim
        | _ => trivial
    tbl0 := fun k hk => by
      have hk : (ct' k).kind = 0 := hk
      show (ct' k).tbl = none
      have ht := ok.tbl k
      have hf : env'.find? (fs.atoms.name k) = none := by
        rw [ok.kind k] at hk
        cases hf : env'.find? (fs.atoms.name k) with
        | none => rfl
        | some ci => rw [hf] at hk; cases ci <;> simp [kindOf] at hk
      have h2 : env'.findTable? (fs.atoms.name k) = none := by unfold Env.findTable?; rw [hf]; rfl
      rw [h2] at ht
      cases e : (ct' k).tbl with
      | none => rfl
      | some x => rw [e] at ht; exact ht.elim
    bB := h.bB
    hi := h.hi
    mono := h.mono
    den := by rw [hSk]; exact fun N h1 h2 => (hden N h1 h2).imp fun _ hd => hd.keep (Nd.cut_cut hxc) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    sur := fun N t hd => h.sur N t (mn' (hbk N t hd))
    nd := by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      have hx := hmore.ext
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => by have := hq.num; exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (fun q q1 q2 => .inl (mn q q1 (by omega))) hnm ⟨hx.nl, hx.lvl⟩ ⟨hx.nls, hx.lvls⟩
        (fun N t hd => mn' (hbk N t hd)) hF.dep.ok hres⟩
    z := zz
    cano := h.cano.mem mn
    near := ⟨h.near.atoms.trans hmore.ext, h.near.nodes, h.near.vals, h.near.frames, h.near.c⟩
    car := h.car.imp fun t q => q.envLe hle
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := h.xo.keep hA fun q hq => by unfold XoR at hq; exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rul := hrul
    cxn := hcxn
    core := h.core.step (fun q hq => by unfold CoreW at hq; exact o q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hlt (.of hmore.ext) (Nat.le_refl _) fun _ _ q => (Nd.den_mem mn q).keep hmore.ext (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩ }
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.many
