import ConPanqueque.NM.Blk.PosRun

/-!
# The telescope of a stored family resolves

`familyTelescope` reads a stored type, or its reduct.  At an environment that has `StoredFacts` both resolve there.
-/

namespace NM.Blk
open ConLeche ConLeche.Model ConLeche.Semantics ConLeche.Verify

theorem whnf_res {env : Env} (h : StoredFacts env) {i : Nat} {e w : Expr} (he : Res env e) (hw : ConLeche.whnf .verified false env i e = .ok w) : Res env w :=
  ((knot_ext .verified (EnvExt.refl h) false).whnf i he).2 w hw

theorem whnfTelescope_res {ops : CheckerOps CheckM} (ho : ops.whnf = ConLeche.whnf .verified false) {env : Env} (h : StoredFacts env) :
    ∀ (n i : Nat) {e : Expr} {bs : List Expr} {s : Level}, Res env e → whnfTelescope ops env i n e = .ok (bs, s) → ∀ b ∈ bs, Res env b
  | 0, i, e, bs, s, he, hr => by
    unfold whnfTelescope at hr
    simp only [bind, Except.bind, pure, Except.pure] at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr; intro b q; cases q
      · cases hr
  | n + 1, i, e, bs, s, he, hr => by
    unfold whnfTelescope at hr
    simp only [bind, Except.bind, pure, Except.pure] at hr
    split at hr
    · cases hr
    · rename_i w hw
      rw [ho] at hw
      have hwr := whnf_res h he hw
      split at hr
      · rename_i dom body
        obtain ⟨hd, hb⟩ := res_forall.mp hwr
        split at hr
        · cases hr
        · rename_i r hr'
          cases hr
          intro b q
          rcases List.mem_cons.1 q with rfl | q
          · exact hd
          · exact whnfTelescope_res ho h n (i + 1) (res_open (d := i) hd hb) hr' b q
      · cases hr

theorem closeTelescope_res {env : Env} : ∀ (bs : List Expr) (i : Nat) {e : Expr}, Res env e → (∀ b ∈ bs, Res env b) → Res env (closeTelescope bs i e)
  | [], _, _, he, _ => he
  | b :: bs, i, e, he, hb => by
    rw [closeTelescope]
    exact res_forall.mpr ⟨hb b List.mem_cons_self, res_abstract1 i _ 0 (closeTelescope_res bs (i + 1) he fun b' q => hb b' (List.mem_cons_of_mem _ q))⟩

/-- **The telescope of a stored family resolves.** -/
theorem familyTelescope_res {ops : CheckerOps CheckM} (ho : ops.whnf = ConLeche.whnf .verified false) {env : Env} (h : StoredFacts env) {cv : ConstantVal} {caps : IndCaps} {n : Name} (hf : env.find? n = some (.indInfo cv caps)) {t : Expr} (ht : familyTelescope ops env cv caps = .ok t) : Res env t := by
  have hcv : Res env cv.type := (h.wf.consts _ (Env.find?_mem hf)).2.2.1
  unfold familyTelescope at ht
  split at ht
  · unfold reducedFormer at ht
    simp only [bind, Except.bind, pure, Except.pure] at ht
    split at ht
    · cases ht
    · rename_i v hv
      split at hv
      · cases hv
      · rename_i r hr
        cases hv; cases ht
        exact closeTelescope_res _ _ res_sort (whnfTelescope_res ho h _ _ hcv hr)
  · cases ht; exact hcv

end NM.Blk
#print axioms NM.Blk.familyTelescope_res
