import ConPanqueque.Prelude.HoistW
import ConPanqueque.Prelude.Text
import ConLeche.Verify.Cached.PureRun

/-! # From the program's parses, passes and fold to con-leche's prepared stream

`final_verdict`: the program parsed the prelude's bytes (`parseBytes` of `builtinPreludeText`'s
UTF-8) to the records `P` and the stream to `Q` in one store; the override pass established `KeyW`
and built `frontW P Q` (front, then rest); the hoist pass rewrote it into `hoistI` (con-leche's ground hoist
on handles); the twin fold accepted that list (as `seq_bridge'` gives it).  Then con-leche's built-in
prelude parses and its pure fold accepts the input prepared with it — the form of
`checkMainG_ndjson_accept`. -/

open ConRon.Arena ConRon.Bridge ConRon.Bridge.Frontend

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

theorem builtinPreludeE_eq {rP : ParseResultD}
    (h : ConLeche.Frontend.parseBytes builtinPreludeText.toUTF8 = .ok rP) : builtinPreludeE = .ok ⟨rP.decls⟩ := by
  simp only [builtinPreludeE, parseExportD, h]; rfl

/-- **The verdict at con-leche's built-in prelude.** -/
theorem final_verdict {st : EStore} (hwf : StoreWF st) {pinH : Array NIdx} (hp : denoteNL st pinH.toList pinNames)
    {Q P : List IDeclaration} {rc rP : ParseResultD}
    (hrP : ConLeche.Frontend.parseBytes builtinPreludeText.toUTF8 = .ok rP)
    (hQ : denoteDecls st Q = some rc.decls.toList) (hP : denoteDecls st P = some rP.decls.toList)
    (hK : KeyW P) {dsP : List Declaration}
    (hds : denoteDecls st (hoistI st pinH ((frontW P Q).1 ++ (frontW P Q).2).toArray) = some dsP)
    {pins : List ConLeche.NatOpPinSet}
    (hacc : ∃ F, ConLeche.checkDeclsPure .verified (ConLeche.fueledOps .verified F) pins dsP =
      .ok (ConLeche.streamEnv dsP)) :
    ∃ pre, builtinPreludeE = .ok pre ∧
      ∃ E, ConLeche.PureRun pins (preparePrelude pre rc.decls).toList Env.empty E := by
  refine ⟨⟨rP.decls⟩, builtinPreludeE_eq hrP, ?_⟩
  obtain ⟨f1, f2⟩ := frontW_denote hwf P _ Q _ hK hP hQ
  have hj := denoteDecls_append f1 f2
  have hj' : denoteDecls st ((frontW P Q).1 ++ (frontW P Q).2).toArray.toList =
      some ((frontSpec rP.decls.toList rc.decls.toList).1 ++ (frontSpec rP.decls.toList rc.decls.toList).2) := by
    simpa using hj
  have hh := hoistI_denote hwf hp hj'
  rw [hds] at hh
  have e : dsP = (hoistNatOpGround Declaration.usedConsts
      ((frontSpec rP.decls.toList rc.decls.toList).1 ++ (frontSpec rP.decls.toList rc.decls.toList).2).toArray).1.toList := by
    have := Option.some.inj hh; simpa using this
  rw [preparePrelude_eq ⟨rP.decls⟩ rc.decls]
  simp only at e ⊢
  rw [← e]
  obtain ⟨F, hF⟩ := hacc
  exact ⟨_, ConLeche.PureRun.of_foldlM (pins := pins) (F := F) dsP hF⟩

end ConPanqueque.Prelude
