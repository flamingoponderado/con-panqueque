import ConPanqueque.Prelude.Rest3
import ConPanqueque.Front.PoolCall

/-! # From one pool process's return to con-leche's view of its work

`post3_pool`: what the pool program's return says about the twin (`Post3G` at the pool's call: the twin
ends in `pure ()`, the answer relation is `PoolQ`), read at con-leche's level: the input and con-leche's
built-in prelude parse, the pin file parses and decodes, the spawn event announces the prepared stream's
length, and the process's claim answers are `ProcOK` for the prepared stream (`PoolVerdict`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Front
open ConRon.Arena ConRon.Bridge ConRon.Bridge.Frontend

namespace ConPanqueque.Prelude

variable {σ : Type}

/-- **What one pool process's return carries**, at con-leche's level. -/
def PoolVerdict (b bP : ByteArray) (st : PState σ) : Prop :=
  ∃ rc, ConLeche.Frontend.parseBytes b = .ok rc ∧ ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
    ∃ rP pins, ConLeche.Frontend.parseBytes bP = .ok rP ∧ decodePins rP.decls.toList = some pins ∧
      SpawnEv st.ffi.ioEvents st.be (ConLeche.Frontend.preparePrelude pre rc.decls).toList.length ∧
      ∃ as : List Nat, (∀ k (hk : k < as.length), ClaimEv st.ffi.ioEvents st.be k as[k]) ∧
        (∀ k, k < (ConLeche.Frontend.preparePrelude pre rc.decls).toList.length → k < as.length ∨
          ∃ j < k, ∃ hj : j < as.length, as[j] ≠ 0 ∧ as[j] ≠ 1) ∧
        ConPanqueque.Bridge.ProcOK pins (ConLeche.Frontend.preparePrelude pre rc.decls).toList as

theorem post3_pool {s : AState} (hst : StateOK s) (hoff : s.store.scratchOn = false) (hpo : PinsOK s)
    {b bP : ByteArray} (hsz : b.size < USize.size) (hszP : bP.size < USize.size)
    {w : BitVec 64} {s4 : AState} {t : PState σ}
    (h : Post3G (fun _ _ => (pure () : AM Unit)) (fun pins L s => PoolQ pins L s) s b bP () w s4 t) :
    PoolVerdict b bP t := by
  obtain ⟨stQ, s1, st2, s2, st3, s3, hrun1, hrun2, hrun3, hOW, -, ⟨ips, hdec⟩, -, hq⟩ := h
  obtain ⟨hstep1, -, rc, hrc, hden1⟩ := parse_twin hst hoff hpo hsz hrun1
  have hp1 : s1.pins = s.pins := hstep1.pins
  obtain ⟨stP, hrunP, est2⟩ := feedAll_withPre stQ.decls preBytes _ 0 (stInit s1) 0 s1 s2 st2 rfl
    (by rw [← stPre_eq, stPre_pins hp1]; exact hrun2)
  have hbs := preBytes_size
  obtain ⟨hstep2, -, rP, hrP, hdenP⟩ := parse_twin hstep1.ok (by rw [hstep1.scratch]; exact hoff)
    (hpo.mono hstep1.ext hstep1.pins) (by rw [hbs]; exact Nat.lt_of_lt_of_le (by decide) USize.le_size) hrunP
  have hp2 : s2.pins = s.pins := hstep2.pins.trans hp1
  have hst12 := hstep1.trans hstep2
  have hpo2 : PinsOK s2 := hpo.mono hst12.ext hp2
  obtain ⟨stP3, hrunP3, est3⟩ := feedAll_withPre st2.decls bP _ 0 (stInit s2) 0 s2 s3 st3 rfl
    (by rw [← stPre_eq, stPre_pins hp2]; exact hrun3)
  obtain ⟨hstep3, -, rP3, hrP3, hden3⟩ := parse_twin hstep2.ok (by rw [hstep2.scratch, hstep1.scratch]; exact hoff)
    hpo2 hszP hrunP3
  have hp3 : s3.pins = s.pins := hstep3.pins.trans hp2
  have hst13 := hst12.trans hstep3
  have hpo3 : PinsOK s3 := hpo.mono hst13.ext hp3
  have hwf3 : StoreWF s3.store := hstep3.ok.wf
  let nq := stQ.decls.size
  have hdecls2 : st2.decls = stQ.decls ++ stP.decls := by rw [est2]; try simp [withPre, stInit]
  have hdecls3 : st3.decls = st2.decls ++ stP3.decls := by rw [est3]; try simp [withPre, stInit]
  have hdrop3 : st3.decls.toList.drop st2.decls.size = stP3.decls.toList := by rw [hdecls3]; simp
  have htake : st2.decls.toList.take nq = stQ.decls.toList := by rw [hdecls2]; simp [nq]
  have hdrop : st2.decls.toList.drop nq = stP.decls.toList := by rw [hdecls2]; simp [nq]
  have hOW' : KeyW stP.decls.toList := by rw [← hdrop]; exact hOW
  have hQ3 : denoteDecls s3.store stQ.decls.toList = some rc.decls.toList :=
    ConRon.Bridge.Frontend.denoteDecls_ext (hstep2.trans hstep3).ext _ _ hden1
  have hP3 : denoteDecls s3.store stP.decls.toList = some rP.decls.toList :=
    ConRon.Bridge.Frontend.denoteDecls_ext hstep3.ext _ _ hdenP
  have eJ : joinedI nq st2.decls =
      ((frontW stP.decls.toList stQ.decls.toList).1 ++ (frontW stP.decls.toList stQ.decls.toList).2).toArray := by
    simp only [joinedI]; rw [htake, hdrop]
  have hLd0 : denoteDecls s3.store ((frontW stP.decls.toList stQ.decls.toList).1 ++
      (frontW stP.decls.toList stQ.decls.toList).2).toArray.toList =
      some ((ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).1 ++ (ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).2) := by
    obtain ⟨f1, f2⟩ := frontW_denote hwf3 _ _ _ _ hOW' hP3 hQ3
    simpa using ConRon.Bridge.Frontend.denoteDecls_append f1 f2
  have hLd := hoistI_denote hwf3 hpo3.names hLd0
  rw [eJ] at hq
  -- the prepared stream is the folded records' denotation
  have hprep : (ConLeche.Frontend.preparePrelude ⟨rP.decls⟩ rc.decls).toList =
      (ConLeche.Frontend.hoistNatOpGround ConLeche.Declaration.usedConsts
        ((ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).1 ++
          (ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).2).toArray).1.toList := by
    rw [preparePrelude_eq ⟨rP.decls⟩ rc.decls]
  rw [← hprep] at hLd
  -- the pin sets the walk ran at
  rw [hdrop3] at hdec
  obtain ⟨ps, hps, hpsd⟩ := decodePinsI_denote s3.store _ _ hden3 ips hdec
  have hpinsOf : pinsOf s3.store st2 st3 = ips := by unfold pinsOf; rw [hdrop3, hdec]; rfl
  rw [hpinsOf] at hq
  obtain ⟨hsp, hJ⟩ := hq
  obtain ⟨as, h1, h2, h3, h4⟩ := hJ ps _ hpsd hLd
  have hlenL := (denoteDecls_getElem hLd).1
  refine ⟨rc, hrc, ⟨rP.decls⟩, builtinPreludeE_eq hrP, rP3, ps, hrP3, hps, by rw [hlenL]; exact hsp, as,
    fun k hk => by simpa using h1 k hk, fun k hk => by simpa using h2 k (by rw [← hlenL]; simpa using hk),
    fun k hk ⟨hak, hbefore⟩ hall => ?_⟩
  obtain ⟨hkl, hak1⟩ := List.getElem?_eq_some_iff.mp hak
  simpa using h4 k hkl hak1 (fun j hj => hall j (by simpa using hj))

end ConPanqueque.Prelude
