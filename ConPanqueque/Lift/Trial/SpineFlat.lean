import ConPanqueque.Lift.Trial.SpineNew
import ConPanqueque.Lift.Trial.ValsFlat
import ConPanqueque.NM.L2.Eval

/-!
# Trial: `mk_app` is `mkApp2` of the flat machine
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open NM.L2 (VRec internV mkApp2)

variable {σ : Type}

theorem VFlat.id_range {I : IdMap} {S : ValSt} {nf nn : Nat} {vals : Array VRec}
    (h : VFlat I S nf nn vals) {v : Nat} (h0 : 0 < v) (h1 : v < vals.size) :
    2 ^ 27 < (I.V v).toNat ∧ (I.V v).toNat < S.n := by
  have := h.ids.V_lo v h0 h1
  exact ⟨by omega, h.lt v h0 h1⟩

/-- The spine that is extended, on both sides. -/
theorem VFlat.spine {I : IdMap} {S : ValSt} {nf nn : Nat} {vals : Array VRec}
    (h : VFlat I S nf nn vals) {f : Nat} (f0 : 0 < f) (f1 : f < vals.size) {more : List Nat}
    (hm : ∀ x ∈ more, 0 < x ∧ x < vals.size) (hne : more ≠ []) :
    ∃ r, Rng vals.size nf nn r ∧
      toKey I r = .app (spineOf S.key (I.V f)).1 ((spineOf S.key (I.V f)).2 ++ more.map I.V) ∧
      ∀ fs : NM.L2.State, fs.vals = vals →
        ((spineOf S.key (I.V f)).2 ++ more.map I.V).length ≤ 65535 →
        mkApp2 f more fs = internV r fs := by
  obtain ⟨rf, hrf⟩ : ∃ rf, vals[f]? = some rf := ⟨_, Array.getElem?_eq_getElem f1⟩
  have hk := h.row f rf f0 hrf
  have hrg := h.rng f rf f0 hrf
  obtain ⟨x, l, rfl⟩ : ∃ x l, more = x :: l := by
    cases more with
    | nil => exact absurd rfl hne
    | cons x l => exact ⟨x, l, rfl⟩
  by_cases ha : ∃ hd as, rf = .app hd as
  · obtain ⟨hd, as, rfl⟩ := ha
    simp only [toKey] at hk
    refine ⟨.app hd (as ++ x :: l), ⟨hrg.1, fun y hy => ?_⟩, ?_, fun fs hfs hl => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact hrg.2 y hy
      · exact hm y hy
    · simp only [spineOf, hk, toKey, List.map_append]
    · simp only [spineOf, hk, List.length_append, List.length_map] at hl
      simp only [mkApp2, hfs, hrf]
      exact ite_eq_left hl
  · have hsp : spineOf S.key (I.V f) = (I.V f, []) := by
      unfold spineOf; rw [hk]
      cases rf with
      | app hd as => exact absurd ⟨hd, as, rfl⟩ ha
      | _ => rfl
    refine ⟨.app f (x :: l), ⟨⟨f0, f1⟩, hm⟩, by rw [hsp]; rfl, fun fs hfs hl => ?_⟩
    rw [hsp] at hl
    simp only [List.nil_append, List.length_map] at hl
    cases rf with
    | app hd as => exact absurd ⟨hd, as, rfl⟩ ha
    | _ => simp only [mkApp2, hfs, hrf]; exact ite_eq_left hl

/-- **`mk_app` is `mkApp2`.** -/
theorem mk_app_flat {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {I : IdMap} {nf nn : Nat}
    {fs : NM.L2.State} {f : Nat} {more : List Nat} {b : W}
    (h : ValRep C s.mem S) (hs : SlackV S) (hF : VFlat I S nf nn fs.vals)
    (f0 : 0 < f) (f1 : f < fs.vals.size) (hm : ∀ x ∈ more, 0 < x ∧ x < fs.vals.size)
    (hx : ArgsAt C s.mem b (more.map I.V)) (hmo : MoreOK S b more.length)
    (hfo : HintOk s.ffi relName) :
    wp (Nm.l_mk_app C (I.V f) b (BitVec.ofNat 64 more.length)) (fun w s' => SameF s.ffi s'.ffi ∧
      ∃ v fs' I' S', mkApp2 f more fs = .ok (v, fs') ∧ w = I'.V v ∧ I'.F = I.F ∧ I'.N = I.N ∧ I'.T = I.T ∧
      (∀ u, u < fs.vals.size → I'.V u = I.V u) ∧
      ValRep C s'.mem S' ∧ SlackV S' ∧ VFlat I' S' nf nn fs'.vals ∧
      (∀ a, IxOwn S' a ↔ IxOwn S a) ∧
      ((s'.mem = s.mem ∧ fs' = fs) ∨ (fs'.vals.size = fs.vals.size + 1 ∧ I'.V fs.vals.size = BitVec.ofNat 64 S.n) ∧ ∃ hd as,
        FreshA C s.mem s'.mem S hd as
          ((more.map I.V).foldl (mstep (depM C s.mem)) (depM C s.mem (I.V f))))) X s := by
  obtain ⟨i1, i2⟩ := hF.id_range f0 f1
  have hsp := mk_app_spec hX h hs i1 i2 hx (by rw [List.length_map]; exact hmo) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hF.id_range (hm y hy).1 (hm y hy).2) hfo
  rw [List.length_map] at hsp
  refine hsp.imp ?_ fun _ _ _ hx => hx
  rintro w s' ⟨hff, ⟨he, rfl, hmem⟩ | ⟨hne, hl, hcase⟩⟩
  · obtain rfl : more = [] := List.map_eq_nil_iff.mp he
    exact ⟨hff, f, fs, I, S, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by rw [hmem]; exact h, hs, hF,
      fun _ => Iff.rfl, .inl ⟨hmem, rfl⟩⟩
  obtain ⟨r, hr, hk, hap⟩ := hF.spine f0 f1 hm (fun e => hne (by rw [e]; rfl))
  have hap := hap fs rfl hl
  rcases hcase with ⟨hmem, w1, w2, hw⟩ | ⟨hno, rfl, hfresh⟩
  · obtain ⟨v, hv, hfi⟩ := hF.hit h hr w1 w2 (hw.trans hk.symm)
    exact ⟨hff, v, fs, I, S, by rw [hap]; simp only [internV, hfi], hv.symm, rfl, rfl, rfl, fun _ _ => rfl,
      by rw [hmem]; exact h, hs, hF, fun _ => Iff.rfl, .inl ⟨hmem, rfl⟩⟩
  · have hfi := hF.miss hr (fun i i1 i2 => by rw [hk]; exact hno i i1 i2)
    obtain ⟨⟨S', hR', hS', hn', -, -, hkey', hown⟩, -⟩ := id hfresh
    have n1 := hR'.n1
    obtain ⟨hcap, hF'⟩ := hF.push h.n0 (by omega) hr hn' (by rw [hkey', hk])
    exact ⟨hff, fs.vals.size, { fs with vals := fs.vals.push r },
      I.addV fs.vals.size (BitVec.ofNat 64 S.n), S',
      by rw [hap]; simp only [internV, hfi, hcap, ite_true],
      by simp only [IdMap.addV, ite_true], rfl, rfl, rfl,
      fun u hu => by simp only [IdMap.addV]; exact ite_eq_right (by omega), hR', hS', hF',
      hown, .inr ⟨⟨Array.size_push _, by simp only [IdMap.addV, ite_true]⟩, _, _, hfresh⟩⟩

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.mk_app_flat
