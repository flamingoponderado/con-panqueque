import ConPanqueque.Lift.Checker.RdLines
import ConPanqueque.Lift.Checker.LnLev
import ConPanqueque.Lift.Checker.InferAtom
import ConPanqueque.Lift.Checker.IotaLvl

/-!
# a level line and the driver's invariant

**`FInv.lvmk`**: `lv_mk`.  **`FInv.pvset`**: the sets of the parameters.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty ty' : Gh} {b b' : W} {s s' : St σ} {I I' : IdMap} {fs fs' g : State} {l : List (Nat × Nat)} {c c' : Lsp}

/-- **`lv_mk`** between two lines. -/
theorem FInv.lvmk (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {t x y : Nat} {V : ConLeche.Level} (hL : LvDen fs.atoms fs.atoms.nl t x y V) (hk : Kids fs.atoms V) :
    wp (Nm.l_lv_mk C (nw t) (nw x) (nw y)) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ j a' ty', w = nw j ∧ j < 2 ^ 32 ∧ j < a'.nl ∧ a'.lvl j = V ∧ fs.atoms.Ext a' ∧ (∀ q, ¬ LvOwn q → s'.mem q = s.mem q) ∧
      FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b s' I { fs with atoms := a' } g l c) X s := by
  have hD := hA.domL
  have hS := h.pre.rep
  have hr : Reps C s.mem fs.atoms := hS.1
  refine (lv_mk_wp hD hX hr.lv h.drop hL).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, j, a', e2, rfl, e3, e4⟩
  have sp := putLvl_spec hr.lv.ok hk
  have hinj := putLvl_inj hr.lv.ok hk h.inj
  obtain ⟨-, -, hv, -⟩ := putLvl_basic fs.atoms V
  rw [e2] at sp hinj hv
  have px : LExt fs.atoms a' := sp.ext
  have hlt : j < a'.nl := sp.lt
  have hcap := e3.cap
  have hR : RepsN C S s'.mem a' := hS.next (hr.lvl hD e3 px e4) px.ext (fun q c => e4 q fun d => d.sep.1 c.ls)
    (hS.2.2.frame hD.reg px.lit px.litR fun q c => e4 q fun d => LvA.nlt (.inl (.inl d)) c)
  obtain ⟨ty', st⟩ := h.pre.atoms' (envN_of hA) e1 px.ext hR fun q hq => e4 q fun c => hq (.inl (.inl (.inl c)))
  exact ⟨e1, j, a', ty', rfl, by omega, hlt, hv, px.ext, e4, h.atoms (fs' := { fs with atoms := a' }) st.sf (fun q hq => e4 q fun d => AreaGc.nat hq (.inl (.inl (.inl d)))) px.ext hinj rfl rfl rfl rfl rfl rfl rfl st.pre⟩

/-- The words of the sets that a call may write. -/
theorem PvOwn.ph1 {q : W} (h : PvOwn q) : Ph1 q ∧ q ≠ 68719478152 := by
  refine ⟨.inl h, fun e => ?_⟩
  subst e
  have k : (68719478152 : W).toNat = 68719478152 := rfl
  rcases h with (h | h | h | h) | h
  · rcases h with h | h | h | h
    · revert h; decide
    · revert h; decide
    · omega
    · have := ownPS h; omega
  · unfold InArg at h; omega
  · omega
  · revert h; decide
  · omega

/-- The node table does not see the sets. -/
theorem _root_.ConPanqueque.Lift.Nd.NdS.out (hA : DomAll C) {m m' : W → W} {sl : Nat → W} {cnt hn : Nat} (h : NdS C m sl cnt hn) (hf : ∀ q, ¬ PvOwn q → m' q = m q) : NdS C m' sl cnt hn := by
  have hc := h.tab.cap
  have out : ∀ q : W, (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) ∨ InT q ∨ q = 68719478024 ∨ q = 68719478144 ∨ q = 68719476744 → m' q = m q := fun q hq => hf q fun c => by
    have e0 : (68719478024 : W).toNat = 68719478024 := rfl
    have e1 : (68719478144 : W).toNat = 68719478144 := rfl
    have e2 : (68719476744 : W).toNat = 68719476744 := rfl
    have hq' : (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) ∨ InT q ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ q.toNat = 68719476744 := by
      rcases hq with q | q | rfl | rfl | rfl
      · exact .inl q
      · exact .inr (.inl q)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl)))
    unfold InT at hq'
    rcases c with (c | c | c | c) | c
    · rcases c with rfl | rfl | c | c
      · revert hq'; decide
      · revert hq'; decide
      · omega
      · have := ownPS c; omega
    · unfold InArg at c; omega
    · omega
    · subst c; revert hq'; decide
    · omega
  have k : ∀ i, i < cnt → Nd.keyOf m' i = Nd.keyOf m i := fun i hi => by
    have hid := nid_nat (n := i) (by omega)
    have a0 := (node_ad (N := nid i) (by omega)).1; have a1 := w1A_toNat (N := nid i) (by omega)
    unfold Nd.keyOf; rw [out _ (.inl (by omega)), out _ (.inl (by omega))]
  exact ⟨⟨h.tab.congr k, fun j hj => (sl_same hA (fun q hq => out q (.inr (.inl hq))) hj).trans (h.rd j hj), h.hn28, (out _ (.inr (.inr (.inl rfl)))).trans h.hnc⟩, fun i i0 hi => by rw [k i hi]; exact h.ch i i0 hi, h.pos, h.h20,
    (out _ (.inr (.inr (.inr (.inl rfl))))).trans h.lim, h.le, (out _ (.inr (.inr (.inr (.inr rfl))))).trans h.nd⟩

/-- **A step of the parameters' sets** between two lines. -/
theorem FInv.pvset (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat} (hb : B = 2 ^ 31 + cnt) (hM : NdM C s.mem fs.atoms env cnt ps n P sl hn)
    {ps' : Nat → List W} {n' P' : Nat} (hr : PvRes C s.mem fs.atoms ps n P s s' ps' n' P') :
    ∃ K, S.keep ≤ K ∧ FInv hctx hA hX (slotOf I.N) cmp B nnm env { S with fe := s'.mem, keep := K } Lp Rl fs.nodes.size (ty.cut nn) b s' (reN I I.N) (withNs fs fs.nodes) g l c := by
  subst hb
  have h0 : 0 < cnt := hM.t.pos
  have c27 : cnt ≤ 2 ^ 27 := by have := h.bnd; omega
  have hreg := hA.domL.reg
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hF : MkF (2 ^ 31 + cnt) s.mem s'.mem := fun q hq _ _ _ _ => hr.fr q fun c => hq (.inl c)
  have hE := PhS.pv hA h.bB hM.e hr
  obtain ⟨K, k1, -, k3⟩ := litRep_up hreg hp0.evm.lvl.2.2 hE.kp fun q hq hn => mkF_lit c27 hF hq hn
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → s'.mem q = s.mem q := fun q q1 q2 => hr.fr q fun c => by have := (PvOwn.ph1 c).1.num; omega
  have hM' : NdM C s'.mem fs.atoms env cnt ps' n' P' sl hn := ⟨hE.st, hM.t.out hA hr.fr, fun i i0 i1 => (hM.d i i0 i1).imp fun _ => Nd.den_mem mn⟩
  exact ⟨K, k1, h.grow0 h0 c27 hr.ffi hF hM' (Nat.le_refl _) k1 k3 (h.cano.mem mn) (fun N h1 h2 => (h.den N h1 h2).imp fun _ q => q.up c27 hF (Nat.le_refl _) (ConPanqueque.Lift.Stores.cutN_mono k1))
    (fun M t q _ => by obtain ⟨_, _, _, _, r⟩ := q.row; exact r.bd)⟩

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FInv.lvmk
#print axioms ConPanqueque.Lift.Front.FInv.pvset
