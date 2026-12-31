import ConPanqueque.Lift.Checker.McRef

/-!
# frames for the machine

**`MPre.stk`**: the scratch stack is written.  **`fr_make_n_eng`**, **`fr_make_c1_eng`**: the constructors of frames as steps of the engine.  **`m_inst_wp`**, **`nd_far_eng`**: small reads.
**`EnvS`**: a frame whose slots mean what the entries of an environment mean, as far as a node uses them.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met frMake trimGoI)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {nn v0 : Nat}
  {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}

/-- **The scratch stack is written**, and its top moved. -/
theorem MPre.stk (hV : EnvN L) (h : MPre L T nn ty b s I fs) (hφ : s'.ffi = s.ffi) (ho : ∀ a, ¬ AreaT a → a ≠ GSS → s'.mem a = s.mem a) (hg : s'.mem GSS = b') (hb : TopOK b')
    (hk : Keep C kb s.mem s'.mem) : MStep L T Sx nn v0 kb ty s.mem s.ffi I fs ty b' s' I fs := by
  have h1 := h.pre.scr hV ho hg hb
  have h2 : MPre L T nn ty b' s' I fs := ⟨h1.at (s' := s') rfl hφ, h.md⟩
  exact ⟨by rw [hφ]; exact .refl _, .refl _ _, rfl, .refl _, .refl _, rfl, rfl, .refl _, h2, hk, .refl⟩

/-- **`fr_make_n`** as a step of the engine. -/
theorem fr_make_n_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) {n : Nat} (hn : n < fs.nodes.size) {p : W} {P : List Nat}
    (hPv : ∀ x ∈ P, x < fs.vals.size) (hPl : P.length < 2 ^ 64) (hPa : ArgsAt C s.mem p (P.map I.V)) (hPo : p.toNat + 4 * P.length ≤ 2 ^ 34 ∨ 2 ^ 34 + 2 ^ 31 ≤ p.toNat) :
    wp (Nm.l_fr_make_n C (I.F f) (I.N n) p (BitVec.ofNat 64 P.length)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs (fun f' fs' I' => frMake f n P fs = .ok (f', fs') ∧ x = I'.F f') s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem hn⟩
  refine (fr_make_n_wp hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint (fun a a1 a2 => hp.evc.dom a a1 (.inl a2)) hp.evm.nod hf he hPv hPl hPa hPo).imp ?_ fun _ _ _ x => x
  intro x s' hg
  refine (EvM.frGot hp.evm hV.sep hp.top hg).eng hCo hJ hp.evc hp.top ?_
  rintro g fs' I' ⟨q, -⟩
  obtain ⟨c1, c2, -, -, -⟩ := NM.L2.frMake_spec hp.wf he hf hPv q
  have c3 := NM.L2.frMake_c q
  exact ⟨c1, c2, hp.cok.mono hp.wf c1 c3, by rw [c3]⟩

/-- **`fr_make_c`** with a new innermost slot, for the mask `m`, as a step of the engine. -/
theorem fr_make_c1_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (m : W) {k z : Nat} (hz : z < fs.vals.size)
    (hk : (k = 1 ∧ z ≠ 0) ∨ (k = 2 ∧ z = 0)) :
    wp (Nm.l_fr_make_c C (I.F f) m 1 (nw k) (I.V z)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun f' fs' I' => NM.L2.internF ⟨fr.inst, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: fr.slots)⟩ fs = .ok (f', fs') ∧ x = I'.F f') s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  refine (fr_make_c1_wp (s := s) hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint (fun x a1 a2 => hp.evc.dom x a1 (.inl a2)) hf m true hz hk).imp ?_ fun _ _ _ x => x
  intro x s' hg
  refine (EvM.internGot hp.evm hV.sep hp.top (fun r q => ⟨_, q⟩) hg).eng hCo hJ hp.evc hp.top ?_
  rintro g fs' I' ⟨q, -⟩
  have hw := hp.wf.frames f fr hf
  obtain ⟨c1, c2, -, -, -, -⟩ := NM.L2.internF_spec hp.wf (by exact hw.1) (by
    intro x hx
    rcases NM.L2.trimGoI_mem hx with rfl | hx
    · exact NM.L2.lt_of_get hp.wf.v0
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hz
      · exact hw.2 x hx) (NM.L2.trimGoI_noTrail _ _ _) q
  have c3 := NM.L2.internF_c q
  exact ⟨c1, c2, hp.cok.mono hp.wf c1 c3, by rw [c3]⟩
end

/-! ## The slots of a frame -/

/-- **What the id `x` in the slot `k` says of the entry `V`**, for the node `t`. -/
def SV (fs : State) (t : ConLeche.Expr) (V : NM.Val) (k x : Nat) : Prop :=
  (VOK fs x ∧ V ≠ .dummy ∧ FEqv fs V (absV fs x) ∧ uses t k = true) ∨ (x = 0 ∧ (uses t k = true → V = .dummy))

theorem SV.later {fs fs' : State} {t : ConLeche.Expr} {V : NM.Val} {k x : Nat} (h : SV fs t V k x) (hl : Later fs fs') (hwf : fs.WF) : SV fs' t V k x := by
  rcases h with ⟨h1, h2, h3, h4⟩ | h
  · exact .inl ⟨hl.vok h1, h2, by rw [hl.absV hwf h1.2]; exact h3.later hl, h4⟩
  · exact .inr h

/-- A reference denotes something. -/
theorem RefM.ne_dummy {C : Ctx} {σm : MSt} {mp : Nat} {ep sh : W} {m : W → W} {I : IdMap} {fs : State} (hW : MW C σm mp ep sh m I fs) (hwf : fs.WF) (hv0 : ∀ v, VOK fs v → absV fs v ≠ .dummy)
    {r : W} {V : NM.Val} (h : RefM σm I fs r V) : V ≠ .dummy := by
  cases h with
  | lit => exact fun q => nomatch q
  | val h => exact hv0 _ h
  | cell h1 h2 h3 =>
    rcases (hW.at h3).1 with ⟨-, h⟩ | h
    · obtain ⟨k, x, y, r, n, ii, l, -, -, -, -, -, -, -, h, -⟩ := h
      rw [h]; exact fun q => nomatch q
    · obtain ⟨c, ls, r, as, Ds, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
      rw [h]; exact fun q => nomatch q

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **`eval` under a frame whose slots mean what the entries mean.** -/
theorem eval_env (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {a f : Nat} {fr : FRec} (ha : a < fs.nodes.size) (hf : fs.frames[f]? = some fr)
    {i : NM.Inst} {l : List NM.Val} (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) i l)) (hi : instFor (absN fs.atoms fs.nodes a) i = instFor (absN fs.atoms fs.nodes a) (fs.atoms.inst fr.inst))
    (hs : ∀ k, SV fs (absN fs.atoms fs.nodes a) (NM.slot l k) k (fr.slots.getD k 0)) :
    wp (Nm.l_evalw C (I.N a) (I.F f)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) i l))) X s := by
  have hwf := h.wf
  have e : ∀ k, NM.slot (absF fs f).slots k = absV fs (fr.slots.getD k 0) := fun k => by
    rw [slot_absF hwf hf]; unfold NM.L2.frLookup; rw [NM.L2.kidsF_of hf]; first | rfl | simp [List.getD_eq_getElem?_getD]
  refine eval_mc (wr := true) H h ha hf hr (by rw [hi, NM.L2.absF_of hf]) (fun k hk => ?_) fun k hk hu => ?_
  · rw [e]
    rcases hs k with ⟨-, h2, h3, -⟩ | ⟨h1, h2⟩
    · exact ⟨fun q => absurd q h2, h3⟩
    · rw [h1, NM.L2.absV_zero hwf, h2 hk]; exact ⟨fun _ => rfl, .refl _ _⟩
  · rw [e]
    rcases hs k with ⟨-, -, -, h4⟩ | ⟨h1, -⟩
    · rw [h4] at hu; exact nomatch hu
    · rw [h1, NM.L2.absV_zero hwf]

/-- **`m_inst`**: the instance of an environment. -/
theorem m_inst_wp (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hM : MW C σm mp ep sh s.mem I fs) {y : W} {ii : Nat} {l : List NM.Val}
    (hy : EnvM σm I fs y ii l) : wp (Nm.l_m_inst C y) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = nw ii ∧ ii < 2 ^ 32) X s := by
  have eF : (2147483648 : W).toNat = 2147483648 := rfl
  have e0 : (0 : W).toNat = 0 := rfl
  unfold Nm.l_m_inst
  show wp (Nm.s_m_inst C _).1 _ _ _
  dsimp only [Nm.s_m_inst]
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F1, hMa⟩ := hp.evm.mach
  cases hy with
  | nil hy0 => subst hy0; exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl, by decide⟩) fun q => absurd rfl q
  | @frame f fr hfr hy0 =>
    subst hy0
    obtain ⟨-, i1, i2, i3⟩ := hMa.st.fr_id (Array.getElem?_eq_some_iff.mp hfr).1
    obtain ⟨q1, q2, -⟩ := hp.evm.inst hfr
    refine wp_ite (fun q => by have q := congrArg BitVec.toNat q; rw [e0] at q; omega) fun _ => wp_ite (fun _ => wp_ev (by exact q1) (wp_pure ⟨rfl, rfl, rfl, q2⟩)) fun q => absurd (show (2147483648 : W).toNat ≤ (I.F f).toNat by rw [eF]; omega) q
  | @chunk i _ _ z hi hy0 h1 hσ =>
    subst hy0
    have ci := cref_toNat (i := i) (by omega)
    obtain ⟨⟨es, p, jj, l0, Es, a0, a1, a2, a3, b1, b2, -⟩, r1, r2, r3⟩ := hM.at hσ
    refine wp_ite (fun q => by rw [q, e0] at ci; omega) fun _ => wp_ite (fun q => absurd (show (2147483648 : W).toNat ≤ (cref i).toNat from q) (by rw [eF, ci]; omega)) fun _ => ?_
    exact wp_ev (by rw [madr hi]; exact a0) (wp_pure ⟨rfl, rfl, rfl, b2⟩)

/-- **`nd_far`**, for the engine. -/
theorem nd_far_eng (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) :
    wp (Nm.l_nd_far C (I.N a)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ((nmask (absN fs.atoms fs.nodes a)).ovf = true → w = nw (NM.nfar (absN fs.atoms fs.nodes a))) ∧
      ((nmask (absN fs.atoms fs.nodes a)).ovf = false → w = 4294967295)) X s := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[a]? = some e := ⟨_, Array.getElem?_eq_getElem ha⟩
  obtain ⟨w, w1, w2, -⟩ := hp.evm.nod.ovf a e he
  have em := h.wf.nodes.mask a e he
  have ef := h.wf.nodes.far a e he
  rw [em] at w2
  dsimp only [Nm.l_nd_far, Nm.s_nd_far]
  refine wp_ev (a := w) (by exact w1) (wp_ite (fun g => ?_) fun g => wp_pure ⟨rfl, rfl, fun q => absurd (w2.mpr q) g, fun _ => rfl⟩)
  have ho := w2.mp g
  obtain ⟨w', f1, f2, -⟩ := hp.evm.nod.far a e he (by rw [em]; exact ho)
  obtain rfl := Option.some.inj (w1.symm.trans f1)
  exact wp_ev (a := w) (by exact w1) (wp_ev (by exact f2) (wp_pure ⟨rfl, rfl, fun _ => by rw [ef], fun q => by rw [ho] at q; exact nomatch q⟩))
end
end ConPanqueque.Lift.Stores
