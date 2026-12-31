import ConPanqueque.Lift.Trial.McFrame

/-!
# Trial: tools for the machine's functions

**`MPre.pin`**: the opened memory, named in the ghost.  **`MPre.poke`**: the words of an object change.  **`putVal`**: a cell gets its value.  **`mpush_wp`**, **`pop`**: the scratch stack.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small slot4 slot4_shift slot4_succ ne_of_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met frMake trimGoI)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

theorem Fd_mrb {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 114, 98]) [a] = Nm.l_m_rb C a := by unfold Fd; rw [Nm.F_m_rb h]; rfl
theorem Fd_mclose {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 99, 108, 111, 115, 101]) [a, b] = Nm.l_m_close C a b := by unfold Fd; rw [Nm.F_m_close h]; rfl
theorem Fd_mclosew {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 99, 108, 111, 115, 101, 95, 119]) [a, b] = Nm.l_m_close_w C a b := by
  unfold Fd; rw [Nm.F_m_close_w h]; rfl
theorem Fd_mforce {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 102, 111, 114, 99, 101]) [a] = Nm.l_m_force C a := by unfold Fd; rw [Nm.F_m_force h]; rfl
theorem Fd_mstab {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 115, 116, 97, 98]) [a] = Nm.l_m_stab C a := by unfold Fd; rw [Nm.F_m_stab h]; rfl
theorem Fd_mwref {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 119, 114, 101, 102]) [a] = Nm.l_m_wref C a := by unfold Fd; rw [Nm.F_m_wref h]; rfl
theorem Fd_mrun {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 114, 117, 110]) [a, b, c] = Nm.l_m_run C a b c := by unfold Fd; rw [Nm.F_m_run h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {v0 : Nat}

/-- **The store of the objects that was opened** is named in the ghost. -/
theorem MPre.pin (hV : EnvN (lvlSvc hctx hD hX slot S)) (hI : MIn C T) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hle : ty.pool.ms.at_.Le σm)
    (hW : MW C σm mp ep sh s.mem I fs) (hp : ld64 C s.mem MPc = some (nw mp)) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s' I fs :=
  h.own hV hI (by rw [e2]; exact .refl _) (fun q _ => by rw [e1]) (by rw [e1]; exact hW) (by rw [e1]; exact hp) hle

/-- **The words of an object change**, and they still say what the ghost says. -/
theorem MPre.poke (hV : EnvN (lvlSvc hctx hD hX slot S)) (hI : MIn C T) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hle : ty.pool.ms.at_.Le σm)
    (hW : MW C σm mp ep sh s.mem I fs) (hp : ld64 C s.mem MPc = some (nw mp)) {i : Nat} {e : MEnt} (hi : σm i = some e) (hφ : s'.ffi = s.ffi)
    (hm : ∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + e.sz)) → s'.mem q = s.mem q) (ho : ObjOK C σm s'.mem I fs i e) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s' I fs := by
  obtain ⟨-, r1, r2, r3⟩ := hW.at hi
  have hhi := hW.hi
  have r3 : i + e.sz ≤ mp := r3
  refine h.own hV hI (by rw [hφ]; exact .refl _) (fun q hq => hm q fun c => hq ?_) (hW.poke h.pre.wf hi hm ho) (ld64_new hp ?_) hle
  · unfold MaOwn; omega
  · have := hm MPc fun c => by have := MPc_nat; omega
    rw [this]; unfold ld64 at hp; split at hp
    · exact Option.some.inj hp
    · exact nomatch hp

/-- A word of an object: where it is. -/
theorem MA_in {i k z : Nat} (_hi : i < 2 ^ 29) (hk : k < 2 * z) (hz : i + z ≤ 2 ^ 29) :
    (MA i k).toNat % 4 = 0 ∧ 265214230528 + 8 * i ≤ (align8 (MA i k)).toNat ∧ (align8 (MA i k)).toNat < 265214230528 + 8 * (i + z) ∧ (align8 (MA i k)).toNat % 8 = 0 := by
  have e1 := MA_toNat (i := i) (k := k) (by omega)
  have e2 := Memo.align8_toNat (MA i k)
  omega

/-- **One word of an object is written.** -/
theorem st32_obj (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) {m : W → W} {i k z : Nat} (hi : i < 2 ^ 29) (hk : k < 2 * z) (hz : i + z ≤ 2 ^ 29) (w : W) :
    ∃ m', st32 C m (MA i k) w = some m' ∧ ld32 C m' (MA i k) = some (lo32 w) ∧ (∀ j, j < 2 * z → j ≠ k → ld32 C m' (MA i j) = ld32 C m (MA i j)) ∧
      ∀ q : W, ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + z)) → m' q = m q := by
  obtain ⟨a1, a2, a3, a4⟩ := MA_in hi hk hz
  obtain ⟨m', h1, h2, h3, h4⟩ := st32_frame (C := C) (m := m) (a := MA i k) w a1 (hdom _ a4 (by omega) (by omega))
  refine ⟨m', h1, h2, fun j hj hne => h3 _ (MA_in hi hj hz).1 fun q => hne ?_, fun q hq => h4 q fun e => hq (by rw [e]; exact ⟨a2, a3⟩)⟩
  have e1 := MA_toNat (i := i) (k := k) (by omega)
  have e2 := MA_toNat (i := i) (k := j) (by omega)
  rw [q, e1] at e2; omega

/-- The value that is kept for a reference's cell. -/
def KeepV (I : IdMap) (fs : State) (V : NM.Val) (r : W) : Prop := r = 0 ∨ ∃ v, VOK fs v ∧ r = I.V v ∧ FEqv fs V (absV fs v)

/-- **A cell with its kind**: the words of `V` at `i`, for a kind that keeps a value. -/
theorem ObjOK.setVal {σm : MSt} {m m' : W → W} {i z : Nat} {V : NM.Val} (h : ObjOK C σm m I fs i ⟨.cell V, z⟩) (hz : 0 < z) {k r : W} (hk : ld32 C m (MA i 0) = some k)
    (hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) (hr : ld32 C m' (MA i 3) = some r) (hs : ∀ j, j < 2 * z → j ≠ 3 → ld32 C m' (MA i j) = ld32 C m (MA i j)) (hv : KeepV I fs V r) :
    ObjOK C σm m' I fs i ⟨.cell V, z⟩ := by
  rcases h with ⟨rfl, h⟩ | h
  · obtain ⟨k1, x, y, r1, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    obtain rfl := Option.some.inj (a0.symm.trans hk)
    refine .inl ⟨rfl, ⟨k1, x, y, r, n, ii, l, (hs 0 (by decide) (by decide)).trans a0, (hs 1 (by decide) (by decide)).trans a1, (hs 2 (by decide) (by decide)).trans a2, hr, a4, a5, a6, a7, ?_⟩⟩
    rcases a8 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩
    · subst q; rcases hk' with q | q | q | q <;> exact absurd q (by decide)
    · subst q; rcases hk' with q | q | q | q <;> exact absurd q (by decide)
    · subst q; rcases hk' with q | q | q | q <;> exact absurd q (by decide)
    · exact .inr (.inr ⟨q, hv⟩)
  · obtain ⟨c, ls, r1, as, Ds, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, -⟩ := h
    refine .inr ⟨c, ls, r, as, Ds, (hs 0 (by omega) (by decide)).trans a0, (hs 1 (by omega) (by decide)).trans a1, (hs 2 (by omega) (by decide)).trans a2, hr,
      (hs 4 (by omega) (by decide)).trans a4, a5.congr fun j hj => hs _ (by omega) (by omega), a6, a7, a8, a9, b1, b2, hv⟩

/-- The word of a value. -/
theorem EPre.v28 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : 2 ^ 27 ≤ (I.V v).toNat ∧ (I.V v).toNat < 2 ^ 28 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F, hM⟩ := hp.evm.mach
  have q := hM.st.vf.ids.V_lo v hv.1 hv.2
  exact ⟨by omega, hM.st.vf.ids.V_hi v hv.1 hv.2⟩

/-- **Two meanings of a reference are one.** -/
theorem EPre.refs_det (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {ws : List W} {Vs Vs' : List NM.Val} (h1 : RefsM σm I fs ws Vs) (h2 : RefsM σm I fs ws Vs') : Vs = Vs' := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F, hM⟩ := hp.evm.mach
  exact h1.det hM.st.vf.ids h2

/-- **The top of the scratch stack is set.** -/
theorem MPre.top (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hb : TopOK b') (e1 : s'.mem = upd1 s.mem GSS b') (e2 : s'.ffi = s.ffi) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s.mem s.ffi I fs ty b' s' I fs ∧ ∀ a : W, a.toNat % 4 = 0 → SSBn ≤ a.toNat → ld32 C s'.mem a = ld32 C s.mem a := by
  have g := GSS_nat
  have k : ∀ a : W, a.toNat % 4 = 0 → SSBn ≤ a.toNat → ld32 C s'.mem a = ld32 C s.mem a := fun a a0 a1 => by
    have q := Memo.align8_toNat a
    have e3 : SSBn = 143881404416 := rfl
    have : s'.mem (align8 a) = s.mem (align8 a) := by rw [e1]; exact upd1_ne _ _ fun e => by rw [e] at q; omega
    exact ld32_congr a0 this
  exact ⟨h.stk hV e2 (fun a _ a2 => by rw [e1]; exact upd1_ne _ _ a2) (by rw [e1]; exact upd1_self _ _ _) hb fun a a1 a2 _ => k a a2 a1, k⟩

/-- **A word of the scratch area** (from `kb` on, in the area) is written. -/
theorem MPre.push (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : W} (ha : a.toNat % 4 = 0) (h1 : SSBn ≤ a.toNat) (h2 : a.toNat + 4 ≤ SSE + 128)
    (h3 : kb.toNat ≤ a.toNat) (x : W) :
    ∃ m', st32 C s.mem a x = some m' ∧ ld32 C m' a = some (lo32 x) ∧ (∀ c : W, c.toNat % 4 = 0 → c ≠ a → ld32 C m' c = ld32 C s.mem c) ∧ (∀ c : W, ¬ AreaT c → m' c = s.mem c) ∧
      ∀ s' : St σ, s'.mem = m' → s'.ffi = s.ffi → MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s.mem s.ffi I fs ty b s' I fs := by
  have e1 := GSS_nat
  have q8 := Memo.align8_toNat a
  have e2 : SSE = 148176367616 := rfl
  have e3 : SSBn = 143881404416 := rfl
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have hin : AreaT (align8 a) := by unfold AreaT; omega
  obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := s.mem) x (a := a) ha (hp.evc.dom _ (by omega) (by simp [hin]))
  have r4 : ∀ c : W, ¬ AreaT c → m1 c = s.mem c := fun c c1 => r3 c fun e => c1 (e ▸ hin)
  refine ⟨m1, r0, r1, r2, r4, fun s' g1 g2 => h.stk hV g2 (fun c c1 _ => by rw [g1]; exact r4 c c1) ?_ h.pre.top fun c c1 c2 c3 => by rw [g1]; exact r2 c c2 (ne_of_toNat (by omega))⟩
  rw [g1, r4 _ (by unfold AreaT; omega)]; exact hp.evm.ss

theorem slot4_nw {p : W} {j : Nat} : p + nw j <<< (2 : Nat) = slot4 p j := by rw [slot4_shift]; unfold slot4; congr 1; apply BitVec.eq_of_toNat_eq; simp only [nw, BitVec.toNat_ofNat]; omega

/-- One word more at the end of a list of words. -/
theorem argsAt_push {m m' : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) {x : W} (hf : p.toNat + 4 * l.length + 4 < 2 ^ 64) (hx : ld32 C m' (slot4 p l.length) = some x)
    (hm : ∀ c : W, c.toNat % 4 = 0 → c ≠ slot4 p l.length → ld32 C m' c = ld32 C m c) : ArgsAt C m' p (l ++ [x]) := by
  have e := h.toNat (Nat.le_refl _)
  refine ⟨h.al, by rw [List.length_append, List.length_singleton]; omega, fun j w hj => ?_⟩
  by_cases q : j < l.length
  · rw [List.getElem?_append_left q] at hj
    have := h.toNat (Nat.le_of_lt q)
    rw [hm _ (by have := h.al; omega) (ne_of_toNat (by omega))]; exact h.rd j w hj
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_append, List.length_singleton] at hj'
    obtain rfl : j = l.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    rw [hx]; exact hj

/-- The word of a reference. -/
theorem EPre.ref32 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {x : W} {R : NM.Val} (hr : RefM σm I fs x R) : x.toNat < 2 ^ 32 ∧ x ≠ 0 := by
  have e0 : (0 : W).toNat = 0 := rfl
  cases hr with
  | lit h1 h2 => exact ⟨h2, fun q => by rw [q, e0] at h1; omega⟩
  | val hv hx => have := h.v28 hv; subst hx; exact ⟨by omega, fun q => by rw [q, e0] at this; omega⟩
  | @cell i _ _ hi hx => have := cref_toNat (i := i) (by omega); subst hx; exact ⟨by omega, fun q => by rw [q, e0] at this; omega⟩

/-- **A closure is evaluated**: the words 0 and 3 of its cell. -/
theorem ObjOK.evald {σm : MSt} {m m' : W → W} {i : Nat} {V R : NM.Val} (h : ObjOK C σm m I fs i ⟨.cell V, 2⟩) {k x : W} (hk : ld32 C m (MA i 0) = some k)
    (h0 : ld32 C m' (MA i 0) = some (3 ||| k)) (h1 : ld32 C m' (MA i 1) = ld32 C m (MA i 1)) (h2 : ld32 C m' (MA i 2) = ld32 C m (MA i 2)) (h3 : ld32 C m' (MA i 3) = some x)
    (hr : RefM σm I fs x R) (hf : Fact fs V R) : ObjOK C σm m' I fs i ⟨.cell V, 2⟩ := by
  rcases h with ⟨-, h⟩ | h
  · obtain ⟨k1, x1, y, r1, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    obtain rfl := Option.some.inj (a0.symm.trans hk)
    refine .inl ⟨rfl, ⟨3 ||| k1, x1, y, x, n, ii, l, h0, h1.trans a1, h2.trans a2, h3, a4, a5, a6, a7, .inl ⟨?_, R, hr, hf⟩⟩⟩
    rcases a8 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q | q | q, -⟩ <;> subst q <;> decide
  · obtain ⟨c, ls, r1, as, Ds, -, -, -, -, -, -, -, -, -, a9, -⟩ := h; omega

theorem EPre.V00 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) : I.V 0 = 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F, hM⟩ := hp.evm.mach
  exact hM.v0
end
end ConPanqueque.Lift.Stores
