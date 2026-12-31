import ConPanqueque.Lift.Trial.McList

/-!
# Trial: the machine with its stack top and its free index in registers

`m_args` and `m_args1` push many arguments and store the stack top and the free index at the end only.  `VM m sp mp` is the memory as if they were stored.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)

variable {σ : Type}

/-- The memory with the stack top and the free index stored. -/
def VM (m : W → W) (sp : W) (mp : Nat) : W → W := fun q => if q = GSS then sp else if q = MPc then nw mp else m q

section
variable {C : Ctx} {m m' : W → W} {sp sp' : W} {mp mp' : Nat}

theorem VM.gss : VM m sp mp GSS = sp := by unfold VM; exact ite_eq_left rfl
theorem VM.mpc : VM m sp mp MPc = nw mp := by unfold VM; rw [ite_eq_right (by decide)]; exact ite_eq_left rfl
theorem VM.ne {q : W} (h1 : q ≠ GSS) (h2 : q ≠ MPc) : VM m sp mp q = m q := by unfold VM; rw [ite_eq_right h1, ite_eq_right h2]
theorem VM.of {q : W} (h : m' q = m q) : VM m' sp mp q = VM m sp mp q := by unfold VM; rw [h]
theorem VM.far {q : W} (h : q.toNat ≠ 68719477760 ∧ q.toNat ≠ 68719479296) : VM m sp mp q = m q :=
  VM.ne (ne_of_toNat (by rw [GSS_nat]; exact h.1)) (ne_of_toNat (by rw [MPc_nat]; exact h.2))
theorem VM.ld32 {a : W} (h4 : a.toNat % 4 = 0) (h : a.toNat < 68719477760 ∨ 68719479304 ≤ a.toNat) : ld32 C (VM m sp mp) a = ld32 C m a :=
  Memo.ld32_congr h4 (VM.far (by have := Memo.align8_toNat a; omega))
theorem VM.ld8 {a : W} (h : a.toNat < 68719477760 ∨ 68719479304 ≤ a.toNat) : ld8 C (VM m sp mp) a = ld8 C m a :=
  ld8_congr (VM.far (by have := Memo.align8_toNat a; omega))
theorem VM.ld64 {a : W} (h : a.toNat ≠ 68719477760 ∧ a.toNat ≠ 68719479296) : ld64 C (VM m sp mp) a = ld64 C m a := by unfold ConPanqueque.Lift.ld64; rw [VM.far h]
theorem VM.self (h1 : m GSS = sp) (h2 : m MPc = nw mp) : VM m sp mp = m := by
  funext q; unfold VM; split
  · rename_i c; rw [c, h1]
  · split
    · rename_i c; rw [c, h2]
    · rfl
theorem VM.stored : upd1 (upd1 m GSS sp) MPc (nw mp) = VM m sp mp := by
  funext q
  by_cases c2 : q = MPc
  · rw [c2, upd1_self, VM.mpc]
  · rw [upd1_ne _ _ c2]
    by_cases c1 : q = GSS
    · rw [c1, upd1_self, VM.gss]
    · rw [upd1_ne _ _ c1, VM.ne c1 c2]
theorem VM.top : upd1 (VM m sp mp) GSS sp' = VM m sp' mp := by
  funext q
  by_cases c1 : q = GSS
  · rw [c1, upd1_self, VM.gss]
  · rw [upd1_ne _ _ c1]; unfold VM; rw [ite_eq_right c1, ite_eq_right c1]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot' : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot' S).A} {ty ty' : Gh} {b sp sp' : W} {s s1 : St σ} {I : IdMap} {fs : State} {mp mp' : Nat} {m m' : W → W} {φ : HolFfiState σ}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **The machine's state with `sp` and `mp` in registers.** -/
structure VSt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot' : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot' S).A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat)
    (b : W) (ty : Gh) (s : St σ) (I : IdMap) (fs : State) (ty' : Gh) (m : W → W) (φ : HolFfiState σ) (sp : W) (mp : Nat) : Prop where
  lt : mp < 2 ^ 32
  bs : b.toNat ≤ sp.toNat
  st : ∀ ck, MStep (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty s.mem s.ffi I fs ty' sp (⟨VM m sp mp, ck, φ⟩ : St σ) I fs

theorem VSt.pre (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) : EPre (lvlSvc hctx hD hX slot' S) T nn ty' sp (⟨VM m sp mp, 0, φ⟩ : St σ) I fs := (h.st 0).pre.pre

/-- At the start nothing is in a register. -/
theorem VSt.start (h : MPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) (hl : mp < 2 ^ 32) (hp : ld64 C s.mem MPc = some (nw mp)) : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty s.mem s.ffi b mp := ⟨hl, Nat.le_refl _, fun ck => by
  have h1 := h.pre.ss
  have e1 : s.mem GSS = b := by have := h1.1; rw [ld64, ite_eq_left h1.2] at this; exact Option.some.inj this
  have e2 : s.mem MPc = nw mp := by unfold ld64 at hp; split at hp <;> first | exact Option.some.inj hp | exact nomatch hp
  exact h.same (Sx := Sx) (v0 := v0) b (s' := ⟨VM s.mem b mp, ck, s.ffi⟩) (VM.self e1 e2) rfl⟩

/-- What the machine has, seen with everything that is there. -/
theorem VSt.view (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) :
    ∃ ty2 ep sh, ty'.pool.ms.at_.Le ty2.pool.ms.at_ ∧ VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty2 m φ sp mp ∧ MW C ty2.pool.ms.at_ mp ep sh (VM m sp mp) I fs := by
  obtain ⟨σm, mp2, ep, sh, h1, h2, h3⟩ := (h.st 0).pre.open H.ma
  have hhi := h2.hi
  obtain rfl : mp2 = mp := by
    have h3' : ld64 C (VM m sp mp) MPc = some (nw mp2) := h3
    unfold ld64 at h3'; split at h3'
    · rw [VM.mpc] at h3'; exact (nw_inj h.lt (by omega) (Option.some.inj h3')).symm
    · exact nomatch h3'
  refine ⟨ty'.mpin ⟨σm, true⟩, ep, sh, h1, ⟨h.lt, h.bs, fun ck => ?_⟩, h2⟩
  exact ((h.st ck).trans ((h.st ck).pre.pin (Sx := Sx) (v0 := v0) (s' := (⟨VM m sp mp2, ck, φ⟩ : St σ)) H.env H.ma h1 h2 h3 rfl rfl) h.bs)

/-- **A new cell.** -/
theorem VSt.cell (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) (hmp : mp < 520093696) {a ii : Nat} {l : List Val} {k e : W} (hk : k = 0 ∨ k = 1 ∨ k = 4)
    (ha : a < fs.nodes.size) (he : EnvM ty'.pool.ms.at_ I fs e ii l) (h0 : m' (MA mp 0) = I.N a <<< (32 : Nat) ||| k) (h1 : m' (MA mp 2) = e) (hu : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m' q = m q) :
    ∃ ty2, ty'.pool.ms.at_.Le ty2.pool.ms.at_ ∧ VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty2 m' φ sp (mp + 2) ∧ RefM ty2.pool.ms.at_ I fs (cref mp) (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) := by
  obtain ⟨ty2, ep, sh, g1, g2, hW⟩ := h.view H
  have hlo := hW.lo
  have a0 := MA_toNat (i := mp) (k := 0) (by omega)
  have a2 := MA_toNat (i := mp) (k := 2) (by omega)
  have he' := he.up g1 g2.pre.wf
  have hm : ∀ q, ¬ MFreeW mp q → VM m' sp (mp + 2) q = VM m sp mp q := fun q hq => by
    by_cases c : q = GSS
    · rw [c, VM.gss, VM.gss]
    · rw [VM.ne c fun e => hq (.inr (.inl e)), VM.ne c fun e => hq (.inr (.inl e))]; exact hu q fun e => hq (.inl e)
  have hW2 := MW.cell H.dom g2.pre hW hmp hk ha he' ((VM.far (by omega)).trans h0) ((VM.far (by omega)).trans h1) hm
  refine ⟨ty2.mpin ⟨ty2.pool.ms.at_.set mp ⟨.cell (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l), 2⟩, true⟩, g1.trans (hW.leSet _), ⟨by have := h.lt; omega, h.bs, fun ck => ?_⟩, .cell (by omega) rfl (MSt.set_self _ _ _)⟩
  refine (g2.st ck).trans ((g2.st ck).pre.own (Sx := Sx) (v0 := v0) (s' := (⟨VM m' sp (mp + 2), ck, φ⟩ : St σ)) H.env H.ma (.refl _) (fun q hq => hm q fun c => hq c.own) hW2 ?_ (hW.leSet _)) h.bs
  show ld64 C (VM m' sp (mp + 2)) MPc = _
  unfold ld64; rw [ite_eq_left (H.dom _ (by decide) (by decide) (by decide)), VM.mpc]

/-- **A new cell of a closed node**, and the table says so. -/
theorem VSt.ncell (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) (hmp : mp < 520093696) {a ii j : Nat} {l : List Val} {ep : W}
    (ha : a < fs.nodes.size) (hc : ClosedN fs a) (hj : j < 2 ^ 27) (hN : I.N a = BitVec.ofNat 64 (2 ^ 31 + j)) (hep : ld64 C m MEPc = some ep) (h0 : m' (MA mp 0) = I.N a <<< (32 : Nat) ||| 4) (h1 : m' (MA mp 2) = 0)
    (hn : m' (nbA j) = ep ||| cref mp) (hu : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → q ≠ nbA j → m' q = m q) :
    ∃ ty2, ty'.pool.ms.at_.Le ty2.pool.ms.at_ ∧ VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty2 m' φ sp (mp + 2) ∧ RefM ty2.pool.ms.at_ I fs (cref mp) (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) := by
  obtain ⟨ty2, ep', sh, g1, g2, hW⟩ := h.view H
  have hlo := hW.lo
  have a0 := MA_toNat (i := mp) (k := 0) (by omega)
  have a2 := MA_toNat (i := mp) (k := 2) (by omega)
  have aN := nbA_nat (j := j) (by omega)
  have eEP := MEPc_nat
  have hwf := g2.pre.wf
  obtain rfl : ep = ep' := by
    have := hW.epc; rw [VM.ld64 (by omega), hep] at this; exact Option.some.inj this
  -- first the cell
  obtain ⟨mx, hx⟩ : ∃ mx : W → W, mx = fun q => if q = nbA j then VM m sp mp q else VM m' sp (mp + 2) q := ⟨_, rfl⟩
  have x1 : mx (nbA j) = VM m sp mp (nbA j) := by rw [hx]; exact ite_eq_left rfl
  have x2 : ∀ q, q ≠ nbA j → mx q = VM m' sp (mp + 2) q := fun q hq => by rw [hx]; exact ite_eq_right hq
  have hm : ∀ q, ¬ MFreeW mp q → mx q = VM m sp mp q := fun q hq => by
    by_cases d : q = nbA j
    · rw [d, x1]
    rw [x2 q d]
    by_cases c : q = GSS
    · rw [c, VM.gss, VM.gss]
    · rw [VM.ne c fun e => hq (.inr (.inl e)), VM.ne c fun e => hq (.inr (.inl e))]; exact hu q (fun e => hq (.inl e)) d
  have hW2 := MW.cell H.dom g2.pre hW hmp (ii := 0) (l := []) (.inr (.inr rfl)) ha (.nil rfl) ((x2 _ (ne_of_toNat (by omega))).trans ((VM.far (by omega)).trans h0)) ((x2 _ (ne_of_toNat (by omega))).trans ((VM.far (by omega)).trans h1)) hm
  have hW3 := hW2.nbPut (m' := VM m' sp (mp + 2)) hwf (j := j) (n := a) (i := mp) (z := 2) (by omega) ha hN hc (by omega) (MSt.set_self _ _ _) ((VM.far (by omega)).trans hn) fun q hq => (x2 q hq).symm
  refine ⟨ty2.mpin ⟨ty2.pool.ms.at_.set mp ⟨.cell (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst 0) []), 2⟩, true⟩, g1.trans (hW.leSet _), ⟨by have := h.lt; omega, h.bs, fun ck => ?_⟩, by rw [NM.clo_closed hc.1 hc.2 (fs.atoms.inst ii) (fs.atoms.inst 0) l []]; exact .cell (by omega) rfl (MSt.set_self _ _ _)⟩
  refine (g2.st ck).trans ((g2.st ck).pre.own (Sx := Sx) (v0 := v0) (s' := (⟨VM m' sp (mp + 2), ck, φ⟩ : St σ)) H.env H.ma (.refl _) (fun q hq => ?_) hW3 ?_ (hW.leSet _)) h.bs
  · have d : q ≠ nbA j := fun e => hq (by unfold MaOwn; rw [e]; omega)
    exact (x2 q d).symm.trans (hm q fun c => hq c.own)
  · show ld64 C (VM m' sp (mp + 2)) MPc = _
    unfold ld64; rw [ite_eq_left (H.dom _ (by decide) (by decide) (by decide)), VM.mpc]

/-- **The table of closed nodes**: a word of this epoch is the node's cell. -/
theorem VSt.nb (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) {a ii j : Nat} {l : List Val} {ep : W}
    (ha : a < fs.nodes.size) (hc : ClosedN fs a) (hj : j < 2 ^ 27) (hN : I.N a = BitVec.ofNat 64 (2 ^ 31 + j)) (hep : ld64 C m MEPc = some ep) :
    ∃ u, ld64 C m (nbA j) = some u ∧ ((u ^^^ ep) >>> (32 : Nat) = 0 → ∃ ty2, ty'.pool.ms.at_.Le ty2.pool.ms.at_ ∧ VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty2 m φ sp mp ∧
      RefM ty2.pool.ms.at_ I fs (u ^^^ ep) (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)) := by
  obtain ⟨ty2, ep', sh, g1, g2, hW⟩ := h.view H
  have eEP := MEPc_nat
  have aN := nbA_nat (j := j) (by omega)
  obtain rfl : ep = ep' := by
    have := hW.epc; rw [VM.ld64 (by omega), hep] at this; exact Option.some.inj this
  obtain ⟨u, u1, u2⟩ := hW.dyn.nb j (by omega)
  refine ⟨u, by rw [VM.ld64 (by omega)] at u1; exact u1, fun q => ⟨ty2, g1, g2, ?_⟩⟩
  have hin := ep_test.mp q
  obtain ⟨n, i, z, n1, n2, -, n4, n5, n6⟩ := u2 hin
  have hP := g2.pre
  obtain rfl : n = a := hP.N_inj (by rw [← hP.nsz.1]; exact n1) (by rw [← hP.nsz.1]; exact ha) (n2.trans hN.symm)
  rw [NM.clo_closed hc.1 hc.2 (fs.atoms.inst ii) (fs.atoms.inst 0) l []]
  exact .cell n4 (BitVec.eq_of_toNat_eq (by rw [ep_low hW.ep1 hin, n5, cref_toNat (by omega)])) n6

/-- **The table of the constants without levels.** -/
theorem VSt.cval (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) {c : Nat} (hc : c < 2 ^ 27) (τ : MSt) :
    ∃ u g, ld64 C m (105226698752 + nw c <<< (3 : Nat)) = some u ∧ ld64 C m 68719477936 = some g ∧ ((u ^^^ g) >>> (32 : Nat) = 0 → RefM τ I fs (u ^^^ g) (.const (fs.atoms.name c) [])) := by
  have hP := h.pre
  obtain ⟨cells, hq, -⟩ := hP.far
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hq.evm.kv
  obtain ⟨k5, k6⟩ := k4 c hc
  have eK := KVE_toNat hc
  have eG := GEP_nat
  have dK : C.dom (KVE c) = true := hq.evc.dom _ (by omega) (.inr (.inr (.inl (by unfold AreaK; omega))))
  have dG : C.dom GEP = true := hq.evc.dom _ (by decide) (.inr (.inr (.inr (.inr (.inr rfl)))))
  have rK : VM m sp mp (KVE c) = m (KVE c) := VM.far (by omega)
  have rG : VM m sp mp GEP = m GEP := VM.far (by omega)
  dsimp only at k1 k2 k3 k5 k6
  rw [rK, rG] at k5 k6; rw [rG] at k1 k2 k3
  refine ⟨m (KVE c), m GEP, by show ld64 C m (KVE c) = _; unfold ld64; rw [ite_eq_left dK], by show ld64 C m GEP = _; unfold ld64; rw [ite_eq_left dG], fun q => ?_⟩
  cases hv : NM.assoc c fs.c.cval with
  | none => exact absurd q (gen_ne (k5 hv) k1)
  | some v =>
    obtain ⟨v1, v2⟩ := k6 v hv
    obtain ⟨v3, v4⟩ := hP.cok.cval _ (NM.assoc_mem hv)
    rw [← v4]
    refine .val v3 ?_
    have h32 := (hP.ref32 (.val v3 rfl : RefM τ I fs (I.V v) _)).1
    have hin : InEp (m GEP) (m (KVE c)) := ep_test.mp q
    apply BitVec.eq_of_toNat_eq
    rw [ep_low k1 hin, v2, BitVec.toNat_or, Nat.or_mod_two_pow, k1, Nat.or_zero, Nat.mod_eq_of_lt h32]

/-- A word below the registers' words is stored: the same with them. -/
theorem VM.st32 {a x : W} (h4 : a.toNat % 4 = 0) (h : a.toNat < 68719477760 ∨ 68719479304 ≤ a.toNat) (h' : st32 C m a x = some m') : st32 C (VM m sp mp) a x = some (VM m' sp mp) := by
  have q8 := Memo.align8_toNat a
  have hne : VM m sp mp (align8 a) = m (align8 a) := VM.far (by omega)
  rw [st32_eq C m x h4] at h'
  rw [st32_eq C _ x h4, hne]
  split at h'
  · rename_i c; rw [ite_eq_left c]
    obtain rfl := Option.some.inj h'
    refine congrArg some (funext fun q => ?_)
    by_cases e : q = align8 a
    · rw [e, upd1_self, VM.far (by omega), upd1_self]
    · rw [upd1_ne _ _ e]; exact (VM.of (upd1_ne _ _ e)).symm
  · exact nomatch h'

/-- **A push.** -/
theorem VSt.push (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) {ws : List W} (hS : Stk C m sp ws) {x : W} (hx : x.toNat < 2 ^ 32) (hsp : sp.toNat < SSE) :
    ∃ m', st32 C m sp x = some m' ∧ VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m' φ (sp + 4) mp ∧ Stk C m' (sp + 4) (x :: ws) ∧ ∀ q, ¬ AreaT q → m' q = m q := by
  have ht := h.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hlo := ht.lo
  have hal := ht.al
  have q8 := Memo.align8_toNat sp
  obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := m) x hal (H.dom _ (by omega) (by omega) (by omega))
  rw [lo32_small hx] at r1
  have e4 : (sp + 4).toNat = sp.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
  have ho : ∀ q, ¬ AreaT q → m1 q = m q := fun q hq => r3 q fun e => hq (by unfold AreaT; rw [e]; omega)
  have hk : Keep C sp m m1 := fun a a1 a2 a3 => r2 a a2 (ne_of_toNat (by omega))
  refine ⟨m1, r0, ⟨h.lt, by rw [e4]; have := h.bs; omega, fun ck => ?_⟩, hS.push hal hk r1 e4, ho⟩
  obtain ⟨m2, g1, -, -, -, g5⟩ := (h.st ck).pre.push (Sx := Sx) (v0 := v0) (kb := sp) (a := sp) H.env hal hlo (by omega) (Nat.le_refl _) x
  have g1 : st32 C (VM m sp mp) sp x = some m2 := g1
  rw [VM.st32 hal (by omega) r0] at g1; obtain rfl := Option.some.inj g1
  have g6 := g5 (⟨VM m1 sp mp, ck, φ⟩ : St σ) rfl rfl
  obtain ⟨g7, -⟩ := g6.pre.top (Sx := Sx) (v0 := v0) (kb := sp) (b' := sp + 4) (s' := (⟨VM m1 (sp + 4) mp, ck, φ⟩ : St σ)) H.env ⟨by omega, by omega, by omega⟩ VM.top.symm rfl
  exact ((h.st ck).trans g6 h.bs).trans g7 h.bs

/-- **A node**, read without the registers' words. -/
theorem VSt.node (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ t r, ld8 C m (I.N a <<< (4 : Nat) + 12) = some t ∧ RowIs fs.nodes a r ∧ NRow C m I nn (I.N a) r ∧ (∀ m ∈ r.kids, m < a) ∧ absN fs.atoms fs.nodes a = absNRow fs.atoms (absN fs.atoms fs.nodes) r ∧
      (t = 4 ↔ ∃ f x hd, r = .app f x hd) ∧ (t = 1 ↔ ∃ i, r = .bvar i) ∧ (t = 3 → ∃ c ls, r = .const c ls) ∧ (t = 8 → ∃ x, r = .lit 2 x) := by
  obtain ⟨t, r, h1, h2, h3, h4⟩ := node_tag h.pre ha
  have h32 := h.pre.N32 (n := a) (by rw [← h.pre.nsz.1]; exact ha)
  have e : (I.N a <<< (4 : Nat) + 12).toNat = 16 * (I.N a).toNat + 12 := by rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (12 : W).toNat = 12 from rfl]; omega
  exact ⟨t, r, (VM.ld8 (by omega)).symm.trans h1, h2, h3.agree h32 fun q hq => (VM.far (by omega)).symm, h4⟩

theorem VSt.mask (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ w fl, ld32 C m (I.N a <<< (2 : Nat)) = some w ∧ ld8 C m (I.N a <<< (4 : Nat) + 13) = some fl ∧ (w = 0 → fl &&& 1 = 0 → ClosedN fs a) := by
  obtain ⟨w, fl, h1, h2, h3, h4⟩ := h.pre.maskRd ha
  have h32 := h.pre.N32 (n := a) (by rw [← h.pre.nsz.1]; exact ha)
  have e : (I.N a <<< (4 : Nat) + 13).toNat = 16 * (I.N a).toNat + 13 := by rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (13 : W).toNat = 13 from rfl]; omega
  have e' : (I.N a <<< (2 : Nat)).toNat = 4 * (I.N a).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  exact ⟨w, fl, (VM.ld32 (by omega) (by omega)).symm.trans h1, (VM.ld8 (by omega)).symm.trans h2, fun q1 q2 => ⟨h4.mp q2, h3 q1⟩⟩

set_option maxRecDepth 8000 in
/-- **The walk along the chunks of an environment**: the reference of the variable `k`, or 0. -/
theorem chunk_walk {σm : MSt} {ep sh : W} (hW : MW C σm mp ep sh (VM m sp mp) I fs) (hm : s1.mem = m) {c k : W} {ii : Nat} {l : List Val} (hc : EnvM σm I fs c ii l) (hF : ∀ f, f < fs.frames.size → 2 ^ 31 ≤ (I.F f).toNat ∧ (I.F f).toNat < 2 ^ 32)
    {R : List W} {Q : SR → St σ → Prop} (hQ : ∀ s2 c' r k', s2.mem = m → s2.ffi = s1.ffi → s2.clock ≤ s1.clock → (r = 0 ∨ RefM σm I fs r (slot l k.toNat)) → Q (.norm (c' :: r :: k' :: R)) s2) :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 >>> (30 : Nat) = 1 then 1 else 0))
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat) + 4)) fun v =>
        PM.popS (fun vs => vs.tail.tail) ((if x.getD 2 0 < v then PM.ev (fun x_1 => ld32 C x_1.mem (265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat) + 12 + (v - 1 - x.getD 2 0) <<< (2 : Nat))) fun v_5 =>
          PM.pure (SR.brk (v :: (265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat)) :: x.set 1 v_5)) else PM.pure (SR.norm (v :: (265214230528 + (x.getD 0 0 &&& 1073741823) <<< (3 : Nat)) :: x))).seqS
          fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 8)) fun v => PM.pure (SR.norm ((x.set 4 (x.getD 4 0 - x.getD 0 0)).set 2 v)))) (c :: 0 :: k :: R)) Q X s1 := by
  refine wp_while (fun ys s2 => s2.mem = m ∧ s2.ffi = s1.ffi ∧ s2.clock ≤ s1.clock ∧ ∃ c1 k1 i1 l1, ys = c1 :: 0 :: k1 :: R ∧ EnvM σm I fs c1 i1 l1 ∧ slot l1 k1.toNat = slot l k.toNat) ?_ ⟨hm, rfl, Nat.le_refl _, c, k, ii, l, rfl, hc, rfl⟩
  rintro ys s2 ⟨e1, e2, e3, c1, k1, i1, l1, rfl, hc1, hsl⟩
  refine ⟨if c1 >>> (30 : Nat) = 1 then 1 else 0, rfl, fun _ => hQ s2 c1 0 k1 e1 e2 e3 (.inl rfl), fun q => ?_⟩
  have q : c1 >>> (30 : Nat) = 1 := Classical.byContradiction fun d => q (ite_eq_right d)
  obtain ⟨q1, q2⟩ := is_cell.mp q
  have hhi := hW.hi
  cases hc1 with
  | nil h0 => rw [h0] at q1; exact absurd q1 (by decide)
  | @frame f fr hf h0 => rw [h0] at q1 q2; have := hF f (Array.getElem?_eq_some_iff.mp hf).1; omega
  | @chunk i _ _ z hi h0 h1 hσ =>
    subst h0
    obtain ⟨⟨es, p, jj, l0, Es, a0, a1, a2, a3, b1, b2, b3, b4, b5, b6, -⟩, r1, r2, r3⟩ := hW.at hσ
    have r3 : i + z ≤ mp := r3
    have hel := b4.1
    have rd : ∀ d, d < 2 * z → ld32 C (VM m sp mp) (MA i d) = ld32 C m (MA i d) := fun d hd => by
      have := MA_toNat (i := i) (k := d) (by omega); exact VM.ld32 (by omega) (by omega)
    have hn : (nw es.length).toNat = es.length := nw_toNat (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [madr hi, MA4 hi, MA12 hi]
    refine wp_ev (a := nw es.length) (by show ld32 C s2.mem _ = _; rw [e1, ← rd 1 (by omega)]; exact a1) (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_)))
    · have q : k1.toNat < es.length := by have : k1.toNat < (nw es.length).toNat := q; rwa [hn] at this
      obtain ⟨w, w1, w2⟩ := b4.get (j := es.length - 1 - k1.toNat) (by omega)
      have ea : nw es.length - 1 - k1 = nw (es.length - 1 - k1.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [nw_toNat (by omega), BitVec.toNat_sub, BitVec.toNat_sub, hn, show (1 : W).toNat = 1 from rfl]; omega
      rw [ea, MA_idx (by omega)]
      refine wp_ev (a := w) (by show ld32 C s2.mem _ = _; rw [e1, ← rd _ (by omega)]; exact a3 _ w w1) (wp_pure ?_)
      refine hQ s2.dec _ w k1 e1 e2 (Nat.le_trans (Nat.sub_le _ _) e3) (w2.imp And.left fun w2 => ?_)
      rw [← hsl, b6, slot_append_left (by rw [List.length_reverse]; omega), slot_rev (by omega), ← hel]; exact w2
    · have q : es.length ≤ k1.toNat := by
        have : ¬ k1.toNat < (nw es.length).toNat := q
        rw [hn] at this; omega
      show wp (PM.ev (fun x_1 => ld32 C x_1.mem (MA i 0 + 8)) _) _ _ _
      rw [MA8 hi]
      refine wp_ev (a := p) (by show ld32 C s2.mem _ = _; rw [e1, ← rd 2 (by omega)]; exact a2) (wp_pure ⟨e1, e2, Nat.le_trans (Nat.sub_le _ _) e3, p, k1 - nw es.length, jj, l0, rfl, b5, ?_⟩)
      rw [← hsl, b6, slot_append_right (by rw [List.length_reverse]; omega), List.length_reverse, ← hel]
      congr 1
      rw [BitVec.toNat_sub, hn]; omega
end
end ConPanqueque.Lift.Stores
