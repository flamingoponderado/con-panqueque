import ConPanqueque.Lift.Trial.McVirt

/-!
# Trial: the arguments of an application spine (`m_args1`, `m_args`)
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)

variable {σ : Type}

/-- The references `ws` denote the closures of the nodes `as`, one by one. -/
inductive ArV (σm : MSt) (I : IdMap) (fs : State) (i : NM.Inst) (l : List Val) : List W → List Nat → Prop
  | nil : ArV σm I fs i l [] []
  | cons {w : W} {a : Nat} {ws : List W} {as : List Nat} : RefR (clo (absN fs.atoms fs.nodes a) i l) w σm I fs → ArV σm I fs i l ws as → ArV σm I fs i l (w :: ws) (a :: as)

section
variable {σ1 σ2 : MSt} {I : IdMap} {fs : State} {i : NM.Inst} {l : List Val} {ws : List W} {as : List Nat}

theorem RefR.up {V : Val} {x : W} (h : RefR V x σ1 I fs) (hs : σ1.Le σ2) (hwf : fs.WF) : RefR V x σ2 I fs := by
  obtain ⟨R, h1, h2⟩ := h; exact ⟨R, h1.mono hs (fun _ _ => rfl) (.refl fs) hwf, h2⟩

theorem ArV.up (h : ArV σ1 I fs i l ws as) (hs : σ1.Le σ2) (hwf : fs.WF) : ArV σ2 I fs i l ws as := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.up hs hwf) ih

theorem ArV.len (h : ArV σ1 I fs i l ws as) : ws.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

/-- One reference is replaced by another for the same node. -/
theorem ArV.set (h : ArV σ1 I fs i l ws as) {j a : Nat} {w : W} (ha : as[j]? = some a) (hw : RefR (clo (absN fs.atoms fs.nodes a) i l) w σ1 I fs) : ArV σ1 I fs i l (ws.set j w) as := by
  induction h generalizing j with
  | nil => exact nomatch ha
  | cons h1 h2 ih =>
    cases j with
    | zero => obtain rfl := Option.some.inj ha; exact .cons hw h2
    | succ j => exact .cons h1 (ih ha)

theorem ArV.get (h : ArV σ1 I fs i l ws as) {j a : Nat} (ha : as[j]? = some a) : ∃ w, ws[j]? = some w ∧ RefR (clo (absN fs.atoms fs.nodes a) i l) w σ1 I fs := by
  induction h generalizing j with
  | nil => exact nomatch ha
  | cons h1 h2 ih =>
    cases j with
    | zero => obtain rfl := Option.some.inj ha; exact ⟨_, rfl, h1⟩
    | succ j => exact ih ha

theorem ArV.vals (h : ArV σ1 I fs i l ws as) : ∃ Vs, RefsM σ1 I fs ws Vs ∧ ∀ env, EnvAt env fs → Eqvs env (as.map fun a => clo (absN fs.atoms fs.nodes a) i l) Vs := by
  induction h with
  | nil => exact ⟨[], ⟨rfl, fun j w V q => nomatch q⟩, fun _ _ => .nil⟩
  | cons h1 _ ih =>
    obtain ⟨R, r1, r2⟩ := h1
    obtain ⟨Vs, v1, v2⟩ := ih
    refine ⟨R :: Vs, ⟨by rw [List.length_cons, List.length_cons, v1.1], fun j w V q1 q2 => ?_⟩, fun env q => .cons (r2 env q) (v2 env q)⟩
    cases j with
    | zero => obtain rfl := Option.some.inj q1; obtain rfl := Option.some.inj q2; exact r1
    | succ j => exact v1.2 j w V q1 q2

/-- **The closure of a spine** is the closure of its head at the closures of its arguments. -/
theorem spine_eqv {env : ConLeche.Env} (hwf : fs.WF) {n hd : Nat} (h : Spn fs.nodes n hd as) :
    Eqv env (clo (absN fs.atoms fs.nodes n) i l) (.app (clo (absN fs.atoms fs.nodes hd) i l) (as.reverse.map fun a => clo (absN fs.atoms fs.nodes a) i l)) := by
  induction h with
  | nil n => exact NM.eqv_nil_app _
  | @cons n f a hh h e as h1 h2 _ ih =>
    have e1 : absN fs.atoms fs.nodes n = .app (absN fs.atoms fs.nodes f) (absN fs.atoms fs.nodes a) := by rw [NM.L2.absN_eq (hwf.nodes.kids n e h1) h1, h2]; rfl
    rw [e1, List.reverse_cons, List.map_append]
    exact (NM.clo_app _ _ _ _).trans ((NM.Eqv.app ih (.refl _)).trans (NM.eqv_app_app _ _ _))

theorem ArV.eq (h : ArV σ1 I fs i l ws as.reverse) (hwf : fs.WF) {n hd : Nat} (hs : Spn fs.nodes n hd as) :
    ∃ Vs, RefsM σ1 I fs ws Vs ∧ FEqv fs (clo (absN fs.atoms fs.nodes n) i l) (.app (clo (absN fs.atoms fs.nodes hd) i l) Vs) := by
  obtain ⟨Vs, v1, v2⟩ := h.vals
  exact ⟨Vs, v1, fun env q => (spine_eqv hwf hs).trans (NM.Eqv.app (.refl _) (v2 env q))⟩
end

/-- The words that the argument loops write. -/
def ArgA (q : W) : Prop := AreaT q ∨ (265214230528 ≤ q.toNat ∧ q.toNat < 271656681472)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot' : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot' S).A} {ty ty' : Gh} {b sp sp' : W} {s s1 : St σ} {I : IdMap} {fs : State} {mp mp' : Nat} {m m' : W → W} {φ : HolFfiState σ}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {n ii hd : Nat} {l : List Val} {ws vs : List W} {as : List Nat}

/-- **The state of an argument loop**: `sp` and `mp` are in registers, `m` is the memory. -/
structure ArS (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot' : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot' S).A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat)
    (b : W) (ty : Gh) (s : St σ) (I : IdMap) (fs : State) (n ii : Nat) (l : List Val) (ws : List W) (ty' : Gh) (m : W → W) (sp : W) (mp : Nat) (vs : List W) (as : List Nat) (hd : Nat) : Prop where
  v : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m s.ffi sp mp
  stk : Stk C m sp (vs ++ ws)
  len : sp.toNat = b.toNat + 4 * vs.length
  rf : ArV ty'.pool.ms.at_ I fs (fs.atoms.inst ii) l vs as.reverse
  spn : Spn fs.nodes n hd as
  hh : hd < fs.nodes.size
  le : ty.pool.ms.at_.Le ty'.pool.ms.at_
  fr : ∀ q, ¬ ArgA q → m q = s.mem q

/-- A reference for the node `a` was made. -/
structure NewR (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot' : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot' S).A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat)
    (b : W) (ty : Gh) (s : St σ) (I : IdMap) (fs : State) (ii : Nat) (l : List Val) (ty' : Gh) (m : W → W) (sp : W) (a : Nat) (r : W) (ty2 : Gh) (m2 : W → W) (mp2 : Nat) : Prop where
  v : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty2 m2 s.ffi sp mp2
  le : ty'.pool.ms.at_.Le ty2.pool.ms.at_
  fr : ∀ q : W, ¬ (265214230528 ≤ q.toNat ∧ q.toNat < 271656681472) → m2 q = m q
  rf : RefR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) r ty2.pool.ms.at_ I fs

/-- **What an argument loop gives back**: the node it came to, and the arguments above it on the stack. -/
def ArgsR (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot' : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot' S).A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat)
    (b : W) (ty : Gh) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (n ii : Nat) (l : List Val) (ws : List W) (w : W) (s' : St σ) : Prop :=
  ∃ ty' sp hd vs as, w = I.N hd ∧ hd < fs.nodes.size ∧ MStep (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty m φ I fs ty' sp s' I fs ∧ Stk C s'.mem sp (vs ++ ws) ∧ sp.toNat = b.toNat + 4 * vs.length ∧
    ArV ty'.pool.ms.at_ I fs (fs.atoms.inst ii) l vs as.reverse ∧ Spn fs.nodes n hd as

theorem ArS.start (h : MPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) (hl : mp < 2 ^ 32) (hp : ld64 C s.mem MPc = some (nw mp)) (hS : Stk C s.mem b ws) (hn : n < fs.nodes.size) :
    ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty s.mem b mp [] [] n :=
  ⟨.start h hl hp, hS, rfl, .nil, .nil _, hn, fun _ _ q => q, fun _ _ => rfl⟩

theorem ArS.pin (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) {a : Nat} {r : W} {R : Val} (h1 : RefM ty'.pool.ms.at_ I fs r R) (h2 : FEqv fs (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l) R) :
    NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' m sp a r ty' m mp := ⟨h.v, fun _ _ q => q, fun _ _ => rfl, R, h1, h2⟩

/-- **A cell under the environment.** -/
theorem ArS.open (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) (hmp : mp < 520093696) {a : Nat} {e : W} (ha : a < fs.nodes.size)
    (he : EnvM ty.pool.ms.at_ I fs e ii l) :
    C.dom (MA mp 0) = true ∧ C.dom (MA mp 2) = true ∧ ∃ ty2, NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' m sp a (cref mp) ty2 (upd1 (upd1 m (MA mp 0) (I.N a <<< (32 : Nat))) (MA mp 2) e) (mp + 2) := by
  have hlo : 229376 ≤ mp := by obtain ⟨_, _, _, -, -, hW⟩ := h.v.view H; exact hW.lo
  have a0 := MA_toNat (i := mp) (k := 0) (by omega)
  have a2 := MA_toNat (i := mp) (k := 2) (by omega)
  refine ⟨H.dom _ (by omega) (by omega) (by omega), H.dom _ (by omega) (by omega) (by omega), ?_⟩
  have hu : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → upd1 (upd1 m (MA mp 0) (I.N a <<< (32 : Nat))) (MA mp 2) e q = m q := fun q hq => by
    rw [upd1_ne _ _ fun x => hq (by subst x; omega), upd1_ne _ _ fun x => hq (by subst x; omega)]
  obtain ⟨ty2, g1, g2, g3⟩ := h.v.cell H hmp (a := a) (ii := ii) (l := l) (.inl rfl) ha (he.up h.le h.v.pre.wf) (by rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]; exact (BitVec.or_zero).symm) (upd1_self _ _ _) hu
  exact ⟨ty2, g2, g1, fun q hq => hu q (by omega), _, g3, .refl _ _⟩

/-- **A cell of a closed node.** -/
theorem ArS.closed (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) (hmp : mp < 520093696) {a j : Nat} {ep : W} (ha : a < fs.nodes.size)
    (hc : ClosedN fs a) (hj : j < 2 ^ 27) (hN : I.N a = BitVec.ofNat 64 (2 ^ 31 + j)) (hep : ld64 C m MEPc = some ep) :
    C.dom (MA mp 0) = true ∧ C.dom (MA mp 2) = true ∧ C.dom (nbA j) = true ∧
      ∃ ty2, NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' m sp a (cref mp) ty2 (upd1 (upd1 (upd1 m (nbA j) (ep ||| cref mp)) (MA mp 0) (I.N a <<< (32 : Nat) ||| 4)) (MA mp 2) 0) (mp + 2) := by
  have hlo : 229376 ≤ mp := by obtain ⟨_, _, _, -, -, hW⟩ := h.v.view H; exact hW.lo
  have a0 := MA_toNat (i := mp) (k := 0) (by omega)
  have a2 := MA_toNat (i := mp) (k := 2) (by omega)
  have aN := nbA_nat (j := j) (by omega)
  refine ⟨H.dom _ (by omega) (by omega) (by omega), H.dom _ (by omega) (by omega) (by omega), H.dom _ (by omega) (by omega) (by omega), ?_⟩
  have hu : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → q ≠ nbA j → upd1 (upd1 (upd1 m (nbA j) (ep ||| cref mp)) (MA mp 0) (I.N a <<< (32 : Nat) ||| 4)) (MA mp 2) 0 q = m q := fun q hq hq' => by
    rw [upd1_ne _ _ fun x => hq (by subst x; omega), upd1_ne _ _ fun x => hq (by subst x; omega), upd1_ne _ _ hq']
  obtain ⟨ty2, g1, g2, g3⟩ := h.v.ncell H hmp (ii := ii) (l := l) ha hc hj hN hep (by rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]) (upd1_self _ _ _)
    (by rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]) hu
  exact ⟨ty2, g2, g1, fun q hq => hu q (by omega) fun x => hq (by subst x; omega), _, g3, .refl _ _⟩

/-- **The reference is pushed.** -/
theorem ArS.push (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) {a f hh : Nat} {r : W} {ty2 : Gh} {m2 : W → W} {mp2 : Nat}
    (hr : NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' m sp a r ty2 m2 mp2) (hd' : RowIs fs.nodes hd (.app f a hh)) (hf : f < fs.nodes.size) (hsp : sp.toNat < SSE) :
    r.toNat < 2 ^ 32 ∧ r ≠ 0 ∧ ∃ m3, st32 C m2 sp r = some m3 ∧ ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty2 m3 (sp + 4) mp2 (r :: vs) (as ++ [a]) f := by
  obtain ⟨R, r1, r2⟩ := hr.rf
  obtain ⟨r3, r4⟩ := hr.v.pre.ref32 r1
  refine ⟨r3, r4, ?_⟩
  have ht := hr.v.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hlo := ht.lo
  have hwf := hr.v.pre.wf
  have hk : Keep C sp m m2 := fun a a1 a2 a3 => Memo.ld32_congr a2 (hr.fr _ (by have := Memo.align8_toNat a; have : 143881404416 ≤ a.toNat := a1; omega))
  obtain ⟨m3, g1, g2, g3, g4⟩ := hr.v.push H (h.stk.keep ht.al hk (Nat.le_refl _)) r3 hsp
  have hl := h.len
  refine ⟨m3, g1, g2, g3, ?_, ?_, h.spn.snoc hd', hf, h.le.trans hr.le, fun q hq => ?_⟩
  · rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl, List.length_cons]; omega
  · rw [List.reverse_append]; exact .cons ⟨R, r1, r2⟩ (h.rf.up hr.le hwf)
  · rw [g4 q fun c => hq (.inl c), hr.fr q fun c => hq (.inr c)]; exact h.fr q hq

/-- **The registers are stored.** -/
theorem ArS.fin (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) {s' : St σ} (h1 : s'.mem = upd1 (upd1 m GSS sp) MPc (nw mp)) (h2 : s'.ffi = s.ffi) :
    ArgsR hctx hD hX slot' S T Sx nn v0 b ty s.mem s.ffi I fs n ii l ws (I.N hd) s' := by
  have hm : s' = ⟨VM m sp mp, s'.clock, s.ffi⟩ := by rw [← VM.stored, ← h1, ← h2]
  have ht := h.v.pre.top
  have eB : SSBn = 143881404416 := rfl
  have hlo := ht.lo
  refine ⟨ty', sp, hd, vs, as, rfl, h.hh, by rw [hm]; exact h.v.st _, ?_, h.len, h.rf, h.spn⟩
  rw [hm]
  exact h.stk.keep (kb := sp) ht.al (fun a a1 a2 a3 => VM.ld32 a2 (.inr (by have : 143881404416 ≤ a.toNat := a1; omega))) (Nat.le_refl _)

theorem ArS.view (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) :
    ∃ ty2 ep sh, ty'.pool.ms.at_.Le ty2.pool.ms.at_ ∧ ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty2 m sp mp vs as hd ∧ MW C ty2.pool.ms.at_ mp ep sh (VM m sp mp) I fs := by
  obtain ⟨ty2, ep, sh, h1, h2, h3⟩ := h.v.view H
  exact ⟨ty2, ep, sh, h1, ⟨h2, h.stk, h.len, h.rf.up h1 h2.pre.wf, h.spn, h.hh, h.le.trans h1, h.fr⟩, h3⟩

/-- The node of a spine: its function and its argument. -/
theorem ArS.app (h : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' m sp mp vs as hd) {t : W} {r : NRec} (h2 : RowIs fs.nodes hd r) (h3 : NRow C m I nn (I.N hd) r) (h4 : ∀ m ∈ r.kids, m < hd) (h5 : t = 4 ↔ ∃ f x k, r = .app f x k) (ht : t = 4) :
    ∃ f a k, RowIs fs.nodes hd (.app f a k) ∧ f < fs.nodes.size ∧ a < fs.nodes.size ∧ ld32 C m (I.N hd <<< (4 : Nat)) = some (I.N f) ∧ ld32 C m (I.N hd <<< (4 : Nat) + 4) = some (I.N a) := by
  obtain ⟨f, a, k, rfl⟩ := h5.mp ht
  obtain ⟨-, w1, w2, -⟩ := h3
  exact ⟨f, a, k, h2, Nat.lt_trans (h4 f (by simp [NRec.kids])) h.hh, Nat.lt_trans (h4 a (by simp [NRec.kids])) h.hh, w1, w2⟩

theorem node_mem (h : VSt hctx hD hX slot' S T Sx nn v0 b ty s I fs ty' m φ sp mp) {a : Nat} (ha : a < fs.nodes.size) {x : W} (hx : (I.N a <<< (4 : Nat)).toNat ≤ x.toNat ∧ x.toNat < (I.N a <<< (4 : Nat)).toNat + 16) : ¬ ArgA x := by
  have h32 := h.pre.N32 (n := a) (by rw [← h.pre.nsz.1]; exact ha)
  have e : (I.N a <<< (4 : Nat)).toNat = 16 * (I.N a).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eB : SSBn = 143881404416 := rfl
  unfold ArgA AreaT; omega

theorem F_rng (h : EPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) : ∀ f, f < fs.frames.size → 2 ^ 31 ≤ (I.F f).toNat ∧ (I.F f).toNat < 2 ^ 32 := fun f hf => by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F1, hMa⟩ := hp.evm.mach
  obtain ⟨i0, i1, i2, i3⟩ := hMa.st.fr_id hf
  exact ⟨by omega, by omega⟩

set_option maxRecDepth 8000 in
/-- **`m_args1`.** -/
theorem args1_wp (Sx : Nat → NM.L2.Steps) (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) {e : W} (hn : n < fs.nodes.size) (he : EnvM ty.pool.ms.at_ I fs e ii l) (hS : Stk C s.mem b ws) :
    wp (Nm.l_m_args1 C (I.N n) e) (ArgsR hctx hD hX slot' S T Sx nn v0 b ty s.mem s.ffi I fs n ii l ws) X s := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hwf := h.pre.wf
  have hhi := hW.hi
  have epc := hW.epc
  have eEP := MEPc_nat
  have eB : SSBn = 143881404416 := rfl
  unfold Nm.l_m_args1
  show wp (Nm.s_m_args1 C _ _).1 _ _ _
  dsimp only [Nm.s_m_args1]
  refine wp_ev (by exact h.pre.ss.1) (wp_ev (by exact hmp) (wp_ev (by exact epc) (wp_retS (wp_seqI (fun ys s1 => s1.ffi = s.ffi ∧ ∃ ty' sp mp vs as hd, ys = [ep, nw mp, sp, I.N hd, e] ∧
    ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' s1.mem sp mp vs as hd) ?_ ?_))))
  · refine wp_while (fun ys s1 => s1.ffi = s.ffi ∧ ∃ ty' sp mp vs as hd, ys = [ep, nw mp, sp, I.N hd, e] ∧ ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' s1.mem sp mp vs as hd) ?_
      ⟨rfl, ty, b, mp, [], [], n, rfl, .start h (by omega) hmp hS hn⟩
    rintro ys s1 ⟨hf, ty', sp, mp, vs, as, hd, rfl, hA⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    have hA : ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' s1.dec.mem sp mp vs as hd := hA
    have hf : s1.dec.ffi = s.ffi := hf
    generalize s1.dec = s2 at hA hf ⊢
    have stay : s2.ffi = s.ffi ∧ ∃ ty' sp' mp' vs as hd', [ep, nw mp, sp, I.N hd, e] = [ep, nw mp', sp', I.N hd', e] ∧ ArS hctx hD hX slot' S T Sx nn v0 b ty s I fs n ii l ws ty' s2.mem sp' mp' vs as hd' := ⟨hf, ty', sp, mp, vs, as, hd, rfl, hA⟩
    obtain ⟨t, r, a1, a2, a3, a4, -, t4, -⟩ := hA.v.node hA.hh
    refine wp_ev (by exact a1) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure stay) fun q4 => wp_pure ?_)))
    obtain ⟨f, a, k, hrow, hfs, has, -, w2⟩ := hA.app a2 a3 a4 t4 (Classical.byContradiction q4)
    refine wp_seqS (wp_ite (fun _ => wp_pure stay) fun q5 => wp_pure ?_)
    have hsp : sp.toNat < SSE := Nat.lt_of_not_le fun c => q5 (show (148176367616 : W).toNat ≤ sp.toNat from c)
    refine wp_seqS (wp_ite (fun _ => wp_pure stay) fun q6 => wp_pure ?_)
    have hlt := hA.v.lt
    have hcap : mp < 520093696 := by
      have q : ¬ (520093696 : W).toNat ≤ (nw mp).toNat := q6
      rw [nw_toNat hlt, show (520093696 : W).toNat = 520093696 from rfl] at q; omega
    clear q5 q6
    refine wp_ev (by exact w2) ?_
    obtain ⟨t, r, b1, b2, b3, b4, b5, -, t1, t3, t8⟩ := hA.v.node has
    obtain ⟨x, hx⟩ : ∃ x, ld32 C s2.mem (I.N a <<< (4 : Nat)) = some x := by
      cases r <;> first | exact ⟨_, b3.2.1⟩ | exact ⟨_, b3.2.2.2.1⟩
    refine wp_ev (by exact b1) (wp_ev (by exact hx) (wp_popS (wp_seqI (fun ys s3 => s3.ffi = s.ffi ∧ ∃ r k' ty2 mp2, ys = [r, k', t, I.N a <<< (4 : Nat), I.N a, I.N hd <<< (4 : Nat), ep, nw mp2, sp, I.N hd, e] ∧
      NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' s2.mem sp a r ty2 s3.mem mp2) ?_ ?_)))
    · refine wp_ite (fun q1 => ?_) fun q1 => ?_
      · -- a variable
        obtain ⟨i, rfl⟩ := t1.mp q1
        obtain ⟨-, c2, c3⟩ := b3
        obtain rfl := Option.some.inj (hx.symm.trans c2)
        obtain ⟨ty3, ep3, sh3, hl3, hA3, hW3⟩ := hA.view H
        refine wp_popS (wp_seqS (chunk_walk hW3 rfl (he.up hA3.le hwf) (F_rng hA3.v.pre) ?_))
        intro s3 c' r k' e1 e2 _ hr
        refine wp_ite (fun _ => wp_pure ⟨e2.trans hf, ty', sp, mp, vs, as, hd, rfl, by rw [e1]; exact hA⟩) fun q0 => wp_pure ⟨e2.trans hf, r, k', ty3, mp, rfl, ?_⟩
        rw [e1]
        refine ⟨hA3.v, hl3, fun _ _ => rfl, _, hr.resolve_left q0, fun env _ => ?_⟩
        rw [b5, nw_toNat c3]; exact NM.clo_bvar i _ _
      refine wp_seqS (wp_ite (fun _ => wp_pure stay) fun q8 => wp_pure ?_)
      refine wp_seqI (fun ys s3 => s3 = s2 ∧ ∃ r, ys = [r, x, t, I.N a <<< (4 : Nat), I.N a, I.N hd <<< (4 : Nat), ep, nw mp, sp, I.N hd, e] ∧ (r = 0 ∨ NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' s2.mem sp a r ty' s2.mem mp)) ?_ ?_
      · have plain := (⟨rfl, 0, rfl, .inl rfl⟩ : s2 = s2 ∧ ∃ r, [0, x, t, I.N a <<< (4 : Nat), I.N a, I.N hd <<< (4 : Nat), ep, nw mp, sp, I.N hd, e] = [r, x, t, I.N a <<< (4 : Nat), I.N a, I.N hd <<< (4 : Nat), ep, nw mp, sp, I.N hd, e] ∧
          (r = 0 ∨ NewR hctx hD hX slot' S T Sx nn v0 b ty s I fs ii l ty' s2.mem sp a r ty' s2.mem mp))
        refine wp_ite (fun q3 => ?_) fun _ => wp_pure plain
        obtain ⟨c, ls, rfl⟩ := t3 q3
        obtain ⟨-, c1, c2, c3, c4⟩ := b3
        obtain rfl := Option.some.inj (hx.symm.trans c1)
        refine wp_ev (by exact c2) (wp_ite (fun q0 => ?_) fun _ => wp_pure plain)
        obtain rfl : ls = 0 := nw_inj (by omega) (by decide) q0
        obtain ⟨u, g, u1, u2, u3⟩ := hA.v.cval c3 ty'.pool.ms.at_
        refine wp_ev (by exact u1) (wp_ev (by exact u2) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure stay) fun q9 => wp_pure (wp_pure ⟨rfl, u ^^^ g, rfl, .inr (hA.pin (u3 (Classical.byContradiction q9)) fun env _ => ?_)⟩)))))
        have hab : absN fs.atoms fs.nodes a = .const (fs.atoms.name c) [] := by rw [b5]; show ConLeche.Expr.const _ (fs.atoms.lvls 0) = _; rw [hwf.atoms.lvls0]
        rw [hab]; exact NM.clo_const _ _ _ _
      rintro ys s3 ⟨rfl, r, rfl, hr⟩
      refine wp_ite (fun q0 => ?_) fun q0 => wp_pure ⟨hf, r, x, ty', mp, rfl, hr.resolve_left q0⟩
      obtain ⟨w, fl, m1, m2, m3⟩ := hA.v.mask has
      refine wp_ev (by exact m1) (wp_popS (wp_seqI (fun ys s4 => s4 = s3 ∧ ∃ cl : W, ys = [cl, r, x, t, I.N a <<< (4 : Nat), I.N a, I.N hd <<< (4 : Nat), ep, nw mp, sp, I.N hd, e] ∧ (cl = 0 ∨ ClosedN fs a)) ?_ ?_))
      · refine wp_ite (fun q1 => wp_ev (by exact m2) (wp_ite (fun q2 => wp_pure ⟨rfl, 1, rfl, .inr (m3 q1 q2)⟩) fun _ => wp_pure ⟨rfl, 0, rfl, .inl rfl⟩)) fun _ => wp_pure ⟨rfl, 0, rfl, .inl rfl⟩
      rintro ys s4 ⟨rfl, cl, rfl, hcl⟩
      have eMA : (265214230528 : W) + nw mp <<< (3 : Nat) = MA mp 0 := MA_zero (by omega)
      have eP2 : nw mp + 2 = nw (mp + 2) := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, nw_toNat hlt, nw_toNat (by omega), show (2 : W).toNat = 2 from rfl]; omega
      have ecr : nw mp ||| 1073741824 = cref mp := cref_or (by omega)
      refine wp_ite (fun _ => ?_) fun q1 => ?_
      · -- a cell under the environment
        obtain ⟨d0, d2, ty2, hN⟩ := hA.open H hcap has he
        refine wp_st64 (by show C.dom ((265214230528 : W) + nw mp <<< (3 : Nat)) = true; rw [eMA]; exact d0) (wp_st64 (by show C.dom ((265214230528 : W) + nw mp <<< (3 : Nat) + 8) = true; rw [eMA, MA8 (by omega)]; exact d2) (wp_pure ?_))
        simp only [List.getD_cons_zero, List.getD_cons_succ, eMA, MA8 (show mp < 2 ^ 29 by omega), eP2, ecr]
        exact ⟨hf, cref mp, x, ty2, mp + 2, rfl, hN⟩
      · obtain ⟨j, hj, hNj, hnb⟩ := H.node hA.v.pre has
        have hc := hcl.resolve_left q1
        have hep : ld64 C s4.mem MEPc = some ep := by
          unfold ld64 at epc ⊢; rw [hA.fr _ (by unfold ArgA AreaT; omega)]; exact epc
        obtain ⟨u, u1, u2⟩ := hA.v.nb H (ii := ii) (l := l) has hc hj hNj hep
        refine wp_ev (a := u) (by show ld64 C s4.mem ((269509197824 : W) + (I.N a &&& 268435455) <<< (3 : Nat)) = _; rw [hnb]; exact u1) (wp_ite (fun q2 => ?_) fun _ => ?_)
        · obtain ⟨ty2, g1, g2, g3⟩ := u2 q2
          exact wp_pure ⟨hf, u ^^^ ep, x, ty2, mp, rfl, g2, g1, fun _ _ => rfl, _, g3, .refl _ _⟩
        · obtain ⟨d0, d2, d3, ty2, hN⟩ := hA.closed H hcap has hc hj hNj hep
          refine wp_st64 (by show C.dom ((269509197824 : W) + (I.N a &&& 268435455) <<< (3 : Nat)) = true; rw [hnb]; exact d3) (wp_st64 (by show C.dom ((265214230528 : W) + nw mp <<< (3 : Nat)) = true; rw [eMA]; exact d0)
            (wp_st64 (by show C.dom ((265214230528 : W) + nw mp <<< (3 : Nat) + 8) = true; rw [eMA, MA8 (by omega)]; exact d2) (wp_pure ?_)))
          simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ, eMA, MA8 (show mp < 2 ^ 29 by omega), eP2, ecr, hnb]
          exact ⟨hf, cref mp, x, ty2, mp + 2, rfl, hN⟩
    · rintro ys s3 ⟨hf3, r, k', ty2, mp2, rfl, hN⟩
      obtain ⟨r1, r2, m3, g1, g2⟩ := hA.push H hN hrow hfs hsp
      refine wp_upd (m := m3) (by exact g1) ?_
      obtain ⟨-, r', -, c1, c2, -⟩ := g2.v.node hA.hh
      obtain rfl := c1.det hrow
      obtain ⟨-, w1, -⟩ := c2
      exact wp_ev (a := I.N f) (by exact w1) (wp_pure ⟨hf3, ty2, sp + 4, mp2, r :: vs, as ++ [a], f, rfl, g2⟩)
  rintro ys s1 ⟨hf, ty', sp, mp, vs, as, hd, rfl, hA⟩
  refine wp_st64 (H.dom GSS (by decide) (by decide) (by decide)) (wp_st64 (H.dom MPc (by decide) (by decide) (by decide)) (wp_pure ?_))
  exact hA.fin rfl hf

/-- **A node is marked as met once.** -/
theorem MW.once {p : MSt} {ep sh : W} (h : MW C p mp ep sh m I fs) (hwf : fs.WF) {j : Nat} {w0 : W} (hj : j < 2 ^ 27) (h0 : ld32 C m (tiA j) = some w0) (h2 : w0.toNat < 2) (hj' : ld32 C m' (tiA j) = some 1)
    (hi : ∀ t, t < 2 ^ 27 → t ≠ j → ld32 C m' (tiA t) = ld32 C m (tiA t)) (hu : ∀ q : W, ¬ (272193552384 ≤ q.toNat ∧ q.toNat < 272730423296) → m' q = m q) : MW C p mp ep sh m' I fs := by
  obtain ⟨top, t1, t2, t0, t3⟩ := h.fix.tl
  have eT := MTNc_num
  have hp : ∀ t, t < 2 ^ 27 → ld32 C m' (tpA t) = ld32 C m (tpA t) := fun t ht => by
    have := tpA_nat ht; have := Memo.align8_toNat (tpA t); exact Memo.ld32_congr (by omega) (hu _ (by omega))
  have t1' : ld64 C m' MTNc = some (nw top) := by unfold ld64 at t1 ⊢; rw [hu _ (by omega)]; exact t1
  refine h.lists hwf (fun q hq => hu q fun c => hq (.inl c)) ⟨top, t1', t2, t0, fun j' hj2 => ?_⟩ fun j1 j2 w1 w2 c2 b1 b2 b3 b4 b5 b6 b7 b8 => ?_
  · by_cases e : j' = j
    · subst e; exact ⟨1, hj', .inl (by decide)⟩
    rw [hi j' hj2 e]
    obtain ⟨w', a1, -⟩ := t3 j' hj2
    refine ⟨w', a1, ?_⟩
    rcases Nat.lt_or_ge w'.toNat 2 with x | x
    · exact .inl x
    obtain ⟨n', cw, b1, b2, b3, b4, -⟩ := h.fix.list t1 t2 hj2 a1 x
    exact .inr ⟨n', b1, b2, b3.words b4 (Nat.le_refl _) t2 fun t a _ => hp t a⟩
  · have ne : ∀ {j1 : Nat} {w1 : W}, ld32 C m' (tiA j1) = some w1 → 2 ≤ w1.toNat → j1 ≠ j := fun a1 a2 e => by
      subst e; rw [hj'] at a1; obtain rfl := Option.some.inj a1; exact absurd a2 (by decide)
    have e1 := ne b3 b5
    have e2 := ne b4 b6
    rw [hi j1 b1 e1] at b3; rw [hi j2 b2 e2] at b4
    rw [hp _ (h.fix.lt b2 b4 b6)] at b7
    exact h.fix.sp j1 j2 w1 w2 c2 b1 b2 b3 b4 b5 b6 b7 b8

theorem ArgsR.after {ty1 : Gh} {w : W} {s' : St σ} (h1 : MStep (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I fs) (h : ArgsR hctx hD hX slot' S T Sx nn v0 b ty1 s1.mem s1.ffi I fs n ii l ws w s') :
    ArgsR hctx hD hX slot' S T Sx nn v0 b ty s.mem s.ffi I fs n ii l ws w s' := by
  obtain ⟨ty', sp, hd, vs, as, h2, h3, h4, h5⟩ := h
  exact ⟨ty', sp, hd, vs, as, h2, h3, h1.trans h4 (Nat.le_refl _), h5⟩

theorem xor30 {w : W} {j : Nat} (hj : j < 2 ^ 27) (hw : w.toNat = 2 ^ 30 + j) : w ^^^ 3221225472 = BitVec.ofNat 64 (2 ^ 31 + j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, hw, show (3221225472 : W).toNat = 3 * 2 ^ 30 from rfl, BitVec.toNat_ofNat]
  have h1 : ((2 ^ 30 + j) ^^^ (3 * 2 ^ 30)) / 2 ^ 30 = 2 := by
    rw [Nat.xor_div_two_pow, show (2 ^ 30 + j) / 2 ^ 30 = 1 by omega, show (3 * 2 ^ 30) / 2 ^ 30 = 3 by omega]; rfl
  have h2 : ((2 ^ 30 + j) ^^^ (3 * 2 ^ 30)) % 2 ^ 30 = j := by
    rw [Nat.xor_mod_two_pow, show (2 ^ 30 + j) % 2 ^ 30 = j by omega, show (3 * 2 ^ 30) % 2 ^ 30 = 0 by omega, Nat.xor_zero]
  omega

theorem tpA_plus (t d : Nat) : tpA t + BitVec.ofNat 64 (4 * d) = tpA (t + d) := by
  unfold tpA; rw [← BitVec.ofNat_add]; congr 1; omega
theorem tpA_num {t : Nat} (h : t ≤ 2 ^ 27) : (tpA t).toNat = 273267294208 + 4 * t := by rw [tpA, BitVec.toNat_ofNat]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`m_args`.** -/
theorem args_wp (Sx : Nat → NM.L2.Steps) (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) {e : W} (hn : n < fs.nodes.size) (he : EnvM ty.pool.ms.at_ I fs e ii l) (hS : Stk C s.mem b ws) :
    wp (Nm.l_m_args C (I.N n) e) (ArgsR hctx hD hX slot' S T Sx nn v0 b ty s.mem s.ffi I fs n ii l ws) X s := by
  have hwf := h.pre.wf
  have ht := h.pre.top
  have eB : SSBn = 143881404416 := rfl
  have eS : SSE = 148176367616 := rfl
  have eEP := MEPc_nat
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  -- the plain way, from a later state
  have plain : ∀ (s1 : St σ) (ty1 : Gh), MStep (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I fs →
      wp ((Nm.l_m_args1 C (I.N n) e).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (ArgsR hctx hD hX slot' S T Sx nn v0 b ty s.mem s.ffi I fs n ii l ws)) X s1 := fun s1 ty1 q =>
    wp_call ((args1_wp (v0 := v0) Sx H q.pre.dec hn (he.up q.pm hwf) (hS.keep ht.al q.keep (Nat.le_refl _))).imp (fun w s2 r => wp_pure (ArgsR.after q r)) fun _ _ _ x => wp_throw x)
  obtain ⟨jn, hjn, hNn, -⟩ := H.node h.pre hn
  have enn : (I.N n).toNat = 2 ^ 31 + jn := by rw [hNn, BitVec.toNat_ofNat]; omega
  have eti : (272193552384 : W) + (I.N n &&& 134217727) <<< (2 : Nat) = tiA jn := by rw [tiA_node (by omega) (by omega), enn, Nat.add_sub_cancel_left]
  obtain ⟨w0, top, g1, g2, g3⟩ := H.list h.pre hW hn
  unfold Nm.l_m_args
  show wp (Nm.s_m_args C _ _).1 _ _ _
  dsimp only [Nm.s_m_args]
  refine wp_ev (by exact g1) (wp_retS (wp_seqI (fun ys s1 => ∃ ty1 li u top, ys = [li, u, I.N n, e] ∧ MStep (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I fs ∧ top ≤ 2 ^ 27 ∧ ListP C s1.mem I fs n li.toNat top) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨ty, w0, _, top, rfl, h.refl _, g2, g3.resolve_left q⟩
    refine wp_ite (fun q0 => ?_) fun _ => ?_
    · rw [eti] at g1 ⊢
      obtain ⟨m1, k1, k2, k3, k4⟩ := ti_st H.dom s.mem hjn (w := 1) (by decide)
      refine wp_upd (m := m1) (by exact k1) ((plain _ (ty.mpin ⟨σm, true⟩) ?_).imp (fun r s2 q => ?_) fun _ _ _ x => x)
      · have hW2 := hW.once hwf hjn g1 q k2 k3 k4
        exact LsS.step H h hle hmp ⟨rfl, fun a ha => k4 a fun c => ha (.inl c), hW2⟩
      · cases r <;> first | exact q | exact q.elim
    · refine wp_seqS (wp_call (?_ : wp (Fd C Nm.prog _ _) _ _ _))
      rw [Fd_mlist hctx]
      obtain ⟨tp, t1, t2, -, -⟩ := hW.fix.tl
      refine (list_wp Sx H h hle hmp s.clock s.dec n tp (by exact Nat.sub_le _ _) ⟨rfl, fun _ _ => rfl, hW⟩ hn t1 t2).imp ?_ fun _ _ _ x => wp_throw x
      rintro w s1 ⟨k1, k2⟩
      have hst := k1.step (Sx := Sx) (v0 := v0) H h hle hmp
      refine wp_pure (wp_ite (fun _ => ?_) fun q0 => wp_pure ?_)
      · refine (plain _ _ hst).imp (fun r s2 q => ?_) fun _ _ _ x => x
        cases r <;> first | exact q | exact q.elim
      obtain ⟨-, -, -, -, top', j', -, k3, k4, -⟩ := k2.resolve_left q0
      exact ⟨_, w, _, top', rfl, hst, k3, k4⟩
  clear g1 g2 g3 w0 top
  rintro ys s1 ⟨ty1, li, u, top, rfl, hst, h27, hL⟩
  have hP1 := hst.pre
  obtain ⟨h0, als, lws, cw, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, -, -⟩ := hL
  obtain ⟨L, hLi⟩ : ∃ L, L = li.toNat := ⟨_, rfl⟩
  rw [← hLi] at i2 i3 i8 i9 i12
  have e0 : (273267294208 : W) + li <<< (2 : Nat) = tpA L := by rw [hLi]; have := tpA_word (w := li) (k := 0) (by omega); exact (BitVec.add_zero _).symm.trans this
  have ecw : cw &&& 1073741823 = nw als.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1073741823 : W).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega), i10]
  have e2 : tpA L + 8 = tpA (L + 2) := tpA_plus _ 2
  have e3 : tpA (L + 2) + nw als.length <<< (2 : Nat) = tpA (L + 2 + als.length) := by
    rw [← tpA_plus (L + 2) als.length]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  obtain ⟨σ1, mp1, ep1, sh1, hle1, hW1, hmp1⟩ := hP1.open H.ma
  have hhi := hW1.hi
  simp only [List.getD_cons_zero, List.getD_cons_succ, e0]
  refine wp_ev (by exact i8) (wp_ev (by rw [show tpA L + 4 = tpA (L + 1) from tpA_plus _ 1]; exact i9) (wp_ev (by exact hP1.pre.ss.1) (wp_ev (by exact hmp1) ?_)))
  rw [ecw, e2, e3]
  refine wp_ite (fun _ => wp_popS ?_) fun q5 => wp_ite (fun _ => wp_popS ?_) fun q6 => wp_popS ?_
  · refine (plain _ _ hst).imp (fun r s2 q => ?_) fun _ _ _ x => x
    cases r <;> first | exact q | exact q.elim
  · refine (plain _ _ hst).imp (fun r s2 q => ?_) fun _ _ _ x => x
    cases r <;> first | exact q | exact q.elim
  have en4 : (nw als.length <<< (2 : Nat)).toNat = 4 * als.length := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have en2 : (nw als.length <<< (1 : Nat)).toNat = 2 * als.length := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have hsp : b.toNat + 4 * als.length < SSE := by
    have := ht.hi
    have q : ¬ (148176367616 : W).toNat ≤ (b + nw als.length <<< (2 : Nat)).toNat := q5
    rw [BitVec.toNat_add, en4, show (148176367616 : W).toNat = 148176367616 from rfl] at q; omega
  have hcap : mp1 + 2 * als.length < 520093696 := by
    have q : ¬ (520093696 : W).toNat ≤ (nw mp1 + nw als.length <<< (1 : Nat)).toNat := q6
    rw [BitVec.toNat_add, en2, nw_toNat (by omega), show (520093696 : W).toNat = 520093696 from rfl] at q; omega
  clear q5 q6 en4 en2
  have he1 := he.up hst.pm hwf
  have hS1 := hS.keep ht.al hst.keep (Nat.le_refl _)
  refine wp_seqI (fun ys s2 => s2.ffi = s1.ffi ∧ ∃ ty' sp mp' vs j hd, ys = [nw mp', sp, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + j), li, u, I.N n, e] ∧
    ArS hctx hD hX slot' S T Sx nn v0 b ty1 s1 I fs n ii l ws ty' s2.mem sp mp' vs (als.take j) hd ∧ j ≤ als.length ∧ mp' ≤ mp1 + 2 * j ∧ Spn fs.nodes hd h0 (als.drop j)) ?_ ?_
  · refine wp_while (fun ys s2 => s2.ffi = s1.ffi ∧ ∃ ty' sp mp' vs j hd, ys = [nw mp', sp, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + j), li, u, I.N n, e] ∧
      ArS hctx hD hX slot' S T Sx nn v0 b ty1 s1 I fs n ii l ws ty' s2.mem sp mp' vs (als.take j) hd ∧ j ≤ als.length ∧ mp' ≤ mp1 + 2 * j ∧ Spn fs.nodes hd h0 (als.drop j)) ?_
      ⟨rfl, ty1, b, mp1, [], 0, n, rfl, .start hP1 (by omega) hmp1 hS1 hn, Nat.zero_le _, Nat.le_refl _, i5⟩
    rintro ys s2 ⟨hf, ty', sp, mp', vs, j, hd, rfl, hA, hj, hm', hdr⟩
    refine ⟨if tpA (L + 2 + j) ≠ tpA (L + 2 + als.length) then 1 else 0, rfl, fun _ => ⟨hf, ty', sp, mp', vs, j, hd, rfl, hA, hj, hm', hdr⟩, fun q => ?_⟩
    have hjl : j < als.length := by
      have q : tpA (L + 2 + j) ≠ tpA (L + 2 + als.length) := Classical.byContradiction fun c => q (ite_eq_right c)
      rcases Nat.lt_or_ge j als.length with x | x
      · exact x
      · exact absurd (by rw [Nat.le_antisymm hj x]) q
    clear q
    have hA : ArS hctx hD hX slot' S T Sx nn v0 b ty1 s1 I fs n ii l ws ty' s2.dec.mem sp mp' vs (als.take j) hd := hA
    have hf : s2.dec.ffi = s1.ffi := hf
    generalize s2.dec = s3 at hA hf ⊢
    have stay : s3.ffi = s1.ffi ∧ ∃ ty0 sp0 mp0 vs0 j0 hd0, [nw mp', sp, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + j), li, u, I.N n, e] =
        [nw mp0, sp0, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + j0), li, u, I.N n, e] ∧
      ArS hctx hD hX slot' S T Sx nn v0 b ty1 s1 I fs n ii l ws ty0 s3.mem sp0 mp0 vs0 (als.take j0) hd0 ∧ j0 ≤ als.length ∧ mp0 ≤ mp1 + 2 * j0 ∧ Spn fs.nodes hd0 h0 (als.drop j0) := ⟨hf, ty', sp, mp', vs, j, hd, rfl, hA, hj, hm', hdr⟩
    obtain ⟨a, ha⟩ : ∃ a, als[j]? = some a := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨w, hw⟩ : ∃ w, lws[j]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have has : a < fs.nodes.size := i6 a (List.mem_of_getElem? ha)
    obtain ⟨er, er1, er2⟩ := i13 j w a hw ha
    have hdr' : als.drop j = a :: als.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hjl]; congr 1
      rw [List.getElem?_eq_getElem hjl] at ha; exact Option.some.inj ha
    rw [hdr'] at hdr
    obtain ⟨f, k, hrow, hSf⟩ := hdr.uncons
    have hfs : f < fs.nodes.size := by obtain ⟨e9, x1, x2⟩ := hrow; exact Nat.lt_trans (hwf.nodes.kids _ _ x1 f (by rw [x2]; simp [NRec.kids])) hA.hh
    have hvl : vs.length = j := by rw [hA.rf.len, List.length_reverse, List.length_take]; omega
    have hsl := hA.len
    have hsp' : sp.toNat < SSE := by omega
    have hcap' : mp' < 520093696 := by omega
    have hab : absN fs.atoms fs.nodes a = absNRow fs.atoms (absN fs.atoms fs.nodes) er.row := NM.L2.absN_eq (hwf.nodes.kids a er er1) er1
    obtain ⟨ja, hja, hNa, hnb⟩ := H.node hA.v.pre has
    have ena : (I.N a).toNat = 2 ^ 31 + ja := by rw [hNa, BitVec.toNat_ofNat]; omega
    have eMA : (265214230528 : W) + nw mp' <<< (3 : Nat) = MA mp' 0 := MA_zero (by omega)
    have eP2 : nw mp' + 2 = nw (mp' + 2) := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (2 : W).toNat = 2 from rfl]; omega
    have ecr : nw mp' ||| 1073741824 = cref mp' := cref_or (by omega)
    refine wp_ev (a := w) (by
      show ld32 C s3.mem (tpA (L + 2 + j)) = _
      have e9 := tpA_num (t := L + 2 + j) (by omega)
      have e8 := Memo.align8_toNat (tpA (L + 2 + j))
      rw [Memo.ld32_congr (m := s1.mem) (by omega) (hA.fr _ fun c => by unfold ArgA AreaT at c; omega)]
      exact i12 j w hw) (wp_popS (wp_seqI (fun ys s4 => s4.ffi = s1.ffi ∧ ∃ r k' ty2 mp2, ys = [r, k', nw mp2, sp, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + j), li, u, I.N n, e] ∧ mp2 ≤ mp' + 2 ∧
        NewR hctx hD hX slot' S T Sx nn v0 b ty1 s1 I fs ii l ty' s3.mem sp a r ty2 s4.mem mp2) ?_ ?_))
    · have k30 : (1073741824 : W).toNat = 2 ^ 30 := rfl
      have k31 : (2147483648 : W).toNat = 2 ^ 31 := rfl
      have k33 : (3221225472 : W).toNat = 3 * 2 ^ 30 := rfl
      refine wp_ite (fun q1 => ?_) fun q1 => ?_
      · -- a variable
        have q1 : w.toNat < 2 ^ 30 := q1
        obtain ⟨i, x1, x2, x3⟩ : ∃ i, er.row = .bvar i ∧ i < 2 ^ 30 ∧ w = nw i := by
          rcases er2 with x | ⟨-, -, x⟩ | ⟨-, x⟩ | ⟨c, -, x0, x⟩
          · exact x
          all_goals exfalso; have := congrArg BitVec.toNat x; first | (rw [BitVec.toNat_ofNat] at this; omega) | omega
        obtain ⟨ty3, ep3, sh3, hl3, hA3, hW3⟩ := hA.view H
        refine wp_popS (wp_seqS (chunk_walk hW3 rfl (he1.up hA3.le hwf) (F_rng hA3.v.pre) ?_))
        intro s4 c' r k' e1 e2 _ hr
        refine wp_ite (fun _ => wp_pure ⟨e2.trans hf, ty', sp, mp', vs, j, hd, rfl, by rw [e1]; exact hA, hj, hm', by rw [hdr']; exact hdr⟩) fun q0 => wp_pure ⟨e2.trans hf, r, k', ty3, mp', rfl, Nat.le_add_right _ _, ?_⟩
        rw [e1]
        refine ⟨hA3.v, hl3, fun _ _ => rfl, _, hr.resolve_left q0, fun env _ => ?_⟩
        rw [hab, x1, x3, nw_toNat (by omega)]; exact NM.clo_bvar i _ _
      have q1 : 2 ^ 30 ≤ w.toNat := Nat.le_of_not_lt q1
      refine wp_ite (fun q2 => ?_) fun q2 => ?_
      · have q2 : w.toNat < 3 * 2 ^ 30 := q2
        refine wp_ite (fun q3 => ?_) fun q3 => ?_
        · -- a cell under the environment
          have q3 : 2 ^ 31 ≤ w.toNat := q3
          obtain rfl : w = I.N a := by
            rcases er2 with ⟨i, -, x1, x⟩ | ⟨-, -, x⟩ | ⟨-, x⟩ | ⟨c, -, x0, x⟩
            · exfalso; rw [x, nw_toNat (by omega)] at q3; omega
            · exfalso; rw [x, BitVec.toNat_ofNat] at q3; omega
            · exact x
            · exfalso; rw [x, BitVec.toNat_ofNat] at q2; omega
          obtain ⟨d0, d2, ty2, hN⟩ := hA.open H hcap' has he1
          refine wp_st64 (by show C.dom ((265214230528 : W) + nw mp' <<< (3 : Nat)) = true; rw [eMA]; exact d0) (wp_st64 (by show C.dom ((265214230528 : W) + nw mp' <<< (3 : Nat) + 8) = true; rw [eMA, MA8 (by omega)]; exact d2) (wp_pure ?_))
          simp only [List.set_cons_zero, List.getD_cons_zero, List.getD_cons_succ, eMA, MA8 (show mp' < 2 ^ 29 by omega), eP2, ecr]
          exact ⟨hf, cref mp', _, ty2, mp' + 2, rfl, Nat.le_refl _, hN⟩
        · -- a closed node
          have q3 : w.toNat < 2 ^ 31 := Nat.lt_of_not_le q3
          obtain ⟨hc, hw1⟩ : ClosedN fs a ∧ w.toNat = 2 ^ 30 + ja := by
            rcases er2 with ⟨i, -, x1, x⟩ | ⟨-, x1, x⟩ | ⟨-, x⟩ | ⟨c, -, x0, x⟩
            · exfalso; rw [x, nw_toNat (by omega)] at q1; omega
            · exact ⟨x1, by rw [x, BitVec.toNat_ofNat, ena]; omega⟩
            · exfalso; rw [x] at q3; omega
            · exfalso; rw [x, BitVec.toNat_ofNat] at q2; omega
          have ewn : w ^^^ 3221225472 = I.N a := (xor30 hja hw1).trans hNa.symm
          have ewb : (269509197824 : W) + (w &&& 268435455) <<< (3 : Nat) = nbA ja := by
            rw [← hnb]; congr 2
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, BitVec.toNat_and, show (268435455 : W).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, hw1, ena]; omega
          have hep : ld64 C s3.mem MEPc = some ep1 := by
            have epc := hW1.epc
            unfold ld64 at epc ⊢; rw [hA.fr _ (by unfold ArgA AreaT; omega)]; exact epc
          obtain ⟨u1, y1, y2⟩ := hA.v.nb H (ii := ii) (l := l) has hc hja hNa hep
          refine wp_ev (by exact hep) (wp_ev (a := u1) (by show ld64 C s3.mem ((269509197824 : W) + (w &&& 268435455) <<< (3 : Nat)) = _; rw [ewb]; exact y1) (wp_ite (fun q4 => ?_) fun _ => ?_))
          · obtain ⟨ty2, g1, g2, g3⟩ := y2 q4
            exact wp_pure ⟨hf, u1 ^^^ ep1, w, ty2, mp', rfl, Nat.le_add_right _ _, g2, g1, fun _ _ => rfl, _, g3, .refl _ _⟩
          · obtain ⟨d0, d2, d3, ty2, hN⟩ := hA.closed H hcap' has hc hja hNa hep
            refine wp_st64 (by show C.dom ((269509197824 : W) + (w &&& 268435455) <<< (3 : Nat)) = true; rw [ewb]; exact d3) (wp_st64 (by show C.dom ((265214230528 : W) + nw mp' <<< (3 : Nat)) = true; rw [eMA]; exact d0)
              (wp_st64 (by show C.dom ((265214230528 : W) + nw mp' <<< (3 : Nat) + 8) = true; rw [eMA, MA8 (by omega)]; exact d2) (wp_pure ?_)))
            simp only [List.set_cons_zero, List.getD_cons_zero, List.getD_cons_succ, eMA, MA8 (show mp' < 2 ^ 29 by omega), eP2, ecr, ewb, ewn]
            exact ⟨hf, cref mp', _, ty2, mp' + 2, rfl, Nat.le_refl _, hN⟩
      · -- a constant
        have q2 : 3 * 2 ^ 30 ≤ w.toNat := Nat.le_of_not_lt q2
        obtain ⟨c, x1, x2, x3⟩ : ∃ c, er.row = .const c 0 ∧ c < 2 ^ 27 ∧ w.toNat = 3 * 2 ^ 30 + c := by
          rcases er2 with ⟨i, -, x1, x⟩ | ⟨-, x1, x⟩ | ⟨-, x⟩ | ⟨c, x1, x0, x⟩
          · exfalso; rw [x, nw_toNat (by omega)] at q1; omega
          · exfalso; rw [x, BitVec.toNat_ofNat] at q2; omega
          · exfalso; rw [x] at q2; omega
          · exact ⟨c, x1, x0, by rw [x, BitVec.toNat_ofNat]; omega⟩
        have ewc : w &&& 1073741823 = nw c := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (1073741823 : W).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega), x3]; omega
        obtain ⟨u1, g, u2, u3, u4⟩ := hA.v.cval x2 ty'.pool.ms.at_
        refine wp_ev (a := u1) (by show ld64 C s3.mem ((105226698752 : W) + (w &&& 1073741823) <<< (3 : Nat)) = _; rw [ewc]; exact u2) (wp_ev (by exact u3) (wp_ite (fun _ => wp_pure ?_) fun q9 => wp_pure ⟨hf, u1 ^^^ g, w, ty', mp', rfl, Nat.le_add_right _ _,
          hA.pin (u4 (Classical.byContradiction q9)) fun env _ => ?_⟩))
        · exact stay
        have hab : absN fs.atoms fs.nodes a = .const (fs.atoms.name c) [] := by rw [hab, x1]; show ConLeche.Expr.const _ (fs.atoms.lvls 0) = _; rw [hwf.atoms.lvls0]
        rw [hab]; exact NM.clo_const _ _ _ _
    · rintro ys s4 ⟨hf4, r, k', ty2, mp2, rfl, hmp2, hN⟩
      obtain ⟨-, -, m3, g1, g2⟩ := hA.push H hN hrow hfs hsp'
      refine wp_upd (m := m3) (by exact g1) (wp_pure ⟨hf4, ty2, sp + 4, mp2, r :: vs, j + 1, f, ?_, ?_, hjl, by omega, hSf⟩)
      · show [nw mp2, sp + 4, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + j) + 4, li, u, I.N n, e] = _
        rw [show tpA (L + 2 + j) + 4 = tpA (L + 2 + (j + 1)) from tpA_plus _ 1]
      · rw [List.take_add_one, ha]; exact g2
  rintro ys s2 ⟨hf, ty', sp, mp', vs, j, hd, rfl, hA, hj, hm', hdr⟩
  refine wp_st64 (H.dom GSS (by decide) (by decide) (by decide)) (wp_st64 (H.dom MPc (by decide) (by decide) (by decide)) ?_)
  have hfin : ∀ s3 : St σ, s3.mem = upd1 (upd1 s2.mem GSS sp) MPc (nw mp') → s3.ffi = s2.ffi → ArgsR hctx hD hX slot' S T Sx nn v0 b ty s.mem s.ffi I fs n ii l ws (I.N hd) s3 := fun s3 q1 q2 => .after hst (hA.fin q1 (q2.trans hf))
  refine wp_ite (fun q => wp_pure ?_) fun _ => ?_
  · obtain rfl : j = als.length := by
      have := congrArg BitVec.toNat (show tpA (L + 2 + j) = tpA (L + 2 + als.length) from q)
      rw [tpA_num (by omega), tpA_num (by omega)] at this; omega
    rw [List.drop_length] at hdr
    cases hdr
    exact hfin _ rfl rfl
  refine wp_seqS (wp_while (fun ys s3 => s3.mem = upd1 (upd1 s2.mem GSS sp) MPc (nw mp') ∧ s3.ffi = s2.ffi ∧ ∃ cur rest, ys = [nw mp', sp, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + rest.length), li, u, I.N cur, e] ∧
    rest.length ≤ j ∧ cur < fs.nodes.size ∧ Spn fs.nodes cur hd rest) ?_ ⟨rfl, rfl, n, als.take j, by rw [List.length_take, Nat.min_eq_left hj], by rw [List.length_take]; omega, hn, hA.spn⟩)
  rintro ys s3 ⟨k1, k2, cur, rest, rfl, k3, k4, k5⟩
  refine ⟨if tpA (L + 2 + rest.length) ≠ tpA (L + 2) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : tpA (L + 2 + rest.length) = tpA (L + 2) := Classical.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    have := congrArg BitVec.toNat q
    rw [tpA_num (by omega), tpA_num (by omega)] at this
    obtain rfl := List.eq_nil_of_length_eq_zero (show rest.length = 0 by omega)
    cases k5
    exact wp_pure (hfin _ k1 k2)
  · cases rest with
    | nil => exact absurd (ite_eq_right fun c => c rfl) q
    | cons a rest =>
      obtain ⟨f, k, hrow, hSf⟩ := k5.uncons
      obtain ⟨t, r, -, c1, c2, c3, -⟩ := node_tag (hA.v.pre) k4
      obtain rfl := c1.det hrow
      obtain ⟨-, w1, -⟩ := c2
      rw [List.length_cons] at k3
      refine wp_ev (a := I.N f) (by show ld32 C s3.mem _ = _; rw [k1, VM.stored]; exact w1) (wp_pure ⟨k1, k2, f, rest, ?_, by omega, Nat.lt_trans (c3 f (by simp [NRec.kids])) k4, hSf⟩)
      show [nw mp', sp, tpA (L + 2 + als.length), tpA (L + 2), nw als.length, I.N h0, tpA (L + 2 + (a :: rest).length) - 4, li, u, I.N f, e] = _
      rw [show tpA (L + 2 + (a :: rest).length) - 4 = tpA (L + 2 + rest.length) by
        rw [List.length_cons, ← Nat.add_assoc, ← tpA_plus _ 1]; exact BitVec.add_sub_cancel _ _]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.args1_wp
#print axioms ConPanqueque.Lift.Stores.args_wp
