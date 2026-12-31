import ConPanqueque.Lift.Checker.McRecCut

/-!
# Lift/Checker/McRec: the machine at a recursor

The major is evaluated; a recursor met several times at the same major has its value kept (the state memo without the arguments behind the major); then ι.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

/-- The counters of the majors. -/
def mscA (i : Nat) : W := BitVec.ofNat 64 (272730488832 + 8 * i)
theorem mscA_nat {i : Nat} (h : i < 8192) : (mscA i).toNat = 272730488832 + 8 * i := by unfold mscA; rw [BitVec.toNat_ofNat]; omega
theorem mscA_al {i : Nat} (h : i < 8192) : align8 (mscA i) = mscA i := by
  apply BitVec.eq_of_toNat_eq
  have := Memo.align8_toNat (mscA i); have := mscA_nat h; omega
theorem msc_ix (y : W) : ∃ i, i < 8192 ∧ 272730488832 + (y >>> (8 : Nat)) >>> (44 : Nat) <<< (3 : Nat) = mscA i := by
  have h : ((y >>> (8 : Nat)) >>> (44 : Nat)).toNat < 4096 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; have := y.isLt; omega
  refine ⟨((y >>> (8 : Nat)) >>> (44 : Nat)).toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [mscA_nat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (272730488832 : W).toNat = 272730488832 from rfl]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {base : W} {P : Val}
  {ty : Gh} {m : W → W} {φ : HolFfiState σ} {I : IdMap} {fs : State}
  {ty' ty2 : Gh} {b' b2 kb : W} {I' I2 : IdMap} {fs' fs2 : State} {s' s2 : St σ} {ws ws2 : List W} {Ds Ds2 : List Val} {Cur Cur2 : Val} {tr : W}

local notation "RC" => RunC (X := X) hctx hD hX T Sx nn N v0 base P fs Lp Rl
local notation "RS" => RSt hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RI" => RunI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RE" => RunE hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NI" => NodeI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NQ" => NodeQ hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RQ" => RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

local notation "CI" => ConI (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)
local notation "CQ" => ConQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- **A counter is written.** -/
theorem MPre.msc (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs') {i : Nat} (hi : i < 8192) :
    C.dom (mscA i) = true ∧ ∀ s2 : St σ, (∀ q, q ≠ mscA i → s2.mem q = s'.mem q) → s2.ffi = s'.ffi → ∃ ty2, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s'.mem s'.ffi I' fs' ty2 b' s2 I' fs' := by
  have g := mscA_nat hi
  have hd : C.dom (mscA i) = true := H.dom _ (by omega) (by omega) (by omega)
  refine ⟨hd, fun s2 hf e2 => ?_⟩
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hhi := hW.hi
  refine ⟨_, h.own H.env H.ma (by rw [e2]; exact .refl _) (fun q hq => hf q (by rintro rfl; exact hq (.inl (by omega)))) (hW.frame h.pre.wf fun q hq => hf q (by
    rintro rfl
    rcases hq with q | q | q | q | q | q | q
    · omega
    · omega
    · omega
    all_goals (have := congrArg BitVec.toNat q; rw [g] at this; revert this; first | exact fun c => absurd c (by unfold MEPc; simp; omega) | exact fun c => absurd c (by unfold MDc; simp; omega) | exact fun c => absurd c (by unfold MSHc; simp; omega) | exact fun c => absurd c (by unfold MTNc; simp; omega)))) (by
    unfold ld64 at hmp ⊢; rw [hf MPc (ne_of_toNat (by have := MPc_nat; omega))]; exact hmp) hle⟩

/-- **Arguments are taken off.** -/
theorem RSt.toDn (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) {k : Nat} (hk : k ≤ ws.length) (eb : b2.toNat + 4 * k = b'.toNat) (hF : Fact fs' Cur Cur2) (e1 : s2.mem = upd1 s'.mem GSS b2) (e2 : s2.ffi = s'.ffi)
    (hc : s2.clock ≤ N) : RS ty' b2 I' fs' s2 (ws.drop k) (Ds.drop k) Cur2 tr := by
  have ht := h.top
  have h1 := ht.lo; have h2 := ht.hi; have h3 := ht.al; have h4 := h.hb; have h5 := K.bt.lo
  have hb2 : TopOK b2 := ⟨by omega, by omega, by omega⟩
  have hm := (h.st.pre.top (Sx := Sx) (v0 := v0) (kb := b2) K.H.env hb2 e1 e2).1
  exact h.move (kb := b2) hc hm (by omega) ((h.stk.drop hk eb).keep hb2.al hm.keep (Nat.le_refl _)) (by rw [List.length_drop]; omega) ⟨by rw [List.length_drop, List.length_drop, h.refs.1], fun j w V q q' => h.refs.2 (k + j) w V (by rwa [List.getElem?_drop] at q) (by rwa [List.getElem?_drop] at q')⟩ hF

/-- What is known at a recursor whose major is evaluated: `f` is the reference to it. -/
structure RecF (ty' : Gh) (b' : W) (I' : IdMap) (fs' : State) (ws : List W) (Ds : List Val) (c ls : Nat) (f ap mi kn na sp n e : W) : Prop where
  hc : c < 2 ^ 27
  kind : (fs'.ct c).kind = 6
  hls : ls < fs'.atoms.nls
  hls' : ls < 2 ^ 32
  en : n = nw c
  ee : e = nw ls
  esp : b' = sp
  ena : na = nw ws.length
  ekn : kn = nw (fs'.ct c).kind
  emi : mi = nw (fs'.ct c).mi
  lt : (fs'.ct c).mi < ws.length
  eap : ap = stA b' (fs'.ct c).mi
  maj : ∃ M m0, RefM ty'.pool.ms.at_ I' fs' f M ∧ Ds[(fs'.ct c).mi]? = some m0 ∧ Fact fs' m0 M

/-- At a recursor. -/
def RecI (f ap mi kn na sp tr n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds c ls, RS ty' b' I' fs' s' ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr ∧ RecF ty' b' I' fs' ws Ds c ls f ap mi kn na sp n e

local notation "CR" => RecI (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- A step above the stack keeps it. -/
theorem RecF.call {c ls : Nat} {f ap mi kn na sp n e : W} (h : RecF ty' b' I' fs' ws Ds c ls f ap mi kn na sp n e) (hwf : fs'.WF) (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty' s'.mem s'.ffi I' fs' ty2 b2 s2 I2 fs2) :
    RecF ty2 b' I2 fs2 ws Ds c ls f ap mi kn na sp n e := by
  have e := hm.le.ct
  obtain ⟨M, m0, h1, h2, h3⟩ := h.maj
  exact ⟨h.hc, by rw [e]; exact h.kind, Nat.lt_of_lt_of_le h.hls hm.later.atoms.nls, h.hls', h.en, h.ee, h.esp, h.ena, by rw [e]; exact h.ekn, by rw [e]; exact h.emi, by rw [e]; exact h.lt, by rw [e]; exact h.eap,
    M, m0, hm.ref hwf h1, by rw [e]; exact h2, hm.fact hwf h3⟩

/-- **The major** is evaluated. -/
theorem recMaj_wp (K : RC) {f0 r tr hk n e sp kn : W} {s1 : St σ} {ws : List W} {Ds : List Val} {c ls : Nat} (hS : RS ty' b' I' fs' s1 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr)
    (hc : c < 2 ^ 27) (hk6 : (fs'.ct c).kind = 6) (hls : ls < fs'.atoms.nls) (hls' : ls < 2 ^ 32) (en : n = nw c) (ee : e = nw ls) (esp : b' = sp) (ekn : kn = nw (fs'.ct c).kind) (hlt : (fs'.ct c).mi < ws.length)
    (hf0 : ws[(fs'.ct c).mi]? = some f0) {Q : SR → St σ → Prop}
    (hQ : ∀ {f : W} {s' : St σ}, CR f (stA b' (fs'.ct c).mi) (nw (fs'.ct c).mi) kn (nw ws.length) sp tr n e s' → Q (.norm [f, stA b' (fs'.ct c).mi, nw (fs'.ct c).mi, kn, nw ws.length, sp, r, tr, base, hk, n, e]) s') :
    wp (if f0 >>> (31 : Nat) = 0 then (Fd C Nm.prog (nm [109, 95, 102, 111, 114, 99, 101]) [f0]).call (fun w => PM.pure (SR.norm [w, stA b' (fs'.ct c).mi, nw (fs'.ct c).mi, kn, nw ws.length, sp, r, tr, base, hk, n, e])) PM.throw
      else PM.pure (SR.norm [f0, stA b' (fs'.ct c).mi, nw (fs'.ct c).mi, kn, nw ws.length, sp, r, tr, base, hk, n, e])) Q X s1 := by
  obtain ⟨-, m0, h1, h2⟩ := hS.arg hf0
  refine wp_ite (fun _ => ?_) fun _ => wp_pure (hQ ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hk6, hls, hls', en, ee, esp, rfl, ekn, rfl, hlt, rfl, m0, m0, h2, h1, .refl _ _⟩)
  refine wp_callC hS.clk (fun hc' => by
    rw [Fd_mforce hctx]
    exact K.M.force v0 ty' b' s1.dec I' fs' f0 m0 (hS.ini K hc') h2 ((hS.rea K).arg (List.mem_of_getElem? h1))) ?_
  rintro w s2 hc2 ⟨ty2, I2, fs2, hm, M, r1, r2⟩
  obtain ⟨hS2, hls2, hct⟩ := hS.conC hls hc2 hm
  exact wp_pure (hQ ⟨ty2, b', I2, fs2, ws, Ds, c, ls, hS2, hc, by rw [hct]; exact hk6, hls2, hls', en, ee, esp, rfl, by rw [hct]; exact ekn, by rw [hct], by rw [hct]; exact hlt, by rw [hct], M, m0, r1, by rw [hct]; exact h1, r2⟩)


theorem RecI.step {f ap mi kn na sp tr n e : W} {s1 : St σ} (hS : RS ty' b' I' fs' s1 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr) (hF : RecF ty' b' I' fs' ws Ds c ls f ap mi kn na sp n e) (hc : s2.clock ≤ N)
    (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s1.mem s1.ffi I' fs' ty2 b' s2 I2 fs2) :
    RS ty2 b' I2 fs2 s2 ws Ds (.app (.const (fs2.atoms.name c) (fs2.atoms.lvls ls)) Ds) tr ∧ RecF ty2 b' I2 fs2 ws Ds c ls f ap mi kn na sp n e := by
  exact ⟨(hS.conC hF.hls hc hm).1, hF.call hS.wf hm⟩

/-- At a recursor whose universes fit, with the address of a counter. -/
def RecG (cp go f ap mi kn na sp tr n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds c ls, RS ty' b' I' fs' s' ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr ∧ RecF ty' b' I' fs' ws Ds c ls f ap mi kn na sp n e ∧
  (go = 0 ∨ (fs'.ct c).nlps = (fs'.atoms.lvls ls).length ∧ ∃ i, i < 8192 ∧ cp = mscA i)

local notation "CG" => RecG (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- **The counter of a major.** -/
theorem recCnt_wp (K : RC) {f ap mi kn na sp r tr hk n e : W} {s1 : St σ} (h : CR f ap mi kn na sp tr n e s1) {Q : SR → St σ → Prop}
    (hQ : ∀ {cp go : W} {s' : St σ}, CG cp go f ap mi kn na sp tr n e s' → Q (.norm [cp, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (recCnt C [f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [recCnt]
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hF⟩ := h
  have no : ∀ go' : W, go' = 0 → CG 0 go' f ap mi kn na sp tr n e s1 := fun _ q => ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hF, .inl q⟩
  obtain rfl := hF.en
  obtain rfl := hF.ee
  have hP := hS.st.pre.pre
  obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hF.hc
  obtain ⟨l1, l2⟩ := K.H.ct.rd.len ty' b' s1 I' fs' ls hP hF.hls
  refine wp_ite (fun q0 => ?_) fun _ => wp_pure (hQ (no 0 rfl))
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact q.nlps.1) (wp_ev (by exact l1) (wp_ite (fun q1 => ?_) fun _ => wp_pure (hQ (no 0 rfl)))))
  have hlen : (fs'.ct c).nlps = (fs'.atoms.lvls ls).length := nw_inj q.nlps.2 l2 q1
  refine wp_popS (wp_seqI (fun ys s2 => s2 = s1 ∧ ∃ y, ys = [y, 0, 0, f, ap, mi, kn, na, sp, r, tr, base, hk, nw c, nw ls]) ?_ ?_)
  · refine wp_ite (fun _ => wp_pure ⟨rfl, 0, rfl⟩) fun q2 => ?_
    have hmi : 0 < (fs'.ct c).mi := by
      apply Nat.pos_of_ne_zero; intro c0; exact q2 (by show mi = 0; rw [hF.emi, c0]; rfl)
    have hl := hS.stk.len
    have hlt := hF.lt
    have hhi := hS.top.hi
    have eS : SSE = 148176367616 := rfl
    have ea : ap + 4 = stA b' ((fs'.ct c).mi - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [hF.eap, BitVec.toNat_add, stA_toNat (by omega), stA_toNat (by omega), show (4 : W).toNat = 4 from rfl]; omega
    have hw : ws[(fs'.ct c).mi - 1]? = some (ws[(fs'.ct c).mi - 1]'(by omega)) := List.getElem?_eq_getElem _
    generalize ws[(fs'.ct c).mi - 1]'(by omega) = y at hw
    obtain ⟨y1, V, y2, y3⟩ := hS.arg hw
    refine wp_ev (a := y) (by show ld32 C s1.mem (ap + 4) = some y; rw [ea]; exact y1) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨rfl, y, rfl⟩)
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
    obtain ⟨i, z, hi, rfl, hat⟩ := ref_cell y3 hP q3
    obtain ⟨x, hx⟩ : ∃ x, ld32 C s1.mem (MA i 1) = some x := by
      have a1 := MA_toNat (i := i) (k := 1) (by omega)
      rw [ld32_eq C _ (by omega), ite_eq_left (K.H.dom _ (by have := Memo.align8_toNat (MA i 1); omega) (by have := Memo.align8_toNat (MA i 1); omega) (by have := Memo.align8_toNat (MA i 1); omega))]; exact ⟨_, rfl⟩
    exact wp_ev (a := x) (by show ld32 C s1.mem (265214230528 + (cref i &&& 1073741823) <<< (3 : Nat) + 4) = _; rw [madr hi, MA4 hi]; exact hx) (wp_pure ⟨rfl, x, rfl⟩)
  rintro ys s2 ⟨rfl, y, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  generalize ((nw c <<< (32 : Nat) ||| f) * 11400714819323198485 ^^^ y * 14029467366897019727) = u
  obtain ⟨i, hi, ei⟩ := msc_ix u
  rw [ei]
  obtain ⟨hd, hw⟩ := hS.st.pre.msc (Sx := Sx) (v0 := v0) K.H hi
  have fin : ∀ (go : W) (s' : St σ), s'.clock ≤ N → (∀ q, q ≠ mscA i → s'.mem q = s2.mem q) → s'.ffi = s2.ffi → CG (mscA i) go f ap mi kn na sp tr (nw c) (nw ls) s' := fun go s' hc e1 e2 => by
    obtain ⟨ty2, hm⟩ := hw s' e1 e2
    obtain ⟨g1, g2⟩ := RecI.step hS hF hc hm
    exact ⟨ty2, b', I', fs', ws, Ds, c, ls, g1, g2, .inr ⟨hlen, i, hi, rfl⟩⟩
  have hst : ∀ x : W, st64 C s2.mem (mscA i) x = some (upd1 s2.mem (mscA i) x) := fun x => by unfold st64; exact ite_eq_left hd
  refine wp_ev (a := s2.mem (mscA i)) (by show ld64 C s2.mem (mscA i) = _; unfold ld64; exact ite_eq_left hd) ?_
  refine wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure (hQ (fin 1 s2 hS.clk (fun _ _ => rfl) rfl))) fun _ => wp_pure (hQ (fin 0 s2 hS.clk (fun _ _ => rfl) rfl))) fun _ => ?_) fun _ => ?_
  · exact wp_upd (hst _) (wp_pure (hQ (fin 0 _ hS.clk (fun q hq => upd1_ne _ _ hq) rfl)))
  · exact wp_upd (hst _) (wp_pure (hQ (fin 0 _ hS.clk (fun q hq => upd1_ne _ _ hq) rfl)))

/-- What must hold when a part of the recursor's case goes on or breaks. -/
structure RecQ (Q : SR → St σ → Prop) : Prop where
  cont : ∀ {f ap mi kn na sp r tr hk n e : W} {s' : St σ}, RI tr hk n e s' → Q (.cont [f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) s'
  brk : ∀ {f ap mi kn na sp r tr hk n e : W} {s' : St σ}, RE r tr s' → Q (.brk [f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) s'

local notation "RCQ" => RecQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- **ι**, or the recursor is stuck. -/
theorem recIota_wp (K : RC) {f ap mi kn na sp r tr hk n e : W} {s1 : St σ} (h : CR f ap mi kn na sp tr n e s1) {Q : SR → St σ → Prop} (hQ : RCQ Q) :
    wp (recIota C [f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [recIota]
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hF⟩ := h
  obtain rfl := hF.en
  obtain rfl := hF.ee
  obtain rfl := hF.emi
  obtain ⟨M, m0, h1, h2, h3⟩ := hF.maj
  refine wp_callC hS.clk (fun _ => m_iota_wp (Sx := Sx) (v0 := v0) (base := base) (s := s1.dec) K.H hS.st.pre.dec hF.hc hF.kind hF.hls hF.hls' h1 h2 h3 hS.stk hS.hb K.bt hS.refs) ?_
  rintro x s2 hc2 (⟨rfl, ty2, I2, fs2, hm⟩ | ⟨ty2, b2, I2, fs2, n', ii, l', x0, hm, eb, hn', g1, g2, g3, g4⟩)
  · obtain ⟨hS2, hF2⟩ := RecI.step hS hF hc2 hm
    obtain ⟨M2, m2, k1, -, -⟩ := hF2.maj
    refine wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q))
    refine wp_callC hc2 (fun _ => neutral_wp (s := s2.dec) K.H hS2.st.pre.dec hF.hc hF2.kind k1) ?_
    rintro y s3 hc3 ⟨e1, e2⟩
    have hS3 := hS2.call hc3 (hS2.st.pre.same (Sx := Sx) (v0 := v0) b' e1 e2)
    refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun _ => ?_))
    · refine const_general K hS3 hF.hc hF2.hls hF.hls' (f := fun h r => [y, 0, f, ap, nw (fs'.ct c).mi, kn, na, sp, r, tr, base, hk, nw c, nw ls]) ?_
      exact fun h r s' he => hQ.brk he
    · refine wp_seqS (wp_callC hc3 (fun _ => mobj_wp (Sx := Sx) (v0 := v0) K.H hS3.st.pre.dec hF.hc hF2.hls hF.hls' hS3.stk hS3.hb K.bt hS3.refs) ?_)
      intro w s4 hc4 hw
      exact wp_pure (wp_pure (hQ.brk (hS3.fin hc4 (hw.imp fun ty2 I2 fs2 _ h => ⟨_, h, .refl _ _⟩))))
  · have hlt := hF.lt
    have hb' := hS.hb
    have hS2 := hS.move (kb := base) (Ds2 := Ds.drop ((fs'.ct c).mi + 1)) hc2 hm (Nat.le_refl _) g3 (by rw [List.length_drop]; omega) (Cur2 := .app (clo (absN fs2.atoms fs2.nodes n') (fs2.atoms.inst ii) l') (Ds.drop ((fs'.ct c).mi + 1))) ?_ g4
    · refine wp_popS (wp_seqS (wp_ite (fun q => absurd q x0) fun _ => wp_pure ?_))
      exact wp_ev (by exact g1) (wp_pure (hQ.cont ⟨ty2, b2, I2, fs2, _, _, 0, _, hS2, rfl, .node ⟨n', ii, l', hn', rfl, g2, rfl⟩⟩))
    · have hR := hm.refs hS.wf hS.refs
      exact ⟨by rw [List.length_drop, List.length_drop, hR.1], fun j w V q q' => hR.2 (_ + j) w V (by rwa [List.getElem?_drop] at q) (by rwa [List.getElem?_drop] at q')⟩

/-- **A row's result is written.** -/
theorem MPre.rowR (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs') {j z : Nat} {Sv : Val} {t : W} (hj : j < 2 ^ 29) (hat : ty'.pool.ms.at_ j = some ⟨.row Sv t, z⟩)
    {x : W} {R : Val} (hx : RefM ty'.pool.ms.at_ I' fs' x R) (hF : Fact fs' Sv R) :
    ∃ m1, st32 C s'.mem (MA j 0) x = some m1 ∧ ld32 C m1 (MA j 1) = some t ∧ ∀ s2 : St σ, s2.mem = m1 → s2.ffi = s'.ffi → ∃ ty2, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s'.mem s'.ffi I' fs' ty2 b' s2 I' fs' := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hi := hle _ _ hat
  obtain ⟨r0, r1, r2, r3⟩ := hW.at hi
  have hhi := hW.hi
  have r3 : j + z ≤ mp := r3
  obtain ⟨c, ls, r, as, Ds, w0, w1, w2, w3, w4, w5, k1, k2, k3, k4, k5, k6, -⟩ := r0
  have k4 : 5 + as.length ≤ 2 * z := k4
  obtain ⟨m1, b1, b2, b3, b4⟩ := st32_obj (m := s'.mem) H.dom hj (show 0 < 2 * z by omega) (by omega) x
  rw [lo32_small (h.pre.ref32 hx).1] at b2
  refine ⟨m1, b1, (b3 1 (by omega) (by decide)).trans w1, fun s2 e1 e2 => ⟨_, h.poke H.env H.ma hle hW hmp hi e2 (by rw [e1]; exact b4) ?_⟩⟩
  rw [e1]
  exact ⟨c, ls, x, as, Ds, b2, (b3 1 (by omega) (by decide)).trans w1, (b3 2 (by omega) (by decide)).trans w2, (b3 3 (by omega) (by decide)).trans w3, (b3 4 (by omega) (by decide)).trans w4,
    fun i w q => (b3 (5 + i) (by have := (List.getElem?_eq_some_iff.mp q).1; omega) (by omega)).trans (w5 i w q), k1, k2, k3, k4, k5, k6, .inr ⟨R, hx.mono hle (fun _ _ => rfl) (.refl _) h.pre.wf, hF⟩⟩

/-- A byte of a counter. -/
theorem st8_msc (H : McE C X hctx hD hX slot S Lp Rl T nn) {i : Nat} (hi : i < 8192) (m : W → W) (x : W) : ∃ m1, st8 C m (mscA i) x = some m1 ∧ ∀ q, q ≠ mscA i → m1 q = m q := by
  have g := mscA_nat hi
  obtain ⟨m1, h1, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := mscA i) x (by rw [mscA_al hi]; exact H.dom _ (by omega) (by omega) (by omega))
  exact ⟨m1, h1, fun q hq => h2 q (by rw [mscA_al hi]; exact hq)⟩

theorem fact_split {fs' : State} {H R : Val} {Ds : List Val} {k : Nat} (h : Fact fs' (.app H (Ds.take k)) R) : Fact fs' (.app H Ds) (.app R (Ds.drop k)) := fun env henv => by
  have e := NM.eqv_app_app' (env := env) H (Ds.take k) (Ds.drop k)
  rw [List.take_append_drop] at e
  exact (NM.Eqv.red e).trans (.head _ (h env henv))

/-- After the memo was asked for the value `x` of the recursor with its major: the stack as it was, or without these arguments (they are in the row). -/
def KInv (row x ap mi kn na sp tr n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds c ls f, RecF ty' b' I' fs' ws Ds c ls f ap mi kn na sp n e ∧ RefsM ty'.pool.ms.at_ I' fs' ws Ds ∧
  ((x = 0 ∨ ∃ R, RefM ty'.pool.ms.at_ I' fs' x R ∧ Fact fs' (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) (Ds.take ((fs'.ct c).mi + 1))) R) ∧
    RS ty' b' I' fs' s' ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr ∨
   (∃ R, RefM ty'.pool.ms.at_ I' fs' x R ∧ Fact fs' (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) (Ds.take ((fs'.ct c).mi + 1))) R) ∧
    RS ty' (stA b' (fs'.ct c).mi) I' fs' s' (ws.drop ((fs'.ct c).mi + 1)) (Ds.drop ((fs'.ct c).mi + 1)) (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr ∧ b'.toNat = base.toNat + 4 * ws.length ∧
    ∃ j z, j < 2 ^ 29 ∧ row = cref j ∧ ty'.pool.ms.at_ j = some ⟨.row (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) (Ds.take ((fs'.ct c).mi + 1))) 0, z⟩)

local notation "KI" => KInv (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

theorem stA_mi {sp : W} {k : Nat} (h : 4 * (k + 1) ≤ sp.toNat) (hk : k < 2 ^ 31) : sp - (nw k + 1) <<< (2 : Nat) = stA sp k := by
  apply BitVec.eq_of_toNat_eq
  have e : (nw k + 1).toNat = k + 1 := by rw [BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, stA_toNat h]; have := sp.isLt; omega

theorem hk3_nat {k : Nat} (hk : k < 2 ^ 31) : (3 ||| (nw k + 1) <<< (4 : Nat) : W).toNat = 3 + 16 * (k + 1) := by
  have e : (nw k + 1).toNat = k + 1 := by rw [BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  have e2 : ((nw k + 1) <<< (4 : Nat) : W).toNat = (k + 1) <<< 4 := by rw [BitVec.toNat_shiftLeft, e, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  rw [BitVec.toNat_or, e2, show (3 : W).toNat = 3 from rfl, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 3 < 2 ^ 4), Nat.shiftLeft_eq]; omega

/-- **The value of the recursor with its major**, by the memo or by a run of its own. -/
theorem recKeep1_wp (K : RC) {go f ap mi kn na sp r tr hk n e : W} {i : Nat} {s1 : St σ} (hS : RS ty' b' I' fs' s1 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr)
    (hF : RecF ty' b' I' fs' ws Ds c ls f ap mi kn na sp n e) (hlen : (fs'.ct c).nlps = (fs'.atoms.lvls ls).length) (hi : i < 8192) {Q : SR → St σ → Prop}
    (hQ : ∀ {row x : W} {s' : St σ}, s'.clock ≤ N → KI row x ap mi kn na sp tr n e s' → wp ((recK2 C [row, x, mscA i, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]).seqS fun x => (recK3 C x).seqS (recK4 C)) (popQ (fun vs => vs.tail.tail) Q) X s') :
    wp (recKeep C [mscA i, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [recKeep]
  obtain rfl := hF.en
  obtain rfl := hF.ee
  obtain rfl := hF.emi
  have hlt := hF.lt
  have hl := hS.stk.len
  have hbb := hS.hb
  have hhi := hS.top.hi
  have hlo := K.bt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  generalize hki : (fs'.ct c).mi = k at *
  have eb2 : (stA b' k).toNat + 4 * (k + 1) = b'.toNat := by rw [stA_toNat (by omega)]; omega
  have ek : nw k + 1 = nw (k + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  show wp ((Fd C Nm.prog (nm [109, 95, 109, 101, 109, 111]) [nw c, nw ls, nw k + 1, 0]).call _ _) _ _ _
  refine wp_callC hS.clk (fun hc' => by
    rw [Fd_mmemo hctx, ek]
    exact memo_wp (Sx := Sx) (v0 := v0) (s := s1.dec) (kb := stA b' k) K.H K.M hS.st.pre.dec (hS.vok K) (Nat.le_of_lt hc') hF.hc hF.hls hF.hls' (by rw [hF.kind]; decide) hlen hS.stk hS.refs (hS.rea K) (by omega) (by omega) (by decide) eb2) ?_
  rintro x s2 hc2 ⟨ty2, I2, fs2, ws2, Ds2, y, hm, hS2, hl2, hR2, hF2, hy, hx⟩
  have hS3 := hS.move hc2 hm (by omega) hS2 (by rw [hl2]; exact hbb) hR2 hF2
  have en := congrFun hm.later.atoms.name c
  have el := hm.later.atoms.lvls ls hF.hls
  have hct : (fs2.ct c) = fs'.ct c := by rw [hm.le.ct]
  obtain ⟨f1, hf1⟩ : ∃ f1, ws2[k]? = some f1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, m1, a2, a3⟩ := hS3.arg hf1
  have hF3 : RecF ty2 b' I2 fs2 ws2 Ds2 c ls f1 ap (nw k) kn na sp (nw c) (nw ls) :=
    ⟨hF.hc, by rw [hct]; exact hF.kind, Nat.lt_of_lt_of_le hF.hls hm.later.atoms.nls, hF.hls', rfl, rfl, hF.esp, by rw [hl2]; exact hF.ena, by rw [hct]; exact hF.ekn, by rw [hct, hki], by rw [hct, hki, hl2]; exact hlt, by rw [hct, hF.eap],
      m1, m1, a3, by rw [hct, hki]; exact a2, .refl _ _⟩
  rw [← en, ← el] at hS3 hx
  obtain ⟨hd, hw⟩ := hS3.st.pre.msc (Sx := Sx) (v0 := v0) K.H hi
  -- a step that writes the counter only
  have cnt : ∀ s' : St σ, s'.clock ≤ N → (∀ q, q ≠ mscA i → s'.mem q = s2.mem q) → s'.ffi = s2.ffi → ∃ ty3, RS ty3 b' I2 fs2 s' ws2 Ds2 (.app (.const (fs2.atoms.name c) (fs2.atoms.lvls ls)) Ds2) tr ∧ RecF ty3 b' I2 fs2 ws2 Ds2 c ls f1 ap (nw k) kn na sp (nw c) (nw ls) ∧
      MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty2 s2.mem s2.ffi I2 fs2 ty3 b' s' I2 fs2 := fun s' hc e1 e2 => by
    obtain ⟨ty3, hm3⟩ := hw s' e1 e2
    obtain ⟨g1, g2⟩ := RecI.step hS3 hF3 hc hm3
    exact ⟨ty3, g1, g2, hm3⟩
  refine wp_ev (a := y) (by exact hy) (wp_popS (wp_seqI (fun ys s' => ∃ row x, ys = [row, x, mscA i, go, f, ap, nw k, kn, na, sp, r, tr, base, hk, nw c, nw ls] ∧ s'.clock ≤ N ∧ KI row x ap (nw k) kn na sp tr (nw c) (nw ls) s') ?_ ?_))
  rotate_left
  · rintro ys s' ⟨row, x, rfl, hc, h⟩
    exact hQ hc h
  rcases hx with ⟨x0, rfl, R, r1, r2⟩ | ⟨rfl, hx⟩
  · obtain ⟨m1, b1, b2⟩ := st8_msc K.H hi s2.mem 6
    refine wp_ite (fun c => absurd c x0) fun _ => wp_upd (m := m1) (by exact b1) (wp_pure ⟨0, x, rfl, hc2, ?_⟩)
    obtain ⟨ty3, g1, g2, g3⟩ := cnt ⟨m1, s2.clock, s2.ffi⟩ hc2 b2 rfl
    exact ⟨ty3, b', I2, fs2, ws2, Ds2, c, ls, f1, g2, g1.refs, .inl ⟨.inr ⟨R, g3.ref hS3.wf r1, by rw [hct, hki]; exact r2⟩, g1⟩⟩
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  refine wp_ev (a := s2.mem (mscA i)) (by show ld64 C s2.mem (mscA i) = _; unfold ld64; exact ite_eq_left hd) ?_
  refine wp_upd (m := upd1 s2.mem (mscA i) (s2.mem (mscA i) + 1)) (by show st64 C s2.mem (mscA i) _ = _; unfold st64; exact ite_eq_left hd) ?_
  obtain ⟨ty3, g1, g2, g3⟩ := cnt ⟨upd1 s2.mem (mscA i) (s2.mem (mscA i) + 1), s2.clock, s2.ffi⟩ hc2 (fun q hq => upd1_ne _ _ hq) rfl
  refine wp_ite (fun q => wp_pure ⟨y, 0, rfl, hc2, ty3, b', I2, fs2, ws2, Ds2, c, ls, f1, g2, g1.refs, .inl ⟨.inl rfl, g1⟩⟩) fun q => ?_
  obtain ⟨j, z, hj, rfl, hat⟩ := hx.resolve_left q
  have hat3 : ty3.pool.ms.at_ j = some _ := g3.pm _ _ hat
  have hlt2 : k < ws2.length := by omega
  have hb2 : (stA b' k).toNat = base.toNat + 4 * (ws2.length - (k + 1)) := by omega
  have hba := K.bt.al
  have hT2 : TopOK (stA b' k) := ⟨by omega, by omega, by omega⟩
  have hltk : (ws2.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  -- the run on the recursor with its major
  refine wp_seqS ?_
  refine wp_callC (N := N) hc2 (fun hc' => by
    rw [Fd_mrun hctx]
    exact K.M.run v0 ty3 b' (stA b' k) (⟨upd1 s2.mem (mscA i) (s2.mem (mscA i) + 1), s2.clock, s2.ffi⟩ : St σ).dec I2 fs2 3 (3 ||| (nw k + 1) <<< (4 : Nat)) (nw c) (nw ls) (ws2.take (k + 1)) (.const (fs2.atoms.name c) (fs2.atoms.lvls ls)) (Ds2.take (k + 1))
      (g1.ini K hc') (by rw [hk3_nat (by omega), hltk]) (.const (.inr rfl) hF.hc g2.hls hF.hls') (g1.stk.take _) (by rw [hltk]; exact eb2.symm) hT2 (g1.refs.take _)
      (.mkApp (g1.rea K).head fun x hx => (g1.rea K).arg (List.mem_of_mem_take hx))) ?_
  rintro x s4 hc4 ⟨ty4, I4, fs4, hm4, R, r1, r2⟩
  have g4 := g1.move (kb := stA b' k) (Ds2 := Ds2.drop (k + 1)) hc4 hm4 (by omega) ((g1.stk.drop (by omega) eb2).keep hT2.al hm4.keep (Nat.le_refl _)) (by rw [List.length_drop]; exact hb2)
    ⟨by rw [List.length_drop, List.length_drop, g1.refs.1], fun j w V q q' => (hm4.refs g1.wf g1.refs).2 (k + 1 + j) w V (by rwa [List.getElem?_drop] at q) (by rwa [List.getElem?_drop] at q')⟩ (.refl _ _)
  have hF4 := g2.call g1.wf hm4
  have hR4 := hm4.refs g1.wf g1.refs
  have en4 := congrFun hm4.later.atoms.name c
  have el4 := hm4.later.atoms.lvls ls g2.hls
  have hct4 : (fs4.ct c) = fs2.ct c := by rw [hm4.le.ct]
  have hat4 := hm4.pm _ _ hat3
  obtain ⟨m5, b1, -, b2⟩ := g4.st.pre.rowR (Sx := Sx) (v0 := v0) K.H hj hat4 r1 r2
  obtain ⟨ty5, hm5⟩ := b2 ⟨m5, s4.clock, s4.ffi⟩ rfl rfl
  refine wp_pure (wp_upd (m := m5) (by show st32 C s4.mem (265214230528 + (cref j &&& 1073741823) <<< (3 : Nat)) x = _; rw [madr hj]; exact b1) (wp_pure ⟨cref j, x, rfl, hc4, ?_⟩))
  have g5 := g4.call (s2 := ⟨m5, s4.clock, s4.ffi⟩) hc4 hm5
  rw [← en4, ← el4] at g5 r2 hat4
  have hk4 : (fs4.ct c).mi = k := by rw [hct4, hct, hki]
  exact ⟨ty5, b', I4, fs4, ws2, Ds2, c, ls, f1, hF4.call g4.wf hm5, hm5.refs g4.wf hR4, .inr ⟨⟨R, hm5.ref g4.wf r1, by rw [hk4]; exact r2⟩, by rw [hk4]; exact g5, g1.hb, j, z, hj, rfl, by rw [hk4]; exact hm5.pm _ _ hat4⟩⟩

/-- **A value that is itself stuck at a recursor** is not used: the arguments are put back. -/
theorem recK2_wp (K : RC) {row x go f ap mi kn na sp r tr hk n e : W} {i : Nat} {s1 : St σ} (h : KI row x ap mi kn na sp tr n e s1) (hc1 : s1.clock ≤ N) (hi : i < 8192) {Q : SR → St σ → Prop}
    (hQ : ∀ {x : W} {s' : St σ}, s'.clock ≤ N → KI row x ap mi kn na sp tr n e s' → Q (.norm [row, x, mscA i, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (recK2 C [row, x, mscA i, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [recK2]
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, f1, hF, hR, hor⟩ := h
  refine wp_ite (fun _ => wp_pure (hQ hc1 h0)) fun x0 => ?_
  have hstk : ∃ b1 R ws1 Ds1 Cur1, RS ty' b1 I' fs' s1 ws1 Ds1 Cur1 tr ∧ RefM ty'.pool.ms.at_ I' fs' x R := by
    rcases hor with ⟨h1, h2⟩ | ⟨⟨R, h1, -⟩, h2, -⟩
    · obtain ⟨R, h1, -⟩ := h1.resolve_left x0
      exact ⟨_, R, _, _, _, h2, h1⟩
    · exact ⟨_, R, _, _, _, h2, h1⟩
  obtain ⟨b1, R1, ws1, Ds1, Cur1, hSa, hx⟩ := hstk
  refine wp_callC hc1 (fun _ => stuck_wp (s := s1.dec) K.H hSa.st.pre.dec hx) ?_
  rintro w s2 hc2 ⟨e1, e2⟩
  have e1 : s2.mem = s1.mem := e1
  have e2 : s2.ffi = s1.ffi := e2
  obtain ⟨m3, d1, d2⟩ := st8_msc K.H hi s2.mem 10
  -- the state, with a byte of the counter written or not
  have keep : ∀ s3 : St σ, s3.clock ≤ N → (∀ q, q ≠ mscA i → s3.mem q = s1.mem q) → s3.ffi = s1.ffi → ∃ ty3, RecF ty3 b' I' fs' ws Ds c ls f1 ap mi kn na sp n e ∧ RefsM ty3.pool.ms.at_ I' fs' ws Ds ∧
      ((RefM ty3.pool.ms.at_ I' fs' x R1) ∧ (RS ty' b' I' fs' s1 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr → RS ty3 b' I' fs' s3 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr) ∧
        (RS ty' (stA b' (fs'.ct c).mi) I' fs' s1 (ws.drop ((fs'.ct c).mi + 1)) (Ds.drop ((fs'.ct c).mi + 1)) (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr →
          RS ty3 (stA b' (fs'.ct c).mi) I' fs' s3 (ws.drop ((fs'.ct c).mi + 1)) (Ds.drop ((fs'.ct c).mi + 1)) (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr) ∧ ty'.pool.ms.at_.Le ty3.pool.ms.at_) := fun s3 hc e1 e2 => by
    rcases hor with ⟨-, h2⟩ | ⟨-, h2, -⟩
    · obtain ⟨-, hw⟩ := h2.st.pre.msc (Sx := Sx) (v0 := v0) K.H hi
      obtain ⟨ty3, hm⟩ := hw s3 e1 e2
      refine ⟨ty3, hF.call h2.wf hm, hm.refs h2.wf hR, hm.ref h2.wf hx, fun q => q.call hc hm, fun q => ?_, hm.pm⟩
      exact absurd (h2.st.pre.pre.ss.1.symm.trans q.st.pre.pre.ss.1) fun c => by
        have c := congrArg BitVec.toNat (Option.some.inj c)
        have := h2.stk.len; have := hF.lt
        rw [stA_toNat (by omega)] at c; omega
    · obtain ⟨-, hw⟩ := h2.st.pre.msc (Sx := Sx) (v0 := v0) K.H hi
      obtain ⟨ty3, hm⟩ := hw s3 e1 e2
      refine ⟨ty3, hF.call h2.wf hm, hm.refs h2.wf hR, hm.ref h2.wf hx, fun q => ?_, fun q => q.call hc hm, hm.pm⟩
      exact absurd (h2.st.pre.pre.ss.1.symm.trans q.st.pre.pre.ss.1) fun c => by
        have c := congrArg BitVec.toNat (Option.some.inj c)
        have := q.stk.len; have := hF.lt
        rw [stA_toNat (by omega)] at c; omega
  refine wp_ite (fun _ => wp_pure (hQ hc2 ?_)) fun _ => ?_
  · obtain ⟨ty3, k1, k2, k3, k4, k5, k6⟩ := keep s2 hc2 (fun q _ => by rw [e1]) e2
    refine ⟨ty3, b', I', fs', ws, Ds, c, ls, f1, k1, k2, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨⟨R, h1, h3⟩, h2, h4, j, z, j1, j2, j3⟩
    · obtain ⟨R, h1, h3⟩ := h1.resolve_left x0
      exact .inl ⟨.inr ⟨R, h1.mono k6 (fun _ _ => rfl) (.refl _) h2.wf, h3⟩, k4 h2⟩
    · exact .inr ⟨⟨R, h1.mono k6 (fun _ _ => rfl) (.refl _) h2.wf, h3⟩, k5 h2, h4, j, z, j1, j2, k6 _ _ j3⟩
  obtain ⟨ty3, k1, k2, k3, k4, k5, k6⟩ := keep ⟨m3, s2.clock, s2.ffi⟩ hc2 (fun q hq => by rw [← e1]; exact d2 q hq) e2
  refine wp_upd (m := m3) (by exact d1) ?_
  rcases hor with ⟨-, h2⟩ | ⟨⟨R, h1, h3⟩, h2, h4, j, z, j1, rfl, j3⟩
  · have h5 := k4 h2
    refine wp_ev (a := b') (by exact h5.st.pre.pre.ss.1) (wp_ite (fun q => absurd hF.esp q) fun _ => wp_pure (hQ hc2 ⟨ty3, b', I', fs', ws, Ds, c, ls, f1, k1, k2, .inl ⟨.inl rfl, h5⟩⟩))
  have h5 := k5 h2
  have hl := h2.stk.len
  have hlt := hF.lt
  have hb5 := h5.hb
  have hbt := K.bt.lo
  have hhi := h5.top.hi
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have eb2 : (stA b' (fs'.ct c).mi).toNat + 4 * ((fs'.ct c).mi + 1) = b'.toNat := by rw [stA_toNat (by omega)]; omega
  -- the row has the arguments
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h5.st.pre.open K.H.ma
  have hin := hle _ _ (k6 _ _ j3)
  have hown := h5.st.pre.own (Sx := Sx) (v0 := v0) K.H.env K.H.ma (s' := ⟨m3, s2.clock, s2.ffi⟩) (.refl _) (fun _ _ => rfl) hW hmp hle
  have h5 := h5.call (s2 := ⟨m3, s2.clock, s2.ffi⟩) hc2 hown
  have k1 := k1.call h5.wf hown
  obtain ⟨r0, r1, r2, r3⟩ := hW.at hin
  have hWh := hW.hi
  have r3 : j + z ≤ mp := r3
  obtain ⟨c', ls', r', as, Dr, w0, w1, w2, w3, w4, w5, q1, q2, q3, q4, q5, q6, -⟩ := r0
  have q4 : 5 + as.length ≤ 2 * z := q4
  injection q6 with _ q6
  subst q6
  have hDl : (Ds.take ((fs'.ct c).mi + 1)).length = (fs'.ct c).mi + 1 := by rw [List.length_take, ← hR.1]; omega
  have hal : as.length = (fs'.ct c).mi + 1 := q5.1.trans hDl
  have esp := hF.esp
  have emi := hF.emi
  subst esp
  subst emi
  have es : b' - (nw (fs'.ct c).mi + 1) <<< (2 : Nat) = stA b' (fs'.ct c).mi := stA_mi (by omega) (by omega)
  refine wp_ev (a := stA b' (fs'.ct c).mi) (by exact h5.st.pre.pre.ss.1) (wp_ite (fun _ => ?_) fun q => absurd (Classical.not_not.mp q) fun q => by
    have := congrArg BitVec.toNat q
    have this : (stA b' (fs'.ct c).mi).toNat = b'.toNat := this
    omega)
  have h6 := h5.toDn (k := 0) (b2 := stA b' (fs'.ct c).mi) (s2 := ⟨upd1 m3 GSS (stA b' (fs'.ct c).mi), s2.clock, s2.ffi⟩) K (Nat.zero_le _) rfl (.refl _ _) rfl rfl hc2
  rw [List.drop_zero, List.drop_zero] at h6
  refine wp_st64 (w := b' - (nw (fs'.ct c).mi + 1) <<< (2 : Nat)) h5.st.pre.pre.ss.2 (wp_popS ?_)
  rw [es]
  have hsrc : MSrcW C σm (upd1 m3 GSS (stA b' (fs'.ct c).mi)) (MA j 0 + 20) as := fun i w q => by
    have hil := (List.getElem?_eq_some_iff.mp q).1
    have e3 : MA j 0 + 20 + nw (4 * i) = MA j (5 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, MA_toNat (by omega), MA_toNat (by omega), nw_toNat (by omega), show (20 : W).toNat = 20 from rfl]; omega
    have e4 := MA_toNat (i := j) (k := 5 + i) (by omega)
    rw [e3]
    refine ⟨?_, by omega, .inr ⟨j, _, hin, by omega, by show _ ≤ 265214230528 + 8 * (j + z); omega⟩⟩
    rw [ld32_congr (m := m3) (by omega) (upd1_ne _ _ fun q => by
      have g := GSS_nat
      have := Memo.align8_toNat (MA j (5 + i)); rw [q] at this; omega)]
    exact w5 i w q
  have eas : nw (fs'.ct c).mi + 1 = nw as.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hal, BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  refine wp_callC hc2 (fun _ => by
    show wp (Nm.l_m_push C (265214230528 + (cref j &&& 1073741823) <<< (3 : Nat) + 20) (nw (fs'.ct c).mi + 1)) _ _ _
    rw [madr j1, eas]
    exact h6.pushs K hsrc (by omega) (q5.mono (.refl _) (fun _ _ => rfl) (.refl _) h5.wf) (.refl _ _)) ?_
  rintro w s4 hc4 h7
  obtain ⟨b2, h7⟩ := h7 hc4
  rw [List.take_append_drop] at h7
  have hlen : (as ++ ws.drop ((fs'.ct c).mi + 1)).length = ws.length := by rw [List.length_append, List.length_drop]; omega
  obtain rfl : b2 = b' := BitVec.eq_of_toNat_eq (by rw [h7.hb, hlen, h4])
  obtain ⟨f2, hf2⟩ : ∃ f2, (as ++ ws.drop ((fs'.ct c).mi + 1))[(fs'.ct c).mi]? = some f2 := ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hlt)⟩
  obtain ⟨-, m1, a2, a3⟩ := h7.arg hf2
  exact wp_pure (hQ hc4 ⟨_, b2, I', fs', _, Ds, c, ls, f2, ⟨k1.hc, k1.kind, k1.hls, k1.hls', k1.en, k1.ee, rfl, by rw [hlen]; exact k1.ena, k1.ekn, rfl, by rw [hlen]; exact hlt, k1.eap, m1, m1, a3, a2, .refl _ _⟩, h7.refs, .inl ⟨.inl rfl, h7⟩⟩)

/-- **The kept value of a recursor**, or the major once more. -/
theorem recGo_wp (K : RC) {f ap mi kn na sp r tr hk n e : W} {s1 : St σ} (h : CR f ap mi kn na sp tr n e s1) {Q : SR → St σ → Prop} (hQ : RCQ Q)
    (hn : ∀ {f : W} {s' : St σ}, CR f ap mi kn na sp tr n e s' → Q (.norm [f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (recGo C [f, ap, mi, kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  refine wp_popS (wp_seqI (fun ys s2 => ∃ cp go, ys = [cp, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e] ∧ CG cp go f ap mi kn na sp tr n e s2) (recCnt_wp K h fun h => ⟨_, _, rfl, h⟩) ?_)
  rintro ys s2 ⟨cp, go, rfl, ty', b', I', fs', ws, Ds, c, ls, hS, hF, hgo⟩
  refine wp_ite (fun _ => wp_pure (hn ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hF⟩)) fun g0 => ?_
  obtain ⟨hlen, i, hi, rfl⟩ := hgo.resolve_left g0
  refine recKeep1_wp K hS hF hlen hi fun {row x s3} hc3 h3 => ?_
  refine wp_seqI (fun ys s4 => ∃ x, ys = [row, x, mscA i, go, f, ap, mi, kn, na, sp, r, tr, base, hk, n, e] ∧ s4.clock ≤ N ∧ KI row x ap mi kn na sp tr n e s4) (recK2_wp K h3 hc3 hi fun hc h => ⟨_, rfl, hc, h⟩) ?_
  rintro ys s4 ⟨x, rfl, hc4, ty', b', I', fs', ws, Ds, c, ls, f1, hF, hR, hor⟩
  dsimp only [recK3, recK4]
  have hlt := hF.lt
  have esp := hF.esp
  have emi := hF.emi
  have hl : 4 * ((fs'.ct c).mi + 1) ≤ b'.toNat ∧ (fs'.ct c).mi < 2 ^ 31 := by
    have eS : SSE = 148176367616 := rfl
    have eB : SSBn = 143881404416 := rfl
    have hbt := K.bt.lo
    rcases hor with ⟨-, h2⟩ | ⟨-, h2, h4⟩
    · have := h2.hb; have := h2.top.hi; omega
    · obtain ⟨j, z, j1, -, j3⟩ := h4.2
      obtain ⟨σm, mp, ep, sh, hle, hW, -⟩ := h2.st.pre.open K.H.ma
      obtain ⟨r0, -, -, r3⟩ := hW.at (hle _ _ j3)
      have hWh := hW.hi
      have r3 : j + z ≤ mp := r3
      obtain ⟨c', ls', r', as, Dr, -, -, -, -, -, -, -, -, -, q4, q5, q6, -⟩ := r0
      have q4 : 5 + as.length ≤ 2 * z := q4
      injection q6 with _ q6
      have hDl : (Ds.take ((fs'.ct c).mi + 1)).length = (fs'.ct c).mi + 1 := by rw [List.length_take, ← hR.1]; omega
      have := q5.1
      rw [← q6, hDl] at this
      omega
  have es : b' - (nw (fs'.ct c).mi + 1) <<< (2 : Nat) = stA b' (fs'.ct c).mi := stA_mi hl.1 hl.2
  by_cases x0 : x = 0
  · subst x0
    have hS : RS ty' b' I' fs' s4 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr := by
      rcases hor with ⟨-, h2⟩ | ⟨⟨R, h1, -⟩, h2, -⟩
      · exact h2
      · exact absurd rfl (h2.st.pre.pre.ref32 h1).2
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q)
    obtain ⟨f2, hf2⟩ : ∃ f2, ws[(fs'.ct c).mi]? = some f2 := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨a1, m1, a2, a3⟩ := hS.arg hf2
    refine wp_ev (a := f2) (by show ld32 C s4.mem ap = _; rw [hF.eap]; exact a1) ?_
    refine wp_callC hc4 (fun hc' => by
      rw [Fd_mforce hctx]
      exact K.M.force v0 ty' b' s4.dec I' fs' f2 m1 (hS.ini K hc') a3 ((hS.rea K).arg (List.mem_of_getElem? a2))) ?_
    rintro w s5 hc5 ⟨ty5, I5, fs5, hm, M, r1, r2⟩
    obtain ⟨g1, g2⟩ := RecI.step hS hF hc5 hm
    have hct : (fs5.ct c) = fs'.ct c := by rw [hm.le.ct]
    exact wp_pure (hn ⟨ty5, b', I5, fs5, ws, Ds, c, ls, g1, ⟨g2.hc, g2.kind, g2.hls, g2.hls', g2.en, g2.ee, g2.esp, g2.ena, g2.ekn, g2.emi, g2.lt, g2.eap, M, m1, r1, by rw [hct]; exact a2, r2⟩⟩)
  · refine wp_seqS (wp_ite (fun q => absurd q x0) fun _ => ?_)
    subst esp
    subst emi
    obtain ⟨R, ho, hx, m1, h6⟩ : ∃ R, C.dom GSS = true ∧ RefM ty'.pool.ms.at_ I' fs' x R ∧
        RS ty' (stA b' (fs'.ct c).mi) I' fs' ⟨upd1 s4.mem GSS (b' - (nw (fs'.ct c).mi + 1) <<< (2 : Nat)), s4.clock, s4.ffi⟩ (ws.drop ((fs'.ct c).mi + 1)) (Ds.drop ((fs'.ct c).mi + 1)) (.app R (Ds.drop ((fs'.ct c).mi + 1))) tr ∧ True := by
      rcases hor with ⟨h1, h2⟩ | ⟨⟨R, h1, h3⟩, h2, -⟩
      · obtain ⟨R, h1, h3⟩ := h1.resolve_left x0
        exact ⟨R, h2.st.pre.pre.ss.2, h1, h2.toDn K (by omega) (by rw [stA_toNat hl.1]; omega) (fact_split h3) (by rw [es]) rfl hc4, trivial⟩
      · have := h2.toDn (k := 0) (b2 := stA b' (fs'.ct c).mi) (s2 := ⟨upd1 s4.mem GSS (b' - (nw (fs'.ct c).mi + 1) <<< (2 : Nat)), s4.clock, s4.ffi⟩) K (Nat.zero_le _) rfl (fact_split h3) (by rw [es]) rfl hc4
        rw [List.drop_zero, List.drop_zero] at this
        exact ⟨R, h2.st.pre.pre.ss.2, h1, this, trivial⟩
    exact wp_st64 ho (wp_pure (hQ.cont ⟨ty', _, I', fs', _, _, 1, R, m1, rfl, .ref hx⟩))

/-- **A recursor.** -/
theorem constRec_wp (K : RC) {kn na sp r tr hk n e : W} {s1 : St σ} (h : CI kn na sp tr n e s1) (hk6 : kn = 6) {Q : SR → St σ → Prop} (hQ : CQ Q) (hn : ∀ {s' : St σ}, CI kn na sp tr n e s' → Q (.norm [kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (constRec C [kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, rfl, rfl⟩ := h
  have hP := hS.st.pre.pre
  have hhi := hS.top.hi
  have hbb := hS.hb
  have hlo := K.bt.lo
  have hl := hS.stk.len
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
  have hkc : (fs'.ct c).kind = 6 := nw_inj (by have := q.kind.2; omega) (by decide) hk6
  obtain ⟨g1, -, -, g2, -⟩ := q.recu hkc
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact g2) (wp_ite (fun q1 => ?_) fun _ => wp_pure (hn h0)))
  have hlt : (fs'.ct c).mi < ws.length := by
    have q1 : nw (fs'.ct c).mi < nw ws.length := q1
    rw [BitVec.lt_def, nw_toNat g1, nw_toNat (by omega)] at q1; exact q1
  obtain ⟨f0, hf0⟩ : ∃ f0, ws[(fs'.ct c).mi]? = some f0 := ⟨_, List.getElem?_eq_getElem hlt⟩
  have es : b' - 4 - nw (fs'.ct c).mi <<< (2 : Nat) = stA b' (fs'.ct c).mi := stA_sub (by omega) (by omega)
  refine wp_ev (a := f0) (by show ld32 C s1.mem (b' - 4 - nw (fs'.ct c).mi <<< (2 : Nat)) = _; rw [es]; exact (hS.arg hf0).1) (wp_popS ?_)
  have hQ' : RCQ (popQ (fun vs => vs.tail.tail.tail) Q) := ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
  generalize hap : b' - 4 - nw (fs'.ct c).mi <<< (2 : Nat) = ap at es
  subst es
  refine wp_seqI (fun ys s2 => ∃ f, ys = [f, stA b' (fs'.ct c).mi, nw (fs'.ct c).mi, nw (fs'.ct c).kind, nw ws.length, b', r, tr, base, hk, nw c, nw ls] ∧ CR f (stA b' (fs'.ct c).mi) (nw (fs'.ct c).mi) (nw (fs'.ct c).kind) (nw ws.length) b' tr (nw c) (nw ls) s2) ?_ ?_
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hap]
    exact recMaj_wp K hS hc hkc hls hls' rfl rfl rfl rfl hlt hf0 fun h => ⟨_, rfl, h⟩
  rintro ys s2 ⟨f, rfl, h2⟩
  refine wp_seqI (fun ys s3 => ∃ f, ys = [f, stA b' (fs'.ct c).mi, nw (fs'.ct c).mi, nw (fs'.ct c).kind, nw ws.length, b', r, tr, base, hk, nw c, nw ls] ∧ CR f (stA b' (fs'.ct c).mi) (nw (fs'.ct c).mi) (nw (fs'.ct c).kind) (nw ws.length) b' tr (nw c) (nw ls) s3) ?_ ?_
  · exact wp_ite (fun _ => recGo_wp K h2 ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => ⟨_, rfl, h⟩) fun _ => wp_pure ⟨f, rfl, h2⟩
  rintro ys s3 ⟨f, rfl, h3⟩
  exact recIota_wp K h3 hQ'
end
end ConPanqueque.Lift.Stores
