import ConPanqueque.Lift.Trial.RecInst
import ConPanqueque.Lift.Trial.XeSort
import ConPanqueque.Lift.Trial.PkNames

/-!
# Trial: a theorem or a definition

**`pk_value_wp`**: `pk_value`, for a name that con-leche does not treat specially, returns only if the record is one that the model accepts (`Rec2`, from a state that `Bnd` allows
behind the chain's); and it leaves the driver's invariant at the environment with the new constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open ConLeche.Model (thmC defnC)
open NM (envWF_thm envWF_defn envWF_axiom hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK kindOf Bnd NR PlainC Carry EnvLe hintReg Rec2 recStart Snap)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The driver's clock. -/
theorem instrT_wp (hA : DomAll C) {s : St σ} (hf : RetOk s.ffi instrName) {vs : List W} {Q : SR → St σ → Prop}
    (h : ∀ s', SameF s.ffi s'.ffi → (∀ q, q ≠ 68719483448 → s'.mem q = s.mem q) → Q (.norm vs) s') :
    wp (PM.ffi C (nm [105, 110, 115, 116, 114]) 0 0 68719483448 8 (PM.pure (SR.norm vs))) Q X s := by
  have e : (68719483448 : W).toNat = 68719483448 := rfl
  have e8 : (8 : W).toNat = 8 := rfl
  refine wp_call_half (name := instrName) hf ⟨by omega, fun x x1 x2 => ?_⟩ fun m' f' q1 q2 _ => wp_pure (h _ q1 fun q hq => q2 q fun x x1 x2 e' => hq ?_)
  · have := align8_toNat x
    exact hA.reg.glob _ (by omega) (by omega) (by omega)
  · have := align8_toNat x
    rw [← e']; exact BitVec.eq_of_toNat_eq (by omega)

/-- **An accepted record continues the chain.** -/
theorem rec_carry {slot : Nat → Nat → Nat} {cmp : LvlCmp} (hcmp : cmp.OK) {env : Env} {g fs0 fs' : State} {cv : ConstantVal} {value : Expr} {isThm : Bool} {seg : List Snap}
    (hr : Rec2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' cv value isThm seg) (hb : Bnd g fs0) (hc : ∃ t, Carry env g t) :
    NM.HeaderGuards env cv ∧ ∃ t, Carry env fs' t := by
  obtain ⟨t, hc⟩ := hc
  obtain ⟨hI0, t0, -, -, hT0⟩ := hb.rel hc
  obtain ⟨hg, _, _, _, st', -, -, -, -, hI, hT⟩ := NM.L2.rec2_run (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok hcmp hr hI0 hT0 (fun j => seg[j - t0.clk]?)
    fun i x hx => by show seg[t0.clk + i - t0.clk]? = _; rw [Nat.add_sub_cancel_left]; exact hx
  exact ⟨hg, st', hI, env, EnvLe.refl _, hT⟩

/-- **From the engine's run to the model's record.** -/
theorem rec_of_runs {slot : Nat → Nat → Nat} {cmp : LvlCmp} {env : Env} {fs0 fs' : State} {cv : ConstantVal} {value : Expr} {isThm : Bool} {tn vn : Nat}
    (hg : (NM.headerB env cv && NM.valueB env cv value) = true) (hct : CtOK env fs0) (ht : NR fs0 tn cv.type) (hv : NR fs0 vn value)
    (hr : Runs (towRec slot cmp tn vn isThm) (recStart fs0) true fs') : ∃ seg, Rec2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' cv value isThm seg := by
  obtain ⟨N, seg, mh, mhl, h⟩ := hr
  exact ⟨seg, hg, tn, vn, N, N, N, mh ++ [], hct, ht, hv, h (N, N) (Nat.le_refl _) (Nat.le_refl _) []⟩

theorem FrS.scr (hD : DomAll C) {A : Atoms} {B : Nat} {env : Env} {m m' : W → W} (hB : B ≤ 3221225472) (hF : FrS C m A B env) (hm : ∀ q, ¬ Scr q → m' q = m q) : FrS C m' A B env := by
  have sn : ∀ {q}, Scr q → _ := fun x => Scr.num x
  refine hF.same hD hB (fun q hq => hm q fun x => ?_) (hF.dep.kinds.congr fun q h1 h2 => hm q fun x => by have := sn x; omega) (fun _ x => x) rfl rfl rfl
  have := sn x
  rcases hq with y | y | y | y | y
  · omega
  · omega
  · omega
  · omega
  · rcases y with y | y
    · have := rwOwn_num y; omega
    · have := pnOwn_num y; omega

/-- The tests do not write the reader's words. -/
theorem ChkStep.prs {m m' : W → W} (h : ChkStep m m') {q : W} (hq : Prs q) : m' q = m q := by
  rcases h q (fun x => by have := x.num; unfold Prs at hq; omega) (fun x => by
      rcases x with x | x
      · have := rwOwn_num x; unfold Prs at hq; omega
      · have := pnOwn_num x; unfold Prs at hq; omega) with e | ⟨a, b, -⟩
  · exact e
  · unfold Prs at hq; omega

/-- What the check of a record may write in the front end's memory. -/
def ChgP (q : W) : Prop := Chg q ∧ ¬ Prs q

theorem ChgP.num {q : W} (h : ChgP q) : q.toNat = 68719483224 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478160 ∨
    (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨
    (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) ∨ q.toNat = 300647743488 ∨ q.toNat = 68719483448 ∨ q.toNat = 68719483544 ∨
    (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36 ∧ q.toNat % 16 = 8) ∨ (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) := by
  have a := h.1.num
  have b := h.2
  unfold Prs at b
  omega

/-- Where the tests have led from the state `s`. -/
structure Kst (C : Ctx) (A : Atoms) (B : Nat) (env : Env) (s s' : St σ) : Prop where
  sf : SameF s.ffi s'.ffi
  st : PStep s.mem s'.mem
  fr : FrS C s'.mem A B env
  pr : ∀ q, Prs q → s'.mem q = s.mem q

section
variable {A : Atoms} {B : Nat} {env : Env} {s s1 s2 : St σ}

theorem Kst.chk (h : Kst C A B env s s1) (h1 : SameF s1.ffi s2.ffi) (h2 : ChkStep s1.mem s2.mem) (h3 : FrS C s2.mem A B env) : Kst C A B env s s2 := by
  exact ⟨h.sf.trans h1, h.st.trans h2.p, h3, fun q hq => (h2.prs hq).trans (h.pr q hq)⟩

theorem Kst.cell (hA : DomAll C) (hB : B ≤ 3221225472) (h : Kst C A B env s s1) (h1 : SameF s1.ffi s2.ffi) {p : W} (hp : p = 68719483448 ∨ p = 68719483544)
    (h2 : ∀ q, q ≠ p → s2.mem q = s1.mem q) : Kst C A B env s s2 := by
  have e : ∀ q, ¬ Scr q → s2.mem q = s1.mem q := fun q hq => h2 q fun x => hq (by rw [x]; exact .inr (hp.imp id .inl))
  exact ⟨h.sf.trans h1, h.st.trans (.scr e), h.fr.scr hA hB e, fun q hq => (h2 q (by rintro rfl; unfold Prs at hq; revert hq; rcases hp with rfl | rfl <;> decide)).trans (h.pr q hq)⟩
end

section
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

/-- The terms and the table after a step that only drops numbers which no node has. -/
theorem FInv.after (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {fs' : State} (hx : (cutN fs.atoms S.keep).Ext fs'.atoms) (e1 : fs'.nodes = fs.nodes)
    (e2 : fs'.ct = fs.ct) (e3 : fs'.cfg = fs.cfg) : CtOK env fs' ∧ ∀ n, n < nn → NR fs' n (absN fs.atoms fs.nodes n) := by
  have hw := h.pre.wf
  have okc : NodesOK (cutN fs.atoms S.keep) fs.nodes := nodesOK_cut hw.nodes h.lt
  constructor
  · have q := CtOK'.cut h.ct S.keep
    have hI := regState_inv hw h.inj h.lt
    have := CtOK.mono (env := env) (s := regState fs S.keep) q hI.wf (hI.wf.setAtoms hx).1
    unfold CtOK at this ⊢
    rw [e1, e2, e3]; exact this
  · intro n hn
    obtain ⟨cells, hp0, -⟩ := h.pre.far
    have hs : n < fs.nodes.size := by rw [hp0.evm.nod.sz]; exact hn
    unfold NR; rw [e1]
    exact ⟨hs, (NM.L2.absN_ext okc hx (fun _ _ q => q) n _ (Array.getElem?_eq_getElem hs)).trans (absN_cut _ _ _ _)⟩

/-- Ids whose names are all different are no more than there are ids. -/
theorem nodup_len {f : Nat → Name} {xs : List Nat} (h : Name.nodup (xs.map f) = true) {n : Nat} (hx : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  have nd : xs.Nodup := by
    clear hx
    induction xs with
    | nil => exact .nil
    | cons a l ih =>
      simp only [List.map_cons, Name.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨fun q => ?_, ih h.2⟩
      have := h.1
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this (List.mem_map_of_mem q)
  have := List.Nodup.length_le_of_subset nd (l₂ := List.range n) fun x q => List.mem_range.mpr (hx x q)
  rwa [List.length_range] at this

/-- What a record may write in the front end's memory. -/
def KStep (m m' : W → W) : Prop := ∀ q, AreaG q → ¬ ChgP q → q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → m' q = m q

set_option maxRecDepth 8000 in
/-- **`pk_value`**, at a name without a gate. -/
theorem pk_value_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : cmp.OK)
    (hz : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) {c tn vn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn) (hv : vn < nn)
    {kd lpp rk fl : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296)
    (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) (hng : (kd = 2 → natOpName (fs.atoms.name c) = false) ∧ (kd = 7 → fs.atoms.name c ∉ reduceOpNames)) (hrk : s.mem 68719484768 = 0 ∨ ∃ pw, ld64 C s.mem (115964116992 + nw c <<< (4 : Nat) + 8) = some pw ∧ pw >>> (48 : Nat) ≠ 0) (hfl : fl.toNat < 256) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0)
    {cv : ConstantVal} {value : Expr} {ci : ConstantInfo} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hval : value = absN fs.atoms fs.nodes vn)
    (hci : (kd = 3 ∧ ci = thmC cv) ∨ (kd = 7 ∧ ci = .axiomInfo cv) ∨ ∃ hint, kd = 2 ∧ ci = defnC cv value hint ∧ rk = rkW (hintRank hint) ∧ (∀ r, hintRank hint = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ hintReg hint = false)) :
    wp (Nm.l_pk_value C (nw c) (I.N tn) (I.N vn) kd lpp (nw xs.length) rk fl) (fun _ s' => SameF s.ffi s'.ffi ∧ KStep s.mem s'.mem ∧ (fs.atoms.name c ≠ sorryAxName ∧ fs.atoms.name c ∉ reduceOpNames) ∧ ∃ fs0 g' seg, Bnd g fs0 ∧
      Rec2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 g' cv value (decide (kd = 3)) seg ∧ ∃ S' Lp' ty' b' I' fs' c', I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧ (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) ∧
        FInv hctx hA hX slot cmp B nnm (env.consC ci) S' Lp' Rl nn ty' b' s' I' fs' g' [] c') X s := by
  have hB := h.bB
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have ec : (nw c).toNat = c := nw_toNat (by omega)
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have wn := watch_nat hcn
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  obtain ⟨ek, hek⟩ : ∃ ek : W, ek = if kd = 7 then 1 else kd := ⟨_, rfl⟩
  have ek3 : (ek = 3) = (kd = 3) := by rw [hek]; rcases hci with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ <;> decide
  have enm : nms fs.atoms (xs.map nw) = xs.map fs.atoms.name := by
    unfold nms; rw [List.map_map]
    exact List.map_congr_left fun x hx => by show fs.atoms.name (nw x).toNat = _; rw [nw_toNat (by have := hxs' x hx; omega)]
  have hlp : ∀ w ∈ xs.map nw, w.toNat < nnm := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    rw [nw_toNat (by have := hxs' x hx; omega)]; exact hxs x hx
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B := fun n q => ⟨by have := h.hi n q; omega, h.hi n q⟩
  have hK : LitK fs.atoms := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, L⟩ := hp0.evm.lvl.2.2
    refine fun k x hx => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rcases e with rfl | rfl
      · exact ⟨_, L.natV x ((L.nat x).1 hx)⟩
      · obtain ⟨a, b⟩ := (L.big x).1 hx; exact ⟨_, L.bigV x a b⟩
    · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.str x).1 hx; obtain ⟨z, z1, -⟩ := L.strV x a b d; exact ⟨z, z1⟩
    · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.byt x).1 hx; obtain ⟨z, z1, -⟩ := L.bytV x a b d; exact ⟨z, z1⟩
  -- a term of a node, after some tests
  have den0 := den_of_rep hA hp0.evm.nod h.pre.wf.nodes hh h.mono
  have pden : ∀ {s1 : St σ} {N t}, PStep s.mem s1.mem → Den C s.mem fs.atoms B N t → Den C s1.mem fs.atoms B N t := fun p d =>
    d.keep (.refl _) (Nat.le_refl _) fun N h1 h2 _ => by obtain ⟨e1, e2, e3, e4, -⟩ := p.node hA h1 h2; exact ⟨e1, e2, e3, e4⟩
  have pgo : ∀ {m1 : W → W} {q : W}, PStep s.mem m1 → 115964116992 ≤ q.toNat → q.toNat < 179048546304 → (q.toNat < 120259084288 ∨ 120393302016 ≤ q.toNat) → m1 q = s.mem q := fun p a b c => p.same fun x => by have := x.num; omega
  have pL : ∀ {s1 : St σ}, PStep s.mem s1.mem → LpA C s1.mem lpp (nw xs.length) (xs.map nw) := fun p => by
    refine ⟨⟨hL.ids.1, fun i hi => ?_⟩, hL.len, hL.al, hL.lo, hL.hi⟩
    have e := ad4_toNat (p := lpp) (i := i) (by have := hL.ids.1; omega)
    have hi' : i < xs.length := by rwa [List.length_map] at hi
    have := hL.al
    exact (ld32_congr (by omega) (pgo p (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))).trans (hL.ids.2 i hi)
  show wp (Nm.s_pk_value C _ _ _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_value]
  refine wp_ev (a := s.mem 68719484768) (ld64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  refine wp_retS ?_
  refine wp_seqI (fun vs s' => vs = [nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · obtain ⟨pw, w1, w2⟩ := hrk.resolve_left q
    exact wp_ev w1 (wp_ite (fun e => absurd e w2) fun _ => wp_pure ⟨rfl, rfl⟩)
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_call ((pk_names_wp (s := s.dec) hctx hA hE (hP.cellK h.nam hc) h.nam hc).imp (fun al s1 h1 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨⟨m1, f1⟩, hR⟩ := h1
  have m1 : s1.mem = s.mem := m1
  have f1 : s1.ffi = s.ffi := f1
  obtain ⟨rfl, hsp, nsy, nrd⟩ : al = 0 ∧ NM.L2.special (fs.atoms.name c) = false ∧ fs.atoms.name c ≠ sorryAxName ∧ fs.atoms.name c ∉ reduceOpNames := by
    rcases hR with h | ⟨h0, ⟨-, h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact h
    · exact absurd h2 (hng.2 h1)
    · have h3 := hng.1 h1
      simp only [natOpName, Bool.or_eq_false_iff] at h3
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
      rcases h2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h h0
      · rw [h4] at h; exact nomatch h
      · rw [h5] at h; exact nomatch h
      · rw [h6] at h; exact nomatch h
      · rw [h7] at h; exact nomatch h
  have k1 : Kst C fs.atoms B env s s1 := by
    have e : ∀ q, ¬ Scr q → s1.mem q = s.mem q := fun q _ => by rw [m1]
    exact ⟨by rw [f1]; exact .refl _, .scr e, h.fr.scr hA hB e, fun q _ => by rw [m1]⟩
  clear m1 f1 hR
  have sweep : ∀ n, n < nn → wp (Fd C Nm.prog (nm [102, 101, 95, 111, 107, 95, 115, 119, 101, 101, 112]) [I.N n]) (fun _ s' => Kst C fs.atoms B env s s') X s1.dec := fun n hn => by
    unfold Fd
    rw [Nm.F_fe_ok_sweep hctx]
    refine (sweep_wp hctx hA hK (s := s1.dec) (hh n hn).1 k1.fr.dep fun N h1 h2 => ?_).imp (fun _ s' q => k1.chk (by rw [q.1]; exact .refl _) q.2.1.chk (k1.fr.okStep hA q.2.1 q.2.2.1)) fun _ _ _ x => x
    obtain ⟨t', ht'⟩ := h.dens N h1 (by have := (hh n hn).2; omega)
    exact ⟨_, pden (s1 := s1) k1.st ht'⟩
  refine wp_popS (wp_seqI (fun vs s' => vs = [(0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ Kst C fs.atoms B env s s')
    (wp_ite (fun _ => wp_call ((sweep vn hv).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) fun _ => wp_call ((sweep tn ht).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s2 ⟨rfl, k2⟩
  nrm
  refine wp_seqI (fun vs s' => vs = [(0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ Kst C fs.atoms B env s s' ∧ NM.headerB env cv = true) ?_ ?_
  · unfold Fd
    rw [Nm.F_pk_const_syn hctx]
    refine wp_call ((const_syn_wp hctx hA hK hE (s := s2.dec) (Lp := xs.map nw) (nn := nnm) (c := nw c) (h.drop.same k2.sf) k2.fr (pden (s1 := s2) k2.st (den0 tn ht)) (pL (s1 := s2) k2.st)
      (h.nam.move rfl fun q q1 q2 => pgo k2.st (by omega) (by omega) (by omega)) (by rw [ec]; exact hc) hlp).imp (fun _ s' q => wp_pure ⟨rfl, k2.chk q.1 q.2.1 q.2.2.1, ?_⟩) fun _ _ _ x => wp_throw x)
    have := q.2.2.2; rw [ec, enm] at this; rw [hcv]; exact header_of this.1 hsp this.2.1 this.2.2
  rintro vs s3 ⟨rfl, k3, hH⟩
  nrm
  refine wp_popS (wp_seqI (fun vs s' => vs = [ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s3) (wp_ite (fun q => wp_pure ⟨by rw [hek, ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [hek, ite_eq_right q], rfl⟩) ?_)
  rintro vs s3 ⟨rfl, rfl⟩
  nrm
  unfold Fd
  rw [Nm.F_pk_term_syn hctx]
  refine wp_call ((term_syn_wp hctx hA hK hX (s := s3.dec) (Lp := xs.map nw) (h.drop.same k3.sf) k3.fr (pden (s1 := s3) k3.st (den0 vn hv)) (pL (s1 := s3) k3.st)).imp (fun w s4 q => ?_) fun _ _ _ x => wp_throw x)
  have k4 := k3.chk q.1 q.2.1 q.2.2.1
  refine wp_popS (wp_seqI (fun vs s' => vs = [w, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s4 ∧ w = 0) (wp_ite (fun q0 => wp_pure ⟨rfl, rfl, q0⟩) fun _ => ?_) ?_)
  · -- the value is bad
    refine wp_call ((sort_zero_wp hcmp (hE 1) hXp (h.step (s' := s4.dec) k4.sf k4.st k4.fr) ht (by have := (NM.headerB_sound hH).nofvar; rw [hcv] at this; exact this)).imp (fun w1 s' q => ?_) fun _ _ _ x => wp_throw x)
    refine wp_popS (wp_seqI (fun _ _ => True) (wp_ite (fun _ => wp_call (q.imp (fun _ _ _ => wp_ite (fun _ => wp_throw (hE _ _)) fun _ => wp_pure trivial) fun _ _ _ x => wp_throw x)) fun _ => wp_pure trivial) fun _ _ _ => wp_throw (hE _ _))
  rintro vs s4 ⟨rfl, rfl, w0⟩
  try nrm
  have hV : NM.valueB env cv value = true := by
    have := value_of (cv := cv) (v := value) (env := env) (by rw [hcv, hval]; have := q.2.2.2 w0; rw [enm] at this; exact this)
    exact this
  -- `nm_check`
  refine wp_seqI (fun vs s' => vs = [w, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ ∃ s6 s7 : St σ, (∀ q, AreaG q → s7.mem q = s6.mem q) ∧ Kst C fs.atoms B env s s6 ∧ SameF s6.ffi s7.ffi ∧
      ∃ S' ty' b' I' fs0 fs' c', FInv hctx hA hX slot cmp B nnm env S' Lp Rl nn ty' b' s7 I' fs' fs' [] c' ∧ I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ S'.nm = S.nm ∧ Bnd g fs0 ∧
        (∃ seg, Rec2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' cv value (decide (kd = 3)) seg) ∧ (∀ n, n < nn → NR fs' n (absN fs.atoms fs.nodes n)) ∧ Kst C fs'.atoms B env s7 s') ?_ ?_
  · have k6 := k4
    have h6 := h.step k6.sf k6.st k6.fr
    rw [Nm.F_nm_check hctx]
    refine wp_call ((nm_check_wp hA hcmp hz (hE 1) hXp h6.pre.dec h6.lt h6.inj h6.stat.stat ht hv).imp (fun _ s7 a => wp_pure ?_) fun _ _ _ x => wp_throw x)
    obtain ⟨a1, fs0, fs', I', ty', b', c', a2, ⟨a3, a4, a5, a6⟩, a7, a8, a9, a10, a11, a12, a13, a14⟩ := a
    obtain ⟨o1, o2⟩ := h6.after (fs' := fs0) a3 a4 a5 a6
    obtain ⟨seg, r⟩ := rec_of_runs (cv := cv) (value := value) (by rw [hH, hV]; rfl) o1 (by rw [hcv]; exact o2 tn ht) (by rw [hval]; exact o2 vn hv) a7
    have bg := h.near.bnd a2
    rw [show decide (ek = 3) = decide (kd = 3) from decide_eq_decide.mpr (iff_of_eq ek3)] at r
    have h7 := h6.check a1 a14 a8 a9 a10 a11 a12 a13 (rec_carry hcmp r bg h.car).2
    exact ⟨rfl, s4, s7, a14, k6, a1, _, ty', b', I', fs0, fs', c', h7, a12, a9, a8.name, rfl, bg, ⟨seg, r⟩, (h6.after a8 a9 a10 a11).2,
      ⟨.refl _, fun _ _ _ _ => .inl rfl, h7.fr, fun _ _ => rfl⟩⟩
  rintro vs s8 ⟨rfl, s6, s7, m7, k6, f7, S', ty', b', I', fs0, fs', c', h7, a12, a9, an, sn, bg, ⟨seg, r⟩, nr, k8⟩
  try nrm
  have h8 := h7.step k8.sf k8.st k8.fr
  -- the front end's memory so far
  have so : ∀ q : W, AreaG q → ¬ ChgP q → s8.mem q = s.mem q := fun q q1 q2 => by
    by_cases hq : Prs q
    · exact (k8.pr q hq).trans ((m7 q q1).trans (k6.pr q hq))
    · have q2 : ¬ Chg q := fun x => q2 ⟨x, hq⟩
      exact (k8.st.same q2).trans ((m7 q q1).trans (k6.st.same q2))
  refine wp_seqI (fun vs s' => vs = [w, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s8) (wp_pure ⟨rfl, rfl⟩) ?_
  rintro vs s8 ⟨rfl, rfl⟩
  try nrm
  refine wp_popS (wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s' = s8)
    (wp_ite (fun q => wp_pure ⟨by rw [ite_eq_left q], rfl⟩) fun q => wp_pure ⟨by rw [ite_eq_right q], rfl⟩) ?_)
  rintro vs s8 ⟨rfl, rfl⟩
  try nrm
  -- the constant is stored
  obtain ⟨cells8, hp8, -⟩ := h8.pre.far
  have hh8 : ∀ n, n < nn → (I'.N n).toNat < 2 ^ 32 := fun n q => by have := h8.hi n q; omega
  have hlen : xs.length < 2 ^ 28 := by
    have nd : Name.nodup cv.levelParams = true := by
      simp only [NM.headerB, NM.headerGB, Bool.and_eq_true] at hH; exact hH.1.1.1.1.1.1.1.2
    have := nodup_len (f := fs.atoms.name) (by rw [hcv] at nd; exact nd) hxs
    have := h.nam.bd
    omega
  have args : ArgsAt C s8.mem lpp (xs.map nw) := by
    refine ⟨hL.al, hL.ids.1, fun j x hj => ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have e : slot4 lpp j = ad4 lpp j := by unfold slot4 ad4 nw; bv_omega
    have e2 := ad4_toNat (p := lpp) (i := j) (by have := hL.ids.1; omega)
    have hj2 : j < xs.length := by rwa [List.length_map] at hj'
    have := hL.al
    rw [e]
    refine (ld32_congr (by omega) (so _ (by unfold AreaG; rw [align8_toNat]; omega) fun x => by have := x.num; rw [align8_toNat] at this; omega)).trans ((hL.ids.2 j hj').trans ?_)
    rw [← hj, List.getElem?_eq_getElem hj']
  have kk : ek = nw (kindOf (some ci)) ∧ PlainC ci ∧ ci.name = fs.atoms.name c ∧ ci.toConstantVal = cv := by
    rcases hci with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hint, rfl, rfl, -⟩ <;> exact ⟨by rw [hek]; rfl, trivial, by rw [hcv]; rfl, rfl⟩
  obtain ⟨kk1, kk2, kk3, kk4⟩ := kk
  have hG := (rec_carry hcmp r bg h.car).1
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ SameF s8.ffi s'.ffi ∧
      ∃ i pl k n a', InstQ C { S' with fe := s8.mem } fs' I' s8.mem c ek fl (if kd = 2 then I.N vn else 0) tn xs i pl k n a' s'.mem)
    (wp_call ((show wp (Nm.l_fe_inst C (nw c) ek fl (I.N tn) (if kd = 2 then I.N vn else 0) lpp (nw xs.length)) _ _ _ by
      rw [← a12]
      exact (fe_inst_wp (s := s8.dec) hA hA.domL hX (hE 14) hp8.evm.lvl hp8.evm.nod hh8 h8.pre.wf h8.drop h8.room h8.cin hcn (by rw [hek]; rcases hci with ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩ <;> rw [e] <;> decide) hfl
        (by split; (exact hh8 vn hv); decide) ht args (fun x hx => by have := hxs' x hx; omega) hlen (by omega) (by omega)).imp (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x))) ?_
  rintro vs s9 ⟨rfl, f9, i, pl, k, n, a', hq⟩
  try nrm
  have iB := hq.lt
  have r0 := rowA_nat iB
  have r56 : (rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  refine wp_seqI (fun vs s' => vs = [if kd = 2 then I.N vn else 0, w, ek, (0 : W), nw c, I.N tn, I.N vn, kd, lpp, nw xs.length, rk, fl] ∧ s'.ffi = s9.ffi ∧ s'.mem = upd1 s9.mem (rowA i + 56) rk)
    (wp_call ((c_row_wp hctx (s := s9.dec) (c := nw c) hq.own fun e => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun x s' ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)) ?_
  · subst e3
    refine wp_upd (m := upd1 s9.mem (rowA i + 56) rk) ?_ (wp_pure ⟨rfl, e2, rfl⟩)
    rw [e1]; exact st64_dom (gl _ (by show (rowA i + 56).toNat % 8 = 0; omega) (by show _ ≤ (rowA i + 56).toNat; omega) (by show (rowA i + 56).toNat < _; omega))
  rintro vs s10 ⟨rfl, f10, m10⟩
  try nrm
  refine wp_seqI (fun _ s' => s' = s10) (wp_pure rfl) ?_
  rintro vs s11 e11
  have e11 := e11.symm
  subst e11
  have hfr : env.find? ci.name = none := by have := hG.fresh; rw [hcv] at this; rw [kk3]; exact this
  have hsp : NM.L2.special ci.name = false := by rw [kk3]; exact hsp
  obtain ⟨S2, Lp2, fs2, h10⟩ : ∃ S2 Lp2 fs2, (FInv hctx hA hX slot cmp B nnm (env.consC ci) S2 Lp2 Rl nn ty' b' s10 I' fs2 fs' [] c' ∧ fs2.nodes = fs'.nodes ∧ fs2.atoms.name = fs'.atoms.name ∧ (∀ p ps, S' p ps → S2 p ps) ∧ ∀ n, n < nn → absN fs2.atoms fs'.nodes n = absN fs'.atoms fs'.nodes n) := by
    subst kk1
    refine h8.install (s' := s10) (i := i) (pl := pl) (k := k) (n := n) (tn := tn) (vn := vn) (rk := rk) (m1 := s9.mem) (a' := a') (by show SameF s8.ffi s10.ffi; rw [f10]; exact f9) hcn c00 hq
      (fun q hq' => by show s10.mem q = _; rw [m10, upd1_ne _ _ hq']) (by
        show ld64 C s10.mem _ = _
        rw [m10, ld64_dom (gl _ (by omega) (by omega) (by omega)), upd1_self])
      hf hf8 hlen (by rw [an, kk3]) hfr (NM.L2.special_lit hsp) kk2 ?_ ht (by rw [kk4, hcv]; exact nr tn ht) (by rw [kk4, hcv, an])
      (rank := match ci with | .defnInfo _ _ hint => hintRank hint | _ => none) (reg := match ci with | .defnInfo _ _ hint => hintReg hint | _ => false) ?_ ?_
    · rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, -, rfl, -⟩
      · exact envWF_thm h.ct.wf hG.toHeaderG
      · exact envWF_axiom h.ct.wf hG.toHeaderG
      · exact envWF_defn h.ct.wf hint hG.toHeaderG (NM.valueB_sound hV)
    · intro e
      rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, g0, rfl, g1, g2, g3⟩
      · exact absurd e (by simp [kindOf])
      · exact absurd e (by simp [kindOf])
      · exact ⟨by rw [ite_eq_left g0, a12], hv, g1, g2, g3⟩
    · intro cv' value' hint' e
      rcases hci with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hint, -, rfl, -⟩
      · exact nomatch e
      · exact nomatch e
      · obtain ⟨-, rfl, rfl⟩ := ConstantInfo.defnInfo.inj e
        exact ⟨by rw [hval]; exact nr vn hv, rfl, rfl⟩
  refine wp_pure ⟨?_, fun q q1 q2 q3 q4 q5 => ?_, ⟨nsy, nrd⟩, fs0, fs', seg, bg, r, S2, Lp2, ty', b', I', fs2, c', a12, h10.2.1.trans a9, h10.2.2.1.trans an, fun p ps q => h10.2.2.2.1 p ps (by show S'.nm p ps; rw [sn]; exact q), fun n hn => by
    have := h10.2.2.2.2 n hn; rw [a9] at this; rw [this]; have := (nr n hn).2; rw [a9] at this; exact this, h10.1⟩
  · show SameF s.ffi s10.ffi; rw [f10]; exact ((k6.sf.trans f7).trans k8.sf).trans f9
  · show s10.mem q = _
    have e : ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) ∧ ¬ LlOwn q := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · unfold AreaG at q1; omega
      · have := (show LvA q from .inr (.inl x.ls)).num; unfold AreaG at q1; omega
    rw [m10, upd1_ne _ _ (ne_of_toNat (by omega)), hq.out q q3 q4 q5 e.2 (by omega)]
    exact so q q1 q2
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_value_wp
