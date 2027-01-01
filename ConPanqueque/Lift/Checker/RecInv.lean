import ConPanqueque.Lift.Checker.FeTab
import ConPanqueque.Lift.Checker.NodeHdr

/-!
# between two records

The invariant that the driver keeps between two records, `FInv`: the engine's (`EPre`), what the front end's tests need (`FrS`), the constant table against con-leche's
environment (`CtOK`), and a state of the model that the chain of records has reached (`Near`, `Carry`).  **`EPre.step`**: the engine's invariant survives the front end's tests.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK kindOf Bnd)

variable {σ : Type}

/-- **The reader's words**: the ids of the lines read, its counters and cells. -/
def Prs (q : W) : Prop := (108447924224 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) ∨ (68719483456 ≤ q.toNat ∧ q.toNat < 68719483512) ∨ q.toNat = 68719483392

/-- The driver's cells that a record writes: the name at hand, the clock. -/
def Scr (q : W) : Prop := q = 300647743488 ∨ q = 68719483448 ∨ q = 68719483544 ∨ Prs q

theorem Scr.num {q : W} (h : Scr q) : q.toNat = 300647743488 ∨ q.toNat = 68719483448 ∨ q.toNat = 68719483544 ∨ (108447924224 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) ∨ (68719483456 ≤ q.toNat ∧ q.toNat < 68719483512) ∨ q.toNat = 68719483392 := by
  rcases h with h | h | h | h
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr (.inl rfl)
  · rw [h]; exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr h))

/-- The words that the tests of a record write. -/
def Chg (q : W) : Prop := DepC q ∨ TabZ q ∨ Scr q ∨ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 36507222016 ∧ q.toNat % 16 = 8)

/-- **A step of the front end's tests**: the cells of `Chg`; in the nodes only the flag `NF_OK`. -/
def PStep (m m' : W → W) : Prop := ∀ q, ¬ DepC q → ¬ TabZ q → ¬ Scr q →
  m' q = m q ∨ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 36507222016 ∧ q.toNat % 16 = 8 ∧ m' q = m q ||| okB)

theorem ChkStep.p {m m' : W → W} (h : ChkStep m m') : PStep m m' := fun q a b _ => h q a b

theorem PStep.scr {m m' : W → W} (h : ∀ q, ¬ Scr q → m' q = m q) : PStep m m' := fun q _ _ a => .inl (h q a)

theorem PStep.trans {m m' m'' : W → W} (h : PStep m m') (k : PStep m' m'') : PStep m m'' := fun q a b c => by
  rcases h q a b c with h | ⟨a1, a2, a3, h⟩ <;> rcases k q a b c with k | ⟨_, _, _, k⟩
  · exact .inl (k.trans h)
  · exact .inr ⟨by assumption, by assumption, by assumption, by rw [k, h]⟩
  · exact .inr ⟨a1, a2, a3, by rw [k, h]⟩
  · exact .inr ⟨a1, a2, a3, by rw [k, h, or_okB_idem]⟩

theorem PStep.same {m m' : W → W} (h : PStep m m') {q : W} (hq : ¬ Chg q) : m' q = m q := by
  rcases h q (fun x => hq (.inl x)) (fun x => hq (.inr (.inl x))) (fun x => hq (.inr (.inr (.inl x)))) with e | ⟨a, b, c, -⟩
  · exact e
  · exact absurd (.inr (.inr (.inr ⟨a, b, c⟩))) hq

theorem Chg.num {q : W} (h : Chg q) : q.toNat = 68719483224 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478160 ∨
    (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨
    (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) ∨ q.toNat = 300647743488 ∨ q.toNat = 68719483448 ∨ q.toNat = 68719483544 ∨
    (2 ^ 35 ≤ q.toNat ∧ q.toNat < 36507222016 ∧ q.toNat % 16 = 8) ∨
    (108447924224 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) ∨ (68719483456 ≤ q.toNat ∧ q.toNat < 68719483512) ∨ q.toNat = 68719483392 ∨
    (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) := by
  rcases h with h | (h | h) | (rfl | rfl | rfl | h) | h
  · have := h.num; omega
  · have := rwOwn_num h; omega
  · have := pnOwn_num h; omega
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  · unfold Prs at h; omega
  · omega

theorem Chg.g {q : W} (h : Chg q) : AreaG q := by have := h.num; unfold AreaG; omega

/-- The parts of a node's row after the step. -/
theorem PStep.node {C : Ctx} (hD : DomAll C) {m m' : W → W} (h : PStep m m') {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) :
    ld8 C m' (N <<< (4 : Nat) + 12) = ld8 C m (N <<< (4 : Nat) + 12) ∧ ld32 C m' (N <<< (4 : Nat) + 8) = ld32 C m (N <<< (4 : Nat) + 8) ∧
    ld32 C m' (N <<< (4 : Nat)) = ld32 C m (N <<< (4 : Nat)) ∧ ld32 C m' (N <<< (4 : Nat) + 4) = ld32 C m (N <<< (4 : Nat) + 4) ∧
    ∀ fl, ld8 C m (N <<< (4 : Nat) + 13) = some fl → ∃ fl', ld8 C m' (N <<< (4 : Nat) + 13) = some fl' ∧ fl' &&& 1 = fl &&& 1 := by
  have hd := (dom_w1 hD h1 h2).1
  have e := w1A_toNat h2
  have hw : m' (w1A N) = m (w1A N) ∨ m' (w1A N) = m (w1A N) ||| okB := by
    rcases h (w1A N) (fun x => by have := x.num; omega) (fun x => by have := x.num; omega) (fun x => by
      have := x.num
      omega) with e | ⟨-, -, -, e⟩
    · exact .inl e
    · exact .inr e
  have hw' : (m' (w1A N)).toNat % 2 ^ 40 = (m (w1A N)).toNat % 2 ^ 40 ∧ (m' (w1A N)).toNat / 2 ^ 40 % 2 = (m (w1A N)).toNat / 2 ^ 40 % 2 := by
    rcases hw with e | e <;> rw [e]
    · exact ⟨rfl, rfl⟩
    · exact ⟨(okB_parts _).1, (okB_parts _).2.2⟩
  obtain ⟨a1, a2, a3, -⟩ := row_rd (C := C) m h2 hd
  obtain ⟨b1, b2, b3, -⟩ := row_rd (C := C) m' h2 hd
  obtain ⟨e0, ea⟩ := node_ad h2
  have a4 := ea 4 (by decide)
  simp only [show (4 : W).toNat = 4 from rfl] at a4
  refine ⟨?_, ?_, ld32_congr (by omega) (h.same fun x => ?_), ld32_congr (by omega) (h.same fun x => ?_), fun fl hfl => ⟨_, b2, ?_⟩⟩
  · rw [a1, b1, show (m' (w1A N)).toNat / 2 ^ 32 % 256 = (m (w1A N)).toNat / 2 ^ 32 % 256 by omega]
  · rw [a3, b3, show (m' (w1A N)).toNat % 2 ^ 32 = (m (w1A N)).toNat % 2 ^ 32 by omega]
  · have := x.num; rw [align8_toNat] at this; omega
  · have := x.num; rw [align8_toNat] at this; omega
  · rw [← Option.some.inj (a2.symm.trans hfl)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega

/-- The range is not changed by the step. -/
theorem PStep.rngW {C : Ctx} (hD : DomAll C) {m m' : W → W} (h : PStep m m') {N w : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32)
    (hw : ld32 C m (N <<< (4 : Nat) + 12) = some w) : ∃ w', ld32 C m' (N <<< (4 : Nat) + 12) = some w' ∧ w' >>> (16 : Nat) = w >>> (16 : Nat) := by
  have hd := (dom_w1 hD h1 h2).1
  have e := w1A_toNat h2
  have hw' : (m' (w1A N)).toNat / 2 ^ 42 = (m (w1A N)).toNat / 2 ^ 42 := by
    rcases h (w1A N) (fun x => by have := x.num; omega) (fun x => by have := x.num; omega) (fun x => by
      have := x.num
      omega) with e | ⟨-, -, -, e⟩ <;> rw [e]
    exact (okB_parts _).2.1
  obtain ⟨-, -, -, a, -⟩ := row_rd (C := C) m h2 hd
  obtain ⟨-, -, -, b, -⟩ := row_rd (C := C) m' h2 hd
  obtain rfl := Option.some.inj (a.symm.trans hw)
  refine ⟨_, b, BitVec.eq_of_toNat_eq ?_⟩
  have := (m (w1A N)).isLt; have := (m' (w1A N)).isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem NodeRep.pstep {C : Ctx} (hD : DomAll C) {m m' : W → W} (hs : PStep m m') {I : IdMap} {nn : Nat} {nodes : Array NEnt} (h : NodeRep C m I nn nodes)
    (hi : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32) : NodeRep C m' I nn nodes := by
  have lt : ∀ {n e}, nodes[n]? = some e → n < nn := fun {n e} q => by rw [← h.sz]; exact (Array.getElem?_eq_some_iff.mp q).1
  have mk : ∀ {n}, n < nn → ld32 C m' (I.N n <<< (2 : Nat)) = ld32 C m (I.N n <<< (2 : Nat)) := fun {n} q => by
    have h1 := h.lo n q; have h2 := hi n q
    have e : (I.N n <<< (2 : Nat) : W).toNat = 4 * (I.N n).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact ld32_congr (by omega) (hs.same fun x => by have := x.num; rw [align8_toNat] at this; omega)
  refine ⟨h.sz, h.cap, h.lo, fun n e he => ?_, fun n e he => by rw [mk (lt he)]; exact h.ovf n e he, fun n e he ho => by
    rw [mk (lt he)]
    obtain ⟨w, x1, x2, x3⟩ := h.far n e he ho
    obtain ⟨g1, g2⟩ := wmf_ad w
    refine ⟨w, x1, ?_, x3⟩
    generalize (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W) = p at *
    rw [← x2]; exact ld32_congr g1 (hs.same fun x => by have := x.num; rw [align8_toNat] at this; omega), fun n hn => by
    obtain ⟨w, x1, x2⟩ := h.rng n hn
    obtain ⟨w', y1, y2⟩ := hs.rngW hD (h.lo n hn) (hi n hn) x1
    exact ⟨w', y1, fun A => y2.trans (x2 A)⟩⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hs.node hD (h.lo n (lt he)) (hi n (lt he))
  obtain ⟨r, ⟨fl, f1, f2⟩, M, ⟨w, w1, w2⟩, M2⟩ := h.row n e he
  obtain ⟨fl', f3, f4⟩ := e5 fl f1
  refine ⟨?_, ⟨fl', f3, f4.trans f2⟩, M, ⟨w, (mk (lt he)).trans w1, w2.imp_right fun ⟨g1, g2, g3, g4⟩ => ⟨g1, g2, (ld64_congr' (hs.same fun x => ?_)).trans g3, g4⟩⟩, M2⟩
  · generalize e.row = r0 at r ⊢
    cases r0 <;> (simp only [NRow] at r ⊢; simp only [e1, e2, e3, e4]; exact r)
  · have := x.num
    have g5 : 140660178944 ≤ (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat) : W).toNat := by
      have q1 : (w >>> (1 : Nat) &&& 536870911 : W).toNat ≤ 536870911 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (140660178944 : W).toNat = 140660178944 from rfl]; omega
    omega

theorem cfg_step {C : Ctx} {A : Atoms} {env : ConLeche.Env} {m m' : W → W} {φ φ' : HolFfiState σ} {a a' : Atoms} {cfg : LitCfg} {ct : NM.L2.CTab} (h : CfgTab C m φ a cfg ct) (hφ : SameF φ φ') (ha : a.Ext a') (hL : LitI m A env) (hL' : LitI m' A env)
    (e : ∀ q : W, 68719477248 ≤ q.toNat → q.toNat < 68719477760 → m' q = m q) : CfgTab C m' φ' a' cfg ct := by
  have ec : ∀ {p c}, (68719477248 ≤ BitVec.toNat p ∧ BitVec.toNat p < 68719477760) → Cell C m p c → Cell C m' p c := fun hp q => ⟨by rw [ld64, e _ hp.1 hp.2]; exact q.1, q.2⟩
  have ef : ∀ {p f} {P : Prop}, (m p ≠ 0 ↔ P) → (m' p ≠ 0 ↔ P) → Flag C m p f → Flag C m' p f := fun {p f P} h1 h2 ⟨w, q, r⟩ => by
    rw [ld64] at q
    split at q
    · rename_i d
      obtain rfl := Option.some.inj q
      refine ⟨m' p, by rw [ld64, ite_eq_left d], Iff.trans ?_ r⟩
      by_cases x : P
      · exact ⟨fun y => absurd y (h2.2 x), fun y => absurd y (h1.2 x)⟩
      · exact ⟨fun _ => Decidable.not_not.mp fun y => x (h1.1 y), fun _ => Decidable.not_not.mp fun y => x (h2.1 y)⟩
    · exact nomatch q
  have hn : a'.name = a.name := ha.name
  have hi : ∀ (i : Nat) N, opNs[i]? = some N → (68719477248 ≤ (68719477272 + nw i <<< (3 : Nat) : W).toNat ∧ (68719477272 + nw i <<< (3 : Nat) : W).toNat < 68719477760) := fun i N q => by
    have q : i < 14 := (List.getElem?_eq_some_iff.mp q).1
    have e1 : (nw i).toNat = i := nw_toNat (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1, show (68719477272 : W).toNat = 68719477272 from rfl]; omega
  constructor
  · exact h.instr.same hφ
  · exact ef hL.fN hL'.fN h.natLit
  · exact ef hL.fB hL'.fB h.byteLit
  · rw [hn]; exact ⟨ec (by decide) h.zero.1, h.zero.2⟩
  · rw [hn]; exact ⟨ec (by decide) h.succ.1, h.succ.2⟩
  · rw [hn]; exact ⟨ec (by decide) h.tru.1, h.tru.2⟩
  · rw [hn]; exact ⟨ec (by decide) h.fls.1, h.fls.2⟩
  · rw [hn]; exact fun i N q => let ⟨c, c1, c2⟩ := h.ops i N q; ⟨c, ec (hi i N q) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.size; ⟨c, ec (by decide) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.get; ⟨c, ec (by decide) c1, c2⟩
  · rw [hn]; exact ⟨ec (by decide) h.str.1, h.str.2⟩
  · rw [hn]; exact ⟨ec (by decide) h.byt.1, h.byt.2⟩
  · exact let ⟨f, c, c1, c2, c3⟩ := h.strT; ⟨f, c, ef hL.fS hL'.fS c1, ec (by decide) c2, c3⟩
  · exact let ⟨c, c1, c2⟩ := h.bytT; ⟨c, ec (by decide) c1, c2⟩
  · exact ec (by decide) h.amk
  · exact ec (by decide) h.u8
  · exact ec (by decide) h.u8o
  · exact ec (by decide) h.nil
  · exact ec (by decide) h.cons
  · exact ec (by decide) h.chr
  · exact ec (by decide) h.chrO
  · exact ec (by decide) h.strO
  · exact ec (by decide) h.nat
  · rw [hn]; exact h.strN
  · rw [hn]; exact h.natN
  · exact h.ofl


section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp} {A : Atoms} {env : Env}

/-- **The engine's invariant after the front end's tests.** -/
theorem EPre.step (hA : DomAll C) {l : List (Nat × Nat)} {c : Lsp} (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs)
    (hφ : SameF s.ffi s'.ffi) (hs : PStep s.mem s'.mem) (hL : LitI s.mem A env) (hL' : LitI s'.mem A env) (hz : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none)
    (hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (NM.L2.typeLeaf2 fs (fs.ct c).ty)) :
    EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
  obtain ⟨cells, hp, -⟩ := h.far
  have hJ := h.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  have hS := hp.evm.lvl
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => hs.same fun x => by have := x.num; unfold AreaCt at hq; omega
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => hs.same fun x => by
    have := x.num; have := hq.imp LvA.num LtA.num; omega
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  refine h.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
    (fun q q1 _ _ => hs.same fun x => q1 x.g.c) (NodeRep.pstep hA hs hp.evm.nod fun n hn => hM.idr.N_lt n hn) (.refl _) ?_ (fun c hc => by
      obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := I) rfl (.refl _) ct c hc
      exact ⟨w, w1, { q with pool := by rw [show poolE { S with fe := s'.mem } = poolE S from congrArg BitVec.toNat ((hs.same fun x => by have := x.num; revert this; decide).trans (hcfg.fe _ (by unfold AreaGc; decide)))]; exact q.pool }⟩)
    ⟨cfg_step hcfg.toCfgTab hφ (.refl _) hL hL' fun q q1 q2 => hs.same fun x => by have := x.num; omega, fun _ _ => rfl⟩ hmo ?_
  · exact ⟨hS.1.frame hA.domL fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hA.domL.reg rfl rfl fun q hq => fr q (.inr hq)⟩
  · refine ⟨⟨fun _ _ => rfl, hz⟩, hd, fun c w hc hk w1 => ⟨(e32 c hc).trans w1, ?_⟩, fun c _ h1 h2 => absurd h1 h2, fun c c' w hc hc' k1 k2 w1 w2 => ?_, hcls.ar⟩
    · obtain ⟨w', y, w1', -, w3, -⟩ := hcls.c c hc hk
      obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
      have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
      exact ld8_congr (ct _ (by unfold AreaCt; omega))
    · exact hcls.ci c c' w hc hc' k1 k2 ((e32 c hc).symm.trans w1) ((e32 c' hc').symm.trans w2)
end

/-! ### The front end's memory -/

/-- The words that `FrS` reads, but for the constants' rows. -/
def FrA (q : W) : Prop := (2 ^ 35 ≤ q.toNat ∧ q.toNat < 36507222016) ∨ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) ∨ (68719477248 ≤ q.toNat ∧ q.toNat < 68719477496) ∨
  (119185342464 ≤ q.toNat ∧ q.toNat < 124554051584) ∨ TabZ q

theorem FrA.g {q : W} (h : FrA q) : AreaG q := by
  rcases h with h | h | h | h | h
  · unfold AreaG; omega
  · unfold AreaG; omega
  · unfold AreaG; omega
  · unfold AreaG; omega
  · exact Chg.g (.inr (.inl h))

section
variable {C : Ctx} {A A' : Atoms} {B : Nat} {env : Env}

/-- `FrS` stays when its words do, but for the literals' flags, which are exact at the environment afterwards. -/
theorem FrS.sameL (hD : DomAll C) {m m' : W → W} {env' : Env} (hB : B ≤ 2281701376) (hF : FrS C m A B env) (hm : ∀ q, FrA q → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m' q = m q) (hK : Kinds C m' A env')
    (hr : ∀ t : Expr, t.constsResolve env = true → t.constsResolve env' = true) (hL : LitI m' A env') : FrS C m' A B env' := by
  have hm2 : ∀ q, TabZ q → m' q = m q := fun q hq => hm q (.inr (.inr (.inr (.inr hq)))) (by have := hq.num; omega)
  have nd : ∀ {N k : W}, 2 ^ 31 ≤ N.toNat → N.toNat < 2281701376 → k.toNat < 16 → m' (align8 (N <<< (4 : Nat) + k)) = m (align8 (N <<< (4 : Nat) + k)) := fun {N k} h1 h2 hk =>
    hm _ (.inl (by have := (node_ad (by omega : N.toNat < 2 ^ 32)).2 k hk; rw [align8_toNat]; omega)) (by have := (node_ad (by omega : N.toNat < 2 ^ 32)).2 k hk; rw [align8_toNat]; omega)
  have n4 : ∀ {N k : W}, N.toNat < 2 ^ 32 → k.toNat < 16 → k.toNat % 4 = 0 → (N <<< (4 : Nat) + k : W).toNat % 4 = 0 := fun {N k} h2 hk h4 => by have := (node_ad h2).2 k hk; omega
  have z : ∀ N : W, N <<< (4 : Nat) + 0 = N <<< (4 : Nat) := fun N => BitVec.add_zero _
  have rd : ∀ N : W, 2 ^ 31 ≤ N.toNat → N.toNat < 2281701376 → ld8 C m' (N <<< (4 : Nat) + 12) = ld8 C m (N <<< (4 : Nat) + 12) ∧
      ld32 C m' (N <<< (4 : Nat) + 8) = ld32 C m (N <<< (4 : Nat) + 8) ∧ ld32 C m' (N <<< (4 : Nat)) = ld32 C m (N <<< (4 : Nat)) ∧
      ld32 C m' (N <<< (4 : Nat) + 4) = ld32 C m (N <<< (4 : Nat) + 4) := fun N h1 h2 => by
    refine ⟨ld8_congr (nd h1 h2 (by decide)), ld32_congr (n4 (by omega) (by decide) (by decide)) (nd h1 h2 (by decide)), ?_, ld32_congr (n4 (by omega) (by decide) (by decide)) (nd h1 h2 (by decide))⟩
    have := ld32_congr (C := C) (n4 (N := N) (k := 0) (by omega) (by decide) (by decide)) (nd h1 h2 (by decide))
    rwa [z] at this
  have bk : ∀ {N t}, Den C m' A B N t → Den C m A B N t := fun h => h.keep (.refl _) (Nat.le_refl _) fun N h1 _ h3 => by
    obtain ⟨e1, e2, e3, e4⟩ := rd N h1 (by omega); exact ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩
  obtain ⟨f, hf⟩ := hF.pn
  have fw : ∀ N t, Den C m A B N t → Den C m' A B N t := fun _ _ h => h.keep (.refl _) (Nat.le_refl _) fun N h1 _ h3 => rd N h1 (by omega)
  refine ⟨⟨hK, hL, fun N t hd hq => ?_, hF.dep.cap, hF.dep.tbl.keep (fun q hq => hm q (.inr (.inr (.inr (.inl (by unfold OkT at hq; omega))))) (by unfold OkT at hq; omega)) fw hr⟩, fun N t hd w hw => ?_, fun N t hd => ?_, fun N t hd v hv => ?_, hF.memo.congr (rwL hD) fun a ha => hm2 a (.inl ha),
    ⟨f, hf.congr (pnL hD) fun a ha => hm2 a (.inr ha)⟩⟩
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have e := w1A_toNat r.hi; have := r.lo; have := r.hi; have := r.bd
    rw [hm _ (.inl (by omega)) (by omega)] at hq
    exact hr t (hF.dep.ok N t (bk hd) hq)
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    exact hF.rng N t (bk hd) w ((ld32_congr (n4 r.hi (by decide) (by decide)) (nd r.lo (Nat.lt_of_lt_of_le r.bd hB) (by decide))).symm.trans hw)
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have hN := r.bd; have hN' := r.lo; have hi := r.hi
    obtain ⟨v, h1, h0, h2, h3⟩ := hF.par N t (bk hd)
    have cg : ∀ {q w : W}, q.toNat % 4 = 0 → 119185342464 ≤ q.toNat → q.toNat < 124554051584 → ld32 C m q = some w → ld32 C m' q = some w := fun h4 a b e =>
      (ld32_congr h4 (hm _ (.inr (.inr (.inr (.inl (by rw [align8_toNat]; omega))))) (by rw [align8_toNat]; omega))).trans e
    have e1 : (110595407872 + N <<< (2 : Nat) : W).toNat = 110595407872 + 4 * N.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (110595407872 : W).toNat = 110595407872 from rfl]; omega
    refine ⟨v, cg (by omega) (by omega) (by omega) h1, h0, h2, fun q => ?_⟩
    obtain ⟨o, n, L, g1, g2, g3, g6, g4, g5⟩ := h3 q
    have e2 : (123480309760 + v <<< (3 : Nat) : W).toNat = 123480309760 + 8 * v.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (123480309760 : W).toNat = 123480309760 from rfl]; omega
    have e3 : (123480309760 + v <<< (3 : Nat) + 4 : W).toNat = 123480309760 + 8 * v.toNat + 4 := by
      rw [BitVec.toNat_add, e2, show (4 : W).toNat = 4 from rfl]; omega
    have e4 : (123481358336 + o <<< (2 : Nat) : W).toNat = 123481358336 + 4 * o.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (123481358336 : W).toNat = 123481358336 from rfl]; omega
    refine ⟨o, n, L, cg (by omega) (by omega) (by omega) g1, cg (by omega) (by omega) (by omega) g2, g3, g6, ⟨g4.1, fun i hi => ?_⟩, g5⟩
    have := ad4_toNat (p := 123481358336 + o <<< (2 : Nat)) (i := i) (by omega)
    exact cg (by omega) (by omega) (by omega) (g4.2 i hi)
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    exact hF.fv N t (bk hd) v ((ld8_congr (nd r.lo (Nat.lt_of_lt_of_le r.bd hB) (by decide))).symm.trans hv)

/-- `FrS` stays when its words do; the environment may have grown by constants that no literal needs. -/
theorem FrS.same (hD : DomAll C) {m m' : W → W} {env' : Env} (hB : B ≤ 2281701376) (hF : FrS C m A B env) (hm : ∀ q, FrA q → m' q = m q) (hK : Kinds C m' A env')
    (hr : ∀ t : Expr, t.constsResolve env = true → t.constsResolve env' = true) (l1 : natLitStored env' = natLitStored env) (l2 : byteLitStored env' = byteLitStored env)
    (l3 : strLitStored env' = strLitStored env) : FrS C m' A B env' := by
  refine hF.sameL hD hB (fun q hq _ => hm q hq) hK hr ?_
  have hl := hF.dep.lits
  exact ⟨by rw [hm _ (.inr (.inl (by decide))), l1]; exact hl.fN, by rw [hm _ (.inr (.inl (by decide))), l2]; exact hl.fB, by rw [hm _ (.inr (.inl (by decide))), l3]; exact hl.fS,
    fun p N hp => by have := litCells_num hp; rw [hm _ (.inr (.inr (.inl (by omega))))]; exact hl.cell p N hp⟩

/-- `FrS` at other atoms that give the nodes the same terms. -/
theorem FrS.atoms {m : W → W} (hF : FrS C m A B env) (hb : ∀ N t, Den C m A' B N t → Den C m A B N t) (hf : ∀ N t, Den C m A B N t → Den C m A' B N t) (hn : A'.name = A.name) : FrS C m A' B env := by
  have en : ∀ L, nms A' L = nms A L := fun L => by unfold nms; rw [hn]
  refine ⟨⟨by unfold Kinds; rw [hn]; exact hF.dep.kinds, ?_, fun N t hd => hF.dep.ok N t (hb N t hd), hF.dep.cap, hF.dep.tbl.keep (fun _ _ => rfl) hf fun _ x => x⟩, fun N t hd => hF.rng N t (hb N t hd), fun N t hd => ?_,
    fun N t hd => hF.fv N t (hb N t hd), hF.memo, hF.pn⟩
  · have hl := hF.dep.lits
    exact ⟨hl.fN, hl.fB, hl.fS, by rw [hn]; exact hl.cell⟩
  · obtain ⟨v, h1, h0, h2, h3⟩ := hF.par N t (hb N t hd)
    refine ⟨v, h1, h0, h2, fun q => ?_⟩
    obtain ⟨o, n, L, g⟩ := h3 q
    exact ⟨o, n, L, by rw [en]; exact g⟩

/-- The kinds, from the constant table. -/
theorem kinds_of {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {m : W → W} {I : IdMap} {ct : CTab} (h : CtTab C S Lp Rl nn m I A ct)
    (hk : ∀ c, (ct c).kind = kindOf (env.find? (A.name c))) : Kinds C m A env := fun c hc => by
  obtain ⟨w, w1, q⟩ := h c hc
  have e := ctA q.lt (k := 0) (by decide)
  have z0 : (94489280512 + w <<< (7 : Nat) + 0 : W) = 94489280512 + w <<< (7 : Nat) := BitVec.add_zero _
  rw [z0, show (0 : W).toNat = 0 from rfl] at e
  have := q.lt
  refine ⟨w, _, w1, q.kind.1, ?_, by omega, by omega⟩
  have hk := hk c
  have k2 := q.kind.2
  constructor
  · intro h0
    cases z : env.find? (A.name c) with
    | none => rw [z] at hk; exact absurd (by rw [hk]; rfl) h0
    | some ci => rfl
  · intro h0 e0
    have e0 : (ct c).kind = 0 := nw_inj (b := 0) (by omega) (by decide) e0
    cases z : env.find? (A.name c) with
    | none => rw [z] at h0; exact nomatch h0
    | some ci => rw [hk, z] at e0; cases ci <;> exact absurd e0 (by simp [kindOf])

/-- **The terms of the nodes are the same at other atoms**, if the engine's store gives them the same. -/
theorem den_back (hD : DomAll C) {m : W → W} {I : IdMap} {nn : Nat} {nodes : Array NEnt} (h : NodeRep C m I nn nodes) (hA : NodesOK A nodes) (hA' : NodesOK A' nodes) (hB : B ≤ 2 ^ 32)
    (hhi : ∀ n, n < nn → (I.N n).toNat < B) (hmo : ∀ i j, i < j → j < nn → (I.N i).toNat < (I.N j).toNat) (hs : ∀ N : W, 2 ^ 31 < N.toNat → N.toNat < B → ∃ n, n < nn ∧ I.N n = N)
    (hz : ld8 C m ((2147483648 : W) <<< (4 : Nat) + 12) = some 0) (he : ∀ n, n < nn → absN A' nodes n = absN A nodes n) : ∀ N t, Den C m A' B N t → Den C m A B N t := fun N t hd => by
  obtain ⟨k, _, _, _, r, k13, v⟩ := hd.view
  have hN : 2 ^ 31 < N.toNat := by
    refine Nat.lt_of_le_of_ne r.lo fun e => ?_
    obtain rfl : N = 2147483648 := BitVec.eq_of_toNat_eq e.symm
    have := nw_inj (a := k) (b := 0) (by omega) (by decide) (Option.some.inj (r.tg.symm.trans hz))
    subst this
    cases v; omega
  obtain ⟨n, hn, rfl⟩ := hs N hN r.bd
  have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B := fun n q => ⟨by have := hhi n q; omega, hhi n q⟩
  rw [hd.uniq (den_of_rep hD h hA' hh hmo n hn), he n hn]
  exact den_of_rep hD h hA hh hmo n hn
end

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.EPre.step
#print axioms ConPanqueque.Lift.Front.FrS.same
#print axioms ConPanqueque.Lift.Front.den_back
