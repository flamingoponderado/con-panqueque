import ConPanqueque.Lift.Checker.RecTop
import ConPanqueque.Lift.Checker.RecInv
import ConPanqueque.Lift.Checker.IotaParts
import ConPanqueque.Lift.Checker.ShSvc

/-!
# the engine's invariant after the core on shared terms

**`EPre.tried`**: what the core writes (`Sh.Wm`) leaves the engine's invariant as it is, at the atoms with the core's new levels: the scratch stack is empty, the stores of the levels and the tables of their
comparison hold what they should (`Sh.Lvs`), and its own words are the front end's (`AreaGc`), of which the engine only says that it does not write them.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Nf (LeqRep LeqOwn)
open ConPanqueque.Lift.Front (LitI cfg_step)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt)
open ConLeche (Env)

variable {σ : Type}

/-- **The nodes of the input**, when words behind them change. -/
theorem NodeRep.low {C : Ctx} {m m' : W → W} {I : IdMap} {nn : Nat} {nodes : Array NEnt} (h : NodeRep C m I nn nodes) (hi : ∀ n, n < nn → (I.N n).toNat < 2281701376)
    (hs : ∀ q : W, ¬ CoreW q.toNat → m' q = m q) : NodeRep C m' I nn nodes := by
  have lt : ∀ {n e}, nodes[n]? = some e → n < nn := fun {n e} q => by rw [← h.sz]; exact (Array.getElem?_eq_some_iff.mp q).1
  have mk : ∀ {n}, n < nn → ld32 C m' (I.N n <<< (2 : Nat)) = ld32 C m (I.N n <<< (2 : Nat)) := fun {n} q => by
    have h1 := h.lo n q; have h2 := hi n q
    have e : (I.N n <<< (2 : Nat) : W).toNat = 4 * (I.N n).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact ld32_congr (by omega) (hs _ fun x => by unfold CoreW at x; rw [align8_toNat] at x; omega)
  have nd : ∀ {n} {k : W}, n < nn → k.toNat < 16 → m' (align8 (I.N n <<< (4 : Nat) + k)) = m (align8 (I.N n <<< (4 : Nat) + k)) ∧ (I.N n <<< (4 : Nat) + k : W).toNat = 16 * (I.N n).toNat + k.toNat := fun {n k} q hk => by
    have h1 := h.lo n q; have h2 := hi n q
    have e : (I.N n <<< (4 : Nat) + k : W).toNat = 16 * (I.N n).toNat + k.toNat := by rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact ⟨hs _ fun x => by unfold CoreW at x; rw [align8_toNat] at x; omega, e⟩
  have l4 : ∀ {n} {k : W}, n < nn → k.toNat < 16 → k.toNat % 4 = 0 → ld32 C m' (I.N n <<< (4 : Nat) + k) = ld32 C m (I.N n <<< (4 : Nat) + k) := fun {n k} q hk hk4 => by
    obtain ⟨a, b⟩ := nd q hk; exact ld32_congr (by omega) a
  refine ⟨h.sz, h.cap, h.lo, fun n e he => ?_, fun n e he => by rw [mk (lt he)]; exact h.ovf n e he, fun n e he ho => by
    rw [mk (lt he)]
    obtain ⟨w, x1, x2, x3⟩ := h.far n e he ho
    obtain ⟨g1, g2⟩ := wmf_ad w
    refine ⟨w, x1, ?_, x3⟩
    generalize (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W) = p at *
    rw [← x2]; exact ld32_congr g1 (hs _ fun x => by unfold CoreW at x; rw [align8_toNat] at x; omega), fun n hn => by
    obtain ⟨w, x1, x2⟩ := h.rng n hn
    exact ⟨w, (l4 hn (by decide) (by decide)).trans x1, x2⟩⟩
  have hn := lt he
  have e1 := ld8_congr (C := C) (nd (k := 12) hn (by decide)).1
  have e2 := l4 (k := 8) hn (by decide) (by decide)
  have e3 : ld32 C m' (I.N n <<< (4 : Nat)) = ld32 C m (I.N n <<< (4 : Nat)) := by
    have := l4 (k := 0) hn (by decide) (by decide); rwa [show ∀ z : W, z + 0 = z from fun z => BitVec.add_zero z] at this
  have e4 := l4 (k := 4) hn (by decide) (by decide)
  have e5 := ld8_congr (C := C) (nd (k := 13) hn (by decide)).1
  obtain ⟨r, ⟨fl, f1, f2⟩, M, ⟨w, w1, w2⟩, M2⟩ := h.row n e he
  refine ⟨?_, ⟨fl, e5.trans f1, f2⟩, M, ⟨w, (mk hn).trans w1, w2.imp_right fun ⟨g1, g2, g3, g4⟩ => ⟨g1, g2, (ld64_congr' (hs _ fun x => ?_)).trans g3, g4⟩⟩, M2⟩
  · generalize e.row = r0 at r ⊢
    cases r0 <;> (simp only [NRow] at r ⊢; simp only [e1, e2, e3, e4]; exact r)
  · unfold CoreW at x
    have g5 : 140660178944 ≤ (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat) : W).toNat ∧ (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat) : W).toNat < 144955146240 := by
      have q1 : (w >>> (1 : Nat) &&& 536870911 : W).toNat ≤ 536870911 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (140660178944 : W).toNat = 140660178944 from rfl]; omega
    omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp} {A A' : Atoms} {env : Env}

theorem recSvc_leq (hA : DomAll C) {l : List (Nat × Nat)} {c : Lsp} : LeqIn C (recSvc hctx hA hX slot S Lp Rl nn cmp l c) :=
  (leqIn_withLeq (LeqFree.withSub (LeqFree.withCh (LeqFree.withFy (LeqFree.withPr (LeqFree.withPf (LeqFree.withMach (leqFree_tyBase hA.domL _)))))))).withCt.withCfg.withMore.withCls.withSip.withLsp

/-- **The core's own words change.** -/
theorem EPre.coreW (hA : DomAll C) {l : List (Nat × Nat)} {c : Lsp} (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs)
    (hφ : SameF s.ffi s'.ffi) (hs : ∀ q : W, ¬ CoreW q.toNat → s'.mem q = s.mem q) (hL : LitI s.mem A env) (hL' : LitI s'.mem A env) (hz : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none)
    (hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (NM.L2.typeLeaf2 fs (fs.ct c).ty)) (hi : ∀ n, n < nn → (I.N n).toNat < 2281701376) :
    EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
  obtain ⟨cells, hp, -⟩ := h.far
  have hJ := h.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  have hS := hp.evm.lvl
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => hs q fun x => by unfold CoreW at x; unfold AreaCt at hq; omega
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => hs q fun x => by
    unfold CoreW at x; have := hq.imp LvA.num LtA.num; omega
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  refine h.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
    (fun q q1 _ _ => hs q fun x => q1 x.c) (hp.evm.nod.low hi hs) (.refl _) ?_ (fun c hc => by
      obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := I) rfl (.refl _) ct c hc
      exact ⟨w, w1, { q with pool := by rw [show poolE { S with fe := s'.mem } = poolE S from congrArg BitVec.toNat ((hs _ (by unfold CoreW; decide)).trans (hcfg.fe _ (by unfold AreaGc; decide)))]; exact q.pool }⟩)
    ⟨cfg_step hcfg.toCfgTab hφ (.refl _) hL hL' fun q q1 q2 => hs q fun x => by unfold CoreW at x; omega, fun _ _ => rfl⟩ hmo ?_
  · exact ⟨hS.1.frame hA.domL fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hA.domL.reg rfl rfl fun q hq => fr q (.inr hq)⟩
  · refine ⟨⟨fun _ _ => rfl, hz⟩, hd, fun c w hc hk w1 => ⟨(e32 c hc).trans w1, ?_⟩, fun c _ h1 h2 => absurd h1 h2, fun c c' w hc hc' k1 k2 w1 w2 => ?_, hcls.ar⟩
    · obtain ⟨w', y, w1', -, w3, -⟩ := hcls.c c hc hk
      obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
      have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
      exact ld8_congr (ct _ (by unfold AreaCt; omega))
    · exact hcls.ci c c' w hc hc' k1 k2 ((e32 c hc).symm.trans w1) ((e32 c' hc').symm.trans w2)

/-- **After the core on shared terms**, the scratch stack empty. -/
theorem EPre.tried (hA : DomAll C) {l : List (Nat × Nat)} {c : Lsp} (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty 143881404416 s I fs)
    (hφ : SameF s.ffi s'.ffi) (hv : Sh.Lvs C S s.mem fs.atoms s'.mem A') (hg : s'.mem GSS = 143881404416) (hL : LitI s.mem A env) (hL' : LitI s'.mem A env) (hz : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none)
    (hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (NM.L2.typeLeaf2 fs (fs.ct c).ty)) (hi : ∀ n, n < nn → (I.N n).toNat < 2281701376) :
    ∃ ty', EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty' 143881404416 s' I { fs with atoms := A' } := by
  have hV : EnvN (lvlSvc hctx hA.domL hX slot S) := envN_of hA
  have rN : Sh.Rem.toNat = 149253259296 := rfl
  have gN := GSS_nat
  have sN : SSBn = 143881404416 := rfl
  have remA : ∀ q, q = Sh.Rem → AtA q := fun q hq => .inr (by
    have := congrArg BitVec.toNat hq; exact .inr (.inr (.inr (.inl (by omega)))))
  classical
  -- the stores of levels, and the scratch stack
  let P1 : W → Prop := fun q => AtA q ∨ AreaT q ∨ q = GSS
  let m1 : W → W := fun q => if P1 q then s'.mem q else s.mem q
  have i1 : ∀ q, P1 q → m1 q = s'.mem q := fun q hq => ite_eq_left hq
  have o1 : ∀ q, ¬ P1 q → m1 q = s.mem q := fun q hq => ite_eq_right hq
  have hr : RepsN C S m1 A' := ⟨hv.rep.1.frame hA.domL fun q hq => i1 q (.inl (.inl hq)), fun p ps q => (hv.rep.2.1 p ps q).frame hv.rep.1.n26 (.refl _) fun x hx => i1 x (.inl (.inl (.inr (.inl hx.ls)))),
    hv.rep.2.2.frame hA.domL.reg rfl rfl fun q hq => i1 q (.inl (.inr hq))⟩
  obtain ⟨ty', st1⟩ := h.atoms hV (s' := { s' with mem := m1 }) (a' := A') hφ hv.ext hr ((i1 _ (.inr (.inr rfl))).trans hg) (fun a a1 _ a3 => by
      have : (143881404416 : W).toNat = 143881404416 := rfl
      omega)
    fun a a1 a2 a3 => o1 a fun x => x.elim a1 fun x => x.elim a2 a3
  -- the comparison
  let m2 : W → W := fun q => if LeqOwn q then s'.mem q else m1 q
  have i2 : ∀ q, LeqOwn q → m2 q = s'.mem q := fun q hq => ite_eq_left hq
  have o2 : ∀ q, ¬ LeqOwn q → m2 q = m1 q := fun q hq => ite_eq_right hq
  have st2 := st1.pre.own (T' := recSvc hctx hA hX slot S Lp Rl nn cmp l c) (s' := { s' with mem := m2 }) hV (.refl _) (O := LeqOwn) (fun q hq => by
      obtain ⟨a, b, c, d, -⟩ := leqOwn_sep hq; exact ⟨a, b, c, d⟩) o2
    ((recSvc_leq hA).put st1.pre.tab (.refl _) (hv.leq.frame hA.domL (.refl _) i2) o2)
  have oC : ∀ q : W, ¬ CoreW q.toNat → s'.mem q = m2 q := fun q hq => by
    by_cases a : LeqOwn q
    · exact (i2 q a).symm
    by_cases b : P1 q
    · exact ((o2 q a).trans (i1 q b)).symm
    refine (hv.same q fun x => ?_).trans ((o2 q a).trans (o1 q b)).symm
    rcases x with x | x | x | x
    · exact b (.inl (.inl x))
    · exact a x
    · by_cases c : q.toNat = 68719477760
      · exact b (.inr (.inr (BitVec.eq_of_toNat_eq (c.trans gN.symm))))
      · by_cases d : AreaT q
        · exact b (.inr (.inl d))
        · unfold Sh.OwnK at x; unfold AreaT at d; unfold CoreW at hq; omega
    · exact b (.inl (remA q x))
  refine ⟨ty', EPre.coreW hA st2.pre (s' := s') (A := A) (env := env) (.refl _) oC (ConPanqueque.Lift.Nd.LitI_keep hL fun q q1 _ q3 => ?_) hL' hz (fun c h0 hk => by rw [typeLeaf_nodes (s := fs) (t := { fs with atoms := A' }) rfl]; exact hd c h0 hk) hi⟩
  refine (o2 q fun x => ?_).trans (o1 q fun x => ?_)
  · have := LeqOwn.nu x; omega
  · rcases x with x | x | x
    · have := x.imp LvA.num LtA.num; omega
    · unfold AreaT at x; omega
    · have := congrArg BitVec.toNat x; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.tried
