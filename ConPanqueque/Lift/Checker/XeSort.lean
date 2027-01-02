import ConPanqueque.Lift.Checker.RecStep

/-!
# "this term is a type"

**`xe_sort_of_wp`**: at a term without free variables, `xe_sort_of` returns the sort that the model's inference and reduction give (`SortRun`), from the start of a judgement; the
engine's invariant holds after it, and of the front end's memory only the entries' own part (`XoR`) has changed.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

/-- **The model's run**: the empty frame, the type of the node, its sort. -/
def SortRun (slot : Nat → Nat → Nat) (cmp : LvlCmp) (tn : Nat) (fs : State) (l : Nat) (fs' : State) : Prop :=
  ∃ f0 fs1 t fs2, NM.L2.internF ⟨0, []⟩ fs = .ok (f0, fs1) ∧ Runs (fun i => dropN2 (towF slot cmp i) tn f0) fs1 t fs2 ∧
    Runs (fun k => ensureSortT2 (fun v => whnf2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp k.1) k.2 v) t) fs2 l fs'

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {ι : Type}
  {Tf : ι → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {N : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp}

/-- `infer` and `ensure_sort` in the empty frame. -/
theorem sortBody_wp (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (K : CvK hctx hD hX slot S cmp Tw nn N) (i : ι) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s I fs) {tn f0 : Nat} (ht : tn < nn) (hf : fs.frames[f0]? = some ⟨0, []⟩) {f g : List W → List W} :
    wp (PM.popS f ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N tn, I.F f0, 1]).call (fun w1 => PM.popS g
        ((Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116]) [w1]).call (fun w2 => PM.pure (SR.retv w2)) PM.throw)) PM.throw))
      (retQ fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s.mem s.ffi I fs (fun l fs' _ => (∃ t fs2, Runs (fun i => dropN2 (towF slot cmp i) tn f0) fs t fs2 ∧
        Runs (fun k => ensureSortT2 (fun v => whnf2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp k.1) k.2 v) t) fs2 l fs') ∧ l < fs'.atoms.nl ∧ x = nw l) s') X s := by
  have hV := H.env
  have G := K.chk H i
  have hWn : WnAt (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N := (K.r i c 0 (.inl rfl)).2
  refine wp_popS (wp_callC (N := N) hN (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s.mem s.ffi I fs (fun t fs' I' => Runs (fun i => dropN2 (towF slot cmp i) tn f0) fs t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s')
    (fun hl => G.inf c _ _ _ _ _ tn f0 _ hl h.dec ht hf) ?_)
  rintro _ s2 hc2 ⟨t, fs2, I2, ty2, ⟨a2, htR, rfl⟩, st2⟩
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc2) st2.pre.dec htR) ?_)
  rintro _ s3 hc3 ⟨l, fs3, I3, ty3, ⟨a3, hl1, -, rfl⟩, st3⟩
  exact wp_pure ⟨l, fs3, I3, ty3, ⟨⟨t, fs2, a2, a3⟩, hl1, rfl⟩, st2.trans st3⟩
end
end ConPanqueque.Lift.Stores

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

/-- **The driver does not see the entries' memory.** -/
theorem FInv.xo' (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ XoR q → s'.mem q = s.mem q) (hxo : XoOK C s'.mem) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c := by
  have o : ∀ q : W, ¬ (68719478272 ≤ q.toNat ∧ q.toNat < 68719478336) → ¬ (68719482240 ≤ q.toNat ∧ q.toNat < 68719482496) → ¬ (224682573824 ≤ q.toNat ∧ q.toNat < 226427404288) →
      ¬ (287762808832 ≤ q.toNat ∧ q.toNat < 287763070976) → q.toNat ≠ 68719478352 → s'.mem q = s.mem q := fun q a b c d e => hs q fun x => by unfold XoR at x; omega
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega)
  have hF : FrS C s'.mem fs.atoms B env := by
    refine h.fr.same hA h.bN (fun q hq => ?_) (h.fr.dep.kinds.congr fun q h1 h2 => o q (by omega) (by omega) (by omega) (by omega) (by omega)) (fun _ x => x) rfl rfl rfl
    rcases hq with x | x | x | x | x
    · exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases x with x | x
      · have := rwOwn_num x; exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
      · have := pnOwn_num x; exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
  have hp := h.pre
  obtain ⟨cells, hp0, -⟩ := hp.far
  have hJ := hp.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp0.evm.mach
  have hS := hp0.evm.lvl
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => by unfold AreaCt at hq; exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => by have := hq.imp LvA.num LtA.num; exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
  have an : ∀ q, AreaN q → s'.mem q = s.mem q := fun q hq => by unfold AreaN at hq; exact o q (by omega) (by omega) (by omega) (by omega) (by omega)
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  have pre : EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
    refine hp.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
      (fun q q1 _ _ => hs q fun x => q1 x.g.c) (hp0.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl an) (.refl _) ?_ (fun c hc => by
        obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := I) rfl (.refl _) ct c hc
        exact ⟨w, w1, { q with pool := by rw [show poolE { S with fe := s'.mem } = poolE S from congrArg BitVec.toNat ((hs _ (by unfold XoR; decide)).trans (hcfg.fe _ (by unfold AreaGc; decide)))]; exact q.pool }⟩)
      ⟨cfg_step hcfg.toCfgTab hφ (.refl _) h.fr.dep.lits hF.dep.lits fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega), fun _ _ => rfl⟩ hmo ?_
    · exact ⟨hS.1.frame hA.domL fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hA.domL.reg rfl rfl fun q hq => fr q (.inr hq)⟩
    · refine ⟨⟨fun _ _ => rfl, h.tbl0⟩, h.tok, fun c w hc hk w1 => ⟨(e32 c hc).trans w1, ?_⟩, fun c _ h1 h2 => absurd h1 h2, fun c c' w hc hc' k1 k2 w1 w2 => ?_, hcls.ar⟩
      · obtain ⟨w', y, w1', -, w3, -⟩ := hcls.c c hc hk
        obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
        have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
        exact ld8_congr (ct _ (by unfold AreaCt; omega))
      · exact hcls.ci c c' w hc hc' k1 k2 ((e32 c hc).symm.trans w1) ((e32 c' hc').symm.trans w2)
  exact {
    pre := pre
    fr := hF
    ct := h.ct
    inj := h.inj
    lt := h.lt
    nam := h.nam.move rfl fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega)
    room := h.room
    cin := h.cin.keep (o _ (by decide) (by decide) (by decide) (by decide) (by decide)) fun q q1 q2 => o q (by omega) (by omega) (by omega) (by omega) (by omega)
    tok := h.tok
    tbl0 := h.tbl0
    bB := h.bB
    hi := h.hi
    mono := h.mono
    den := fun N h1 h2 h0 => (h.den N h1 h2 h0).imp fun _ => Nd.den_mem mn
    sur := fun N t hd => h.sur N t (Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd)
    nd := by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => hs q fun x => by have := hq.num; unfold XoR at x; omega) (fun q q1 q2 => .inl (mn q q1 (by omega))) rfl ⟨Nat.le_refl _, fun _ _ => rfl⟩ ⟨Nat.le_refl _, fun _ _ => rfl⟩
        (fun N t hd => Nd.den_mem (fun q q1 q2 => (mn q q1 q2).symm) hd) hF.dep.ok fun _ x => x⟩
    cano := h.cano.mem mn
    z := (ld8_congr (o _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.z
    near := h.near
    car := h.car
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := hxo
    rul := h.rul.keep (hs _ (by unfold XoR; decide))
    cxn := by rw [hs _ (by unfold XoR; decide)]; exact h.cxn
    core := h.core.step (fun q hq => hs q fun x => by unfold XoR at x; unfold CoreW at hq; omega) (.refl _) (.refl _) (Nat.le_refl _) fun _ _ => Nd.den_mem mn }

set_option maxRecDepth 8000 in
/-- **`xe_sort_of`** at a term without free variables. -/
theorem xe_sort_of_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {tn : Nat} (ht : tn < nn) (hfv : (absN fs.atoms fs.nodes tn).hasFvar = false) :
    wp (Fd C Nm.prog (nm [120, 101, 95, 115, 111, 114, 116, 95, 111, 102]) [I.N tn]) (fun w s' => SameF s.ffi s'.ffi ∧ (∀ q, AreaG q → ¬ XoR q → s'.mem q = s.mem q) ∧ XoOK C s'.mem ∧
      ∃ k fs' I' ty' b' c' S1 s1, w = nw k ∧ k < fs'.atoms.nl ∧ SortRun slot cmp tn (recStart fs) k fs' ∧ fs.atoms.Ext fs'.atoms ∧ fs'.nodes = fs.nodes ∧ fs'.ct = fs.ct ∧ fs'.cfg = fs.cfg ∧ I'.N = I.N ∧
        FInv hctx hA hX slot cmp B nnm env S1 Lp Rl nn ty b s1 I fs g l c ∧ S1.keep = S.keep ∧ S1.nm = S.nm ∧ SameF s1.ffi s'.ffi ∧ (∀ q, AreaGc q → s'.mem q = s1.mem q) ∧
        EPre (lvlSvc hctx hA.domL hX slot S1) (recSvc hctx hA hX slot S1 Lp Rl nn cmp [] c') nn ty' b' s' I' fs') X s := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  have hN2 : 2 ^ 31 ≤ (I.N tn).toNat ∧ (I.N tn).toNat < 2 ^ 32 := ⟨hp0.evm.nod.lo tn ht, by have := h.hi tn ht; have := h.bB; omega⟩
  have den0 := den_of_rep hA hp0.evm.nod h.pre.wf.nodes (fun n q => ⟨by have := h.hi n q; have := h.bB; omega, h.hi n q⟩) h.mono tn ht
  obtain ⟨-, r13, -⟩ := row_rd (C := C) s.mem hN2.2 (hp0.evm.nod.al tn ht) (dom_w1 hA hN2.1 hN2.2 (hp0.evm.nod.al tn ht)).1
  have f0 := (h.fr.fv _ _ den0 _ r13).2 hfv
  generalize BitVec.ofNat 64 ((s.mem (w1A (I.N tn))).toNat / 2 ^ 40 % 256) = v at r13 f0
  have ea := (node_ad hN2.2) 13 (by decide)
  have e13 : (13 : W).toNat = 13 := rfl
  have hfl : ∀ {m : W → W}, (∀ q, ¬ XoR q → ¬ Few q → q ≠ GCHP → m q = s.mem q) → ld8 C m (I.N tn + 13) = some v := fun hm => by
    have := align8_toNat (I.N tn + 13)
    refine (ld8_congr (hm _ (fun x => ?_) (fun x => ?_) fun x => ?_)).trans r13
    · unfold XoR at x; omega
    · unfold Few at x; omega
    · have := congrArg BitVec.toNat x; have : GCHP.toNat = 68719477808 := rfl; omega
  have chp : s.mem GCHP = 0 := by
    have q := h.pre.tab.1.1.1.1.1.1.1.1.1.1.1.1.1.chp
    rw [ld64_dom (gl GCHP (by decide) (by decide) (by decide))] at q
    exact Option.some.inj q
  unfold Fd
  rw [Nm.F_xe_sort_of hctx]
  show wp (Nm.s_xe_sort_of C _).1 _ _ _
  dsimp only [Nm.s_xe_sort_of]
  refine wp_retS (wp_seqI (fun vs s1 => vs = [I.N tn] ∧ SameF s.ffi s1.ffi ∧ (∀ q, ¬ XoR q → ¬ Few q → q ≠ GCHP → s1.mem q = s.mem q) ∧ s1.mem 68719478280 = 0 ∧ XoOK C s1.mem ∧
      s1.mem GSS = 143881404416 ∧ s1.mem SIPN = 0 ∧ s1.mem LSPN = 0 ∧ s1.mem GCHP = 0 ∧ s1.mem 68719477856 = s.mem 68719477856 ∧ s1.mem 68719477864 = s.mem 68719477864) ?_ ?_)
  · -- the context
    unfold Fd
    rw [Nm.F_xe_ctx1 hctx]
    refine wp_call (wp.imp (Q := fun _ s1 => SameF s.ffi s1.ffi ∧ (∀ q, ¬ XoR q → ¬ Few q → q ≠ GCHP → s1.mem q = s.mem q) ∧ s1.mem 68719478280 = 0 ∧ XoOK C s1.mem ∧
      s1.mem GSS = 143881404416 ∧ s1.mem SIPN = 0 ∧ s1.mem LSPN = 0 ∧ s1.mem GCHP = 0 ∧ s1.mem 68719477856 = s.mem 68719477856 ∧ s1.mem 68719477864 = s.mem 68719477864)
      ?_ (fun _ _ q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)
    show wp (Nm.s_xe_ctx1 C _).1 _ _ _
    dsimp only [Nm.s_xe_ctx1]
    refine wp_retS (T64.seq_call ((xc_begin_wp hA (s := s.dec.dec) h.xo h.drop).imp (fun _ s1 q => ?_) fun _ _ _ x => x))
    refine T64.seq_call ?_
    unfold Fd
    rw [Nm.F_xc_add hctx]
    show wp (Nm.s_xc_add C _).1 _ _ _
    dsimp only [Nm.s_xc_add]
    refine wp_ev (hfl q.2.1) (wp_ite (fun _ => wp_pure ?_) fun x => absurd f0 x)
    rw [Nm.F_xc_vars hctx]
    refine wp_call ?_
    show wp (Nm.s_xc_vars C).1 _ _ _
    dsimp only [Nm.s_xc_vars]
    refine wp_ev ((ld64_dom (gl _ (by decide) (by decide) (by decide))).trans (congrArg some q.2.2.1)) (wp_retS (wp_seqI (fun _ s2 => s2 = s1.dec.dec)
      (wp_while (fun vs s2 => vs = [0, 0, 0] ∧ s2 = s1.dec.dec) (fun vs s2 ⟨e1, e2⟩ => by subst e1; exact ⟨_, rfl, fun _ => e2, fun x => absurd rfl x⟩) ⟨rfl, rfl⟩) fun vs s2 e => ?_))
    subst e
    obtain ⟨q1, q2, q3, q4, q5, q7, q8, q9, q10, q11⟩ := q
    refine wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_pure (wp_pure ?_))
    refine ⟨q1, fun q x y z => ?_, q3, ⟨by show (s1.mem 68719478280).toNat ≤ _; rw [q3]; decide, fun t ht => (q4.tab t ht).imp fun _ y => y.frame (xLay hA t ht) fun a ha => ?_⟩, q5, q7, q8, q9, q10, q11⟩
    · exact (upd1_ne _ _ fun e => x (by rw [e]; unfold XoR; decide)).trans (q2 q x y z)
    · have r := xOwnR ht ha
      exact upd1_ne _ _ fun e => by subst e; revert r; decide
  rintro vs s1 ⟨rfl, a1, a2, a3, a4, a5, a7, a8, a9, a10, a11⟩
  unfold Fd
  rw [Nm.F_xc_abs_go hctx]
  refine wp_call ?_
  show wp (Nm.s_xc_abs_go C _ _).1 _ _ _
  dsimp only [Nm.s_xc_abs_go]
  refine wp_ev (hfl a2) (wp_ite (fun _ => wp_pure ?_) fun x => absurd f0 x)
  refine wp_popS (wp_call ?_)
  show wp (Nm.s_xc_frame C _).1 _ _ _
  dsimp only [Nm.s_xc_frame]
  refine wp_ev ((ld64_dom (gl _ (by decide) (by decide) (by decide))).trans (congrArg some a3)) (wp_ite (fun _ => ?_) fun x => absurd rfl x)
  -- the engine's invariant at the start
  classical
  let m1 : W → W := fun q => if XoR q then s1.mem q else s.mem q
  have m1x : ∀ q, XoR q → m1 q = s1.mem q := fun q hq => ite_eq_left hq
  have m1o : ∀ q, ¬ XoR q → m1 q = s.mem q := fun q hq => ite_eq_right hq
  have h1 := h.xo' (s' := ⟨m1, s1.clock, s1.ffi⟩) a1 m1o (a4.keep hA m1x)
  have hV : EnvN (lvlSvc hctx hA.domL hX slot { S with fe := m1 }) := envN_of hA
  have hp : ∀ k : Nat, EPre (lvlSvc hctx hA.domL hX slot { S with fe := m1 }) (recSvc hctx hA hX slot { S with fe := m1 } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty 143881404416 ⟨s1.mem, k, s1.ffi⟩ I (recStart fs) :=
    fun k => rec_keep (ch := 0) (e := []) hV h1.pre (b' := 143881404416) ⟨by decide, by decide, by decide⟩ (.refl _) (fun q hq => by
      by_cases x : XoR q
      · exact (m1x q x).symm
      · refine Eq.trans ?_ (m1o q x).symm
        by_cases y : q = GCHP
        · rw [y, a9, chp]
        · exact a2 q x hq y) a5 a7 a8 rfl
  have H := cvTabs_of (Lp := Lp) (Rl := Rl) (cmp := cmp) (nn := nn) hcmp hX1 hXp hV hA.domB hA.domBl hA.domS hA.ct
  refine wp_retS (wp_call ((fr_root_wp (i := 0) hV (hp _) (by decide) (hp 0).wf.atoms.nin).imp ?_ fun _ _ _ x => wp_throw (wp_throw x)))
  rintro _ s2 ⟨f0, fs1, I1, ty1, ⟨b1, rfl, hf1⟩, st1⟩
  refine wp_pure ?_
  have q := sortBody_wp (s := s2) H (engine_ok hA hcmp hX1 hXp s2.clock) [] (Nat.le_refl _) st1.pre ht hf1 (f := List.tail) (g := List.tail)
  rw [st1.ext.N] at q
  refine wp.imp q (fun r s' a => ?_) fun _ _ _ x => x
  cases r with
  | retv w =>
    obtain ⟨k, fs', I', ty', ⟨⟨t, fs2, b2, b3⟩, hk, rfl⟩, st2⟩ := a
    have st := st1.trans st2
    have hg : ∀ q, AreaGc q → s'.mem q = m1 q := fun q hq => st2.pre.tab.1.1.1.1.2.fe q hq
    exact ⟨a1.trans st.sf, fun q q1 q2 => (hg q q1.c).trans (m1o q q2), a4.keep hA fun q hq => (hg q hq.g.c).trans (m1x q hq), k, fs', I', ty', _, _, _, _, rfl, hk, ⟨f0, fs1, t, fs2, b1, b2, b3⟩,
      st.le.atoms, st.nodes, st.le.ct, st.le.cfg, st.ext.N, h1, rfl, rfl, st.sf, hg, st.pre⟩
  | _ => exact a

set_option maxRecDepth 4000 in
/-- `xe_sort_of`, then `lv_eq(·, 0)`: defined. (What `pk_value` does before it reports a value that is malformed.) -/
theorem sort_zero_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {tn : Nat} (ht : tn < nn) (hfv : (absN fs.atoms fs.nodes tn).hasFvar = false) :
    wp (Fd C Nm.prog (nm [120, 101, 95, 115, 111, 114, 116, 95, 111, 102]) [I.N tn]) (fun w s' => wp (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [w, 0]) (fun _ _ => True) X s'.dec) X s := by
  refine (xe_sort_of_wp hcmp hX1 hXp h ht hfv).imp (fun w s' q => ?_) fun _ _ _ x => x
  obtain ⟨-, -, -, k, fs', I', ty', b', c', S1, _, rfl, hk, -, -, -, -, -, -, -, -, -, -, -, hp⟩ := q
  have H := cvTabs_of (Lp := Lp) (Rl := Rl) (cmp := cmp) (nn := nn) hcmp hX1 hXp (envN_of (hctx := hctx) (hX := hX) (slot := slot) (S := S1) hA) hA.domB hA.domBl hA.domS hA.ct
  exact (lvZAt_of H.env (H.leq [] 0 c') H.cmpOK _ _ (s'.dec) _ _ k hp.dec hk).imp (fun _ _ _ => trivial) fun _ _ _ x => x
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.xo'
#print axioms ConPanqueque.Lift.Front.xe_sort_of_wp
#print axioms ConPanqueque.Lift.Front.sort_zero_wp
