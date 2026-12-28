import ConPanqueque.Lift.Trial.AppLoop
import ConPanqueque.Lift.Trial.FyPut
import ConPanqueque.Lift.Trial.NfMk

/-!
# Trial: `infer_app`

**`NodO`**: the origin that inference gives a node, and where the program finds it.  **`InNAt`**: the full contract of `infer`, with the origin.
**`infer_app_wp`**: `infer_app` is the model's `inferApp2`; the origin of the type is stored for the caller (`PendE`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 TKey nodeRow appSpine WArg nodeArg telRd telMore telArg2 walkT2 inferApp2 dropN2 checkT2 whnf2)

variable {σ : Type}

/-- The rows of the nodes whose type is stored. -/
def StepRow : NRec → Prop
  | .app .. | .lam .. | .pi .. | .letE .. | .proj .. => True
  | _ => False

/-- **The origin `q.2` of the type `q.1` of the node `n`**, where the program looks for it. -/
structure NodO (fs : State) (n f : Nat) (q : T2 × Pend2) : Prop where
  bv : ∀ i, nodeRow fs n = some (.bvar i) → VOK fs (NM.L2.frLookup fs f i) ∧ SubjP fs (NM.L2.frLookup fs f i) q
  ap : ∀ g x hd, nodeRow fs n = some (.app g x hd) → ∃ f', TrimAt fs n f f' ∧ NM.assoc (.node n f') fs.c.t.tyf = some q
  ot : ∀ r, nodeRow fs n = some r → (∀ i, r ≠ .bvar i) → (∀ g x hd, r ≠ .app g x hd) → q.2 = none
  /-- the type is in the memo -/
  me : ∀ r, nodeRow fs n = some r → StepRow r → ∃ f', TrimAt fs n f f' ∧ NM.assoc (.node n f') fs.c.t.tyf = some q

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Tf : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty1 : Gh} {b b1 : W} {m : W → W} {φ : HolFfiState σ} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State} {c c1 : Lsp} {D : List Nat} {N : Nat}

/-- **`infer(n, env, 1)` at the full grade**, with the origin. -/
def InNAt (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) (nn N : Nat) : Prop :=
  ∀ (c : Lsp) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (n f : Nat) (fr : FRec), s.clock < N → EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs →
    n < nn → fs.frames[f]? = some fr → wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N n, I.F f, 1]) (fun x s' =>
      ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun q fs' I' => Runs (fun i => InN i n f) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ NodO fs' n f q) s') X s

theorem InNAt.inF {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)} (h : InNAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InN nn N) :
    InFAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T (fun i => dropN2 (InN i)) nn N := by
  intro c ty b s I fs n f fr hl hp hn hf
  refine (h c ty b s I fs n f fr hl hp hn hf).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨q, fs', I', ty', ⟨q1, q2, q3, -⟩, q4⟩
  exact ⟨q.1, fs', I', ty', ⟨(q1.bind (g := fun _ q => pure q.1) (Runs.pure q.1 _)).eq fun _ => rfl, q2, q3⟩, q4⟩

/-- The origin of a subject whose type is a value is `none`. -/
theorem SubjP.val {I : IdMap} {v t : Nat} {p : T2 × Pend2} (h : SubjP fs v p) (hk : ∀ q ∈ fs.c.t.tyf, EntOK I fs q) (ht : p.1 = .val t) : p.2 = Option.none := by
  have key : ∀ k, NM.assoc k fs.c.t.tyf = some p → p.2 = Option.none := fun k ha => by
    have q := (hk _ (NM.assoc_mem ha)).pend
    cases e : p.2 with
    | none => rfl
    | some r =>
      dsimp only at q
      rw [e, ht] at q
      obtain ⟨⟨_, e'⟩, -⟩ := q
      cases e'
  cases h with
  | none h => exact h
  | app h as hr ha => exact key _ ha
  | thunk n f0 f a b c hr hn ht' ha => exact key _ ha

theorem OgAt.pend {m : W → W} {cn n f : Nat} {og : W} {t : T2} {p : Pend2} (h : OgAt C m I fs cn og t p) (hA : AppK fs (.node n f)) : PendOK I fs (.node n f) t p := by
  cases p with
  | none => trivial
  | some q => obtain ⟨f', _, h1, -, h3, -, -, -, -, -, h9, -⟩ := h; exact ⟨⟨f', h1⟩, h3, h9, hA⟩

theorem TyR.ext {I' : IdMap} {fs' : State} {t : T2} (h : TyR I fs t) (hx : IdExt I I' fs) (hle : fs.Le fs') : TyR I' fs' t ∧ tyW I' t = tyW I t := by
  cases t with
  | val v => exact ⟨⟨h.1, hle.vlt h.2⟩, hx.V v h.2⟩
  | lamTy n f =>
    obtain ⟨h1, d, b', h2⟩ := h
    have e := hx.T n f h1
    exact ⟨⟨by rw [e]; exact h1, d, b', nodeRow_le hle h2⟩, e⟩

/-- The new top of the stack. -/
theorem blk_top {n : Nat} (h : BlkOK b n) : TopOK (b + 104 + nw n <<< (2 : Nat) + 7 &&& 18446744073709551608) ∧ IaF b (b + 104 + nw n <<< (2 : Nat) + 7 &&& 18446744073709551608) n := by
  have h1 := h.lo; have h2 := h.hi; have h3 := h.al
  have osb : SSBn = 143881404416 := rfl
  have ose : SSE = 148176367616 := rfl
  have c104 : (104 : W).toNat = 104 := rfl
  have c7 : (7 : W).toNat = 7 := rfl
  have e104 : (b + 104).toNat = b.toNat + 104 := addK b 104 (by omega)
  have es := slot4_toNat (b := b + 104) (j := n) (n := n) (by omega) (Nat.le_refl _)
  have e : (b + 104 + nw n <<< (2 : Nat) + 7).toNat = b.toNat + 104 + 4 * n + 7 := by
    rw [slot4_shift, nw_toNat (by omega), BitVec.toNat_add]; omega
  rw [Nf.mask8]
  have q := align8_toNat (b + 104 + nw n <<< (2 : Nat) + 7)
  exact ⟨⟨by omega, by omega, by omega⟩, ⟨h1, h3, by omega, by omega⟩⟩

variable {Wh : Nat × Nat → Nat → K Nat} {InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {Ck : Nat × Nat → T2 → Nat → K Bool} {Cv : Nat × Nat → Nat → Nat → K Bool} {Sx : Nat → NM.L2.Steps}

set_option maxHeartbeats 4000000 in
/-- **`infer_app`** at the full grade. -/
theorem infer_app_wp (H : ChkCtx hctx hD hX slot S (Tf []) nn Cv (fun i => dropN2 (InN i)) Ck N) (hI : InNAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tf []) InN nn N)
    (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hG : ∀ {g m φ I fs}, (Tf []).J g m φ I fs → ld64 C m 68719477808 = some 0) (hSu : SubIn C (Tf [])) (hF : ∀ e, LspFree (Tf e)) (hT : FyIn C Tf) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s I fs) {n f : Nat} {fr : FRec} (hn : n < nn) (hf : fs.frames[f]? = some fr) (hap : ∃ g x hd, nodeRow fs n = some (.app g x hd)) :
    wp (Nm.l_infer_app C (I.N n) (I.F f) 1) (fun x s' => ∃ q e fs' I' ty', Runs (fun i => inferApp2 (lvlOps slot) i.1 (Wh i) (InN i) (Ck i) n f) fs q fs' ∧ EntOK I' fs' (.node n f, q) ∧ x = tyW I' q.1 ∧
      PendE fs' (.node n f) q e ∧ EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs') X s := by
  have hXe := h.evc.hX
  have hfl := (Array.getElem?_eq_some_iff.mp hf).1
  show wp (Nm.s_infer_app C _ _ _).1 _ _ _
  dsimp only [Nm.s_infer_app]
  refine wp_ev (a := b) (by exact h.ss.1) (wp_retS (wp_seqS ?_))
  refine args_loop_wp H.env hXe h hn hap (R := [I.N n, I.F f, 1]) ?_
  intro s1 h' D hsp hc1 st1 hblk hh' hDn hna hargs
  obtain ⟨hb1, hF1⟩ := blk_top hblk
  -- the top is raised
  obtain ⟨r1, st1r⟩ := st1.room H.env hb1 (by have := hF1.up; omega)
  generalize hb1e : b + 104 + nw D.length <<< (2 : Nat) + 7 &&& 18446744073709551608 = b1 at r1 st1r hb1 hF1
  refine wp_upd (m := upd1 s1.mem GSS b1) (by rw [← hb1e] at r1 ⊢; exact r1) ?_
  have hP1 : IaP hctx hD hX slot S (Tf []) nn ty b b1 s.mem s.ffi I fs c D N ty { s1 with mem := upd1 s1.mem GSS b1 } I fs c := by
    refine ⟨.refl _, st1r, ?_, hF1, Nat.le_trans hc1 hN⟩
    have e104 := hF1.k 104 (by decide)
    have c104 : (104 : W).toNat = 104 := rfl
    have e1 := GSS_nat
    have := hF1.lo
    refine argsAt_congr hargs fun a a1 a2 a3 => ?_
    have q := align8_toNat a
    exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by unfold SSBn at this; omega)))
  generalize ({ s1 with mem := upd1 s1.mem GSS b1 } : St σ) = s2 at hP1
  -- the head
  refine wp_callC (N := N) hP1.clk (fun hl => hI c ty b1 s2.dec I fs h' f fr hl hP1.mid.pre.dec hh' hf) ?_
  rintro _ s3 hc3 ⟨q, fs3, I3, ty3, ⟨a1, a2, rfl, a4⟩, a5⟩
  have hP3 := hP1.step a5 hc3
  have e88 := hP3.num.k 88 (by decide)
  have c88 : (88 : W).toNat = 88 := rfl
  have hal := hP3.num.al
  obtain ⟨m4, w1, w2, w3, w4⟩ := hP3.wr H.env (p := b + 88) (w := 0) (by omega) (by omega) (by omega) (by decide)
  refine wp_upd (by exact w1) (wp_ev (a := nw c.n) (by exact w2.mid.pre.lspn) (wp_popS (wp_seqM (fun vs s' => s' = { s3 with mem := m4 } ∧
    vs = 1 :: nw c.n :: (b + 88) :: tyW I3 q.1 :: I.N h' :: nw D.length :: b :: [I.N n, I.F f, 1]) ?_ ?_)))
  · exact wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => wp_ev (a := 0) (by exact hG w2.mid.pre.tab.1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun e => absurd rfl e)
  rintro _ _ ⟨rfl, rfl⟩
  generalize hs4 : ({ s3 with mem := m4 } : St σ) = s4 at w2
  have w3 : ld32 C s4.mem (b + 88) = some 0 := by rw [← hs4]; exact w3
  have hp4 := w2.mid.pre
  have hf3 := w2.mid.le.frames _ _ hf
  -- the origin of the head's type
  refine wp_seqM (fun vs s5 => vs = 1 :: nw c.n :: (b + 88) :: tyW I3 q.1 :: I.N h' :: nw D.length :: b :: [I.N n, I.F f, 1] ∧
    ∃ ty5 I5 c5, IaP hctx hD hX slot S (Tf []) nn ty b b1 s.mem s.ffi I fs c D N ty5 s5 I5 fs3 c5 ∧ TyR I5 fs3 q.1 ∧ tyW I3 q.1 = tyW I5 q.1 ∧ OgAt C s5.mem I5 fs3 c5.n (b + 88) q.1 q.2) ?_ ?_
  · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => ?_
    obtain ⟨r, tg, n1, n2, n3, -, n5, -⟩ := hp4.ntag hh'
    have hkok : ∀ e ∈ fs3.c.t.tyf, EntOK I3 fs3 e := fun e he => (hT.get hp4.tab.1).kok e (by simpa using he)
    have hna' : ∀ g x hd, r ≠ .app g x hd := by
      obtain ⟨r0, hr0, hna0⟩ := hna
      rintro g x hd rfl
      cases (nodeRow_le w2.mid.le hr0).symm.trans n1
      exact hna0 ⟨g, x, hd, rfl⟩
    cases hq : q.1 with
    | val t =>
      have hn0 : q.2 = none := by
        by_cases hb : ∃ i, r = .bvar i
        · obtain ⟨i, rfl⟩ := hb
          exact (a4.bv i n1).2.val hkok hq
        · exact a4.ot r n1 (fun i e => hb ⟨i, e⟩) hna'
      have a2' : VOK fs3 t := by rw [hq] at a2; exact a2
      obtain ⟨tt, t1, t2⟩ := hp4.tagLt a2'
      refine wp_ev (a := tt) (by exact t1) (wp_ite (fun e => absurd e t2) fun _ => wp_pure ⟨rfl, ty3, I3, c, w2, a2', rfl, ?_⟩)
      rw [hn0]; exact w3
    | lamTy n0 f0 =>
      have a2' : TyR I3 fs3 (.lamTy n0 f0) := by rw [hq] at a2; exact a2
      obtain ⟨h0, dn, bn, hnl⟩ := id a2'
      refine wp_ev (a := 10) (by exact (hp4.lmRd h0 hnl).tag) (wp_ite (fun _ => ?_) fun e => absurd rfl e)
      refine wp_ev (a := tg) (by rw [← w2.mid.ext.N]; exact n3) (wp_ite (fun e => ?_) fun e => ?_)
      · obtain ⟨i, rfl⟩ := n5.mp e
        obtain ⟨-, n7, n8⟩ := n2
        obtain ⟨b1', b2⟩ := a4.bv i n1
        refine wp_ev (a := nw i) (by rw [← w2.mid.ext.N]; exact n7) ?_
        have hlk := lookup_eng (s := s4.dec) hp4.dec hf3 (nw i)
        rw [w2.mid.ext.F f hfl, nw_toNat n8] at hlk
        refine wp_callC (N := N) w2.clk (fun _ => hlk) ?_
        rintro _ s5 hc5 ⟨e1, e2, rfl⟩
        have hP5 := w2.step ((EStep.refl hp4).at (s' := s5) e1 e2) hc5
        have htr : TyR I3 fs3 q.1 := a2
        refine wp_popS (wp_callC (N := N) hc5 (Q' := fun _ s' => ∃ I' ty' c', c.Le c' ∧ OgAt C s'.mem I' fs3 c'.n (b + 88) q.1 q.2 ∧
            OMid (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c') nn ty3 (b + 88) b1 s5.mem s5.ffi I3 fs3 ty' s' I' fs3) (fun _ => by
          show wp (Nm.l_og_of_subject C _ (tyW I3 (.lamTy n0 f0)) (b + 88)) _ _ _
          rw [← hq]
          exact og_of_subject_wp (s := s5.dec) H.env hT hF hP5.mid.pre.dec b1' b2 htr hP5.num.og (by show ld32 C s5.mem _ = _; rw [e1]; exact w3)) ?_)
        rintro _ s6 hc6 ⟨I6, ty6, c6, x1, x2, x3⟩
        obtain ⟨y1, y2⟩ := (TyR.ext htr x3.mid.ext x3.mid.le)
        exact wp_pure ⟨rfl, ty6, I6, c6, hP5.og x1 x3 hc6, by rw [← hq]; exact y1, by rw [← hq]; exact y2.symm, by rw [← hq]; exact x2⟩
      · have hn0 := a4.ot r n1 (fun i e' => e (n5.mpr ⟨i, e'⟩)) hna'
        refine wp_pure ⟨rfl, ty3, I3, c, w2, a2', rfl, ?_⟩
        rw [hn0]; exact w3
  rintro _ s5 ⟨rfl, ty5, I5, c5, hP5, k1, k2, k3⟩
  -- the walk
  have hgo : Goes (fun i => inferApp2 (lvlOps slot) i.1 (Wh i) (InN i) (Ck i) n f) fs ((fun t p => wkM (lvlOps slot) Wh (fun i => dropN2 (InN i)) Ck f D (.ty t p)) q.1 q.2) fs3 := by
    intro r fs' hr
    unfold inferApp2
    refine runs_rd (g := fun s => appSpine s (n + 1) n) (G := fun i p => _ >>= _) ?_
    rw [hsp]
    exact (a1.bind (g := fun i Th => wkM (lvlOps slot) Wh (fun i => dropN2 (InN i)) Ck f D (.ty Th.1 Th.2) i) hr).eq fun i => rfl
  refine wp_popS (wp_seqS (iaLoop_wp H hWn hWh hG hSu (hF []) hDn hf (lsp := nw c.n) (hw := I.N h') (cw := nw D.length) (nw' := I.N n) ⟨ty5, I5, fs3, c5, q.1, q.2, hP5, k1, k2, k3, hgo⟩ ?_))
  intro pend t s6 hI6
  refine wp_seqM (fun vs s7 => ∃ t, vs = iaL 0 pend t (nw c.n) b (I.N h') (nw D.length) (I.N n) (I.F f) ∧
    IaA hctx hD hX slot S (Tf []) nn ty b b1 s.mem s.ffi I fs c D N (fun i => inferApp2 (lvlOps slot) i.1 (Wh i) (InN i) (Ck i) n f) (fun t p => wkM (lvlOps slot) Wh (fun i => dropN2 (InN i)) Ck f [] (.ty t p)) t s7)
    (iaP4_wp H.ops H.env H.ev hI6 fun t s7 q => ⟨t, rfl, q⟩) ?_
  rintro _ s7 ⟨t, rfl, ty7, I7, fs7, c7, tt, p, hP7, htt, rfl, hO, hg7⟩
  -- the end
  have hp7 := hP7.mid.pre
  have run := hg7 (tt, p) fs7 ((Runs.pure (tt, p) fs7).eq fun i => congrFun (wkM_nil (ops := lvlOps slot) tt p i) fs7)
  have hA7 : AppK fs7 (.node n f) := by obtain ⟨g, x, hd, e⟩ := hap; exact ⟨g, x, hd, nodeRow_le hP7.mid.le e⟩
  have hK7 : FkOK fs7 (.node n f) := ⟨by obtain ⟨cells, hp, -⟩ := hp7.far; rw [hp.evm.nod.sz]; exact hn, (Array.getElem?_eq_some_iff.mp (hP7.mid.le.frames _ _ hf)).1⟩
  have hent : ∀ {I' : IdMap}, TyR I' fs7 tt → PendOK I' fs7 (.node n f) tt p → EntOK I' fs7 (.node n f, (tt, p)) := fun a b => ⟨hK7, a, b⟩
  have fin : ∀ (e : List Ent) (ty8 : Gh) (s8 : St σ), PendE fs7 (.node n f) (tt, p) e → EMid (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b b1 s.mem s.ffi I fs ty8 s8 I7 fs7 →
      st64 C s8.mem GSS b = some (upd1 s8.mem GSS b) ∧ ∃ q e fs' I' ty', Runs (fun i => inferApp2 (lvlOps slot) i.1 (Wh i) (InN i) (Ck i) n f) fs q fs' ∧
        EntOK I' fs' (.node n f, q) ∧ tyW I7 tt = tyW I' q.1 ∧ PendE fs' (.node n f) q e ∧ EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b s.mem s.ffi I fs ty' { s8 with mem := upd1 s8.mem GSS b } I' fs' := by
    intro e ty8 s8 hpe st8
    refine ⟨by rw [st64_upd1, ite_eq_left st8.pre.ss.2], (tt, p), e, fs7, I7, ty8, run, hent htt (hO.pend hA7), rfl, hpe, st8.pop H.env h.top⟩
  refine wp_popS (wp_seqM (fun vs s8 => s8 = s7 ∧ ∃ kp : W, vs = kp :: iaL 0 pend (tyW I7 tt) (nw c.n) b (I.N h') (nw D.length) (I.N n) (I.F f) ∧ ((kp = 0 ∧ p = none) ∨ (kp = 1 ∧ ∃ q, p = some q))) ?_ ?_)
  · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => ?_
    cases p with
    | none =>
      exact wp_ev (a := 0) (by exact hO) (wp_ite (fun _ => wp_pure ⟨rfl, 0, rfl, .inl ⟨rfl, rfl⟩⟩) fun e => absurd rfl e)
    | some q =>
      obtain ⟨f', off, x1, -, x3, x4, -⟩ := id hO
      have hne : tyW I7 tt ≠ 0 := by subst x1; exact htt.1
      exact wp_ev (a := tyW I7 tt) (by exact x4) (wp_ite (fun e => absurd e hne) fun _ => wp_ev (a := tyW I7 tt) (by exact x4) (wp_ite (fun _ => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, q, rfl⟩⟩) fun e => absurd rfl e))
  rintro _ s7 ⟨rfl, kp, rfl, hkp⟩
  refine wp_seqM (fun vs s8 => vs = kp :: iaL 0 pend (tyW I7 tt) (nw c.n) b (I.N h') (nw D.length) (I.N n) (I.F f) ∧ ∃ e ty8, PendE fs7 (.node n f) (tt, p) e ∧
    EMid (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b b1 s.mem s.ffi I fs ty8 s8 I7 fs7) ?_ ?_
  · rcases hkp with ⟨rfl, rfl⟩ | ⟨rfl, q, rfl⟩
    · refine wp_ite (fun _ => ?_) fun e => absurd rfl e
      have hls : LspS c (upd1 s7.mem LSPN (nw c.n)) := ⟨upd1_self _ _ _, h.tab.2.lt, fun q h1 h2 => by
        have hlt := h.tab.2.lt
        have eN : LSPN.toNat = 68719477848 := rfl
        rw [upd1_ne _ _ (ne_of_toNat (by omega)), hp7.tab.2.prs q h1 (by have := hP7.le.1; omega)]; exact hP7.le.2 q h1 h2⟩
      have st := hp7.lsp (s' := { s7 with mem := upd1 s7.mem LSPN (nw c.n) }) H.env (hF []) (SameF.refl _) (fun q hq => upd1_ne _ _ fun e => hq (.inr e)) hls
      refine wp_upd (m := upd1 s7.mem LSPN (nw c.n)) (by show st64 C s7.mem LSPN _ = _; rw [st64_upd1, ite_eq_left (lspn_dom hD)]; rfl) (wp_pure ⟨rfl, [], ty7, ?_, hP7.mid.step' st⟩)
      cases ha : NM.assoc (TKey.node n f) fs7.c.t.tyf with
      | none => exact .inl ⟨ha, .inr ⟨rfl, rfl⟩⟩
      | some q => exact .inr ⟨⟨q, ha⟩, rfl⟩
    · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => ?_
      refine wp_callC (N := N) hP7.clk (Q' := fun _ s' => ∃ e, ((NM.assoc (.node n f) fs7.c.t.tyf = none ∧ e = [((.node n f : TKey), (tt, some q))]) ∨ ((∃ q, NM.assoc (.node n f) fs7.c.t.tyf = some q) ∧ e = [])) ∧
          EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty7 b1 s7.mem s7.ffi I7 fs7 ty7 s' I7 fs7) (fun _ => by
        show wp (Nm.l_og_store C (pair (I.F f) (I.N n)) (b + 88) (nw c.n)) _ _ _
        rw [← hP7.mid.ext.N, ← hP7.mid.ext.F f hfl]
        exact og_store_wp (s := s7.dec) H.env hT hF hp7.dec hP7.le hK7 hA7 hO hP7.num.og) ?_
      rintro _ s9 _ ⟨e, x1, x2⟩
      refine wp_pure ⟨rfl, e, ty7, ?_, hP7.mid.step' x2⟩
      exact x1.imp (fun x => ⟨x.1, .inl x.2⟩) id
  rintro _ s9 ⟨rfl, e, ty8, hpe, st8⟩
  obtain ⟨z1, z2⟩ := fin e ty8 s9 hpe st8
  exact wp_upd (m := upd1 s9.mem GSS b) (by exact z1) (wp_pure z2)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer_app_wp
