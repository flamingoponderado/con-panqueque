import ConPanqueque.Lift.Checker.NdRec
import ConPanqueque.Lift.Checker.PkAx

/-!
# a new node, for the driver

**`FInv.grow`**: the invariant between two records when `nd_mk` has written a node, for a store of the model that holds the nodes without free variables.
**`FInv.node`**: the invariant after `nd_mk`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN absNRow NodesOK CtOK kindOf Bnd typeLeaf2 nodeRow)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

theorem FInv.sz (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : fs.nodes.size = nn := by
  obtain ⟨cells, hp, -⟩ := h.pre.far
  exact hp.evm.nod.sz

theorem FInv.wf (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : fs.WF := by
  obtain ⟨cells, hp, -⟩ := h.pre.far
  exact hp.wf

theorem FInv.hd (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → HdOK fs c := by
  have ty : ∀ c, (fs.ct c).kind ≠ 0 → (fs.ct c).ty < fs.nodes.size := fun c hk => by
    have := h.ct.kind c
    cases q : env.find? (fs.atoms.name c) with
    | none => rw [q] at this; exact absurd this hk
    | some ci => exact (h.ct.gen c ci q).2.2.1
  refine fun c hc hk => ⟨ty c hk, fun c' ls n e => ?_⟩
  have := h.tok c hc hk
  rw [e] at this
  exact ⟨this, ty c' this⟩

/-- **The invariant with more nodes.** -/
theorem FInv.grow {N : Nat → W} {ns : Array NEnt} {cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn K : Nat} (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c)
    (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, ¬ NW q → s'.mem q = s.mem q) (hrw : ∀ q, T64.Own rwD rwP 26 q → s'.mem q = s.mem q)
    (hz : ld8 C s'.mem ((2147483648 : W) + 12) = some 0) (hM : NdM C s'.mem fs.atoms env cnt ps n P sl hn) (hLR : LitRep C K s'.mem fs.atoms)
    (hcan : RowC C s'.mem (2 ^ 31 + 16 * cnt)) (hns : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ns[n]? = some e) (hok : NodesOK fs.atoms ns) (hN : ∀ n, n < nn → N n = I.N n) (hNr : NodeRep C s'.mem (reN I N) ns.size ns)
    (hlt : LitLt ns K) (hhi : ∀ n, n < ns.size → (N n).toNat < 2 ^ 31 + 16 * cnt) (hmo : ∀ i j, i < j → j < ns.size → (N i).toNat < (N j).toNat)
    (hden : DenC C s'.mem (cutN fs.atoms K) (2 ^ 31 + 16 * cnt)) (hsur : ∀ M t, Den C s'.mem fs.atoms (2 ^ 31 + 16 * cnt) M t → t.hasFvar = false → ∃ n, n < ns.size ∧ N n = M)
    (hfw : ∀ M t, Den C s.mem fs.atoms B M t → Den C s'.mem fs.atoms (2 ^ 31 + 16 * cnt) M t) (hBB : B ≤ 2 ^ 31 + 16 * cnt) : FInv hctx hA hX (slotOf N) cmp (2 ^ 31 + 16 * cnt) nnm env { S with fe := s'.mem, keep := K } Lp Rl ns.size (ty.cut nn) b s' (reN I N) (withNs fs ns) g l c := by
  obtain rfl := h.sz
  have hcap := hM.t.tab.cap
  have hG : Gro fs (withNs fs ns) := ⟨rfl, rfl, rfl, hns, fun _ _ => rfl⟩
  have hk : Clsd fs := .of h.wf.nodes
  have hE := hM.e
  exact {
    pre := EPre.grow hA h.pre hφ hm h.fr.dep.lits hE.li hLR hns hok h.hd hN hNr (fun n q => by have := hhi n q; omega) fun i j hi hj e => by
      rcases Nat.lt_trichotomy i j with q | q | q
      · have := hmo i j q hj; rw [e] at this; omega
      · exact q
      · have := hmo j i q hi; rw [e] at this; omega
    fr := by
      obtain ⟨f, hf⟩ := h.fr.pn
      exact ⟨⟨hE.kd, hE.li, hE.all.ok hA, by omega, h.fr.dep.tbl.keep (fun q hq => hm q fun x => by unfold OkT at hq; unfold NW at x; omega) hfw fun _ x => x⟩, hE.all.rng, hE.all.par hE.pv.sets, hE.all.fv, h.fr.memo.congr (rwL hA) hrw,
        f, hf.congr (pnL hA) fun q hq => hm q fun x => by
          have e1 : pnD.toNat = 68719483712 := rfl
          have e2 : pnP.toNat = 226427404288 := rfl
          unfold NW at x; unfold T64.Own at hq; omega⟩
    ct := h.ct.mono h.wf (withNs_le hns)
    inj := h.inj
    lt := hlt
    nam := h.nam.move rfl fun q q1 q2 => hm q fun x => by unfold NW at x; omega
    room := h.room
    cin := h.cin.keep (hm _ (by unfold NW; decide)) fun q q1 q2 => hm q fun x => by unfold NW at x; omega
    tok := fun c hc hk0 => by
      show TOk fs.ct (typeLeaf2 (withNs fs ns) (fs.ct c).ty)
      rw [(Clsd.typeLeaf hG hk (h.hd c hc hk0).ty).1]; exact h.tok c hc hk0
    tbl0 := h.tbl0
    bB := by omega
    hi := hhi
    mono := hmo
    den := hden
    sur := hsur
    nd := ⟨cnt, ps, n, P, sl, hn, rfl, hE.all, hE.pv, hE.wm, hE.xf, hM.t⟩
    z := hz
    cano := hcan
    near := ⟨h.near.atoms, fun n e q => hns n e (h.near.nodes n e q), h.near.vals, h.near.frames, h.near.c⟩
    car := h.car
    drop := h.drop.same hφ
    stat := h.stat.same hφ
    xo := h.xo.keep hA fun q hq => hm q fun x => by unfold NW at x; unfold XoR at hq; omega
    rul := h.rul.keep (hm _ (by unfold NW; decide))
    cxn := by rw [hm _ (by unfold NW; decide)]; exact h.cxn
    core := h.core.step (fun q hq => hm q fun x => by unfold NW at x; unfold CoreW at hq; omega) (.refl _) (.refl _) hBB hfw }

/-- What `nd_mk` needs. -/
theorem FInv.ndm (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) : ∃ cnt ps n P sl hn, B = 2 ^ 31 + 16 * cnt ∧ NdM C s.mem fs.atoms env cnt ps n P sl hn := by
  obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
  have hd := h.dens
  obtain rfl := q.b
  have hcap := q.t.tab.cap
  obtain ⟨cells, hp, -⟩ := h.pre.far
  exact ⟨cnt, ps, n, P, sl, hn, rfl, ⟨q.all, q.pv, hp.evm.lvl.1, h.fr.dep.kinds, h.fr.dep.lits, q.wm, q.t.nd, by omega, q.xf⟩, q.t,
    fun i i0 hi => by have e := nid_nat (n := i) (by omega); exact hd _ (by omega) (by omega) (by omega)⟩

/-! ### One call -/

/-- The words that a call of `nd_mk` leaves. -/
def MkF (B : Nat) (m m' : W → W) : Prop := ∀ q, ¬ Ph1 q → ¬ (Ph2 B q ∧ B < 4026531840) → ¬ InT q → q ≠ 68719478024 → q ≠ 68719478144 → m' q = m q

theorem Fr.mkF {B : Nat} {m m' : W → W} (h : Fr m m') : MkF B m m' := fun q _ _ a b c => h q a b c

/-- What `nd_mk` may write, but for the cells of the front end. -/
theorem mkF_nw {cnt : Nat} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') {q : W} (hq : ¬ NW q) : m' q = m q := by
  have e1 : (68719478024 : W).toNat = 68719478024 := rfl
  have e2 : (68719478144 : W).toNat = 68719478144 := rfl
  refine h q (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) fun c => ?_ <;> refine hq ?_ <;> unfold NW
  · have := c.num; omega
  · obtain ⟨c, c'⟩ := c; unfold Ph2 at c; omega
  · unfold InT at c; omega
  · rw [c, e1]; omega
  · rw [c, e2]; omega

open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob in
/-- The words of the literals but for the bound. -/
theorem mkF_lit {cnt : Nat} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') {q : W} (hq : LtA q) (hn : q ≠ 68719478152) : m' q = m q := by
  have hn' : q.toNat ≠ 68719478152 := fun e => hn (BitVec.eq_of_toNat_eq e)
  have hr := hq.num
  have ex : q.toNat ≠ 68719478144 ∧ q.toNat ≠ 68719478024 := by
    have e1 : aB.toNat = 68719482048 := rfl
    have e2 : pB.toNat = 172335562752 := rfl
    have e3 : aL.toNat = 68719483008 := rfl
    have e4 : pL.toNat = 176901062656 := rfl
    refine ⟨fun e => ?_, by omega⟩
    unfold LtA BigOwn TrimOwn SOwn BlOwn T8.Own at hq; omega
  refine h q (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ex.2 (by rw [c]; rfl)) fun c => ex.1 (by rw [c]; rfl)
  · rcases c with ((c | c | c | c) | c) | c | c
    · rcases c with rfl | rfl | c | c
      · revert hr; decide
      · revert hr; decide
      · omega
      · have := ownPS c; omega
    · unfold InArg at c; omega
    · omega
    · subst c; revert hr; decide
    · omega
    · rcases c with rfl | rfl | rfl <;> revert hr <;> decide
    · exact hn c
  · obtain ⟨c, c'⟩ := c; unfold Ph2 at c; omega
  · unfold InT at c; omega

/-- The table of the ranges. -/
theorem mkF_rw {cnt : Nat} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') {q : W} (hq : (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ q = 68719483432) : m' q = m q := by
  have hr : (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ q.toNat = 68719483432 := hq.imp id (Or.imp id fun e => by rw [e]; rfl)
  refine h q (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) fun c => ?_
  · rcases c with ((c | c | c | c) | c) | c | c
    · rcases c with rfl | rfl | c | c
      · revert hr; decide
      · revert hr; decide
      · omega
      · have := ownPS c; omega
    · unfold InArg at c; omega
    · omega
    · subst c; revert hr; decide
    · omega
    · rcases c with rfl | rfl | rfl <;> revert hr <;> decide
    · subst c; revert hr; decide
  · obtain ⟨c, c'⟩ := c; unfold Ph2 at c; omega
  · unfold InT at c; omega
  · subst c; revert hr; decide
  · subst c; revert hr; decide

/-- The rows that were there. -/
theorem mkF_row {cnt : Nat} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') {N : W} (n1 : 2 ^ 31 ≤ N.toNat) (n2 : N.toNat < 2 ^ 31 + 16 * cnt) (n0 : N.toNat % 16 = 0) :
    ld8 C m' (N + 12) = ld8 C m (N + 12) ∧ ld32 C m' (N + 8) = ld32 C m (N + 8) ∧
      ld32 C m' N = ld32 C m N ∧ ld32 C m' (N + 4) = ld32 C m (N + 4) := by
  have a1 := w1A_toNat (N := N) (by omega)
  have go : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 31 + 16 * cnt → m' q = m q := fun q q1 q2 => by
    have e1 : (68719478024 : W).toNat = 68719478024 := rfl
    have e2 : (68719478144 : W).toNat = 68719478144 := rfl
    exact h q (fun c => by have := c.num; omega) (fun c => by obtain ⟨c, c'⟩ := c; unfold Ph2 at c; omega) (fun c => by unfold InT at c; omega) (fun c => by rw [c] at q2; omega) fun c => by rw [c] at q2; omega
  exact row_same (by omega) n0 (go _ (by omega) (by omega)) (go _ (by omega) (by omega))

theorem Den.up {cnt B' : Nat} {A A' : Atoms} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') (hB : 2 ^ 31 + 16 * cnt ≤ B') (hx : A.Ext A') {N : W} {t : Expr} (hd : Den C m A (2 ^ 31 + 16 * cnt) N t) : Den C m' A' B' N t :=
  hd.keepA hx hB fun _ n1 _ n0 n3 => mkF_row hc h n1 n3 n0

theorem Den.dn {cnt B' : Nat} {A : Atoms} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') {N : W} {t : Expr} (hd : Den C m' A B' N t) (hN : N.toNat < 2 ^ 31 + 16 * cnt) : Den C m A (2 ^ 31 + 16 * cnt) N t :=
  den_old (fun {N k a b c} r hN => by
    obtain ⟨e1, e2, e3, e4⟩ := mkF_row (C := C) hc h r.lo hN r.al
    exact ⟨r.lo, r.hi, r.al, hN, e1.symm.trans r.tg, e3.symm.trans r.a, e4.symm.trans r.b, e2.symm.trans r.c⟩) hd hN

/-- **Records with the same fields have the same key.** -/
theorem key_row {m m' : W → W} {B B' : Nat} {N N' : W} {r : NRec} {k k' : Nat} {a b c a' b' c' : W} (h : NRow C m I nn N r) (h' : NRow C m' I nn N' r) (hr : Row C m B N k a b c) (hr' : Row C m' B' N' k' a' b' c')
    (hk : k ≤ 13) (hk' : k' ≤ 13) (hc : Canon k b c) (hc' : Canon k' b' c') : mkey k a b c = mkey k' a' b' c' := by
  have kk : ∀ {x : Nat}, x < 2 ^ 32 → ld8 C m (N + 12) = some (nw x) → ld8 C m' (N' + 12) = some (nw x) → k = x ∧ k' = x := fun hx e e' =>
    ⟨nw_inj32 (by omega) hx (Option.some.inj (hr.tg.symm.trans e)), nw_inj32 (by omega) hx (Option.some.inj (hr'.tg.symm.trans e'))⟩
  have aa : ∀ {x}, ld32 C m N = some x → ld32 C m' N' = some x → a = a' := fun e e' => (Option.some.inj (hr.a.symm.trans e)).trans (Option.some.inj (e'.symm.trans hr'.a))
  have bb : ∀ {x}, ld32 C m (N + 4) = some x → ld32 C m' (N' + 4) = some x → b = b' := fun e e' => (Option.some.inj (hr.b.symm.trans e)).trans (Option.some.inj (e'.symm.trans hr'.b))
  have cc : ∀ {x}, ld32 C m (N + 8) = some x → ld32 C m' (N' + 8) = some x → c = c' := fun e e' => (Option.some.inj (hr.c.symm.trans e)).trans (Option.some.inj (e'.symm.trans hr'.c))
  have b0 : k = k' → (k = 1 ∨ k = 2 ∨ (8 ≤ k ∧ k ≤ 11)) → b = b' := fun e q => (hc.1 q).trans (hc'.1 (e ▸ q)).symm
  have c0 : k = k' → k ≠ 4 → k ≠ 7 → k ≠ 12 → c = c' := fun e q1 q2 q3 => (hc.2 q1 q2 q3).trans (hc'.2 (e ▸ q1) (e ▸ q2) (e ▸ q3)).symm
  cases r with
  | bvar i => obtain ⟨rfl, rfl⟩ := kk (x := 1) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, b0 rfl (by omega), c0 rfl (by decide) (by decide) (by decide)]
  | sort i => obtain ⟨rfl, rfl⟩ := kk (x := 2) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, b0 rfl (by omega), c0 rfl (by decide) (by decide) (by decide)]
  | const i j => obtain ⟨rfl, rfl⟩ := kk (x := 3) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, bb h.2.2.1 h'.2.2.1, c0 rfl (by decide) (by decide) (by decide)]
  | app f x hd => obtain ⟨rfl, rfl⟩ := kk (x := 4) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, bb h.2.2.1 h'.2.2.1]; rfl
  | lam f x => obtain ⟨rfl, rfl⟩ := kk (x := 5) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, bb h.2.2.1 h'.2.2.1, c0 rfl (by decide) (by decide) (by decide)]
  | pi f x => obtain ⟨rfl, rfl⟩ := kk (x := 6) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, bb h.2.2.1 h'.2.2.1, c0 rfl (by decide) (by decide) (by decide)]
  | letE f x y => obtain ⟨rfl, rfl⟩ := kk (x := 7) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, bb h.2.2.1 h'.2.2.1, cc h.2.2.2.1 h'.2.2.2.1]
  | lit j x =>
    have := h.2.1; have := h.2.2.1
    obtain ⟨e1, e2⟩ := kk (x := j + 6) (by omega) h.1 h'.1
    have e : k = k' := e1.trans e2.symm
    rw [aa h.2.2.2.1 h'.2.2.2.1, b0 e (by omega), c0 e (by omega) (by omega) (by omega), e]
  | proj f x y => obtain ⟨rfl, rfl⟩ := kk (x := 12) (by decide) h.1 h'.1; rw [aa h.2.1 h'.2.1, bb h.2.2.1 h'.2.2.1, cc h.2.2.2.1 h'.2.2.2.1]

/-- A row at the atoms below a bound. -/
theorem view_cut {A : Atoms} {K : Nat} {D D' : W → Expr → Prop} {N a b c : W} {k : Nat} {t : Expr} (h : View A D N a b c k t) (f : ∀ N t, D N t → D' N t) (hk : k = 9 → a.toNat < K) : View (cutN A K) D' N a b c k t := by
  cases h with
  | bvar e h => exact .bvar e h
  | sort e h h1 => exact .sort (A := cutN A K) e h h1
  | const e e' h h1 h2 => exact .const (A := cutN A K) e e' h h1 h2
  | app o1 o2 h1 h2 => exact .app o1 o2 (f _ _ h1) (f _ _ h2)
  | lam o1 o2 h1 h2 => exact .lam o1 o2 (f _ _ h1) (f _ _ h2)
  | pi o1 o2 h1 h2 => exact .pi o1 o2 (f _ _ h1) (f _ _ h2)
  | letE o1 o2 o3 h1 h2 h3 => exact .letE o1 o2 o3 (f _ _ h1) (f _ _ h2) (f _ _ h3)
  | lit e e' h1 h2 h3 h4 => exact .lit (A := cutN A K) e e' h1 h2 h3 ⟨h4, fun q => by have := hk (by omega); rw [e', show ∀ x, x < 2 ^ 32 → (nw x).toNat = x from fun x q => by unfold nw; rw [BitVec.toNat_ofNat]; omega] at this <;> assumption⟩
  | proj e e' h1 h2 o h => exact .proj (A := cutN A K) e e' h1 h2 o (f _ _ h)
  | fvar e h o h1 => exact .fvar e h o (f _ _ h1)

theorem view_pos {A : Atoms} {D : W → Expr → Prop} {N a b c : W} {k : Nat} {t : Expr} (h : View A D N a b c k t) : 0 < k := by
  cases h <;> omega

/-- **What a new or an old node leaves**: the invariant, and every term where it was. -/
def FNew (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (cmp : LvlCmp) (B nnm : Nat) (env : Env) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (b : W) (s : St σ) (I : IdMap)
    (fs g : State) (l : List (Nat × Nat)) (c : Lsp) (t : Expr) (w : W) (s' : St σ) : Prop :=
  ∃ slot' B' K nn' ty' N' ns', FInv hctx hA hX slot' cmp B' nnm env { S with fe := s'.mem, keep := K } Lp Rl nn' ty' b s' (reN I N') (withNs fs ns') g l c ∧ B ≤ B' ∧ S.keep ≤ K ∧
    (∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ns'[n]? = some e) ∧ (∀ n, n < nn → N' n = I.N n) ∧ (∀ N t, Den C s.mem fs.atoms B N t → Den C s'.mem fs.atoms B' N t) ∧ Den C s'.mem fs.atoms B' w t ∧
    MkF B s.mem s'.mem

/-- The invariant when the model has no new node. -/
theorem FInv.grow0 {cnt cnt' : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat} (h : FInv hctx hA hX slot cmp (2 ^ 31 + 16 * cnt) nnm env S Lp Rl nn ty b s I fs g l c) (h0 : 0 < cnt) (h27 : cnt ≤ 117440512)
    (hφ : SameF s.ffi s'.ffi) (hF : MkF (2 ^ 31 + 16 * cnt) s.mem s'.mem) (hM : NdM C s'.mem fs.atoms env cnt' ps n P sl hn) (hcc : cnt ≤ cnt') {K : Nat} (hK : S.keep ≤ K) (hLR : LitRep C K s'.mem fs.atoms) (hcan : RowC C s'.mem (2 ^ 31 + 16 * cnt'))
    (hden : DenC C s'.mem (cutN fs.atoms K) (2 ^ 31 + 16 * cnt')) (hsur : ∀ M t, Den C s'.mem fs.atoms (2 ^ 31 + 16 * cnt') M t → t.hasFvar = false → M.toNat < 2 ^ 31 + 16 * cnt) :
    FInv hctx hA hX (slotOf I.N) cmp (2 ^ 31 + 16 * cnt') nnm env { S with fe := s'.mem, keep := K } Lp Rl fs.nodes.size (ty.cut nn) b s' (reN I I.N) (withNs fs fs.nodes) g l c := by
  have hsz := h.sz
  obtain ⟨cells, hp, -⟩ := h.pre.far
  have nod := hp.evm.nod
  have hc' := hM.t.tab.cap
  have dn : ∀ n, n < nn → Den C s.mem fs.atoms (2 ^ 31 + 16 * cnt) (I.N n) (absN fs.atoms fs.nodes n) := den_of_rep hA nod h.wf.nodes (fun n hn => ⟨by have := h.hi n hn; omega, h.hi n hn⟩) h.mono
  refine h.grow hφ (fun q hq => mkF_nw h27 hF hq) (fun q hq => mkF_rw h27 hF (by have := rwOwn_num hq; omega))
    ((mkF_row (N := 2147483648) h27 hF (by decide) (by show 2147483648 < _; omega) (by decide)).1.trans h.z) hM hLR hcan (fun _ _ q => q) h.wf.nodes (fun _ _ => rfl) ?_ (fun n e x q1 q2 => Nat.lt_of_lt_of_le (h.lt n e x q1 q2) hK)
    (fun n hn => by have := h.hi n (hsz ▸ hn); omega) (by rw [hsz]; exact h.mono) hden (fun M t hd hf => ?_) (fun M t hd => ?_) (by omega)
  · rw [hsz]
    exact nodeRep_of (I := reN I I.N) hA hsz nod.cap nod.lo (fun n e he => NRow.tr (nod.row n e he).row (Nat.le_refl _) (fun _ _ => rfl) (by
      have hl : n < nn := hsz ▸ (Array.getElem?_eq_some_iff.mp he).1
      exact mkF_row h27 hF (nod.lo n hl) (h.hi n hl) (nod.al n hl))) (fun n hn => Den.up h27 hF (by omega) (.refl _) (dn n hn)) hM.e.all hM.e.wm h.wf.nodes
  · rw [hsz]; exact h.sur M t (Den.dn h27 hF hd (hsur M t hd hf)) hf
  · exact hd.up h27 hF (by omega) (.refl _)

theorem rowC_up {cnt : Nat} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') (hr : RowC C m (2 ^ 31 + 16 * cnt)) {B' : Nat} {N : W} {k : Nat} {a b c : W} (h1 : 2 ^ 31 < N.toNat) (hk : k ≤ 13) (hN : N.toNat < 2 ^ 31 + 16 * cnt)
    (r : Row C m' B' N k a b c) : Canon k b c := by
  obtain ⟨e1, e2, e3, e4⟩ := mkF_row (C := C) hc h r.lo hN r.al
  exact hr N k a b c h1 hk ⟨r.lo, r.hi, r.al, hN, e1.symm.trans r.tg, e3.symm.trans r.a, e4.symm.trans r.b, e2.symm.trans r.c⟩

set_option maxHeartbeats 1600000 in
/-- **The invariant after `nd_mk`.** -/
theorem FInv.node {cnt : Nat} {ps : Nat → List W} {n P : Nat} {k : Nat} {a b1 c1 w : W} {t : Expr} (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hb : B = 2 ^ 31 + 16 * cnt)
    (h0 : 0 < cnt) (h27 : cnt ≤ 117440512) (hv : View fs.atoms (Den C s.mem fs.atoms B) (nw B) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (hp : MkPost C fs.atoms env cnt ps n P k a b1 c1 t s w s') : FNew hctx hA hX cmp B nnm env S Lp Rl nn b s I fs g l c t w s' := by
  subst hb
  have hsz := h.sz
  have hreg := hA.domL.reg
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hL0 := hp0.evm.lvl.2.2
  have nod := hp0.evm.nod
  have em : ∀ K, K ≤ 2 ^ 32 → (BitVec.ofNat 64 K : W).toNat = K := fun K q => by rw [BitVec.toNat_ofNat]; omega
  rcases hp.res with ⟨i, sl', hn', rfl, i0, i1, hM, hd, hfr⟩ | ⟨ps', n', P', sl', hn', c', rfl, n1, n2, hM, hd, hrow, hch, hkey, hfr, hkp, hk9⟩
  · -- it was there
    have c27 := h27
    have hF : MkF (2 ^ 31 + 16 * cnt) s.mem s'.mem := fun q _ _ x y z => hfr q x y z
    obtain ⟨K, k1, -, k3⟩ := litRep_up hreg hL0 (Kp.same (hfr _ (fun c => by unfold InT at c; revert c; decide) (by decide) (by decide))) fun q hq hn => mkF_lit c27 hF hq hn
    have up : ∀ N t, Den C s.mem fs.atoms (2 ^ 31 + 16 * cnt) N t → Den C s'.mem fs.atoms (2 ^ 31 + 16 * cnt) N t := fun _ _ q => q.up c27 hF (Nat.le_refl _) (.refl _)
    refine ⟨_, _, K, _, _, I.N, fs.nodes, h.grow0 h0 c27 hp.ffi hF hM (Nat.le_refl _) k1 k3 (fun N k a b c h1 hk r => rowC_up c27 hF h.cano h1 hk r.bd r) (fun N h1 h2 h0 => (h.den N h1 h2 h0).imp fun _ q => q.up c27 hF (Nat.le_refl _) (cutN_mono k1))
      (fun M t q _ => by obtain ⟨_, _, _, _, r⟩ := q.row; exact r.bd), Nat.le_refl _, k1, fun _ _ q => q, fun _ _ => rfl, up, hd, hF⟩
  -- it is new
  have c27 : cnt < 117440512 := by have := hM.t.tab.cap; omega
  have hF : MkF (2 ^ 31 + 16 * cnt) s.mem s'.mem := fun q a b => hfr q a fun x => b ⟨x, by omega⟩
  have c27' := c27
  replace c27 := Nat.le_of_lt c27
  have hw : (nid cnt).toNat = 2 ^ 31 + 16 * cnt := nid_nat (Nat.lt_trans c27' (by decide))
  have ew : nw (2 ^ 31 + 16 * cnt) = nid cnt := BitVec.eq_of_toNat_eq (by rw [hw, nw_toNat (by omega)])
  rw [ew] at hv
  obtain ⟨K, k1, k2, k3⟩ := litRep_up hreg hL0 hkp fun q hq hn => mkF_lit c27 hF hq hn
  have hKs : K ≤ 2 ^ 32 := by
    obtain ⟨N, _, _, _, _, _, _, _, q, -, -⟩ := k3
    have := q.rep.kn; have := q.rep.n1; omega
  have k9 : k = 9 → a.toNat < K := fun e => by have := hk9 e; rw [k2, em K hKs] at this; exact this
  have up : ∀ N t, Den C s.mem fs.atoms (2 ^ 31 + 16 * cnt) N t → Den C s'.mem fs.atoms (2 ^ 31 + 16 * (cnt + 1)) N t := fun _ _ q => q.up c27 hF (by omega) (.refl _)
  have eqw : ∀ {M : W}, ¬ M.toNat < 2 ^ 31 + 16 * cnt → M.toNat < 2 ^ 31 + 16 * (cnt + 1) → M.toNat % 16 = 0 → M = nid cnt := fun q1 q2 q0 => BitVec.eq_of_toNat_eq (by omega)
  have hcn' : Canon k b1 c' := ⟨hcn.1, fun q1 q2 q3 => (hch.1 q1).trans (hcn.2 q1 q2 q3)⟩
  have hcan : RowC C s'.mem (2 ^ 31 + 16 * (cnt + 1)) := fun N k' a' b' c'' h1 hk' r => by
    by_cases q : N.toNat < 2 ^ 31 + 16 * cnt
    · exact rowC_up c27 hF h.cano h1 hk' q r
    · obtain rfl := eqw q r.bd r.al
      obtain ⟨rfl, rfl, rfl, rfl⟩ := r.agree hrow (by omega) (by omega)
      exact hcn'
  have hden : DenC C s'.mem (cutN fs.atoms K) (2 ^ 31 + 16 * (cnt + 1)) := fun N h1 h2 h0 => by
    by_cases q : N.toNat < 2 ^ 31 + 16 * cnt
    · exact (h.den N h1 q h0).imp fun _ q => q.up c27 hF (by omega) (cutN_mono k1)
    · obtain rfl := eqw q h2 h0
      exact ⟨t, Den.of_view hrow (view_c (view_cut hv (fun N t hd => (den_back2 h.z h.den (.refl _) (cutN_ext _ _) hd).up c27 hF (by omega) (cutN_mono k1)) k9) hch.1)⟩
  cases hf : t.hasFvar with
  | true =>
    exact ⟨_, _, K, _, _, I.N, fs.nodes, h.grow0 h0 c27 hp.ffi hF hM (by omega) k1 k3 hcan hden (fun M t' q hf' => by
      obtain ⟨_, _, _, _, r⟩ := q.row
      refine Decidable.byContradiction fun x => ?_
      obtain rfl := eqw x r.bd r.al
      rw [q.uniq hd, hf] at hf'; exact nomatch hf'), by omega, k1, fun _ _ q => q, fun _ _ => rfl, up, hd, hF⟩
  | false =>
    have dn : ∀ n, n < nn → Den C s.mem fs.atoms (2 ^ 31 + 16 * cnt) (I.N n) (absN fs.atoms fs.nodes n) := den_of_rep hA nod h.wf.nodes (fun n hn => ⟨by have := h.hi n hn; omega, h.hi n hn⟩) h.mono
    obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ := rec_of_view h.wf.nodes hsz (fun n e he => (nod.row n e he).row) dn h.sur hrow hv hch hf
    subst hsz
    -- the store with the node
    obtain ⟨e, he⟩ : ∃ e : NEnt, e = ⟨r, NM.nmask t, NM.nfar t, t.hasLevelParam⟩ := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : Nat → W, N = fun n => if n = fs.nodes.size then nid cnt else I.N n := ⟨_, rfl⟩
    have Nn : N fs.nodes.size = nid cnt := by rw [hN]; exact ite_eq_left rfl
    have No : ∀ n, n < fs.nodes.size → N n = I.N n := fun n q => by rw [hN]; exact ite_eq_right (Nat.ne_of_lt q)
    have hnew : ∀ (n : Nat) (e' : NEnt), fs.nodes[n]? = some e' → e'.row ≠ e.row := fun n e' q x => by
      have hl := (Array.getElem?_eq_some_iff.mp q).1
      have hr := (nod.row n e' q).row
      rw [x, he] at hr
      obtain ⟨k', a', b', c'', rr, hk', -⟩ := (dn n hl).view
      have lo := nod.lo n hl; have hi := h.hi n hl; have al := rr.al
      have h1 : 2 ^ 31 < (I.N n).toNat := by
        refine Nat.lt_of_le_of_ne lo fun e => ?_
        have e' : I.N n = 2147483648 := BitVec.eq_of_toNat_eq e.symm
        have z := rr.tg; rw [e'] at z
        have := nw_inj32 (by omega) (by decide) (Option.some.inj (z.symm.trans h.z)); subst this
        have := (dn n hl).view
        obtain ⟨k2, _, _, _, r2, _, v2⟩ := this
        obtain ⟨rfl, -, -, -⟩ := rr.agree r2 (by decide) (by omega)
        exact absurd (view_pos v2) (by decide)
      have key := key_row hr r1 rr hrow hk' hk (h.cano _ _ _ _ _ h1 hk' rr) hcn'
      have ei : I.N n = nid (((I.N n).toNat - 2 ^ 31) / 16) := BitVec.eq_of_toNat_eq (by rw [nid_nat (by omega)]; omega)
      refine hkey (((I.N n).toNat - 2 ^ 31) / 16) (by omega) (by omega) ?_
      rw [Row.key hA (by omega) hk' (by rw [← ei]; exact rr), key]
      unfold mkey
      by_cases q4 : k = 4
      · rw [ite_eq_left q4, ite_eq_left q4]
      · rw [ite_eq_right q4, ite_eq_right q4, hch.1 q4]
    obtain ⟨ok, ao, an⟩ := nodesOK_push (e := e) h.wf.nodes (by rw [he]; exact r2) (by rw [he]; exact r3) (by rw [he]; exact congrArg NM.nmask r4.symm) (by rw [he]; exact congrArg NM.nfar r4.symm) (by rw [he]; exact congrArg Expr.hasLevelParam r4.symm) (fun f x hd q => r5 f x hd (by rw [he] at q; exact q)) hnew
    rw [show absNRow fs.atoms (absN fs.atoms fs.nodes) e.row = t by rw [he]; exact r4] at an
    have ps1 : (fs.nodes.push e).size = fs.nodes.size + 1 := Array.size_push ..
    have old : ∀ (n : Nat) (e' : NEnt), fs.nodes[n]? = some e' → (fs.nodes.push e)[n]? = some e' := fun _ _ => push_old
    have Nlo : ∀ n, n < fs.nodes.size + 1 → 2 ^ 31 ≤ (N n).toNat ∧ (N n).toNat < 2 ^ 31 + 16 * (cnt + 1) := fun n q => by
      by_cases x : n = fs.nodes.size
      · subst x; rw [Nn, hw]; omega
      · have l1 : n < fs.nodes.size := by omega
        rw [No n l1]; have := nod.lo n l1; have := h.hi n l1; omega
    have hcap : fs.nodes.size + 1 ≤ 2 ^ 32 := by
      have ids : ∀ n, n < fs.nodes.size → n ≤ (I.N n).toNat := fun n => by
        induction n with
        | zero => exact fun _ => Nat.zero_le _
        | succ n ih => exact fun q => by have := ih (by omega); have := h.mono n (n + 1) (by omega) q; omega
      by_cases z : fs.nodes.size = 0
      · omega
      · have := ids (fs.nodes.size - 1) (by omega); have := h.hi (fs.nodes.size - 1) (by omega); omega
    refine ⟨_, _, K, _, _, N, fs.nodes.push e, h.grow (N := N) hp.ffi (fun q hq => mkF_nw c27 hF hq) (fun q hq => mkF_rw c27 hF (by have := rwOwn_num hq; omega))
      ((mkF_row (N := 2147483648) c27 hF (by decide) (by show 2147483648 < _; omega) (by decide)).1.trans h.z) hM k3 hcan old ok No ?_ ?_ ?_ ?_ hden ?_ up (by omega), by omega, k1, old, No, up, hd, hF⟩
    · refine nodeRep_of (I := reN I N) (B := 2 ^ 31 + 16 * (cnt + 1)) hA rfl (by rw [ps1]; exact hcap) (fun n q => (Nlo n (by omega)).1) (fun n e' q => ?_) (fun n q => ?_) hM.e.all hM.e.wm ok
      · rcases push_get q with q | ⟨rfl, rfl⟩
        · have hl := (Array.getElem?_eq_some_iff.mp q).1
          show NRow C s'.mem (reN I N) _ (N n) e'.row
          rw [No n hl]
          exact NRow.tr (nod.row n e' q).row (by omega) No (mkF_row c27 hF (nod.lo n hl) (h.hi n hl) (nod.al n hl))
        · show NRow C s'.mem (reN I N) _ (N _) _
          rw [Nn, he]
          exact NRow.tr r1 (by simp only [Array.size_push]; omega) No ⟨rfl, rfl, rfl, rfl⟩
      · show Den _ _ _ _ (N n) _
        by_cases x : n = fs.nodes.size
        · subst x; rw [Nn, an]; exact hd
        · have l1 : n < fs.nodes.size := by have q : n < (fs.nodes.push e).size := q; rw [ps1] at q; omega
          rw [No n l1, ao n l1]; exact up _ _ (dn n l1)
    · intro n e' x q1 q2
      rcases push_get q1 with q | ⟨rfl, rfl⟩
      · exact Nat.lt_of_lt_of_le (h.lt n e' x q q2) k1
      · rw [he] at q2
        obtain ⟨z1, z2, z3⟩ := r6 x q2
        have := k9 z1; rw [z2, nw_toNat z3] at this; exact this
    · exact fun n q => (Nlo n (by omega)).2
    · intro i j ij hj
      by_cases x : j = fs.nodes.size
      · subst x; rw [Nn, No i ij, hw]; exact h.hi i ij
      · rw [No i (by omega), No j (by omega)]; exact h.mono i j ij (by omega)
    · intro M t' q hf'
      by_cases x : M.toNat < 2 ^ 31 + 16 * cnt
      · obtain ⟨n, n1, n2⟩ := h.sur M t' (Den.dn c27 hF q x) hf'
        exact ⟨n, by omega, (No n n1).trans n2⟩
      · obtain ⟨_, _, _, _, r⟩ := q.row
        obtain rfl := eqw x r.bd r.al
        exact ⟨fs.nodes.size, by omega, Nn⟩

/-- **A call of `nd_mk` between two records.** -/
theorem node_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {k : Nat} {a b1 c1 : W} {t : Expr} (hv : View fs.atoms (Den C s.mem fs.atoms B) (nw B) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (ha : a.toNat < 2 ^ 32) (hb : b1.toNat < 2 ^ 32) (hc : c1.toNat < 2 ^ 32) (hls : k = 3 → ∀ j, j < 2 ^ 32 → b1 = nw j → LvL fs.atoms j) :
    wp (Nm.l_nd_mk C (nw k) a b1 c1) (FNew hctx hA hX cmp B nnm env S Lp Rl nn b s I fs g l c t) X s := by
  obtain ⟨cnt, ps, n, P, sl, hn, rfl, hM⟩ := h.ndm
  exact (nd_mk_wp hctx hA hX h.litK h.drop hM hv ha hb hc hls).imp (fun w s' q => h.node rfl hM.t.pos hM.t.tab.cap hv hk hcn q) fun _ _ _ x => x

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.grow
#print axioms ConPanqueque.Lift.Front.FInv.ndm
#print axioms ConPanqueque.Lift.Front.FInv.grow0
#print axioms ConPanqueque.Lift.Front.key_row
#print axioms ConPanqueque.Lift.Front.FInv.node
#print axioms ConPanqueque.Lift.Front.node_wp
