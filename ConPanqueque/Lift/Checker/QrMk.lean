import ConPanqueque.Lift.Checker.RuleAdd
import ConPanqueque.Lift.Checker.RdConst
import ConPanqueque.Lift.Checker.RdLvl
import ConPanqueque.Lift.Checker.RdLit
import ConPanqueque.Lift.Checker.LnMisc

/-!
# the rule of a quotient recursor

**`GrR`**: the terms and names of a state stay when nodes, levels and rules are added.  **`quot_rule_wp`**: `fe_quot_rule`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart RuleEnt)

variable {σ : Type}

/-- Cells of the reader and the table of the plain bytes: no node touches them. -/
def NoNd (q : W) : Prop := (68719483136 ≤ q.toNat ∧ q.toNat < 68719483168) ∨ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480)

theorem mkF_nond {cnt : Nat} (hc : cnt ≤ 117440512) {m m' : W → W} (h : MkF (2 ^ 31 + 16 * cnt) m m') {q : W} (hq : NoNd q) : m' q = m q := by
  have e1 : (68719478024 : W).toNat = 68719478024 := rfl
  have e2 : (68719478144 : W).toNat = 68719478144 := rfl
  have k1 : (68719476792 : W).toNat = 68719476792 := rfl
  have k2 : (68719476800 : W).toNat = 68719476800 := rfl
  have k3 : (68719476808 : W).toNat = 68719476808 := rfl
  have k4 : (68719478152 : W).toNat = 68719478152 := rfl
  have k5 : (68719483208 : W).toNat = 68719483208 := rfl
  have k6 : (68719483400 : W).toNat = 68719483400 := rfl
  have k7 : (68719483216 : W).toNat = 68719483216 := rfl
  unfold NoNd at hq
  refine h q (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) fun c => ?_
  · rcases c with ((c | c | c | c) | c) | c | c
    · rcases c with rfl | rfl | c | c
      · omega
      · omega
      · omega
      · have := ownPS c; omega
    · unfold InArg at c; omega
    · omega
    · subst c; omega
    · omega
    · unfold LitC at c
      rcases c with rfl | rfl | rfl <;> omega
    · subst c; omega
  · have c := c.1; unfold Ph2 at c; omega
  · unfold InT at c; omega
  · subst c; omega
  · subst c; omega

/-- The words that the making of a rule writes. -/
def QuW (q : W) : Prop := (NW q ∧ ¬ NoNd q) ∨ AtA q ∨ q.toNat = 68719476824 ∨ (104152956928 ≤ q.toNat ∧ q.toNat < 105226698752) ∨ (136368357376 ≤ q.toNat ∧ q.toNat < 136368357384)

theorem _root_.ConPanqueque.Lift.Lvl.AtA.num' {q : W} (h : AtA q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨
    (68719478032 ≤ q.toNat ∧ q.toNat < 68719478160) ∨ (68719482048 ≤ q.toNat ∧ q.toNat < 68719482112) ∨
    (68719483008 ≤ q.toNat ∧ q.toNat < 68719483072) ∨ q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352) ∨
    (138512695296 ≤ q.toNat ∧ q.toNat < 139854905344) ∨ (149251162112 ≤ q.toNat ∧ q.toNat < 149253259328) ∨ (149254307840 ≤ q.toNat ∧ q.toNat < 149258502144) ∨
    (172335562752 ≤ q.toNat ∧ q.toNat < 172603998208) ∨ (176901062656 ≤ q.toNat ∧ q.toNat < 179048546304) ∨ (317827579904 ≤ q.toNat ∧ q.toNat < 317827579904 + 2 ^ 34) ∨ (68719479424 ≤ q.toNat ∧ q.toNat < 68719479440) := by
  rcases h with h | h
  · have := h.num; omega
  · have := h.num; omega

/-- **Growth**: what was there is still there. -/
structure GrR (s : St σ) (B : Nat) (S : SPar) (nn : Nat) (I : IdMap) (fs : State) (s' : St σ) (B' : Nat) (S' : SPar) (nn' : Nat) (I' : IdMap) (fs' : State) : Prop where
  ffi : SameF s.ffi s'.ffi
  bl : B ≤ B'
  le : nn ≤ nn'
  nml : S'.nm = S.nm
  id : ∀ n, n < nn → I'.N n = I.N n
  name : fs'.atoms.name = fs.atoms.name
  ab : ∀ n, n < nn → absN fs'.atoms fs'.nodes n = absN fs.atoms fs.nodes n
  mem : ∀ q, ¬ QuW q → s'.mem q = s.mem q

theorem GrR.trans {s s1 s2 : St σ} {B B1 B2 nn n1 n2 : Nat} {S S1 S2 : SPar} {I I1 I2 : IdMap} {fs fs1 fs2 : State} (h : GrR s B S nn I fs s1 B1 S1 n1 I1 fs1) (k : GrR s1 B1 S1 n1 I1 fs1 s2 B2 S2 n2 I2 fs2) :
    GrR s B S nn I fs s2 B2 S2 n2 I2 fs2 :=
  ⟨h.ffi.trans k.ffi, Nat.le_trans h.bl k.bl, Nat.le_trans h.le k.le, k.nml.trans h.nml, fun n hn => (k.id n (Nat.lt_of_lt_of_le hn h.le)).trans (h.id n hn), k.name.trans h.name,
    fun n hn => (k.ab n (Nat.lt_of_lt_of_le hn h.le)).trans (h.ab n hn), fun q hq => (k.mem q hq).trans (h.mem q hq)⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

/-- The terms stay when the atoms grow. -/
theorem FInv.abA (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {a' : Atoms} (hx : fs.atoms.Ext a') : ∀ n, n < nn → absN a' fs.nodes n = absN fs.atoms fs.nodes n := fun n hn => by
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [h.sz]; exact hn)⟩
  exact NM.L2.absN_ext h.wf.nodes hx (fun _ _ q => q) n e he

/-- **One node**: the state after it, the node's term, and the old terms. -/
theorem FInv.mk1 (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {k : Nat} {a b1 c1 : W} {t : Expr} (hv : View fs.atoms (Den C s.mem fs.atoms B) (nw B) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (ha : a.toNat < 2 ^ 32) (hb : b1.toNat < 2 ^ 32) (hc : c1.toNat < 2 ^ 32) (h3 : k ≠ 3) :
    wp (Nm.l_nd_mk C (nw k) a b1 c1) (fun w s' => ∃ slot' B' S' nn' ty' I' fs', FInv hctx hA hX slot' cmp B' nnm env S' Lp Rl nn' ty' b s' I' fs' g l c ∧ GrR s B S nn I fs s' B' S' nn' I' fs' ∧
      (∀ N t, Den C s.mem fs.atoms B N t → Den C s'.mem fs'.atoms B' N t) ∧ Den C s'.mem fs'.atoms B' w t) X s := by
  obtain ⟨cnt, ps, n, P, sl, hn, rfl, hM⟩ := h.ndm
  refine (nd_mk_wp hctx hA hX h.litK h.drop hM hv ha hb hc (fun q => absurd q h3)).imp (fun w s' q => ?_) fun _ _ _ x => x
  obtain ⟨slot', B', K, nn', ty', N', ns', r1, r2, r3, r4, r5, r6, r7, r8⟩ := h.node rfl hM.t.pos hM.t.tab.cap hv hk hcn q
  have hsz := h.sz
  have ex : ∀ n, n < nn → ∃ e, fs.nodes[n]? = some e := fun n hn => ⟨_, Array.getElem?_eq_getElem (by rw [hsz]; exact hn)⟩
  refine ⟨slot', B', _, nn', ty', _, _, r1, ⟨q.ffi, r2, ?_, rfl, r5, rfl, fun n hn => ?_, fun q hq => Classical.byCases (fun z : NoNd q => mkF_nond hM.t.tab.cap r8 z) fun z => mkF_nw hM.t.tab.cap r8 fun x => hq (.inl ⟨x, z⟩)⟩, r6, r7⟩
  · refine Classical.byContradiction fun c => ?_
    have s2 := r1.sz
    obtain ⟨e, he⟩ := ex nn' (by omega)
    have := r4 nn' e he
    have := (Array.getElem?_eq_some_iff.mp this).1
    have s2 : ns'.size = nn' := s2
    omega
  · obtain ⟨e, he⟩ := ex n hn
    exact NM.L2.absN_ext h.wf.nodes (.refl _) r4 n e he

/-- A term without free variables is one of the model's. -/
theorem FInv.ix (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {w : W} {t : Expr} (hd : Den C s.mem fs.atoms B w t) (hf : t.hasFvar = false) : ∃ n, n < nn ∧ I.N n = w ∧ absN fs.atoms fs.nodes n = t := by
  obtain ⟨n, n1, n2⟩ := h.sur w t hd hf
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hB := h.bN
  have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B := fun n q => ⟨by have := h.hi n q; omega, h.hi n q⟩
  have d := den_of_rep hA hp0.evm.nod h.pre.wf.nodes hh h.mono n n1
  rw [n2] at d
  exact ⟨n, n1, n2, d.uniq hd⟩

/-! ### Words of a row, one after the other -/

/-- The memory `m` is `m0` but for the `n` bytes at `a`, where the words `P` are. -/
structure RowWr (C : Ctx) (m0 m : W → W) (a : W) (n : Nat) (P : List (W × W)) : Prop where
  out : ∀ q : W, ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n) → m q = m0 q
  rd : ∀ x ∈ P, ld32 C m (a + x.1) = some x.2 ∧ x.1.toNat % 4 = 0 ∧ x.1.toNat < n
  kp : ∀ b : W, b.toNat % 4 = 0 → (∀ x ∈ P, b ≠ a + x.1) → ld32 C m b = ld32 C m0 b
  wd : ∀ q, (∀ x ∈ P, q ≠ align8 (a + x.1)) → m q = m0 q

theorem RowWr.st32 {m0 m : W → W} {a : W} {n : Nat} {P : List (W × W)} (h : RowWr C m0 m a n P) (hA : DomAll C) (a8 : a.toNat % 8 = 0) (n8 : n % 8 = 0) (lo : 68719476736 ≤ a.toNat) (hi : a.toNat + n ≤ 335007449088) (n0 : n ≤ 128)
    (k v : W) (hk : k.toNat % 4 = 0) (hn : k.toNat < n) (hv : v.toNat < 2 ^ 32) (hne : ∀ x ∈ P, x.1 ≠ k) : ∃ m', ConPanqueque.Lift.st32 C m (a + k) v = some m' ∧ RowWr C m0 m' a n ((k, v) :: P) := by
  have ek : ∀ k : W, k.toNat < n → (a + k).toNat = a.toNat + k.toNat := fun k hk => by rw [BitVec.toNat_add]; omega
  have e := ek k hn
  have al := align8_toNat (a + k)
  obtain ⟨m', v1, v2, v3, v4⟩ := st32_frame (C := C) (m := m) (a := a + k) v (by omega) (hA _ (by omega) (by omega) (by omega))
  have k1 : ∀ q : W, ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n) → m' q = m0 q := fun q hq => (v4 q (ne_of_toNat (by omega))).trans (h.out q hq)
  have k2 : ∀ x ∈ P, ld32 C m' (a + x.1) = some x.2 ∧ x.1.toNat % 4 = 0 ∧ x.1.toNat < n := by
    intro x hx
    obtain ⟨r1, r2, r3⟩ := h.rd x hx
    have ex := ek x.1 r3
    have nq : a + x.1 ≠ a + k := fun c => by
      have := congrArg BitVec.toNat c
      exact hne x hx (BitVec.eq_of_toNat_eq (by omega))
    exact ⟨(v3 _ (by omega) nq).trans r1, r2, r3⟩
  have k0 : ld32 C m' (a + k) = some v := by rw [v2, lo32_of hv]
  have k3 : ∀ b : W, b.toNat % 4 = 0 → b ≠ a + k → (∀ x ∈ P, b ≠ a + x.1) → ld32 C m' b = ld32 C m0 b := fun b hb h1 h2 => (v3 b hb h1).trans (h.kp b hb h2)
  have k4 : ∀ q, q ≠ align8 (a + k) → (∀ x ∈ P, q ≠ align8 (a + x.1)) → m' q = m0 q := fun q h1 h2 => (v4 q h1).trans (h.wd q h2)
  refine ⟨m', v1, k1, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨k0, hk, hn⟩
    · exact k2 x hx
  · intro b hb hx
    exact k3 b hb (hx (k, v) (List.mem_cons_self ..)) fun x h => hx x (List.mem_cons_of_mem _ h)
  · intro q hx
    exact k4 q (hx (k, v) (List.mem_cons_self ..)) fun x h => hx x (List.mem_cons_of_mem _ h)

theorem RowWr.start {m : W → W} {a : W} {n : Nat} : RowWr C m m a n [] := ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Fd_quot_rule (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 113, 117, 111, 116, 95, 114, 117, 108, 101]) [a0, a1] = Nm.l_fe_quot_rule C a0 a1 := by
  unfold Fd; rw [Nm.F_fe_quot_rule h]; rfl

set_option maxRecDepth 8000 in
/-- **`fe_quot_rule`.** -/
theorem FInv.quot_rule_wp (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {q : Nat} (hq : q < nnm) (hqc : ld64 C s.mem 68719483632 = some (nw q)) {f u : Nat} (hf : f < 2 ^ 32) (hu : u < nnm) :
    wp (Nm.l_fe_quot_rule C (nw f) (nw u)) (fun w s' => ∃ slot' B' S' nn' ty' I' fs' r0 bn ls, FInv hctx hA hX slot' cmp B' nnm env S' Lp Rl nn' ty' b s' I' fs' g l c ∧ GrR s B S nn I fs s' B' S' nn' I' fs' ∧
      w = nw r0 ∧ r0 + 1 < 2 ^ 25 ∧ ld64 C s'.mem 68719476824 = some (nw (r0 + 1)) ∧ RuleRow C s'.mem I' nn' (nw r0) { ctor := q, nfields := 1, body := bn, fire := 2, lvls := ls } ∧
      absN fs'.atoms fs'.nodes bn = .app (.bvar f) (.bvar 0) ∧ ls < fs'.atoms.nls ∧ fs'.atoms.lvls ls = [.param (fs.atoms.name u)]) X s := by
  have hbd := h.nam.bd
  have z0 : (0 : W) = nw 0 := rfl
  dsimp only [Nm.l_fe_quot_rule, Nm.s_fe_quot_rule]
  refine wp_retS ?_
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _]) _ _) _ _ _
  rw [Fd_ndmk hctx]
  refine wp_call (((h.step (s' := s.dec) (.refl _) (.scr fun _ _ => rfl) h.fr).mk1 (k := 1) (a := nw f) (b1 := 0) (c1 := 0) (t := .bvar f) (.bvar rfl hf) (by decide) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (by rw [nw_toNat hf]; exact hf) (by decide) (by decide) (by decide)).imp (fun w1 s1 h1 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨slot1, B1, S1, n1, ty1, I1, fs1, i1, g1, -, d1⟩ := h1
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _]) _ _) _ _ _
  rw [Fd_ndmk hctx]
  refine wp_call (((i1.step (s' := s1.dec) (.refl _) (.scr fun _ _ => rfl) i1.fr).mk1 (k := 1) (a := 0) (b1 := 0) (c1 := 0) (t := .bvar 0) (.bvar rfl (by decide)) (by decide) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (by decide) (by decide) (by decide) (by decide)).imp (fun w2 s2 h2 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨slot2, B2, S2, n2, ty2, I2, fs2, i2, g2, k2, d2⟩ := h2
  have d1 := k2 _ _ d1
  have b2 := i2.bB
  have nB : (nw B2).toNat = B2 := nw_toNat (by omega)
  obtain ⟨_, _, _, _, r1⟩ := d1.row
  obtain ⟨_, _, _, _, r2⟩ := d2.row
  have r1b := r1.bd; have r2b := r2.bd; have r1h := r1.hi; have r2h := r2.hi
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _]) _ _) _ _ _
  rw [Fd_ndmk hctx]
  refine wp_call (((i2.step (s' := s2.dec) (.refl _) (.scr fun _ _ => rfl) i2.fr).mk1 (k := 4) (a := w1) (b1 := w2) (c1 := 0) (t := .app (.bvar f) (.bvar 0)) (.app (by omega) (by omega) d1 d2) (by decide) ⟨fun c => absurd c (by decide), fun _ _ _ => rfl⟩ (by omega) (by omega) (by decide) (by decide)).imp (fun w3 s3 h3 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨slot3, B3, S3, n3, ty3, I3, fs3, i3, g3, -, d3⟩ := h3
  obtain ⟨bn, bn1, bn2, bn3⟩ := i3.ix d3 rfl
  have G3 : GrR s B S nn I fs s3 B3 S3 n3 I3 fs3 := by
    have a1 : GrR s B S nn I fs s1 B1 S1 n1 I1 fs1 := ⟨g1.ffi, g1.bl, g1.le, g1.nml, g1.id, g1.name, g1.ab, g1.mem⟩
    have a2 : GrR s1 B1 S1 n1 I1 fs1 s2 B2 S2 n2 I2 fs2 := ⟨g2.ffi, g2.bl, g2.le, g2.nml, g2.id, g2.name, g2.ab, g2.mem⟩
    have a3 : GrR s2 B2 S2 n2 I2 fs2 s3 B3 S3 n3 I3 fs3 := ⟨g3.ffi, g3.bl, g3.le, g3.nml, g3.id, g3.name, g3.ab, g3.mem⟩
    exact (a1.trans a2).trans a3
  clear i1 i2 g1 g2 g3 k2 d1 d2 d3 r1 r2 r1b r2b r1h r2h nB b2 h
  -- the level and its list
  refine wp_popS (wp_call (((i3.step (s' := s3.dec) (.refl _) (.scr fun _ _ => rfl) i3.fr).lvmk (t := 4) (x := u) (y := 0) (V := .param (fs3.atoms.name u)) (.inr (.inr (.inr ⟨rfl, rfl, by omega, rfl⟩))) trivial).imp (fun w4 s4 h4 => ?_) fun _ _ _ x => wp_throw x))
  obtain ⟨f4, j, a4, ty4, rfl, j32, j1, j2, x4, o4, i4⟩ := h4
  have c0 : (136368357376 : W).toNat = 136368357376 := rfl
  have ac := align8_toNat (136368357376 : W)
  obtain ⟨m5, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s4.mem) (a := 136368357376) (nw j) (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m5) v1 (wp_popS ?_)
  have i5 := i4.scratch (s' := { s4 with mem := m5 }) (.refl _) fun q _ _ q3 => v4 q (ne_of_toNat (by omega))
  refine wp_call (((i5.step (s' := St.dec { s4 with mem := m5 }) (.refl _) (.scr fun _ _ => rfl) i5.fr).llmk (p := 136368357376) (xs := [j]) ⟨by decide, by show (136368357376 : W).toNat + 4 * 1 < 2 ^ 64; decide, fun i w hi => ?_⟩ (fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨j1, j32⟩) (by show 1 < 2 ^ 28; decide) (by decide) (by show (136368357376 : W).toNat + 4 * 1 ≤ 148176371712; decide)).imp (fun w5 s6 h6 => ?_) fun _ _ _ x => wp_throw x)
  · cases i with
    | zero => obtain rfl := Option.some.inj hi; exact v2.trans (congrArg some (lo32_of (by rw [nw_toNat j32]; exact j32)))
    | succ i => simp at hi
  obtain ⟨f6, ls, a6, ty6, rfl, l26, l1, l2, -, l3, x6, o6, i6⟩ := h6
  have lvo : ∀ q, LvOwn q → AtA q := fun q d => .inl (.inl (.inl d))
  have nu : ∀ {q : W}, ¬ QuW q → ¬ AtA q ∧ q.toNat ≠ 68719476824 ∧ ¬ (104152956928 ≤ q.toNat ∧ q.toNat < 105226698752) ∧ ¬ (136368357376 ≤ q.toNat ∧ q.toNat < 136368357384) := fun {q} hq =>
    ⟨fun x => hq (.inr (.inl x)), fun x => hq (.inr (.inr (.inl x))), fun x => hq (.inr (.inr (.inr (.inl x)))), fun x => hq (.inr (.inr (.inr (.inr x))))⟩
  have M6 : ∀ q, ¬ QuW q → s6.mem q = s.mem q := fun q hq =>
    (o6 q (nu hq).1).trans ((v4 q (ne_of_toNat (by have := (nu hq).2.2.2; omega))).trans ((o4 q fun x => (nu hq).1 (lvo q x)).trans (G3.mem q hq)))
  have hqc6 : ld64 C s6.mem 68719483632 = some (nw q) := (ld64_congr' (M6 _ fun x => by
    have := x.imp id (Or.imp_left AtA.num')
    unfold NW at this
    rw [show (68719483632 : W).toNat = 68719483632 from rfl] at this; omega)).trans hqc
  obtain ⟨r0, z1, z2, -, -⟩ := i6.rul
  refine wp_ev (a := nw r0) z1 (wp_ite (fun _ => wp_throw (hE _ _)) fun g0 => ?_)
  have r25 : r0 + 1 < 2 ^ 25 := by
    rw [BitVec.le_def, BitVec.toNat_add, nw_toNat (by omega), show (33554432 : W).toNat = 33554432 from rfl, show (1 : W).toNat = 1 from rfl] at g0; omega
  obtain ⟨a, ea⟩ : ∃ a : W, a = 104152956928 + nw r0 <<< (5 : Nat) := ⟨_, rfl⟩
  have an : a.toNat = 104152956928 + 32 * r0 := by
    have := rlA (r := nw r0) (k := 0) (by rw [nw_toNat (by omega)]; omega) (by decide)
    rw [nw_toNat (by omega), show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at this; rw [ea, this]; rfl
  rw [← ea]
  have a16 : (a + 16).toNat = a.toNat + 16 := by rw [BitVec.toNat_add, show (16 : W).toNat = 16 from rfl]; omega
  have a24 : (a + 24).toNat = a.toNat + 24 := by rw [BitVec.toNat_add, show (24 : W).toNat = 24 from rfl]; omega
  refine wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) ?_)
  have O0 : ∀ q : W, ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 32) → upd1 (upd1 s6.mem (a + 16) 0) (a + 24) 0 q = s6.mem q := fun q hq => (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))
  have R0 : RowWr C (upd1 (upd1 s6.mem (a + 16) 0) (a + 24) 0) (upd1 (upd1 s6.mem (a + 16) 0) (a + 24) 0) a 32 [] := .start
  have q27 : q < 2 ^ 27 := by omega
  refine wp_ev (a := nw q) (by
    show ld64 C (upd1 (upd1 s6.mem _ _) _ _) _ = _
    exact (ld64_congr' (O0 _ (by rw [show (68719483632 : W).toNat = 68719483632 from rfl]; omega))).trans hqc6) ?_
  obtain ⟨n1', e1', R1⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 0 (nw q) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at e1'
  refine wp_upd (m := n1') e1' ?_
  obtain ⟨n2', e2', R2⟩ := R1.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 4 1 (by decide) (by decide) (by decide) (by simp)
  refine wp_upd (m := n2') e2' ?_
  obtain ⟨n3', e3', R3⟩ := R2.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 8 w3 (by decide) (by decide) (by rw [← bn2]; have := i3.hi bn bn1; have := i3.bB; omega) (by simp)
  refine wp_upd (m := n3') e3' ?_
  obtain ⟨n4', e4', R4⟩ := R3.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 12 2 (by decide) (by decide) (by decide) (by simp)
  refine wp_upd (m := n4') e4' ?_
  obtain ⟨n5', e5', R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 16 (nw ls) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := n5') e5' (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
  have gr : (68719476824 : W).toNat = 68719476824 := rfl
  have M7 : ∀ q, ¬ RuW r0 q → upd1 n5' 68719476824 (nw r0 + 1) q = s6.mem q := fun q hq => by
    unfold RuW at hq
    exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans ((R5.out q (by omega)).trans (O0 q (by omega)))
  have rc : ld64 C (upd1 n5' 68719476824 (nw r0 + 1)) 68719476824 = some (nw (r0 + 1)) := by
    rw [glb hA _ _ (by decide) (by decide) (by decide), upd1_self]; congr 1; unfold nw; bv_omega
  have i7 := i6.ruleAdd (s' := { s6 with mem := upd1 n5' 68719476824 (nw r0 + 1) }) (.refl _) z1 (Nat.le_of_lt r25) M7 rc
  have hx : fs3.atoms.Ext a6 := x4.trans x6
  have rd : ∀ x ∈ [((16 : W), nw ls), (12, 2), (8, w3), (4, 1), (0, nw q)], ld32 C (upd1 n5' 68719476824 (nw r0 + 1)) (a + x.1) = some x.2 := fun x hx => by
    obtain ⟨y1, y2, y3⟩ := R5.rd x hx
    have ex : (a + x.1).toNat = a.toNat + x.1.toNat := by rw [BitVec.toNat_add]; omega
    have := align8_toNat (a + x.1)
    exact (ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))).trans y1
  refine ⟨slot3, B3, _, n3, ty6, I3, _, r0, bn, ls, i7, ⟨?_, G3.bl, G3.le, G3.nml, G3.id, hx.name.trans G3.name, fun n hn => ?_, fun q hq => ?_⟩, rfl, r25, rc, ?_, ?_, l1, ?_⟩
  · exact G3.ffi.trans (f4.trans f6)
  · exact (i3.abA hx n (Nat.lt_of_lt_of_le hn G3.le)).trans (G3.ab n hn)
  · exact (M7 q (by unfold RuW; have := nu hq; omega)).trans (M6 q hq)
  · refine ⟨?_, ?_, ?_, ?_, ?_, q27, (by decide : 1 < 2 ^ 32), bn1, (by decide : 2 < 2 ^ 32), fun c => absurd (show (2 : Nat) = 1 from c) (by decide)⟩
    · have := rd (0, nw q) (by simp); rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at this; rw [← ea]; exact this
    · rw [← ea]; exact rd (4, 1) (by simp)
    · rw [← ea, bn2]; exact rd (8, w3) (by simp)
    · rw [← ea]; exact rd (12, 2) (by simp)
    · rw [← ea]; exact rd (16, nw ls) (by simp)
  · exact (i3.abA hx bn bn1).trans bn3
  · show a6.lvls ls = _
    rw [l2]; show [a4.lvl j] = _
    rw [j2, G3.name]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.FInv.mk1
#print axioms ConPanqueque.Lift.Front.FInv.quot_rule_wp
