import ConPanqueque.Lift.Trial.RowStep

/-!
# Trial: `ind_inst_type`

**`InsF`**: what the installation finds and never changes: the nodes, the free slots of the stores.
**`InsM.words`**: a constant after `fe_inst`, further words in the pool and in the rules, and the words of its row.
**`inst_type_wp`**: a type former is stored.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt EnvLe absN CtOK CtOK' typeLeaf2 peelN sortOf)

variable {σ : Type}

/-- What the installation needs of the engine's state, which it leaves alone. -/
structure InsF (C : Ctx) (I : IdMap) (nn : Nat) (fs : State) (m0 : W → W) (φ : HolFfiState σ) : Prop where
  nod : NodeRep C m0 I nn fs.nodes
  hi : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32
  wf : fs.WF
  cap : nn ≤ 2 ^ 32
  drop : DropOk φ relName
  room : NameRoom fs.atoms

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {S0 S : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 m m1 m2 m' : W → W} {Lp : Nat → Nat} {Rl : Nat → W} {a a' : Atoms} {ct : CTab} {pb rb pb' rb' : Nat}

theorem _root_.ConPanqueque.Lift.ArgsAt.mvF {p : W} {xs : List W} (h : ArgsAt C m p xs) (p1 : 171798691840 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 335007449088) (e : ∀ q : W, 171798691840 ≤ q.toNat → m' q = m q) : ArgsAt C m' p xs := by
  refine ⟨h.al, h.fits, fun j x hj => ?_⟩
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have e1 := h.toNat (Nat.le_of_lt hj')
  have a8 := align8_toNat (Memo.slot4 p j)
  have := h.al
  exact (ld32_congr (by omega) (e _ (by omega))).trans (h.rd j x hj)

theorem llnm {q : W} (x : LlOwn q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
    (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) := (show LvA _ from .inr (.inl x.ls)).num

/-- The block's own memory is not written. -/
theorem InsM.far (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) {q : W} (hq : 171798691840 ≤ q.toNat) : m q = m0 q :=
  h.out q (by unfold InsW; omega) fun x => by have := llnm x; omega

theorem InsM.far32 (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) {b : W} (h4 : b.toNat % 4 = 0) (hq : 171798691840 ≤ b.toNat) : ld32 C m b = ld32 C m0 b :=
  ld32_congr h4 (h.far (by have := align8_toNat b; omega))

theorem InsM.far64 (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) {b : W} (hq : 171798691840 ≤ b.toNat) : ld64 C m b = ld64 C m0 b := ld64_congr' (h.far hq)

theorem InsM.nod {φ : HolFfiState σ} (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) (hF : InsF C I nn fs m0 φ) : NodeRep C m I nn fs.nodes :=
  hF.nod.frame hF.hi rfl fun q hq => h.out q (by unfold AreaN at hq; unfold InsW; omega) fun x => by have := llnm x; unfold AreaN at hq; omega

/-- `fe_inst` in the middle of an installation. -/
theorem InsM.fe_inst (hA : DomAll C) (hE : ∀ e s, X (nm [69, 114, 114]) e s) {s : St σ} {φ : HolFfiState σ} (h : InsM C S0 I nn fs m0 s.mem S Lp Rl a ct pb rb) (hF : InsF C I nn fs m0 φ) (hφ : SameF φ s.ffi)
    {c : Nat} (hc : c < 2 ^ 27) {kd fl p : W} (hkd : kd.toNat < 256) (hfl : fl.toNat < 256) {ty : Nat} (hty : ty < nn) {xs : List Nat}
    (hp : ArgsAt C s.mem p (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 28) (hlen : xs.length < 2 ^ 28) (p1 : 171798691840 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 335007449088) :
    wp (Nm.l_fe_inst C (nw c) kd fl (I.N ty) 0 p (nw xs.length)) (fun _ s' => SameF φ s'.ffi ∧ ∃ i pl k n a', InstQ C S { fs with atoms := a } I s.mem c kd fl 0 ty xs i pl k n a' s'.mem) X s :=
  (fe_inst_wp (fs := { fs with atoms := a }) hA hA.domL (fun s => hE _ s) (fun s => hE _ s) h.rep (h.nod hF) hF.hi (hF.wf.setAtoms h.more.ext).2 (hF.drop.same hφ) (hF.room.ext h.more.ext) h.cin hc hkd hfl (by decide) hty hp hxs hlen
    (by omega) (.inr ⟨p1, p2⟩)).imp (fun _ _ ⟨f, q⟩ => ⟨hφ.trans f, q⟩) fun _ _ _ x => x

/-- **A constant of a block after its words are written**: `m1` is what `fe_inst` leaves, `m2` has more words in the pool and more rules, and `m'` the words `P` of the row. -/
theorem InsM.words (hA : DomAll C) {φ : HolFfiState σ} (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) (hF : InsF C I nn fs m0 φ) {c i pl k n tn : Nat} {fl r kw : W} {xs : List Nat} {E : NM.L2.CEnt} {P : List (W × W)}
    (hcn : c < 2 ^ 27) (hnew : (fs.ct c).kind = 0) (hq : InstQ C S { fs with atoms := a } I m c kw fl 0 tn xs i pl k n a' m1)
    (u0 : ∀ q : W, q.toNat ≠ 68719476816 → q.toNat ≠ 68719476824 → ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 105226698752) → m2 q = m1 q)
    (u2 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C m2 b = ld32 C m1 b)
    (u3 : ∀ q : W, 104152956928 ≤ q.toNat → q.toNat < 104152956928 + 32 * rb → m2 q = m1 q) (hW : RowWr C m2 m' (rowA i) 128 P) (hP : ∀ x ∈ P, 28 ≤ x.1.toNat)
    (hkw : kw = nw E.kind) (hk1 : E.kind < 256) (hk0 : E.kind ≠ 0) (hk2 : E.kind ≠ 2) (e2 : E.lps = xs.map a.name) (e3 : E.nlps = xs.length) (e4 : E.ty = tn) (e5 : E.arity = k) (e6 : E.res = sortOf fs n) (e7 : E.tbl = none)
    (f1 : fl &&& 16 = 0) (f2 : fl &&& 8 = 0 ↔ E.isk = false) (hK : KdW C m' I nn fs.atoms i fl r E) (hlen : xs.length < 2 ^ 28) (ht : tn < nn)
    (hPl : RowPl C m' r (nw i) E pb') (hpb : pb ≤ pb') (hpl' : pb' ≤ 2 ^ 28) (hcx : ld64 C m2 68719476816 = some (nw pb'))
    (hrb : rb ≤ rb') (hrl' : rb' ≤ 2 ^ 25) (hrn : ld64 C m2 68719476824 = some (nw rb')) (hE6 : E.kind = 6 → r.toNat + E.rules.length ≤ rb') (F : W → W) :
    InsM C S0 I nn fs m0 m' (S.add pl (xs.map a.name) F) (updN Lp c pl) (updN Rl c r) a' (updN ct c E) pb' rb' := by
  have iB := hq.lt
  have r0 := rowA_nat iB
  have ho : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → m' q = m2 q := fun q x => hW.out q (by omega)
  have rb2 := h.rbl
  have pb2 := h.pbl
  have av : ∀ {k : W}, k.toNat < 28 → ∀ x ∈ P, align8 (rowA i + k) = align8 (rowA i + x.1) → 24 ≤ k.toNat := fun {k} hk x hx c => by
    have a1 := rowA_add iB (k := k) (by omega)
    have a2 := rowA_add iB (k := x.1) (hW.rd x hx).2.2
    have a3 := align8_toNat (rowA i + k); have a4 := align8_toNat (rowA i + x.1)
    have := hP x hx; have := congrArg BitVec.toNat c; omega
  refine h.inst hA hF.wf hF.nod.sz hcn hnew hq (fun q x => ?_) (fun q q1 q2 q3 => ?_) (fun q q1 => ?_) (fun b b1 b2 b3 => ?_) (fun q q1 q2 => ?_) (fun k hk h4 => ?_) (fun k hk => ?_) hkw hk1 hk0 hk2 e2 e3 e4 e5 e6 e7 f1 f2 hK hlen ht hF.cap
    hPl hpb hpl' ((ld64_congr' (ho _ ?_)).trans hcx) hrb hrl' ((ld64_congr' (ho _ ?_)).trans hrn) hE6 F
  · unfold InsW at x
    exact (ho q (by omega)).trans (u0 q (by omega) (by omega) (by omega))
  · exact (ho q q3).trans (u0 q (by omega) (by omega) (by omega))
  · exact (ho q (by omega)).trans (u0 q (by omega) (by omega) (by omega))
  · have := align8_toNat b
    exact (ld32_congr b1 (ho _ (by omega))).trans (u2 b b1 b2 b3)
  · exact (ho q (by omega)).trans (u3 q q1 q2)
  · have a1 := rowA_add iB (k := k) (by omega)
    have a3 := align8_toNat (rowA i + k)
    refine (hW.kp _ (by omega) fun x hx c => ?_).trans (ld32_congr (by omega) (u0 _ (by omega) (by omega) (by omega)))
    have a2 := rowA_add iB (k := x.1) (hW.rd x hx).2.2
    have := hP x hx
    have := congrArg BitVec.toNat c; omega
  · have a1 := rowA_add iB (k := k) (by omega)
    have a3 := align8_toNat (rowA i + k)
    refine (ld8_congr (hW.wd _ fun x hx c => ?_)).trans (ld8_congr (u0 _ (by omega) (by omega) (by omega)))
    have := av (by omega) x hx c; omega
  · have e : (68719476816 : W).toNat = 68719476816 := rfl
    omega
  · have e : (68719476824 : W).toNat = 68719476824 := rfl
    omega

/-- The entry of a type former. -/
def indE (lps : List Name) (nl ty ar : Nat) (res : Option Nat) (np ni : Nat) (cts : List Nat) (eta nz : Bool) : NM.L2.CEnt :=
  { kind := 4, lps := lps, nlps := nl, ty := ty, arity := ar, res := res, inp := np, nidx := ni, cts := cts, eta := eta, nz := nz }

/-- The flag byte of a type former, as `capB` of the checks. -/
def capB' (eta nz : Bool) : W := (if eta then 2 else 0) ||| if nz then 4 else 0

theorem capB_bits (eta nz : Bool) : (capB' eta nz).toNat < 256 ∧ capB' eta nz &&& 16 = 0 ∧ capB' eta nz &&& 8 = 0 ∧ (capB' eta nz &&& 4 = 0 ↔ nz = false) ∧ (capB' eta nz &&& 2 = 0 ↔ eta = false) := by
  cases eta <;> cases nz <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_inst_type`**: the former of the row `i` is stored, with the names `cs` of its constructors in the pool. -/
theorem inst_type_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ e s, X (nm [69, 114, 114]) e s) {s : St σ} {φ : HolFfiState σ} (h : InsM C S0 I nn fs m0 s.mem S Lp Rl a ct pb rb) (hF : InsF C I nn fs m0 φ)
    (hφ : SameF φ s.ffi) {i : Nat} (hi : i < 2 ^ 20) {c tn np ni o : Nat} {p : W} {xs cs : List Nat} {eta nz : Bool}
    (r0 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 0) = some (nw c)) (r4 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 4) = some (I.N tn)) (r12 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 12) = some (nw ni))
    (r56 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 56) = some (nw o)) (r60 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 60) = some (nw cs.length))
    (rfl' : ld64 C m0 (294003933184 + nw i <<< (4 : Nat) + 8) = some (capB' eta nz)) (rp : ld64 C m0 292057776192 = some p) (rn : ld64 C m0 292057776200 = some (nw xs.length)) (rnp : ld64 C m0 292057776168 = some (nw np))
    (hcs : ∀ (k : Nat) x, cs[k]? = some x → x < 2 ^ 27 ∧ ∃ j, j < 2 ^ 20 ∧ ld32 C m0 (292326211584 + nw o <<< (2 : Nat) + nw k <<< (2 : Nat)) = some (nw j) ∧ ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 0) = some (nw x))
    (ho : o + cs.length < 2 ^ 28) (hcn : c < 2 ^ 27) (_c0 : c ≠ 0) (hnew : (fs.ct c).kind = 0) (ht : tn < nn) (hni : np + ni < 2 ^ 32)
    (hp : ArgsAt C m0 p (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 28) (hlen : xs.length < 2 ^ 28) (p1 : 171798691840 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 335007449088) :
    wp (Nm.l_ind_inst_type C (nw i)) (fun _ s' => SameF φ s'.ffi ∧ ∃ S' Lp' Rl' a' pb' k n, PiEnd fs tn k n ∧
      InsM C S0 I nn fs m0 s'.mem S' Lp' Rl' a' (updN ct c (indE (xs.map a.name) xs.length tn k (sortOf fs n) np ni cs eta nz)) pb' rb) X s := by
  have rwn : ∀ {o : W}, o.toNat < 64 → (292058824704 + nw i <<< (6 : Nat) + o : W).toNat = 292058824704 + 64 * i + o.toNat := fun {o} ho => rw_at (T := 292058824704) (by decide) hi ho
  have rd : ∀ {m : W → W} {S Lp Rl a ct pb rb} (_ : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → ld32 C m (292058824704 + nw i <<< (6 : Nat) + o) = ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + o) :=
    fun {_ _ _ _ _ _ _ _} h {o} h1 h4 => h.far32 (by have := rwn h1; omega) (by have := rwn h1; omega)
  have pr : (294003933184 + nw i <<< (4 : Nat) + 8 : W).toNat = 294003933184 + 16 * i + 8 := by
    have e1 : (nw i <<< (4 : Nat) : W).toNat = 16 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_add, BitVec.toNat_add, e1, show (294003933184 : W).toNat = 294003933184 from rfl, show (8 : W).toNat = 8 from rfl]; omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := capB_bits eta nz
  show wp (Nm.s_ind_inst_type C _).1 _ _ _
  dsimp only [Nm.s_ind_inst_type]
  refine wp_ev ((rd h (by decide) (by decide)).trans r0) (wp_ev ((rd h (by decide) (by decide)).trans r60) (wp_ev ((h.far64 (by omega)).trans rfl') (wp_ev ((rd h (by decide) (by decide)).trans r4)
    (wp_ev ((h.far64 (by decide)).trans rp) (wp_ev ((h.far64 (by decide)).trans rn) (wp_retS ?_))))))
  refine wp_seqI (fun vs s' => vs = [nw cs.length, nw c, nw i] ∧ SameF φ s'.ffi ∧ ∃ j pl k n a', InstQ C S { fs with atoms := a } I s.mem c 4 (capB' eta nz) 0 tn xs j pl k n a' s'.mem)
    (wp_call ((InsM.fe_inst (s := s.dec) hA hE h hF hφ hcn (by decide) b1 ht (hp.mvF p1 (by rw [List.length_map]; exact p2) fun q hq => h.far hq) hxs hlen p1 p2).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro _ s1 ⟨rfl, f1, j, pl, k, n, a', hq⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have jB := hq.lt
  have j0 := rowA_nat jB
  have om : ∀ q : W, 99321118720 ≤ q.toNat → q.toNat < 153545080832 ∨ 171798691840 ≤ q.toNat → s1.mem q = s.mem q := fun q q1 q2 => hq.out q (by omega) (by omega) (by omega) (fun x => by have := llnm x; omega) (by omega)
  have cg : ∀ q : W, q.toNat = 68719476816 ∨ q.toNat = 68719476824 → s1.mem q = s.mem q := fun q q1 => hq.out q (by omega) (by omega) (by omega) (fun x => by have := llnm x; omega) (by omega)
  have ff : ∀ q : W, 171798691840 ≤ q.toNat → s1.mem q = m0 q := fun q q1 => (om q (by omega) (.inr q1)).trans (h.far q1)
  have ff32 : ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C s1.mem b = ld32 C m0 b := fun b b4 b1 => ld32_congr b4 (ff _ (by have := align8_toNat b; omega))
  have cx1 : ld64 C s1.mem 68719476816 = some (nw pb) := (ld64_congr' (cg _ (.inl rfl))).trans h.cxn
  have pb2 := h.pbl
  refine wp_ev cx1 (wp_ite (fun _ => wp_throw (hE _ _)) fun hr => ?_)
  rw [nwA] at hr
  have hr : pb + cs.length < 2 ^ 28 := by
    refine Nat.lt_of_not_le fun q => hr ?_
    rw [BitVec.le_def, nw_toNat (by omega)]; exact q
  refine wp_ev ((ff32 _ (by rw [rwn (by decide)]; show (_ + 64 * i + 56) % 4 = 0; omega) (by rw [rwn (by decide)]; omega)).trans r56) (wp_popS (wp_seqI (fun vs s' => vs = [nw pb, nw cs.length, nw c, nw i] ∧ s'.ffi = s1.ffi ∧ PoolW C s1.mem s'.mem pb (cs.map nw)) (wp_popS ?_) ?_))
  · refine wp_while (fun vs s' => ∃ t, t ≤ cs.length ∧ vs = [292326211584 + nw o <<< (2 : Nat), nw t, nw pb, nw cs.length, nw c, nw i] ∧ s'.ffi = s1.ffi ∧ PoolW C s1.mem s'.mem pb ((cs.map nw).take t)) ?_ ⟨0, Nat.zero_le _, rfl, rfl, .nil⟩
    rintro vs s2 ⟨t, htl, rfl, f2, hw⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ t < cs.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      obtain rfl : t = cs.length := by omega
      rw [show (cs.map nw).take cs.length = cs.map nw from by rw [← List.length_map (f := (nw : Nat → W)) (as := cs), List.take_length]] at hw
      exact ⟨rfl, f2, hw⟩
    · have tl : t < cs.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
      obtain ⟨x27, g, gB, g1, g2⟩ := hcs t cs[t] (List.getElem?_eq_getElem tl)
      have ff2 : ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C s2.mem b = ld32 C m0 b := fun b b4 b1 =>
        (ld32_congr b4 (hw.out _ (by have := align8_toNat b; omega))).trans (ff32 b b4 b1)
      have e1 : (292326211584 + nw o <<< (2 : Nat) + nw t <<< (2 : Nat) : W).toNat = 292326211584 + 4 * o + 4 * t := by
        have z1 : (nw o <<< (2 : Nat) : W).toNat = 4 * o := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
        have z2 : (nw t <<< (2 : Nat) : W).toNat = 4 * t := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
        rw [BitVec.toNat_add, BitVec.toNat_add, z1, z2, show (292326211584 : W).toNat = 292326211584 from rfl]; omega
      have e2 : (292066164736 + nw g <<< (6 : Nat) + 0 : W).toNat = 292066164736 + 64 * g + 0 := rw_at (T := 292066164736) (by decide) gB (by decide)
      have tk : ((cs.map nw).take t).length = t := by rw [List.length_take, List.length_map]; omega
      obtain ⟨m3, u1, u2⟩ := hw.snoc hA (v := nw cs[t]) (by rw [nw_toNat (by omega)]; omega) (by omega)
      rw [tk] at u1
      refine wp_ev ((ff2 _ (by omega) (by omega)).trans g1) (wp_ev ((ff2 _ (by omega) (by omega)).trans g2) (wp_upd (m := m3) (by rw [nwA]; exact u1) (wp_pure ⟨t + 1, tl, ?_, f2, ?_⟩)))
      · simp only [List.set_cons_zero, List.set_cons_succ]; rw [nwPl1]
      · rw [List.take_succ_eq_append_getElem (by rw [List.length_map]; exact tl), List.getElem_map]; exact u2
  rintro _ s2 ⟨rfl, f2, hw⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [nwA]
  have hw0 : ∀ q : W, ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 104152956928) → s2.mem q = s1.mem q := hw.out
  refine wp_upd (m := upd1 s2.mem 68719476816 (nw (pb + cs.length))) (st64_dom (hA _ (by decide) (by decide) (by decide))) ?_
  generalize hm3 : upd1 s2.mem 68719476816 (nw (pb + cs.length)) = m3
  have g0 : ∀ q : W, q.toNat ≠ 68719476816 → ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 104152956928) → m3 q = s1.mem q := fun q q1 q2 => by
    rw [← hm3, upd1_ne _ _ (ne_of_toNat q1)]; exact hw0 q q2
  have g32 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → ld32 C m3 b = ld32 C s2.mem b := fun b b1 b2 => by
    have := align8_toNat b
    refine ld32_congr b1 ?_
    rw [← hm3]; exact upd1_ne _ _ (ne_of_toNat (by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega))
  have cxn3 : ld64 C m3 68719476816 = some (nw (pb + cs.length)) := by
    rw [ld64_dom (hA _ (by decide) (by decide) (by decide)), ← hm3, upd1_self]
  have cj := cxC_nat hcn
  have own3 : ld32 C m3 (cxC c) = some (nw j) := (ld32_congr (by omega) (g0 _ (by have := align8_toNat (cxC c); omega) (by have := align8_toNat (cxC c); omega))).trans hq.own
  refine wp_call ((c_row_wp hctx (s := St.dec ⟨m3, s2.clock, s2.ffi⟩) (c := nw c) (w := nw j) own3 fun e => by have := nw_inj (a := j) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun w s3 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
  have e1 : s3.mem = m3 := e1
  have e2 : s3.ffi = s2.ffi := e2
  obtain rfl : w = rowA j := e3
  have fr3 : ∀ {m4 : W → W} {P}, RowWr C m3 m4 (rowA j) 128 P → ∀ q : W, 171798691840 ≤ q.toNat → m4 q = m0 q := fun R q q1 =>
    (R.out q (by omega)).trans ((g0 q (by omega) (by omega)).trans (ff q q1))
  have R0 : RowWr C m3 s3.mem (rowA j) 128 [] := by rw [e1]; exact .start
  refine wp_ev ((ld64_congr' (fr3 R0 _ (by decide))).trans rnp) ?_
  obtain ⟨m4, w4, R4⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 28 (nw np) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m4) w4 (wp_ev ((ld32_congr (by rw [rwn (by decide)]; show (_ + 64 * i + 12) % 4 = 0; omega) (fr3 R4 _ (by have := rwn (o := 12) (by decide); have := align8_toNat (292058824704 + nw i <<< (6 : Nat) + 12); omega))).trans r12) ?_)
  obtain ⟨m5, w5, R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 32 (nw ni) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m5) w5 ?_
  obtain ⟨m6, w6, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 64 (nw pb) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m6) w6 ?_
  obtain ⟨m7, w7, R7⟩ := R6.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 68 (nw cs.length) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m7) w7 (wp_pure ⟨by show SameF φ s3.ffi; rw [e2, f2]; exact f1, S.add pl (xs.map a.name) S.fe, updN Lp c pl, updN Rl c 0, a', pb + cs.length, k, n,
    ⟨by rw [← peelN_nodes (s := fs) (t := { fs with atoms := a }) rfl]; exact hq.pi.peel, hq.pi.stop, hq.pi.le⟩, ?_⟩)
  have hoff : ld32 C m7 (rowA j + 64) = some (nw pb) := (R7.rd (64, nw pb) (by simp)).1
  refine h.words hA hF (E := indE (xs.map a.name) xs.length tn k (sortOf fs n) np ni cs eta nz) hcn hnew hq (fun q q1 _ q3 => g0 q q1 (by omega)) (fun b b1 b2 b3 => (g32 b b1 b2).trans (hw.low b b1 b2 b3))
    (fun q q1 q2 => g0 q (by omega) (by omega)) R7 (by simp) rfl (by decide : 4 < 256) (by decide : 4 ≠ 0) (by decide : 4 ≠ 2) rfl rfl rfl rfl rfl rfl b2 ⟨fun _ => rfl, fun _ => b3⟩ ?_ hlen ht ?_ (Nat.le_add_right _ _) (Nat.le_of_lt hr) cxn3
    (Nat.le_refl _) h.rbl ((ld64_congr' ((g0 _ (by decide) (by decide)).trans (cg _ (.inr rfl)))).trans h.rln) (fun e => absurd (show (4 : Nat) = 6 from e) (by decide)) S.fe
  · refine ⟨fun e => absurd (show (4 : Nat) = 5 from e) (by decide), fun _ => ⟨b4, b5, (R7.rd (28, nw np) (by simp)).1, (R7.rd (32, nw ni) (by simp)).1, hni, pb, hoff, (R7.rd (68, nw cs.length) (by simp)).1, hr, fun t x hx => ?_⟩, fun e => absurd (show (4 : Nat) = 6 from e) (by decide)⟩
    have hx : cs[t]? = some x := hx
    have tl := (List.getElem?_eq_some_iff.1 hx).1
    have pa := plA (j := pb + t) (by omega)
    refine ⟨(ld32_congr (by omega) (R7.out _ (by have := align8_toNat (103079215104 + nw (pb + t) <<< (2 : Nat)); omega))).trans ((g32 _ (by omega) (by omega)).trans (hw.rd t (nw x) (by rw [List.getElem?_map, hx]; rfl))), (hcs t x hx).1⟩
  · refine ⟨fun _ off h1 h2 => ?_, fun e => absurd rfl e, fun e => absurd (show (4 : Nat) = 6 from e) (by decide)⟩
    have := nw_inj (a := off) (b := pb) (by omega) (by omega) (Option.some.inj (h1.symm.trans hoff))
    show off + cs.length ≤ _; omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.InsM.words
#print axioms ConPanqueque.Lift.Front.inst_type_wp
