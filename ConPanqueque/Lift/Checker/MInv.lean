import ConPanqueque.Lift.Checker.MStore
import ConPanqueque.Lift.Checker.LvlStart

/-!
# the tables of the head machine, and its invariant

**Tables that depend on the nodes and constants alone** (`MFix`): the operation of a constant (`MOT`), the rule of a recursor at a constructor (`MRC`), the arguments of an application as a
list (`MTI`, `MTP`).  They stay from one region to the next.  **Tables of the running epoch** (`MDyn`): the cell of a closed node (`MNB`), the memo (`MMT`), the results by value (`MVC`): a
slot counts if it carries the epoch.  **`MInv`** puts them together with the store of `MStore.lean`; the ghost `p` is what a caller has pinned: objects that must still be there.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF CtOK Atoms RuleEnt)
open NM (MRed Eqv clo slot)
open ConLeche

def MPc : W := 68719479296
def MEPc : W := 68719479304
def MDc : W := 68719479312
def MSHc : W := 68719479408
def MTNc : W := 68719479416

/-- The words of the machine: its area, its cells, and those of the operands of large numbers. -/
def AreaMa (q : W) : Prop := (265214230528 ≤ q.toNat ∧ q.toNat < 273804165120) ∨ (68719479296 ≤ q.toNat ∧ q.toNat < 68719479320) ∨
  (68719479400 ≤ q.toNat ∧ q.toNat < 68719479424)

def nbA (j : Nat) : W := BitVec.ofNat 64 (269509197824 + 8 * j)
def mtA (j : Nat) : W := BitVec.ofNat 64 (271656681472 + 8 * j)
def vcA (j : Nat) : W := BitVec.ofNat 64 (271925116928 + 8 * j)
def tiA (j : Nat) : W := BitVec.ofNat 64 (272193552384 + 4 * j)
def otA (j : Nat) : W := BitVec.ofNat 64 (272730423296 + j)
def mrA (j k : Nat) : W := BitVec.ofNat 64 (272730554368 + 32 * j + k)
def tpA (j : Nat) : W := BitVec.ofNat 64 (273267294208 + 4 * j)

/-- The binary operations, in the order of `G_P_OPS`. -/
def opNM : List Name := [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName, natLorName,
  natXorName, natShiftLeftName, natShiftRightName]

/-! ## What the nodes and constants say -/

/-- The application node `n` is `h` applied to `as`, the last argument first. -/
inductive Spn (nodes : Array NEnt) : Nat → Nat → List Nat → Prop
  | nil (n : Nat) : Spn nodes n n []
  | cons {n f a hh h : Nat} {e : NEnt} {as : List Nat} : nodes[n]? = some e → e.row = .app f a hh → Spn nodes f h as → Spn nodes n h (a :: as)

def RowIs (nodes : Array NEnt) (n : Nat) (r : NRec) : Prop := ∃ e, nodes[n]? = some e ∧ e.row = r

/-- The node has no variable that a closure keeps and no level parameter. -/
def ClosedN (s : State) (n : Nat) : Prop := (absN s.atoms s.nodes n).hasLevelParam = false ∧ ∀ k, NM.uses (absN s.atoms s.nodes n) k = false

/-- What a word of an argument list says of the argument `a`. -/
def ArgM (I : IdMap) (s : State) (w : W) (a : Nat) : Prop := ∃ e, s.nodes[a]? = some e ∧
  ((∃ i, e.row = .bvar i ∧ i < 2 ^ 30 ∧ w = nw i) ∨ ((∀ i, e.row ≠ .bvar i) ∧ ClosedN s a ∧ w = BitVec.ofNat 64 (2 ^ 30 + (I.N a).toNat / 16 % 2 ^ 27)) ∨
    ((∀ i, e.row ≠ .bvar i) ∧ (I.N a).toNat < 3 * 2 ^ 30 ∧ w = I.N a) ∨ (∃ c, e.row = .const c 0 ∧ c < 2 ^ 27 ∧ w = BitVec.ofNat 64 (3 * 2 ^ 30 + c)))

/-- The body of a rule only selects: a variable that is no field, applied to the `nf` fields and then to `nr` more arguments; `pos`: which argument of the recursor it is, from 1 on. -/
def BranchP (nodes : Array NEnt) (body rp nf pos nr : Nat) : Prop := ∃ hv v xs bs, Spn nodes body hv (xs ++ bs) ∧ xs.length = nr ∧ nr ≤ 60 ∧ bs.length = nf ∧
  (∀ (i : Nat) b, bs[i]? = some b → RowIs nodes b (.bvar i)) ∧ RowIs nodes hv (.bvar v) ∧ nf ≤ v ∧ v < rp + nf ∧ rp + nf < 2 ^ 16 ∧ pos = rp + nf - v

/-- The node `a` is `k` lambdas over `b`. -/
inductive LamN (nodes : Array NEnt) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : LamN nodes 0 a a
  | cons {k a t c b : Nat} : RowIs nodes a (.lam t c) → LamN nodes k c b → LamN nodes (k + 1) a b

/-- The application `n` of the recursor at `h` to `as`: a rule that selects a branch and gives it recursive calls finds a branch that takes them and does not use them. -/
def CaseP (s : State) (h : Nat) (as : List Nat) : Prop := ∃ c ls, RowIs s.nodes h (.const c ls) ∧ (s.ct c).kind = 6 ∧ (s.ct c).rp ≤ (s.ct c).mi ∧ (s.ct c).mi < as.length ∧
  (s.ct c).nlps = (s.atoms.lvls ls).length ∧ (∀ re ∈ (s.ct c).rules, re.body < s.nodes.size) ∧ ∀ re ∈ (s.ct c).rules, ∀ pos nr, BranchP s.nodes re.body (s.ct c).rp re.nfields pos nr → 0 < nr →
    ∃ a b, as[as.length - pos]? = some a ∧ LamN s.nodes (re.nfields + nr) a b ∧ ∀ i, i < nr → NM.uses (absN s.atoms s.nodes b) i = false

/-- The words of a rule that is entered directly: body, prefix, fields, the constructor's parameters, the recursor's level parameters, the branch. -/
def RuleP (s : State) (n cj body rp nf cnp nl : Nat) (br : W) : Prop :=
  (s.ct n).kind = 6 ∧ (s.ct n).isk = false ∧ (s.ct n).rp ≤ (s.ct n).mi ∧ (s.ct n).mi < (s.ct n).arity ∧ (s.ct cj).kind = 5 ∧ (s.ct (s.ct cj).induct).kind = 4 ∧ (s.ct (s.ct cj).induct).nz = true ∧
  rp = (s.ct n).rp ∧ cnp = (s.ct cj).cnp ∧ nl = (s.ct n).nlps ∧ ∃ re, (s.ct n).rules.find? (fun re => re.ctor == cj) = some re ∧ body = re.body ∧ nf = re.nfields ∧
    re.body < s.nodes.size ∧
    (re.fire = 0 → (s.ct cj).lps.length = (s.ct (s.ct cj).induct).nlps) ∧ (re.fire ≠ 0 → re.lvls < s.atoms.nls ∧ (s.atoms.lvls re.lvls).length = (s.ct (s.ct cj).induct).nlps) ∧
    (br = 0 ∨ ∃ pos nr, BranchP s.nodes re.body rp nf pos nr ∧ br = nw (pos + 65536 * nr))

/-- `t` has at least the nodes and constants of `s`, with their names, levels and denotations. -/
structure NExt (s t : State) : Prop where
  name : t.atoms.name = s.atoms.name
  nls : s.atoms.nls ≤ t.atoms.nls
  lvls : ∀ l, l < s.atoms.nls → t.atoms.lvls l = s.atoms.lvls l
  absN : ∀ n, n < s.nodes.size → NM.L2.absN t.atoms t.nodes n = NM.L2.absN s.atoms s.nodes n
  nodes : ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → t.nodes[n]? = some e
  ct : ∀ c, (s.ct c).kind ≠ 0 ∨ (s.ct c).tbl ≠ none → t.ct c = s.ct c

theorem Later.next {s t : State} (h : Later s t) (hwf : s.WF) : NExt s t :=
  ⟨h.atoms.name, h.atoms.nls, h.atoms.lvls, fun _ hn => h.absN hwf hn, h.nodes, h.ct⟩
theorem NExt.refl (s : State) : NExt s s := ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩
theorem NExt.size {s t : State} (h : NExt s t) : s.nodes.size ≤ t.nodes.size := by
  refine Nat.le_of_not_lt fun q => ?_
  exact absurd (Array.getElem?_eq_some_iff.mp (h.nodes _ _ (Array.getElem?_eq_getElem q))).1 (Nat.lt_irrefl _)

section
variable {s t : State}

theorem Spn.mono {n h : Nat} {as : List Nat} (q : Spn s.nodes n h as) (hl : NExt s t) : Spn t.nodes n h as := by
  induction q with
  | nil n => exact .nil n
  | cons h1 h2 _ ih => exact .cons (hl.nodes _ _ h1) h2 ih

theorem RowIs.mono {n : Nat} {r : NRec} (q : RowIs s.nodes n r) (hl : NExt s t) : RowIs t.nodes n r := by
  obtain ⟨e, h1, h2⟩ := q; exact ⟨e, hl.nodes _ _ h1, h2⟩
theorem RowIs.lt {n : Nat} {r : NRec} (q : RowIs s.nodes n r) : n < s.nodes.size := by
  obtain ⟨e, h1, -⟩ := q; exact (Array.getElem?_eq_some_iff.mp h1).1
theorem RowIs.det {nodes : Array NEnt} {n : Nat} {r r' : NRec} (q : RowIs nodes n r) (q' : RowIs nodes n r') : r = r' := by
  obtain ⟨e, h1, h2⟩ := q; obtain ⟨e', h1', h2'⟩ := q'
  rw [h1] at h1'; obtain rfl := Option.some.inj h1'; exact h2.symm.trans h2'

theorem LamN.mono {k a b : Nat} (q : LamN s.nodes k a b) (hl : NExt s t) : LamN t.nodes k a b := by
  induction q with
  | nil n => exact .nil n
  | cons h1 _ ih => exact .cons (h1.mono hl) ih

theorem ClosedN.mono {n : Nat} (q : ClosedN s n) (hn : n < s.nodes.size) (hl : NExt s t) (hwf : s.WF) : ClosedN t n := by
  unfold ClosedN; rw [hl.absN _ hn]; exact q

theorem ArgM.mono {I I' : IdMap} {w : W} {a : Nat} (q : ArgM I s w a) (hl : NExt s t) (hwf : s.WF) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) : ArgM I' t w a := by
  obtain ⟨e, h1, h2⟩ := q
  refine ⟨e, hl.nodes _ _ h1, ?_⟩
  rw [hN a (Array.getElem?_eq_some_iff.mp h1).1]
  rcases h2 with h2 | ⟨h2, h4, h5⟩ | h2 | h2
  · exact .inl h2
  · exact .inr (.inl ⟨h2, h4.mono (Array.getElem?_eq_some_iff.mp h1).1 hl hwf, h5⟩)
  · exact .inr (.inr (.inl h2))
  · exact .inr (.inr (.inr h2))

theorem Spn.det {nodes : Array NEnt} {n h h' : Nat} {as as' : List Nat} (q : Spn nodes n h as) (q' : Spn nodes n h' as') (hl : as.length = as'.length) : h = h' ∧ as = as' := by
  induction q generalizing as' with
  | nil n => cases q' with
    | nil => exact ⟨rfl, rfl⟩
    | cons => simp at hl
  | cons h1 h2 _ ih => cases q' with
    | nil => simp at hl
    | cons h1' h2' h3' =>
      rw [h1] at h1'; obtain rfl := Option.some.inj h1'
      rw [h2] at h2'; injection h2' with e1 e2 _; subst e1; subst e2
      obtain ⟨rfl, rfl⟩ := ih h3' (by simpa using hl); exact ⟨rfl, rfl⟩

/-- The spine of an application is unique down to a head that is no application. -/
theorem Spn.uniq {nodes : Array NEnt} {n h h' : Nat} {as as' : List Nat} (q : Spn nodes n h as) (q' : Spn nodes n h' as') (n1 : ∀ f a k, ¬ RowIs nodes h (.app f a k))
    (n2 : ∀ f a k, ¬ RowIs nodes h' (.app f a k)) : h = h' ∧ as = as' := by
  induction q generalizing as' with
  | nil n => cases q' with
    | nil => exact ⟨rfl, rfl⟩
    | cons a b _ => exact absurd ⟨_, a, b⟩ (n1 _ _ _)
  | cons h1 h2 _ ih => cases q' with
    | nil => exact absurd ⟨_, h1, h2⟩ (n2 _ _ _)
    | cons h1' h2' h3' =>
      rw [h1] at h1'; obtain rfl := Option.some.inj h1'
      rw [h2] at h2'; injection h2' with e1 e2 _; subst e1; subst e2
      obtain ⟨rfl, rfl⟩ := ih h3' n1; exact ⟨rfl, rfl⟩

theorem BranchP.det {nodes : Array NEnt} {body rp nf pos nr pos' nr' : Nat} (q : BranchP nodes body rp nf pos nr) (q' : BranchP nodes body rp nf pos' nr') :
    pos = pos' ∧ nr = nr' := by
  obtain ⟨hv, v, xs, bs, a1, a2, -, a4, -, a6, -, -, -, a7⟩ := q
  obtain ⟨hv', v', xs', bs', b1, b2, -, b4, -, b6, -, -, -, b7⟩ := q'
  obtain ⟨rfl, e⟩ := a1.uniq b1 (fun _ _ _ x => nomatch a6.det x) (fun _ _ _ x => nomatch b6.det x)
  have h1 := congrArg List.length e
  simp only [List.length_append] at h1
  have := a6.det b6; injection this with this
  exact ⟨by omega, by omega⟩

theorem BranchP.mono {body rp nf pos nr : Nat} (q : BranchP s.nodes body rp nf pos nr) (hl : NExt s t) : BranchP t.nodes body rp nf pos nr := by
  obtain ⟨hv, v, xs, bs, a1, a2, a3, a4, a5, a6, a7⟩ := q
  exact ⟨hv, v, xs, bs, a1.mono hl, a2, a3, a4, fun i b h => (a5 i b h).mono hl, a6.mono hl, a7⟩

/-- A stored branch is the one of the smaller store: a body that is there has its whole spine there. -/
theorem BranchP.back {body rp nf pos nr : Nat} (q : BranchP t.nodes body rp nf pos nr) (hl : NExt s t) (hwf : s.WF) (hb : body < s.nodes.size) :
    BranchP s.nodes body rp nf pos nr := by
  have row : ∀ {n r}, n < s.nodes.size → RowIs t.nodes n r → RowIs s.nodes n r := fun {n r} hn ⟨e, h1, h2⟩ => by
    have h := Array.getElem?_eq_getElem hn
    rw [hl.nodes _ _ h] at h1; obtain rfl := Option.some.inj h1; exact ⟨_, h, h2⟩
  have spn : ∀ {n h as}, Spn t.nodes n h as → n < s.nodes.size → Spn s.nodes n h as ∧ h < s.nodes.size ∧ ∀ a ∈ as, a < s.nodes.size := by
    intro n h as q
    induction q with
    | nil n => exact fun hn => ⟨.nil n, hn, fun _ x => nomatch x⟩
    | @cons n f a hh h e as h1 h2 _ ih =>
      intro hn
      obtain ⟨e', h1', h2'⟩ := row hn ⟨e, h1, h2⟩
      have k := hwf.nodes.kids n e' h1'
      rw [h2'] at k
      have k1 := k f (by simp [NRec.kids]); have k2 := k a (by simp [NRec.kids])
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      exact ⟨.cons h1' h2' i1, i2, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; · omega
                                                  · exact i3 x hx⟩
  obtain ⟨hv, v, xs, bs, a1, a2, a3, a4, a5, a6, a7⟩ := q
  obtain ⟨b1, b2, b3⟩ := spn a1 hb
  exact ⟨hv, v, xs, bs, b1, a2, a3, a4, fun i b h => row (b3 b (List.mem_append_right _ (List.mem_of_getElem? h))) (a5 i b h), row b2 a6, a7⟩

theorem LamN.lt {k a b : Nat} (q : LamN s.nodes k a b) (hwf : s.WF) (ha : a < s.nodes.size) : b < s.nodes.size := by
  induction q with
  | nil n => exact ha
  | cons h1 _ ih =>
    obtain ⟨e, h1, h2⟩ := h1
    have k := hwf.nodes.kids _ e h1
    rw [h2] at k
    have := k _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ih (by omega)

theorem CaseP.mono {h : Nat} {as : List Nat} (q : CaseP s h as) (hl : NExt s t) (hwf : s.WF)
    (has : ∀ a ∈ as, a < s.nodes.size) : CaseP t h as := by
  obtain ⟨c, ls, h1, h2, h0, h3, h4, hct, h5⟩ := q
  have ec : t.ct c = s.ct c := hl.ct c (.inl (by omega))
  have hls : ls < s.atoms.nls := by
    obtain ⟨e, a, b⟩ := h1
    have := hwf.nodes.atoms _ e a; rw [b] at this; exact this
  refine ⟨c, ls, h1.mono hl, by rw [ec]; exact h2, by rw [ec]; exact h0, by rw [ec]; exact h3, by rw [ec, hl.lvls _ hls]; exact h4, fun re hre => Nat.lt_of_lt_of_le (hct re (by rw [← ec]; exact hre)) hl.size, fun re hre pos nr hb h0 => ?_⟩
  rw [ec] at hre hb
  obtain ⟨a, b, i1, i2, i3⟩ := h5 re hre pos nr (hb.back hl hwf (hct re hre)) h0
  refine ⟨a, b, i1, i2.mono hl, fun i hi => ?_⟩
  rw [hl.absN _ (i2.lt hwf (has a (List.mem_of_getElem? i1)))]
  exact i3 i hi

theorem RuleP.body_lt {n cj body rp nf cnp nl : Nat} {br : W} (q : RuleP s n cj body rp nf cnp nl br) : body < s.nodes.size := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, re, -, rfl, -, h, -⟩ := q; exact h

theorem RuleP.mono {n cj body rp nf cnp nl : Nat} {br : W} (q : RuleP s n cj body rp nf cnp nl br) (hl : NExt s t) : RuleP t n cj body rp nf cnp nl br := by
  obtain ⟨h1, h2, h0, h3, h4, h5, h6, h7, h8, h9, re, i1, i2, i3, i4, i5, i6, i7⟩ := q
  have e1 : t.ct n = s.ct n := hl.ct n (.inl (by omega))
  have e2 : t.ct cj = s.ct cj := hl.ct cj (.inl (by omega))
  have e3 : t.ct (s.ct cj).induct = s.ct (s.ct cj).induct := hl.ct _ (.inl (by omega))
  unfold RuleP
  rw [e1, e2, e3]
  refine ⟨h1, h2, h0, h3, h4, h5, h6, h7, h8, h9, re, i1, i2, i3, Nat.lt_of_lt_of_le i4 hl.size, i5, fun h => ?_, i7.imp_right fun ⟨pos, nr, a, b⟩ => ⟨pos, nr, a.mono hl, b⟩⟩
  obtain ⟨a, b⟩ := i6 h
  exact ⟨Nat.lt_of_lt_of_le a hl.nls, by rw [hl.lvls _ a]; exact b⟩
end

/-! ## The tables -/

section
variable (C : Ctx) (m : W → W) (I : IdMap) (s : State)

/-- The list at word `i` is the argument list of the application node `n`; it ends before word `top`. -/
def ListP (n i top : Nat) : Prop := ∃ (h : Nat) (as : List Nat) (ws : List W) (cw : W), 2 ≤ i ∧ i + 2 + as.length ≤ top ∧ as.length < 2 ^ 12 ∧ Spn s.nodes n h as ∧ (∀ a ∈ as, a < s.nodes.size) ∧ h < s.nodes.size ∧
  ld32 C m (tpA i) = some (I.N h) ∧ ld32 C m (tpA (i + 1)) = some cw ∧ cw.toNat % 2 ^ 30 = as.length ∧
  ws.length = as.length ∧ (∀ (j : Nat) w, ws[j]? = some w → ld32 C m (tpA (i + 2 + j)) = some w) ∧ (∀ (j : Nat) w a, ws[j]? = some w → as[j]? = some a → ArgM I s w a) ∧
  (2 ^ 31 ≤ cw.toNat → CaseP s h as) ∧ (cw.toNat / 2 ^ 30 % 2 = 1 → ClosedN s n)

/-- The words of a list with the length word `c` that starts at word `i`. -/
def InL (i : Nat) (c : W) (t : Nat) : Prop := i ≤ t ∧ t < i + 2 + c.toNat % 2 ^ 30

/-- **The length word of a list is in no other list**: a mark there says something of one list only. -/
def SepL (C : Ctx) (m : W → W) : Prop := ∀ (j j' : Nat) (w w' c : W), j < 2 ^ 27 → j' < 2 ^ 27 → ld32 C m (tiA j) = some w → ld32 C m (tiA j') = some w' → 2 ≤ w.toNat → 2 ≤ w'.toNat →
  ld32 C m (tpA (w'.toNat + 1)) = some c → InL w'.toNat c (w.toNat + 1) → j = j'

/-- **The tables that depend on the nodes and constants alone.** -/
structure MFix : Prop where
  ot : ∀ c, c < 4096 → ∃ o, ld8 C m (otA c) = some o ∧ (o = 0 ∨ ∃ i N, o = nw (i + 1) ∧ opNM[i]? = some N ∧ s.atoms.name c = N)
  rc : ∀ j, j < 1024 → ∃ key, ld64 C m (mrA j 0) = some key ∧ (key = 0 ∨ ∃ n cj body rp nf cnp nl br, n < 2 ^ 27 ∧ cj < 2 ^ 27 ∧ key = BitVec.ofNat 64 (n * 2 ^ 32 + cj) ∧
    ld32 C m (mrA j 8) = some (I.N body) ∧ ld32 C m (mrA j 12) = some (nw rp) ∧ ld32 C m (mrA j 16) = some (nw nf) ∧ ld32 C m (mrA j 20) = some (nw cnp) ∧
    ld32 C m (mrA j 24) = some (nw nl) ∧ ld32 C m (mrA j 28) = some br ∧ rp + nf ≤ 2 ^ 16 ∧ cnp < 2 ^ 32 ∧ nl < 2 ^ 32 ∧ RuleP s n cj body rp nf cnp nl br)
  tl : ∃ top, ld64 C m MTNc = some (nw top) ∧ top ≤ 2 ^ 27 ∧ top ≠ 1 ∧
    ∀ j, j < 2 ^ 27 → ∃ w, ld32 C m (tiA j) = some w ∧ (w.toNat < 2 ∨ ∃ n, n < s.nodes.size ∧ I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j) ∧ ListP C m I s n w.toNat top)
  sp : SepL C m

/-- The upper half of the word `w` is the epoch `ep`. -/
def InEp (ep w : W) : Prop := w.toNat / 2 ^ 32 = ep.toNat / 2 ^ 32

variable (σ : MSt)

/-- **The tables of the running epoch.** -/
structure MDyn (ep : W) : Prop where
  nb : ∀ j, j < 2 ^ 28 → ∃ w, ld64 C m (nbA j) = some w ∧ (InEp ep w → ∃ n i z, n < s.nodes.size ∧ I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j) ∧ ClosedN s n ∧ i < 2 ^ 29 ∧
    w.toNat % 2 ^ 32 = 2 ^ 30 + i ∧ σ i = some ⟨.cell (clo (absN s.atoms s.nodes n) (s.atoms.inst 0) []), z⟩)
  mt : ∀ j, j < 2 ^ 18 → ∃ w, ld64 C m (mtA j) = some w ∧ (InEp ep w → ∃ i e, i < 2 ^ 29 ∧ w.toNat % 2 ^ 32 = 2 ^ 30 + i ∧ σ i = some e ∧
    ((∃ S tr, e.obj = .row S tr) ∨ ∃ V, e.obj = .crow V))
  vc : ∀ j, j < 2 ^ 18 → ∃ w r, ld64 C m (vcA (2 * j)) = some w ∧ ld64 C m (vcA (2 * j + 1)) = some r ∧ (InEp ep w → ∃ v R, VOK s v ∧ w.toNat % 2 ^ 32 = (I.V v).toNat ∧
    RefM σ I s r R ∧ Fact s (absV s v) R)

/-- No slot carries a later epoch than `ep`. -/
structure MOld (ep : W) : Prop where
  nb : ∀ j, j < 2 ^ 28 → ∃ w, ld64 C m (nbA j) = some w ∧ w.toNat / 2 ^ 32 ≤ ep.toNat / 2 ^ 32
  mt : ∀ j, j < 2 ^ 18 → ∃ w, ld64 C m (mtA j) = some w ∧ w.toNat / 2 ^ 32 ≤ ep.toNat / 2 ^ 32
  vc : ∀ j, j < 2 ^ 18 → ∃ w, ld64 C m (vcA (2 * j)) = some w ∧ w.toNat / 2 ^ 32 ≤ ep.toNat / 2 ^ 32

/-- **The objects**: apart from each other, between the start of the area and the next free index. -/
structure MObjs (mp : Nat) : Prop where
  ok : ∀ i e, σ i = some e → ObjOK C σ m I s i e
  rng : ∀ i e, σ i = some e → 229376 ≤ i ∧ 0 < e.sz ∧ i + e.sz ≤ mp
  sep : ∀ i j e e', σ i = some e → σ j = some e' → i < j → i + e.sz ≤ j
end

section
variable {C : Ctx} {m m' : W → W} {I I' : IdMap} {s t : State}

theorem ListP.mono {n i top top' : Nat} (q : ListP C m I s n i top) (hl : NExt s t) (hwf : s.WF) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (ht : top ≤ top')
    (hm : ∀ j, j < top → ld32 C m' (tpA j) = ld32 C m (tpA j)) (hn : n < s.nodes.size) : ListP C m' I' t n i top' := by
  obtain ⟨h, as, ws, cw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := q
  exact ⟨h, as, ws, cw, h1, by omega, h3, h4.mono hl, fun a ha => Nat.lt_of_lt_of_le (h5 a ha) hl.size, Nat.lt_of_lt_of_le h6 hl.size, by rw [hN h h6, hm _ (by omega)]; exact h7,
    by rw [hm _ (by omega)]; exact h8, h9, h10, fun j w hj => by rw [hm _ (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)]; exact h11 j w hj,
    fun j w a hj ha => (h12 j w a hj ha).mono hl hwf hN, fun h => (h13 h).mono hl hwf h5, fun h => (h14 h).mono hn hl hwf⟩

theorem SepL.mono (q : SepL C m) (hi : ∀ j, j < 2 ^ 27 → ld32 C m' (tiA j) = ld32 C m (tiA j)) (hp : ∀ j, j < 2 ^ 27 → ld32 C m' (tpA j) = ld32 C m (tpA j))
    (hl : ∀ j w, j < 2 ^ 27 → ld32 C m (tiA j) = some w → 2 ≤ w.toNat → w.toNat + 1 < 2 ^ 27) : SepL C m' := fun j j' w w' c h1 h2 h3 h4 h5 h6 h7 h8 => by
  rw [hi _ h1] at h3; rw [hi _ h2] at h4; rw [hp _ (hl _ _ h2 h4 h6)] at h7
  exact q j j' w w' c h1 h2 h3 h4 h5 h6 h7 h8

/-- A list ends in the pool. -/
theorem MFix.lt (q : MFix C m I s) {j : Nat} {w : W} (hj : j < 2 ^ 27) (h : ld32 C m (tiA j) = some w) (h2 : 2 ≤ w.toNat) : w.toNat + 1 < 2 ^ 27 := by
  obtain ⟨top, -, t2, -, t3⟩ := q.tl
  obtain ⟨w', a1, a2⟩ := t3 j hj
  rw [h] at a1; obtain rfl := Option.some.inj a1
  obtain ⟨n, -, -, _, as, _, _, -, l2, -⟩ := a2.resolve_left (by omega)
  omega

/-- **The lasting tables stay** when nodes and constants are added. -/
theorem MFix.mono (q : MFix C m I s) (hl : NExt s t) (hwf : s.WF) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n)
    (ho : ∀ c, c < 4096 → ld8 C m' (otA c) = ld8 C m (otA c)) (hk : ∀ j, j < 1024 → ld64 C m' (mrA j 0) = ld64 C m (mrA j 0))
    (hr : ∀ j k, j < 1024 → 8 ≤ k → k < 32 → k % 4 = 0 → ld32 C m' (mrA j k) = ld32 C m (mrA j k)) (ht : ld64 C m' MTNc = ld64 C m MTNc)
    (hi : ∀ j, j < 2 ^ 27 → ld32 C m' (tiA j) = ld32 C m (tiA j)) (hp : ∀ j, j < 2 ^ 27 → ld32 C m' (tpA j) = ld32 C m (tpA j)) : MFix C m' I' t where
  ot c hc := by rw [ho c hc, hl.name]; exact q.ot c hc
  rc j hj := by
    obtain ⟨key, h1, h2⟩ := q.rc j hj
    refine ⟨key, by rw [hk j hj]; exact h1, h2.imp_right ?_⟩
    rintro ⟨n, cj, body, rp, nf, cnp, nl, br, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
    exact ⟨n, cj, body, rp, nf, cnp, nl, br, a1, a2, a3, by rw [hr j 8 hj (by omega) (by omega) (by omega), hN body a13.body_lt]; exact a4,
      by rw [hr j 12 hj (by omega) (by omega) (by omega)]; exact a5, by rw [hr j 16 hj (by omega) (by omega) (by omega)]; exact a6,
      by rw [hr j 20 hj (by omega) (by omega) (by omega)]; exact a7, by rw [hr j 24 hj (by omega) (by omega) (by omega)]; exact a8,
      by rw [hr j 28 hj (by omega) (by omega) (by omega)]; exact a9, a10, a11, a12, a13.mono hl⟩
  tl := by
    obtain ⟨top, h1, h2, h0, h3⟩ := q.tl
    refine ⟨top, by rw [ht]; exact h1, h2, h0, fun j hj => ?_⟩
    obtain ⟨w, a1, a2⟩ := h3 j hj
    refine ⟨w, by rw [hi j hj]; exact a1, a2.imp_right ?_⟩
    rintro ⟨n, b1, b2, b3⟩
    exact ⟨n, Nat.lt_of_lt_of_le b1 hl.size, by rw [hN n b1]; exact b2, b3.mono hl hwf hN (Nat.le_refl _) (fun j hj => hp j (by omega)) b1⟩
  sp := q.sp.mono hi hp fun _ _ h1 h2 h3 => q.lt h1 h2 h3

theorem MOld.congr {ep : W} (q : MOld C m ep) (h1 : ∀ j, j < 2 ^ 28 → ld64 C m' (nbA j) = ld64 C m (nbA j)) (h2 : ∀ j, j < 2 ^ 18 → ld64 C m' (mtA j) = ld64 C m (mtA j))
    (h3 : ∀ j, j < 2 ^ 19 → ld64 C m' (vcA j) = ld64 C m (vcA j)) : MOld C m' ep where
  nb j hj := by rw [h1 j hj]; exact q.nb j hj
  mt j hj := by rw [h2 j hj]; exact q.mt j hj
  vc j hj := by rw [h3 _ (by omega)]; exact q.vc j hj

/-- An epoch that no slot has seen: the tables are empty. -/
theorem MOld.dyn {σ : MSt} {ep ep' : W} (q : MOld C m ep) (h : ep.toNat / 2 ^ 32 < ep'.toNat / 2 ^ 32) (hr : ∀ j, j < 2 ^ 19 → ∃ r, ld64 C m (vcA j) = some r) : MDyn C m I s σ ep' where
  nb j hj := by obtain ⟨w, a, b⟩ := q.nb j hj; exact ⟨w, a, fun e => by unfold InEp at e; omega⟩
  mt j hj := by obtain ⟨w, a, b⟩ := q.mt j hj; exact ⟨w, a, fun e => by unfold InEp at e; omega⟩
  vc j hj := by
    obtain ⟨w, a, b⟩ := q.vc j hj
    obtain ⟨r, hr⟩ := hr (2 * j + 1) (by omega)
    exact ⟨w, r, a, hr, fun e => by unfold InEp at e; omega⟩

/-- **The tables of the epoch stay** when the stores grow. -/
theorem MDyn.mono {σ σ' : MSt} {ep : W} (q : MDyn C m I s σ ep) (hs : σ.Le σ') (hV : ∀ v, v < s.vals.size → I'.V v = I.V v) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hl : Later s t) (hwf : s.WF)
    (h1 : ∀ j, j < 2 ^ 28 → ld64 C m' (nbA j) = ld64 C m (nbA j)) (h2 : ∀ j, j < 2 ^ 18 → ld64 C m' (mtA j) = ld64 C m (mtA j))
    (h3 : ∀ j, j < 2 ^ 19 → ld64 C m' (vcA j) = ld64 C m (vcA j)) : MDyn C m' I' t σ' ep where
  nb j hj := by
    obtain ⟨w, a, b⟩ := q.nb j hj
    refine ⟨w, by rw [h1 j hj]; exact a, fun e => ?_⟩
    obtain ⟨n, i, z, c1, c2, c3, c4, c5, c6⟩ := b e
    exact ⟨n, i, z, Nat.lt_of_lt_of_le c1 (hl.next hwf).size, by rw [hN n c1]; exact c2, c3.mono c1 (hl.next hwf) hwf, c4, c5, by rw [hl.absN hwf c1, hl.atoms.inst 0 hwf.atoms.nin]; exact hs _ _ c6⟩
  mt j hj := by
    obtain ⟨w, a, b⟩ := q.mt j hj
    refine ⟨w, by rw [h2 j hj]; exact a, fun e => ?_⟩
    obtain ⟨i, e, c1, c2, c3, c4⟩ := b e
    exact ⟨i, e, c1, c2, hs _ _ c3, c4⟩
  vc j hj := by
    obtain ⟨w, r, a, a', b⟩ := q.vc j hj
    refine ⟨w, r, by rw [h3 _ (by omega)]; exact a, by rw [h3 _ (by omega)]; exact a', fun e => ?_⟩
    obtain ⟨v, R, c1, c2, c3, c4⟩ := b e
    exact ⟨v, R, hl.vok c1, by rw [hV v c1.2]; exact c2, c3.mono hs hV hl hwf, by rw [hl.absV hwf c1.2]; exact c4.later hl hwf⟩

/-- **The objects stay** when the engine's stores grow. -/
theorem MObjs.mono {σ : MSt} {mp : Nat} (q : MObjs C m I s σ mp) (hV : ∀ v, v < s.vals.size → I'.V v = I.V v) (hF : ∀ f, f < s.frames.size → I'.F f = I.F f) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hl : Later s t) (hwf : s.WF)
    (hm : ∀ i k, 8 * i + 4 * k < 8 * mp → ld32 C m' (MA i k) = ld32 C m (MA i k)) : MObjs C m' I' t σ mp where
  ok i e h := (q.ok i e h).mono (.refl _) hV hF hN hl hwf fun k hk => hm i k (by have := (q.rng i e h).2.2; omega)
  rng := q.rng
  sep := q.sep
end

/-! ## Where the words are -/

theorem ofA {a : Nat} (h : a < 2 ^ 63) : (BitVec.ofNat 64 a : W).toNat = a := by rw [BitVec.toNat_ofNat]; omega

section
variable {C : Ctx} {m m' : W → W} (h : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q)
include h

theorem ma64 {a : Nat} (h1 : 265214230528 ≤ a) (h2 : a < 273804165120) : ld64 C m' (BitVec.ofNat 64 a) = ld64 C m (BitVec.ofNat 64 a) := by
  unfold ld64; rw [h _ (by rw [ofA (by omega)]; exact h1) (by rw [ofA (by omega)]; exact h2)]
theorem ma32 {a : Nat} (h1 : 265214230528 ≤ a) (h2 : a < 273804165120) (h3 : a % 4 = 0) : ld32 C m' (BitVec.ofNat 64 a) = ld32 C m (BitVec.ofNat 64 a) := by
  have e := ofA (a := a) (by omega)
  exact Memo.ld32_congr (by rw [e]; exact h3) (h _ (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega) (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega))
theorem ma8 {a : Nat} (h1 : 265214230528 ≤ a) (h2 : a < 273804165120) : ld8 C m' (BitVec.ofNat 64 a) = ld8 C m (BitVec.ofNat 64 a) := by
  have e := ofA (a := a) (by omega)
  exact ld8_congr (h _ (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega) (by have := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at this; omega))
end

theorem ld64_new {C : Ctx} {m m' : W → W} {a v w : W} (h : ld64 C m a = some v) (h' : m' a = w) : ld64 C m' a = some w := by
  unfold ld64 at h ⊢
  by_cases c : C.dom a = true
  · rw [ite_eq_left c, h']
  · rw [ite_eq_right c] at h; exact absurd h (by simp)

/-- **The machine's memory.** -/
structure MInv (C : Ctx) (p : MStore) (m : W → W) (I : IdMap) (s : State) : Prop where
  fix : MFix C m I s
  rd : ∃ (σ : MSt) (mp ep sh md : W), p.at_.Le σ ∧ ld64 C m MPc = some mp ∧ ld64 C m MEPc = some ep ∧ ld64 C m MSHc = some sh ∧ ld64 C m MDc = some md ∧
    (md = if p.md then 1 else 0) ∧ (p.md = false → ∀ i, p.at_ i = none) ∧ ep.toNat % 2 ^ 32 = 0 ∧ ep.toNat < 2 ^ 63 ∧ (ep ≠ 0 → sh = 46 ∨ sh = 52) ∧ MOld C m ep ∧
    (p.md = true → ep ≠ 0 ∧ mp.toNat ≤ 520093760) ∧ (mp.toNat ≤ 520093760 ∨ mp = 1073741824) ∧
    (ep ≠ 0 → mp.toNat ≤ 520093760 → 229376 ≤ mp.toNat ∧ MObjs C m I s σ mp.toNat ∧ MDyn C m I s σ ep)

section
variable {C : Ctx} {m m' : W → W} {I I' : IdMap} {s t : State} {p : MStore}

theorem MFix.keep' (q : MFix C m I s) (hl : NExt s t) (hwf : s.WF) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hm : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q)
    (ht : m' MTNc = m MTNc) : MFix C m' I' t :=
  q.mono hl hwf hN (fun c hc => ma8 hm (by omega) (by omega)) (fun j hj => ma64 hm (by omega) (by omega)) (fun j k hj h1 h2 h3 => ma32 hm (by omega) (by omega) (by omega))
    (by unfold ld64; rw [ht]) (fun j hj => ma32 hm (by omega) (by omega) (by omega)) fun j hj => ma32 hm (by omega) (by omega) (by omega)

theorem MFix.keep (q : MFix C m I s) (hl : NExt s t) (hwf : s.WF) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hm : ∀ q, AreaMa q → m' q = m q) : MFix C m' I' t :=
  q.keep' hl hwf hN (fun q h1 h2 => hm q (.inl ⟨h1, h2⟩)) (hm _ (.inr (.inr (by decide))))

/-- **The machine's memory is not touched by the rest of the engine, and its facts stay.** -/
theorem MInv.keepN (q : MInv C p m I s) (hV : ∀ v, v < s.vals.size → I'.V v = I.V v) (hF : ∀ f, f < s.frames.size → I'.F f = I.F f) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hl : Later s t) (hwf : s.WF) (hm : ∀ q, AreaMa q → m' q = m q) : MInv C p m' I' t where
  fix := q.fix.keep (hl.next hwf) hwf hN hm
  rd := by
    obtain ⟨σ, mp, ep, sh, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := q.rd
    have g : ∀ c, AreaMa c → ld64 C m' c = ld64 C m c := fun c hc => by unfold ld64; rw [hm _ hc]
    have hm : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q h1 h2 => hm q (.inl ⟨h1, h2⟩)
    refine ⟨σ, mp, ep, sh, md, a1, by rw [g _ (.inr (.inl (by decide)))]; exact a2, by rw [g _ (.inr (.inl (by decide)))]; exact a3, by rw [g _ (.inr (.inr (by decide)))]; exact a4,
      by rw [g _ (.inr (.inl (by decide)))]; exact a5, a6, a7, a8, a9, a10, ?_, a12, a13, fun h1 h2 => ?_⟩
    · exact a11.congr (fun j hj => ma64 hm (by omega) (by omega)) (fun j hj => ma64 hm (by omega) (by omega)) fun j hj => ma64 hm (by omega) (by omega)
    · obtain ⟨b1, b2, b3⟩ := a14 h1 h2
      exact ⟨b1, b2.mono hV hF hN hl hwf fun i k hk => ma32 hm (by omega) (by omega) (by omega),
        b3.mono (.refl _) hV hN hl hwf (fun j hj => ma64 hm (by omega) (by omega)) (fun j hj => ma64 hm (by omega) (by omega)) fun j hj => ma64 hm (by omega) (by omega)⟩

theorem MInv.keep (q : MInv C p m I s) (hx : IdExt I I' s) (hl : Later s t) (hwf : s.WF) (hm : ∀ q, AreaMa q → m' q = m q) : MInv C p m' I' t :=
  q.keepN hx.V hx.F (fun n _ => congrFun hx.N n) hl hwf hm

/-- Nothing pinned, and the machine is not running. -/
def noMS : MStore := ⟨fun _ => none, false⟩

/-- **After a reset**: the area counts as full, so that no object and no table of the epoch counts; the lasting tables stay. -/
theorem MInv.reset (q : MInv C p m I s) (hl : NExt s t) (hwf : s.WF) (hN : ∀ n, n < s.nodes.size → I'.N n = I.N n) (hm : ∀ q, AreaMa q → q ≠ MPc → q ≠ MDc → m' q = m q) (h1 : m' MPc = 1073741824) (h2 : m' MDc = 0) :
    MInv C noMS m' I' t := by
  have hr : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q h1 h2 =>
    hm q (.inl ⟨h1, h2⟩) (fun e => by rw [e] at h1; exact absurd h1 (by decide)) fun e => by rw [e] at h1; exact absurd h1 (by decide)
  obtain ⟨σ, mp, ep, sh, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := q.rd
  refine ⟨q.fix.keep' hl hwf hN hr (hm _ (.inr (.inr (by decide))) (by decide) (by decide)), fun _ => none, 1073741824, ep, sh, 0, fun _ _ h => (by cases h), ?_, ?_, ?_, ?_, rfl, fun _ _ => rfl, a8, a9, a10,
    ?_, fun h => (by cases h), .inr rfl, fun _ h => absurd h (by decide)⟩
  · exact ld64_new a2 h1
  · unfold ld64 at a3 ⊢; rw [hm _ (.inr (.inl (by decide))) (by decide) (by decide)]; exact a3
  · unfold ld64 at a4 ⊢; rw [hm _ (.inr (.inr (by decide))) (by decide) (by decide)]; exact a4
  · exact ld64_new a5 h2
  · exact a11.congr (fun j hj => ma64 hr (by omega) (by omega)) (fun j hj => ma64 hr (by omega) (by omega)) fun j hj => ma64 hr (by omega) (by omega)

/-- **Nothing is pinned any more**: only the word that says so changes. -/
theorem MInv.unpin (q : MInv C p m I s) (hwf : s.WF) (hm : ∀ q, AreaMa q → q ≠ MDc → m' q = m q) (h2 : m' MDc = 0) : MInv C noMS m' I s := by
  have hr : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q h1 h2 =>
    hm q (.inl ⟨h1, h2⟩) fun e => by rw [e] at h1; exact absurd h1 (by decide)
  obtain ⟨σ, mp, ep, sh, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := q.rd
  refine ⟨q.fix.keep' (.refl s) hwf (fun _ _ => rfl) hr (hm _ (.inr (.inr (by decide))) (by decide)), σ, mp, ep, sh, 0, fun _ _ h => (by cases h), ?_, ?_, ?_, ?_, rfl, fun _ _ => rfl, a8, a9, a10,
    ?_, fun h => (by cases h), a13, fun h1 h2 => ?_⟩
  · unfold ld64 at a2 ⊢; rw [hm _ (.inr (.inl (by decide))) (by decide)]; exact a2
  · unfold ld64 at a3 ⊢; rw [hm _ (.inr (.inl (by decide))) (by decide)]; exact a3
  · unfold ld64 at a4 ⊢; rw [hm _ (.inr (.inr (by decide))) (by decide)]; exact a4
  · exact ld64_new a5 h2
  · exact a11.congr (fun j hj => ma64 hr (by omega) (by omega)) (fun j hj => ma64 hr (by omega) (by omega)) fun j hj => ma64 hr (by omega) (by omega)
  · obtain ⟨b1, b2, b3⟩ := a14 h1 h2
    exact ⟨b1, b2.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl _) hwf fun i k hk => ma32 hr (by omega) (by omega) (by omega),
      b3.mono (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl _) hwf (fun j hj => ma64 hr (by omega) (by omega)) (fun j hj => ma64 hr (by omega) (by omega)) fun j hj => ma64 hr (by omega) (by omega)⟩

/-- **At the very start**: the memory is zero but for the word that says that the area is full. -/
theorem MInv.zero (hd : ∀ q : W, q.toNat % 8 = 0 → AreaMa q → C.dom q = true) (hm : ∀ q : W, q.toNat % 8 = 0 → AreaMa q → q ≠ MPc → m q = 0) (h1 : m MPc = 1073741824) : MInv C noMS m I s := by
  have hz : ∀ q : W, q.toNat % 8 = 0 → 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m q = 0 := fun q h0 h1 h2 =>
    hm q h0 (.inl ⟨h1, h2⟩) fun e => by rw [e] at h1; exact absurd h1 (by decide)
  have z64 : ∀ a, a % 8 = 0 → 265214230528 ≤ a → a < 273804165120 → ld64 C m (BitVec.ofNat 64 a) = some 0 := fun a h0 h1 h2 => by
    have e := ofA (a := a) (by omega)
    unfold ld64; rw [ite_eq_left (hd _ (by rw [e]; exact h0) (.inl (by rw [e]; exact ⟨h1, h2⟩))), hz _ (by rw [e]; exact h0) (by rw [e]; exact h1) (by rw [e]; exact h2)]
  have c64 : ∀ c, c.toNat % 8 = 0 → AreaMa c → c ≠ MPc → ld64 C m c = some 0 := fun c h0 h1 h2 => by
    unfold ld64; rw [ite_eq_left (hd _ h0 h1), hm c h0 h1 h2]
  have al : ∀ a, 265214230528 ≤ a → a < 273804165120 → C.dom (align8 (BitVec.ofNat 64 a)) = true ∧ m (align8 (BitVec.ofNat 64 a)) = 0 := fun a h1 h2 => by
    have e := ofA (a := a) (by omega)
    have g := Memo.align8_toNat (BitVec.ofNat 64 a); rw [e] at g
    exact ⟨hd _ (by omega) (.inl (by omega)), hz _ (by omega) (by omega) (by omega)⟩
  have z32 : ∀ a, a % 4 = 0 → 265214230528 ≤ a → a < 273804165120 → ld32 C m (BitVec.ofNat 64 a) = some 0 := fun a h0 h1 h2 =>
    Lvl.ld32_zero (by rw [ofA (by omega)]; exact h0) (al a h1 h2).1 (al a h1 h2).2
  have z8 : ∀ a, 265214230528 ≤ a → a < 273804165120 → ld8 C m (BitVec.ofNat 64 a) = some 0 := fun a h1 h2 => by
    have h := ld8_eq C m (BitVec.ofNat 64 a)
    rw [ite_eq_left (al a h1 h2).1, (al a h1 h2).2] at h
    rw [h]; simp
  have e0 : (0 : W).toNat = 0 := rfl
  refine ⟨⟨fun c hc => ⟨0, z8 _ (by omega) (by omega), .inl rfl⟩, fun j hj => ⟨0, z64 _ (by omega) (by omega) (by omega), .inl rfl⟩,
    ⟨0, c64 _ (by decide) (.inr (.inr (by decide))) (by decide), by decide, by decide, fun j hj => ⟨0, z32 _ (by omega) (by omega) (by omega), .inl (by decide)⟩⟩,
    fun j j' w w' c h1 _ h3 _ h5 _ _ _ => absurd h5 (by
      rw [show ld32 C m (tiA j) = some 0 from z32 _ (by omega) (by omega) (by omega)] at h3; obtain rfl := Option.some.inj h3; decide)⟩,
    fun _ => none, 1073741824, 0, 0, 0, fun _ _ h => (by cases h), ?_, c64 _ (by decide) (.inr (.inl (by decide))) (by decide), c64 _ (by decide) (.inr (.inr (by decide))) (by decide),
    c64 _ (by decide) (.inr (.inl (by decide))) (by decide), rfl, fun _ _ => rfl, by decide, by decide, fun h => absurd rfl h,
    ⟨fun j hj => ⟨0, z64 _ (by omega) (by omega) (by omega), Nat.le_refl _⟩, fun j hj => ⟨0, z64 _ (by omega) (by omega) (by omega), Nat.le_refl _⟩,
      fun j hj => ⟨0, z64 _ (by omega) (by omega) (by omega), Nat.le_refl _⟩⟩, fun h => (by cases h), .inr rfl, fun h => absurd rfl h⟩
  unfold ld64; rw [ite_eq_left (hd _ (by decide) (.inr (.inl (by decide)))), h1]
end

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.MInv.keep
#print axioms ConPanqueque.Lift.Stores.MOld.dyn
#print axioms ConPanqueque.Lift.Stores.MInv.reset
#print axioms ConPanqueque.Lift.Stores.MInv.unpin
#print axioms ConPanqueque.Lift.Stores.MInv.zero
