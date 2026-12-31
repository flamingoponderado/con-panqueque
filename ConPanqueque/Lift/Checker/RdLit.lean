import ConPanqueque.Lift.Checker.RdName
import ConPanqueque.Lift.Checker.StrNew
import ConPanqueque.Lift.Checker.LnNat
import ConPanqueque.Lift.Checker.LnSv
import ConPanqueque.Lift.Checker.LnBytes

/-!
# the lines of the literals in the loop

**`RdI.move`**: a step inside a line.  **`RdI.nat`**, **`RdI.str`**, **`RdI.bytes`**.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConPanqueque.Lift.Big (InOwn SOwn NPost BigOwn bigOwn_range) 
open ConPanqueque.Lift.Blob (BlOwn BlPost BlobC blob_mk_wp ownL)
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty ty' : Gh} {b b' : W} {s s' : St σ} {I I' : IdMap} {fs fs' g : State} {l : List (Nat × Nat)} {c c' : Lsp}

/-- The number's word is a literal. -/
theorem FInv.num (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) :
    ∃ N off L keep, Big.BigC C s.mem N off L keep ∧ ∀ n w s', NPost C N off L keep n s w s' → ∃ k x a' ty', NumW w k x ∧ a'.litR k x ∧ a'.lit k x = .natVal n ∧ fs.atoms.Ext a' ∧
      (∀ q, ¬ InOwn q → ¬ SOwn q → s'.mem q = s.mem q) ∧ FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b s' I { fs with atoms := a' } g l c := by
  obtain ⟨N, off, L, keep, h1, -, h2⟩ := Lit.EPre.num (envN_of hA) h.pre
  refine ⟨N, off, L, keep, h1, fun n w s' hw => ?_⟩
  obtain ⟨k, x, a', ty', e1, e2, e3⟩ := h2 n w s' hw
  obtain ⟨x1, x2, x3, x4⟩ := litOps_ok.mkNat _ _ _ _ _ e1
  exact ⟨k, x, a', ty', e2, x2, x3, x1, hw.2.1, h.atoms (fs' := { fs with atoms := a' }) e3.sf (fun q hq => hw.2.1 q
    (fun d => AreaG.nat hq (.inr (.inl (d.imp id .inr)))) fun d => AreaG.nat hq (.inr (.inr (.inl d)))) x1 (x4 h.inj) rfl rfl rfl rfl rfl rfl rfl e3.pre⟩

/-- **A new blob** between two lines. -/
theorem FInv.blob (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {f : Bool} {k : Nat} {v : Literal} {p : W} {ls : List Nat} (hk : k = 4 ∨ k = 5)
    (hst : ∀ {N keep nb e : Nat} {off : Nat → Nat} {L : Nat → List Nat} {P : Nat → Nat} {F : Nat → Bool} {Bl : Nat → List Nat}, LitA fs.atoms N L nb F Bl → Big.BigC C s.mem N off L keep → BlobC C s.mem nb P F Bl e → ∀ {w : W} {s' : St σ}, BlPost C nb P F Bl e f ls s w s' →
      ∃ x a' nb' P' F' B' e', putLit fs.atoms k (blobU fs.atoms) v = .ok ((k, x), a') ∧ w = nw x ∧ x < 2 ^ 32 ∧ a'.litR k x ∧ LitA a' N L nb' F' B' ∧ BlobC C s'.mem nb' P' F' B' e' ∧ (a' = fs.atoms ∨ ∃ v, a' = pushLit fs.atoms k x v))
    (hp : ArgsAt C s.mem p (ls.map nw)) (hlen : ls.length < 2 ^ 32) (h32 : ∀ x ∈ ls, x < 2 ^ 32) (hap : 132070244352 ≤ p.toNat ∧ p.toNat + 4 * ls.length ≤ 172335562752) :
    wp (Nm.l_blob_mk C (bitN f) p (nw ls.length)) (fun w s' => ∃ x a' ty', w = nw x ∧ x < 2 ^ 32 ∧ a'.litR k x ∧ a'.lit k x = v ∧ fs.atoms.Ext a' ∧ (∀ q, ¬ BlOwn q → s'.mem q = s.mem q) ∧
      FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b s' I { fs with atoms := a' } g l c) X s := by
  have hD := hA.domL
  have hr := h.pre.rep
  obtain ⟨N, off, L, nb, P, F, Bl, e, h1, h2, h3⟩ := hr.2.2
  refine (blob_mk_wp hD.reg hA.domBl hX h2 h.drop hp hlen h32 hap).imp ?_ fun _ _ _ x => x
  intro w s' hw
  obtain ⟨x, a', nb', P', F', B', e', g1, g2, g3, g4, g5, g6, g7⟩ := hst h3 h1 h2 hw
  obtain ⟨w1, w2, -⟩ := hw
  obtain ⟨hx, -, hv, hin⟩ := putLit_ok (fun _ h => by rcases hk with rfl | rfl; exact .inl h; exact .inr h) g1
  have nb2 : ∀ q : W, BlOwn q → LtA q := fun q c => .inr (.inr (.inl c))
  have o1 : ∀ q, LvA q → s'.mem q = s.mem q := fun q c => w2 q fun d => LvA.nlt c (nb2 q d)
  have o3 : ∀ q, BigOwn q → s'.mem q = s.mem q := fun q c => w2 q fun d => by
    have := bigOwn_range c
    rcases d with d | d | d | d
    · omega
    · omega
    · have := ownL d; omega
    · omega
  have hR' : Reps C s'.mem a' := by
    rcases g7 with rfl | ⟨v, rfl⟩
    · exact hr.1.frame hD o1
    · exact Reps.push (hr.1.frame hD o1) _ _ _
  obtain ⟨ty', q⟩ := h.pre.atoms' (envN_of hA) w1 hx (a' := a') (hr.next hR' hx (fun q c => o1 q (.inr (.inl c.ls))) ⟨N, off, L, nb', P', F', B', e', h1.frame hD.reg o3, g6, g5⟩)
    fun q c => w2 q fun d => c (.inr (nb2 q d))
  exact ⟨x, a', ty', g2, g3, g4, hv, hx, w2, h.atoms (fs' := { fs with atoms := a' }) q.sf (fun q hq => w2 q fun d => AreaG.nat hq (.inr (nb2 q d))) hx (hin h.inj) rfl rfl rfl rfl rfl rfl rfl q.pre⟩

/-- The names' invariant does not see the scratch arrays. -/
theorem FInv.scratch (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi)
    (hs : ∀ q : W, q ≠ 68719483392 → ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) → ¬ (136368357376 ≤ q.toNat ∧ q.toNat < 136372551680) → s'.mem q = s.mem q) :
    FInv hctx hA hX slot cmp B nnm env { S with fe := s'.mem } Lp Rl nn ty b s' I fs g l c := by
  have e0 : (68719483392 : W).toNat = 68719483392 := rfl
  refine h.names hφ (fun q hq => hs q (fun e => hq (by subst e; unfold NmV; decide)) (fun c => hq (by unfold NmV; omega)) fun c => hq (by unfold NmV; omega)) ⟨h.nam.inj, h.nam.bd, fun i hi => ?_⟩
  have w := watch_nat (c := i) (by have := h.nam.bd; omega)
  obtain ⟨w1, a1, a2⟩ := h.nam.watch i hi
  refine ⟨w1, ?_, a2⟩
  rw [← a1]
  exact ld64_congr' (hs _ (ne_of_toNat (by rw [w, e0]; have := h.nam.bd; omega)) (by rw [w]; have := h.nam.bd; omega) (by rw [w]; have := h.nam.bd; omega))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 s' : St σ}
  {slot slot' : Nat → Nat → Nat} {B B' : Nat} {P P' : SPar} {nn nn' : Nat} {ty ty' : Gh} {I I' : IdMap} {fs fs' : State} {NE NL n : Nat} {Q : W → St σ → Prop}

/-- The words of the loop. -/
def RdA (q : W) : Prop := RdO q ∨ (108447924224 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ q.toNat = 68719483136 ∨ q.toNat = 68719483152

/-- A step inside a line; the levels' table on its own. -/
theorem RdI.move' (h : RdI R S l st p s slot B P nn ty I fs NE NL) (o : ∀ q, RdO q → s'.mem q = s.mem q) (ox : ∀ q : W, (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q = 68719483136 → s'.mem q = s.mem q)
    (hv : LvRd C s'.mem fs'.atoms NL st.levels) (hi : FInv R.hctx R.hA R.hX slot' R.cmp B' S.nn R.env P' R.Lp R.Rl nn' ty' R.b s' I' fs' R.g R.lz R.c)
    (hn : fs.atoms.Ext fs'.atoms) (hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs'.atoms B' w e) (hl' : P'.nm = P.nm := by rfl) : RdI R S l st p s' slot' B' P' nn' ty' I' fs' NE NL := by
  have hT : TxtA s'.mem p l := h.txt.congr fun q hq => o q (by
    unfold RdO
    rcases hq with hq | rfl | rfl
    · omega
    · rw [show (68719483480 : W).toNat = 68719483480 from rfl]; omega
    · rw [show (68719483616 : W).toNat = 68719483616 from rfl]; omega)
  refine ⟨hi, hn.name.trans h.name, h.nms.congr R.hA rfl fun q hq => o q ?_, h.ex.congr hd ox, hv, clsT_congr h.cls fun q q1 q2 => o q (by unfold RdO; omega), hT,
    R.hZ hn (.refl _) hd rfl (fun q hq => o q (by unfold ZW SvW at hq; unfold RdO; omega)) h.z, fun q hq => (o q (by unfold KpW at hq; unfold RdO; omega)).trans (h.kw q hq), hl'.trans h.nl, hi_congr h.hi fun q q1 q2 => o q (by unfold RdO; omega), h.le, by rw [o _ (by unfold RdO; decide)]; exact h.rl, fun q q1 q2 => (o q (by have := h.rl; have := h.txt.rel.2; have := h.txt.hi; unfold RdO; omega)).trans (h.kt q q1 q2), h.gd⟩
  unfold RdO
  rcases hq with ⟨x, x1, x2⟩ | rfl
  · rcases x with x | x | x | x | x
    · rcases x with x | x | x | x
      · omega
      · omega
      · have := ownN x; omega
      · omega
    · omega
    · omega
    · exact absurd (BitVec.eq_of_toNat_eq x) x1
    · exact absurd x x2
  · rw [show (68719483488 : W).toNat = 68719483488 from rfl]; omega

/-- **A step inside a line**, that the reader does not see. -/
theorem RdI.move (h : RdI R S l st p s slot B P nn ty I fs NE NL) (o : ∀ q, RdA q → s'.mem q = s.mem q) (hi : FInv R.hctx R.hA R.hX slot' R.cmp B' S.nn R.env P' R.Lp R.Rl nn' ty' R.b s' I' fs' R.g R.lz R.c)
    (hn : fs.atoms.Ext fs'.atoms) (hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs'.atoms B' w e) (hl' : P'.nm = P.nm := by rfl) : RdI R S l st p s' slot' B' P' nn' ty' I' fs' NE NL := by
  refine h.move' (fun q hq => o q (.inl hq)) (fun q hq => o q ?_) (h.lv.congr hn fun q hq => o q ?_) hi hn hd hl'
  · rcases hq with hq | rfl
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl rfl))
  · rcases hq with hq | rfl
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inr rfl))

/-- The scratch arrays are not the loop's. -/
theorem RdI.scratch (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hφ : s'.ffi = s.ffi)
    (hs : ∀ q : W, q ≠ 68719483392 → ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) → ¬ (136368357376 ≤ q.toNat ∧ q.toNat < 136372551680) → s'.mem q = s.mem q) : RdI R S l st p s' slot B { P with fe := s'.mem } nn ty I fs NE NL := by
  have e0 : (68719483392 : W).toNat = 68719483392 := rfl
  refine h.move (fun q hq => hs q (fun e => ?_) (fun c => ?_) fun c => ?_) (h.inv.scratch (by rw [hφ]; exact .refl _) hs) (.refl _) fun w e hd => Nd.den_mem (fun q q1 q2 => hs q (ne_of_toNat (by omega)) (by omega) (by omega)) hd
  · subst e; revert hq; unfold RdA RdO; decide
  · unfold RdA RdO at hq; omega
  · unfold RdA RdO at hq; omega

/-- The line is where it was. -/
theorem RdI.ln (h : RdI R S l st p s slot B P nn ty I fs NE NL) (o : ∀ q, RdA q → s'.mem q = s.mem q) {ln : List UInt8} {r : LineRec} (hl : LnAt s.mem p ln r) : LnAt s'.mem p ln r := by
  obtain ⟨l', rfl, -⟩ := h.txt.line hl
  have h1 := h.txt.lo; have h2 := h.txt.hi
  refine { hl with ats := fun i hi => ?_ }
  have q := hl.ats i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi h2
  have e := off_nat (p := p) (k := 0 + i) (by omega)
  have a := align8_toNat (p + nw (0 + i))
  rw [← q]
  unfold Bt byt; rw [o _ (.inl (.inl (by omega)))]

/-- A literal's node. -/
theorem RdI.lit (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {ln : List UInt8} {r : ExprRec} {i : Nat} (hl : LnAt s.mem p ln (.expr i r)) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000)
    {j x : Nat} {v : Literal} (j2 : 2 ≤ j) (j5 : j ≤ 5) (hx : x < 2 ^ 32) (hr : fs.atoms.litR j x) (hv : fs.atoms.lit j x = v) (he : exprOf st.lk r = .ok (.lit v)) :
    wp (Nm.l_fe_misc C (p + nw (ln.length + 1)) (nw i) (nw (j + 6)) (nw x) 0 0) Q X s0 := by
  subst hv
  exact h.misc hN hn hm hf hl hi i9 (k := j + 6) (t := .lit (fs.atoms.lit j x)) (.lit rfl rfl j2 j5 hx hr) (by omega) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (by rw [nw64 (by omega)]; omega) (by decide) (by decide) (fun q => absurd q (by omega)) he rfl

/-- Terms stay where they are, when the nodes do. -/
theorem den_out {m m' : W → W} {A A' : Atoms} {B : Nat} (hx : A.Ext A') (o : ∀ q : W, 2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36 → m' q = m q) (w : W) (e : Expr) (hd : Den C m A B w e) : Den C m' A' B w e :=
  hd.keep hx (Nat.le_refl _) fun N n1 n2 _ => by
    have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
    exact row_same n2 (o _ ⟨by omega, by omega⟩) (o _ ⟨by omega, by omega⟩)

theorem blRd {q : W} (h : BlOwn q) : ¬ RdA q ∧ ¬ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) := by
  unfold RdA RdO
  rcases h with h | h | h | h
  · omega
  · omega
  · have := ownL h; omega
  · omega

theorem numRd {q : W} (h : InOwn q ∨ SOwn q) : ¬ RdA q ∧ ¬ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36) := by
  unfold RdA RdO
  rcases h with h | h
  · have := bigOwn_range (h.imp id .inr); omega
  · unfold SOwn at h; omega

/-- **`fe_nat`.** -/
theorem RdI.nat (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {d i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (vi : i < 1000000000) (hd : d ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d)
    (hi : s.mem 68719483136 = nw i) : wp (Nm.l_fe_nat C p (p + nw d) (nw i)) Q X s0 := by
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  refine fe_nat_wp R.hctx R.hA R.hP r1 r2 r3 (by rw [hm]; exact h.txt.z) Ii vi hd (by rw [hm]; exact T0) (by rw [hm]; exact hi) (fun s' m' f' ln v hl hv => ?_) fun s' m' f' ln d1 k hl k10 hdk hdg => ?_
  · rw [hm] at hl
    exact h.small hN hn (m'.trans hm) (f'.trans hf) hl hi vi hv
  · have h0 := h.at (m'.trans hm) (f'.trans hf)
    rw [← m'] at hl hdg
    have hi' : s'.mem 68719483136 = nw i := by rw [m', hm]; exact hi
    obtain ⟨N, off, L, keep, b1, b2⟩ := h0.inv.num
    refine (Big.bg_parse_wp R.hA.reg R.hA.domB R.hA.domS R.hX b1 h0.inv.drop r1 r4 (Nat.le_trans hdk (Nat.le_trans (Nat.le_add_right _ _) r3)) hdg).imp ?_ fun _ _ _ x => x
    intro w s2 hw
    obtain ⟨j, x, a', ty', w1, w2, w3, w4, w5, w6⟩ := b2 _ _ _ hw
    have o : ∀ q, RdA q → s2.mem q = s'.mem q := fun q hq => w5 q (fun c => (numRd (.inl c)).1 hq) fun c => (numRd (.inr c)).1 hq
    have h2 := h0.move o w6 w4 (den_out w4 fun q hq => w5 q (fun c => (numRd (.inl c)).2 hq) fun c => (numRd (.inr c)).2 hq)
    have hl2 := h0.ln o hl
    have hi2 : s2.mem 68719483136 = nw i := (o _ (.inr (.inr (.inl rfl)))).trans hi'
    rcases w1 with ⟨rfl, rfl, x32⟩ | ⟨rfl, rfl, x24⟩
    · refine ⟨fun _ => h2.lit (s0 := s2.dec) hN hn rfl rfl hl2 hi2 vi (j := 2) (by decide) (by decide) x32 w2 w3 (by exo), fun c => absurd ?_ c⟩
      have k : (4294967296 : W).toNat = 2 ^ 32 := rfl
      have x64 : x < 2 ^ 64 := Nat.lt_trans x32 (by decide)
      rw [BitVec.lt_def, nw64 x64, k]; exact x32
    · refine ⟨fun c => absurd c ?_, fun _ => ?_⟩
      · rw [BitVec.lt_def, Big.big_nat (by omega), show (4294967296 : W).toNat = 4294967296 from rfl]; omega
      · rw [Big.big_low (by omega)]
        exact h2.lit (s0 := s2.dec) hN hn rfl rfl hl2 hi2 vi (j := 3) (by decide) (by decide) (by omega) w2 w3 (by exo)

/-- **The end of a string's or an array's line.** -/
theorem RdI.blobs (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hf : s'.ffi = s.ffi)
    (hs : ∀ q : W, q ≠ 68719483392 → ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) → s'.mem q = s.mem q) {ln : List UInt8} {r : ExprRec} {i : Nat} (hl : LnAt s.mem p ln (.expr i r)) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000)
    {f : Bool} {k : Nat} {v : Literal} {ls : List Nat} (hk : k = 4 ∨ k = 5)
    (hst : ∀ {a : Atoms} {m : W → W} {N keep nb e : Nat} {off : Nat → Nat} {L : Nat → List Nat} {P : Nat → Nat} {F : Nat → Bool} {Bl : Nat → List Nat}, LitA a N L nb F Bl → Big.BigC C m N off L keep → BlobC C m nb P F Bl e → ∀ {s s' : St σ} {w : W}, s.mem = m → BlPost C nb P F Bl e f ls s w s' →
      ∃ x a' nb' P' F' B' e', putLit a k (blobU a) v = .ok ((k, x), a') ∧ w = nw x ∧ x < 2 ^ 32 ∧ a'.litR k x ∧ LitA a' N L nb' F' B' ∧ BlobC C s'.mem nb' P' F' B' e' ∧ (a' = a ∨ ∃ v, a' = pushLit a k x v))
    (hp : ArgsAt C s'.mem 132070244352 (ls.map nw)) (hlen : ls.length ≤ 268435452) (h32 : ∀ x ∈ ls, x < 2 ^ 32) (he : exprOf st.lk r = .ok (.lit v)) :
    wp (Nm.l_blob_mk C (bitN f) 132070244352 (nw ls.length)) (fun b s2 => wp (Nm.l_fe_misc C (p + nw (ln.length + 1)) (nw i) (nw (k + 6)) b 0 0) Q X s2.dec) X s' := by
  have e0 : (68719483392 : W).toNat = 68719483392 := rfl
  have h1 := h.scratch hf fun q q1 q2 _ => hs q q1 q2
  have o1 : ∀ q, RdA q → s'.mem q = s.mem q := fun q hq => hs q (fun e => by subst e; revert hq; unfold RdA RdO; decide) (fun c => by unfold RdA RdO at hq; omega)
  refine (h1.inv.blob hk (fun a b c => hst a b c rfl) hp (by omega) h32 ⟨Nat.le_refl _, by show 132070244352 + _ ≤ _; omega⟩).imp ?_ fun _ _ _ x => x
  rintro w s2 ⟨x, a', ty', rfl, x32, w2, w3, w4, w5, w6⟩
  have o : ∀ q, RdA q → s2.mem q = s'.mem q := fun q hq => w5 q fun c => (blRd c).1 hq
  have h2 := h1.move o w6 w4 (den_out w4 fun q hq => w5 q fun c => (blRd c).2 hq)
  exact h2.lit (s0 := s2.dec) hN hn rfl rfl (h1.ln o (h.ln o1 hl)) ((o _ (.inr (.inr (.inl rfl)))).trans ((o1 _ (.inr (.inr (.inl rfl)))).trans hi)) i9 (by omega) (by omega) x32 w2 w3 he

/-- **`fe_str`.** -/
theorem RdI.str (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {d i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (vi : i < 1000000000) (hd : d ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d)
    (hi : s.mem 68719483136 = nw i) : wp (Nm.l_fe_str C p (p + nw d) (nw i)) Q X s0 := by
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  have h0 := h.at hm hf
  refine fe_str_wp R.hctx R.hA R.hP r1 r2 r3 h.txt.lo r4 R.hX h0.txt.z Ii vi hd (by rw [hm]; exact T0) fun s' ln y hl hs => ?_
  have q := h0.blobs hN hn hs.ffi (fun q q1 q2 => hs.same q q1 (by rw [show (132070244352 : W).toNat = 132070244352 from rfl]; omega)) hl (by rw [hm]; exact hi) vi (f := false) (k := 4) (v := .strVal y) (.inl rfl)
    (fun a b c _ _ _ e w => a.strs b c e w) hs.args hs.len (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact Nat.lt_trans (char_lt c) (by decide)) (by exo)
  rw [List.length_map] at q
  exact q

/-- **`fe_bytes`.** -/
theorem RdI.bytes (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) : wp (Nm.l_fe_bytes C p) Q X s0 := by
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  have h0 := h.at hm hf
  refine fe_bytes_wp R.hctx R.hA R.hP r1 r2 r3 h.txt.lo r4 R.hX h0.txt.z fun s' ln i z hl hi vi hs => ?_
  have q := h0.blobs hN hn hs.ffi (fun q q1 q2 => hs.same q q1 (by omega)) hl hi vi (f := true) (k := 5) (v := .byteArrayVal z) (ls := z.data.toList.map UInt8.toNat) (.inr rfl)
    (fun a b c _ _ _ e w => a.bytes b c e w) (by rw [List.map_map]; exact hs.args) (by rw [List.length_map]; exact Nat.le_trans hs.len (by decide)) (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact Nat.lt_trans (UInt8.toNat_lt c) (by decide)) (by exo)
  rw [List.length_map] at q
  exact q

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FInv.num
#print axioms ConPanqueque.Lift.Front.FInv.blob
#print axioms ConPanqueque.Lift.Front.RdI.move
#print axioms ConPanqueque.Lift.Front.RdI.scratch
#print axioms ConPanqueque.Lift.Front.RdI.ln
#print axioms ConPanqueque.Lift.Front.RdI.lit
#print axioms ConPanqueque.Lift.Front.RdI.nat
#print axioms ConPanqueque.Lift.Front.RdI.str
#print axioms ConPanqueque.Lift.Front.RdI.bytes
