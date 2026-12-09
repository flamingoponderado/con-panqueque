import ConPanqueque.Front.Name
import ConPanqueque.Front.RetCall
import ConPanqueque.Front.Const
import ConPanqueque.Scan.StrTok

/-! # Filling a key with a string's decoded bytes

A string with escapes has bytes that are not a slice of the buffer.  `dcLoop` fills the key cells
one decoded byte at a time.  A first decoder call (`strDecode`, `Scan/Str.lean`) checks that the
string walks to its closing quote; then the fill walks it once, token by token: `kJ` is the token's
place in the buffer, `kS` the byte's bit offset in the token's packed bytes (`strTok`,
`Scan/StrTok.lean`), and `wpos` (the token and offset of decoded byte `k`) is the loop's invariant.
Only strings with escapes take this path. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan

variable {σ : Type}

theorem retP_mono {t : PanSemStateFiniteExact 64 σ} {c : ProgHOL 64} {P Q : BitVec 64 → Prop}
    (h : RetP t c P) (hq : ∀ w, P w → Q w) : RetP t c Q := by
  rcases h with hs | ⟨w, r1, hp, r2⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, r1, hq w hp, r2⟩

theorem callRetP4 (s : PanSemStateFiniteExact 64 σ) (x f x1 x2 x3 x4 : MlS) (body : ProgHOL 64)
    (a1 a2 a3 a4 : ExpHOL 64) (v1 v2 v3 v4 w0 : BitVec 64) (P : BitVec 64 → Prop) (hnd : [x1, x2, x3, x4].Nodup)
    (hcode : s.code.lookup f = some ([(x1, .one), (x2, .one), (x3, .one), (x4, .one)], body, .one))
    (ha1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a1 =
      some (.val (.word v1)))
    (ha2 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a2 =
      some (.val (.word v2)))
    (ha3 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a3 =
      some (.val (.word v3)))
    (ha4 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a4 =
      some (.val (.word v4)))
    (hx : s.locals.lookup x = some (.val (.word w0)))
    (hbody : ∀ callee : HolFiniteMapExact MlS (ValueHOL 64),
      callee.lookup x1 = some (.val (.word v1)) → callee.lookup x2 = some (.val (.word v2)) →
      callee.lookup x3 = some (.val (.word v3)) → callee.lookup x4 = some (.val (.word v4)) →
      RetP (callEntryStateHOLFinite s callee) body P) :
    Stop (evaluateHOLFiniteState s (.call (some (some (.local, x), none)) f [a1, a2, a3, a4])).1 ∨
      ∃ w u, P w ∧ evaluateHOLFiniteState s (.call (some (some (.local, x), none)) f [a1, a2, a3, a4]) = (none, u) ∧
        SetsLocal s x w u := by
  obtain ⟨callee, hlk, hx1, hx2, hx3, hx4⟩ := Scan.lookupCode4 s f x1 x2 x3 x4 body v1 v2 v3 v4 hnd hcode
  rcases hbody callee hx1 hx2 hx3 hx4 with hs | ⟨w, r1, hp, r2⟩
  · have := call_ret s x f [a1, a2, a3, a4] _ body callee 0 w0
      (by simp [evalListHOLFinite, evalListHOLExact, ha1, ha2, ha3, ha4]) hlk (Or.inl hs) hx
    rcases this with h | ⟨u, hu, -⟩
    · exact Or.inl h
    · exfalso
      rw [evaluateHOLFiniteState_call] at hu
      simp only [evalListHOLFinite] at hu
      have hcl : s.clock ≠ 0 := by
        intro h0; simp [evalListHOLExact, ha1, ha2, ha3, ha4, hlk, h0] at hu
      generalize he : evaluateHOLFiniteState (callEntryStateHOLFinite s callee) body = r at hs
      obtain ⟨r1', r2'⟩ := r
      simp only at hs
      rcases hs with e | ⟨ev, e⟩ <;> subst e <;> simp [evalListHOLExact, ha1, ha2, ha3, ha4, hlk, hcl, he] at hu
  · rcases call_ret s x f [a1, a2, a3, a4] _ body callee w w0
      (by simp [evalListHOLFinite, evalListHOLExact, ha1, ha2, ha3, ha4]) hlk (Or.inr ⟨r1, r2⟩) hx with h | ⟨u, hu, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, u, hp, hu, hs⟩

/-- `x := f(a₁, …, a₄)` at a pure callee returning exactly `v`, as a step. -/
theorem step_retP4 {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x f x1 x2 x3 x4 : MlS) (body : ProgHOL 64) (a1 a2 a3 a4 : ExpHOL 64) (v1 v2 v3 v4 v : BitVec 64)
    (hnd : [x1, x2, x3, x4].Nodup) (hx : x ∈ D)
    (hcode : ∀ t : PState σ, Inv C s Γ M D t →
      t.code.lookup f = some ([(x1, .one), (x2, .one), (x3, .one), (x4, .one)], body, .one))
    (he1 : sev Γ a1 = some v1) (he2 : sev Γ a2 = some v2) (he3 : sev Γ a3 = some v3) (he4 : sev Γ a4 = some v4)
    (hbody : ∀ (t : PState σ) (callee : HolFiniteMapExact MlS (ValueHOL 64)), Inv C s Γ M D t →
      callee.lookup x1 = some (.val (.word v1)) → callee.lookup x2 = some (.val (.word v2)) →
      callee.lookup x3 = some (.val (.word v3)) → callee.lookup x4 = some (.val (.word v4)) →
      RetP (callEntryStateHOLFinite t callee) body (fun w => w = v)) :
    Step (Inv (σ := σ) C s Γ M D) (callTo x f [a1, a2, a3, a4]) (Inv C s ((x, v) :: Γ) M D) := by
  intro t ht
  obtain ⟨w0, hw0⟩ := ht.decl x hx
  rcases callRetP4 t x f x1 x2 x3 x4 body a1 a2 a3 a4 v1 v2 v3 v4 w0 _ hnd (hcode t ht)
      (inv_ev ht he1) (inv_ev ht he2) (inv_ev ht he3) (inv_ev ht he4) hw0
      (fun callee h1 h2 h3 h4 => hbody t callee ht h1 h2 h3 h4) with
    hs | ⟨w, u, hp, hu, m1, d1, g1, c1, b1, lx, lo⟩
  · exact Or.inl hs
  subst hp
  have hinv : Inv C s ((x, w) :: Γ) M D u := by
    refine ⟨sr_of_eq ht.sr m1 d1 g1 c1, fun y v hy => ?_, fun a v ha => by rw [m1, d1]; exact ht.mem a v ha,
      fun y hy => ?_⟩
    · simp only [Env.get] at hy
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact lx
      · rename_i e; rw [lo y e]; exact ht.env y v hy
    · by_cases e : y = x
      · subst e; exact ⟨w, lx⟩
      · rw [lo y e]; exact ht.decl y hy
  simp only [callTo]
  rw [hu]
  exact Or.inr ⟨rfl, hinv⟩

/-- `x := f(a₁, …, a₄); rest` at a pure callee specified by `RetP`. -/
theorem specR_retP4' {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (x f x1 x2 x3 x4 : MlS) (body : ProgHOL 64) (a1 a2 a3 a4 : ExpHOL 64) (v1 v2 v3 v4 : BitVec 64)
    (P : BitVec 64 → Prop) (hnd : [x1, x2, x3, x4].Nodup) (hx : x ∈ D)
    (hcode : ∀ t : PState σ, Inv C s Γ M D t →
      t.code.lookup f = some ([(x1, .one), (x2, .one), (x3, .one), (x4, .one)], body, .one))
    (he1 : sev Γ a1 = some v1) (he2 : sev Γ a2 = some v2) (he3 : sev Γ a3 = some v3) (he4 : sev Γ a4 = some v4)
    (hbody : ∀ (t : PState σ) (callee : HolFiniteMapExact MlS (ValueHOL 64)), Inv C s Γ M D t →
      callee.lookup x1 = some (.val (.word v1)) → callee.lookup x2 = some (.val (.word v2)) →
      callee.lookup x3 = some (.val (.word v3)) → callee.lookup x4 = some (.val (.word v4)) →
      RetP (callEntryStateHOLFinite t callee) body P)
    (hk : ∀ w, P w → SpecR (Inv C s ((x, w) :: Γ) M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (callTo x f [a1, a2, a3, a4]) rest) s m R := by
  intro t ht
  obtain ⟨w0, hw0⟩ := ht.decl x hx
  rcases callRetP4 t x f x1 x2 x3 x4 body a1 a2 a3 a4 v1 v2 v3 v4 w0 P hnd (hcode t ht)
      (inv_ev ht he1) (inv_ev ht he2) (inv_ev ht he3) (inv_ev ht he4) hw0
      (fun callee h1 h2 h3 h4 => hbody t callee ht h1 h2 h3 h4) with
    hs | ⟨w, u, hp, hu, m1, d1, g1, c1, b1, lx, lo⟩
  · exact Or.inl (seq_stop t _ _ hs)
  have hinv : Inv C s ((x, w) :: Γ) M D u := by
    refine ⟨sr_of_eq ht.sr m1 d1 g1 c1, fun y v hy => ?_, fun a v ha => by rw [m1, d1]; exact ht.mem a v ha,
      fun y hy => ?_⟩
    · simp only [Env.get] at hy
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact lx
      · rename_i e; rw [lo y e]; exact ht.env y v hy
    · by_cases e : y = x
      · subst e; exact ⟨w, lx⟩
      · rw [lo y e]; exact ht.decl y hy
  simp only [callTo]
  rw [seq_normal _ hu]
  exact hk w hp u hinv

theorem sev_eq2 (Γ : Env) (x y : MlS) (a b : BitVec 64) (hx : Γ.get x = some a) (hy : Γ.get y = some b) :
    sev Γ (.cmp .equal (vv x) (vv y)) = some (bw (a = b)) := by
  simp only [sev, vv, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1; by_cases h : a = b <;> simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, h]

theorem packed_kcH' {H : List (BitVec 64)} {j0 : Nat} {bs : List UInt8} (h : Packed H j0 bs) (o : Nat)
    (ws : List (BitVec 64)) (hdis : j0 + bs.length / 8 < o) : ∀ i, Packed (kcH H o ws i) j0 bs
  | 0 => h
  | i + 1 => packed_set (packed_kcH' h o ws hdis i) _
      (fun k hk => by have := Nat.div_le_div_right (c := 8) (Nat.le_of_lt hk); omega) _

/-- `x := f(a₁, a₂, a₃)` at a pure callee returning exactly `v`, as a step. -/
theorem step_retP3 {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x f x1 x2 x3 : MlS) (body : ProgHOL 64) (a1 a2 a3 : ExpHOL 64) (v1 v2 v3 v : BitVec 64)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) (hx : x ∈ D)
    (hcode : ∀ t : PState σ, Inv C s Γ M D t →
      t.code.lookup f = some ([(x1, .one), (x2, .one), (x3, .one)], body, .one))
    (he1 : sev Γ a1 = some v1) (he2 : sev Γ a2 = some v2) (he3 : sev Γ a3 = some v3)
    (hbody : ∀ (t : PState σ) (callee : HolFiniteMapExact MlS (ValueHOL 64)), Inv C s Γ M D t →
      callee.lookup x1 = some (.val (.word v1)) → callee.lookup x2 = some (.val (.word v2)) →
      callee.lookup x3 = some (.val (.word v3)) →
      RetP (callEntryStateHOLFinite t callee) body (fun w => w = v)) :
    Step (Inv (σ := σ) C s Γ M D) (callTo x f [a1, a2, a3]) (Inv C s ((x, v) :: Γ) M D) := by
  intro t ht
  obtain ⟨w0, hw0⟩ := ht.decl x hx
  rcases call3_retP t x f x1 x2 x3 body a1 a2 a3 v1 v2 v3 w0 _ h12 h13 h23 (hcode t ht)
      (inv_ev ht he1) (inv_ev ht he2) (inv_ev ht he3) hw0
      (fun callee h1 h2 h3 => hbody t callee ht h1 h2 h3) with
    hs | ⟨w, u, hp, hu, m1, d1, g1, c1, b1, lx, lo⟩
  · exact Or.inl hs
  subst hp
  have hinv : Inv C s ((x, w) :: Γ) M D u := by
    refine ⟨sr_of_eq ht.sr m1 d1 g1 c1, fun y v hy => ?_, fun a v ha => by rw [m1, d1]; exact ht.mem a v ha,
      fun y hy => ?_⟩
    · simp only [Env.get] at hy
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact lx
      · rename_i e; rw [lo y e]; exact ht.env y v hy
    · by_cases e : y = x
      · subst e; exact ⟨w, lx⟩
      · rw [lo y e]; exact ht.decl y hy
  simp only [callTo]
  rw [hu]
  exact Or.inr ⟨rfl, hinv⟩

theorem specR_assoc {α : Type} {P : PState σ → Prop} {p q r : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (h : SpecR P (.seq p (.seq q r)) s m R) :
    SpecR P (.seq (.seq p q) r) s m R := by
  intro t ht; rw [seq_assoc]; exact h t ht

/-- A word constant. -/
def dcK (n : Nat) : ExpHOL 64 := .const (BitVec.ofNat 64 n)

def dcBody : ProgHOL 64 :=
  .seq (callTo kW fTok [vv kBA, vv kBN, vv kJ])
  (.seq (.assign .local kC (.op .and [.shift .lsr (vv kW) (vv kS), dcK (2 ^ 8 - 1)]))
  (.seq (.store (.op .add [vv kKA, .shift .lsl (vv kK) (.const 3)]) (vv kC))
  (.seq (.assign .local kC (.cmp .equal (.op .add [.shift .lsr (vv kS) (dcK 3), dcK 1])
      (.op .and [.shift .lsr (vv kW) (dcK 32), dcK (2 ^ 4 - 1)])))
  (.seq (.assign .local kJ (.op .add [vv kJ, .op .and [.shift .lsr (vv kW) (dcK 36), .op .sub [dcK 0, vv kC]]]))
  (.seq (.assign .local kS (.op .and [.op .add [vv kS, dcK 8], .op .sub [vv kC, dcK 1]]))
    (.assign .local kK (.op .add [vv kK, .const 1])))))))

def dcLoop : ProgHOL 64 :=
  .seq (callTo kW fDec [vv kBA, vv kBN, vv kQ, dcK 0])
  (.seq (.assign .local kJ (.op .add [vv kQ, dcK 1]))
  (.seq (.assign .local kS (dcK 0))
    (.while (.cmp .lower (vv kK) (vv kN)) dcBody)))

/-- The environment after `i` decoded bytes. -/
def dcG (bs : List UInt8) (q : Nat) (ws : List (BitVec 64)) (w0 : BitVec 64) (Γ0 : Env) : Nat → Env
  | 0 => (kS, BitVec.ofNat 64 (8 * (wpos bs (q + 1) 0).2)) :: (kJ, BitVec.ofNat 64 (wpos bs (q + 1) 0).1) ::
      (kW, w0) :: Γ0
  | i + 1 => (kK, BitVec.ofNat 64 (i + 1)) :: (kS, BitVec.ofNat 64 (8 * (wpos bs (q + 1) (i + 1)).2)) ::
      (kJ, BitVec.ofNat 64 (wpos bs (q + 1) (i + 1)).1) ::
      (kC, if (wpos bs (q + 1) i).2 + 1 = (tokL bs (wpos bs (q + 1) i).1).2.1 then 1 else 0) ::
      (kC, ws.getD i 0) :: (kW, BitVec.ofNat 64 (tokW bs (wpos bs (q + 1) i).1)) :: dcG bs q ws w0 Γ0 i

theorem dcG_get (bs : List UInt8) (q : Nat) (ws : List (BitVec 64)) (w0 : BitVec 64) (Γ0 : Env) (x : MlS)
    (hx : x ∉ [kK, kC, kS, kW, kJ]) : ∀ i, Env.get (dcG bs q ws w0 Γ0 i) x = Env.get Γ0 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  intro i
  induction i with
  | zero => simp [dcG, h1, h2, h3, h4, h5]
  | succ i ih => simp [dcG, h1, h2, h3, h4, h5, ih]

theorem dcG_k (bs : List UInt8) (q : Nat) (ws : List (BitVec 64)) (w0 : BitVec 64) (Γ0 : Env)
    (h0 : Env.get Γ0 kK = some 0) : ∀ i, Env.get (dcG bs q ws w0 Γ0 i) kK = some (BitVec.ofNat 64 i)
  | 0 => by simp (config := { decide := true }) [dcG, h0]
  | i + 1 => by simp [dcG]

theorem dcG_s (bs : List UInt8) (q : Nat) (ws : List (BitVec 64)) (w0 : BitVec 64) (Γ0 : Env) :
    ∀ i, Env.get (dcG bs q ws w0 Γ0 i) kS = some (BitVec.ofNat 64 (8 * (wpos bs (q + 1) i).2))
  | 0 => by simp [dcG]
  | i + 1 => by simp (config := { decide := true }) [dcG]

theorem dcG_j (bs : List UInt8) (q : Nat) (ws : List (BitVec 64)) (w0 : BitVec 64) (Γ0 : Env) :
    ∀ i, Env.get (dcG bs q ws w0 Γ0 i) kJ = some (BitVec.ofNat 64 (wpos bs (q + 1) i).1)
  | 0 => by simp (config := { decide := true }) [dcG]
  | i + 1 => by simp (config := { decide := true }) [dcG]

/-! ## The packed token, unpacked -/

theorem tokW_byte (bs : List UInt8) (J O : Nat) (hO : O < 4) :
    tokW bs J / 2 ^ (8 * O) % 2 ^ 8 = (tokL bs J).2.2 / 256 ^ O % 256 := by
  have hd := tokN_dl (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))
  have hw := tokN_dw (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5)) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  unfold tokW
  unfold tokL at hd hw ⊢
  generalize (tokN (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))) = T at hd hw ⊢
  obtain rfl | rfl | rfl | rfl : O = 0 ∨ O = 1 ∨ O = 2 ∨ O = 3 := by omega
  all_goals simp only [Nat.reducePow, Nat.reduceMul]; omega

theorem tokW_dl (bs : List UInt8) (J : Nat) : tokW bs J / 2 ^ 32 % 2 ^ 4 = (tokL bs J).2.1 := by
  have hd := tokN_dl (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))
  have hw := tokN_dw (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5)) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  unfold tokW
  unfold tokL at hd hw ⊢
  generalize (tokN (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))) = T at hd hw ⊢
  simp only [Nat.reducePow]; omega

theorem tokW_uk (bs : List UInt8) (J : Nat) : tokW bs J / 2 ^ 36 = (tokL bs J).1 := by
  have hd := tokN_dl (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))
  have hw := tokN_dw (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5)) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  unfold tokW
  unfold tokL at hd hw ⊢
  generalize (tokN (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))) = T at hd hw ⊢
  simp only [Nat.reducePow]; omega

theorem ofNat_toNat_small (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  simp [BitVec.toNat_ofNat]; omega

theorem ofNat_eq_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [ofNat_toNat_small a ha, ofNat_toNat_small b hb] at this
  · intro h; rw [h]

/-- **The token walk fills a key** with the decoded bytes of the string at `q`. -/
theorem dcFill {C0 : Ctx} (hok : CtxOK C0) {H2 : List (BitVec 64)} (hp2 : C0.H <+: H2) {s : AState} {Γ0 : Env}
    {D : List MlS} (hD : ∀ x ∈ [kK, kC, kS, kW, kJ], x ∈ D)
    (hsc : ∀ t : PState σ, t.code = C0.code → ScanCodes t)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C0 bufJ b) (p e0 : USize) (str : String)
    (hscan : ConLeche.Frontend.scanString b p = .ok str e0) (o : Nat)
    (hko : o + str.toByteArray.data.toList.length ≤ H2.length)
    (hon : 8 * (o + str.toByteArray.data.toList.length) < 2 ^ 64) (hoC : C0.H.length ≤ o)
    (hBA : Γ0.get kBA = some (cellA C0 bufJ)) (hBN : Γ0.get kBN = some (BitVec.ofNat 64 b.size))
    (hQ : Γ0.get kQ = some (BitVec.ofNat 64 p.toNat)) (hKA : Γ0.get kKA = some (cellA C0 o))
    (hK0 : Γ0.get kK = some 0) (hN : Γ0.get kN = some (BitVec.ofNat 64 str.toByteArray.data.toList.length)) :
    KeyFill (σ := σ) dcLoop (ctxH C0 H2) s Γ0 D o str.toByteArray.data.toList.length (Enc.strW str) := by
  intro α rest m R hr
  let n := str.toByteArray.data.toList.length
  let ws := Enc.strW str
  let bs := b.data.toList
  let q := p.toNat
  have hplat := hbuf.plat
  have hpb : p.toNat < b.size := scanString_pos_lt hplat hscan
  have hroom : bs.length + 8 < 2 ^ 64 := by have := hplat.room; simp [bs]; omega
  have hdis : bufJ + b.data.toList.length / 8 < o := by have := hbuf.len; simp; omega
  have hbt : ∀ (i : Nat) (t : PState σ) {Γ : Env} {M : Mem},
      Inv (ctxH C0 (kcH H2 o ws i)) s Γ M D t → BytesAt t (cellA C0 bufJ) b.data.toList := fun i t _ _ ht =>
    bufOK_bytes hok hbuf ht (packed_kcH' (packed_prefix hbuf.pk hp2) o ws hdis i)
      (by rw [kcH_length]; exact hp2.length_le)
  unfold dcLoop
  refine specR_assoc ?_
  have e0' : ctxH C0 H2 = ctxH C0 (kcH H2 o ws 0) := rfl
  rw [e0']
  -- kW := strDecode(kBA, kBN, kQ, 0): the string walks to its closing quote
  refine specR_retP4' kW fDec sB sN sI sKk decFun (vv kBA) (vv kBN) (vv kQ) (dcK 0)
    (cellA C0 bufJ) (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 q) (BitVec.ofNat 64 0)
    (fun _ => ∃ e out, StrEnd bs q e out) (by decide) (hD kW (by simp))
    (fun t ht => (hsc t ht.sr.code).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by simp only [sev, vv]; exact hBA) (by simp only [sev, vv]; exact hBN) (by simp only [sev, vv]; exact hQ)
    (by simp only [sev, dcK])
    (fun t callee ht c1 c2 c3 c4 => retP_mono (decFun_spec (callEntryStateHOLFinite t callee) _ bs q 0
      (bytesAt_congr (hbt 0 t ht) rfl rfl rfl) (by simp [bs, q]; omega) hroom (by decide) c1
      (by rw [show bs.length = b.size by simp [bs]]; exact c2) c3 c4) (fun w ⟨e, out, h, _⟩ => ⟨e, out, h⟩)) (fun w0 ⟨e, out, hend⟩ => ?_)
  obtain ⟨eU, heU, he, hie, s', h1, h2⟩ := strEnd_scan hplat p hend
  have hss : str = s' := by
    have := hscan.symm.trans h1
    simp only [ConLeche.Frontend.ScanRes.ok.injEq] at this; exact this.1
  subst hss
  have hW : Walk bs (q + 1) e str.toByteArray.data.toList := by
    rw [show str.toByteArray = str.toUTF8 from rfl, h2]; exact hend.2.2.2.2
  have hel : e < bs.length := hend.2.1
  have hwi : ∀ i (hi : i < n), ws.getD i 0 = BitVec.ofNat 64 (str.toByteArray.data.toList[i]'hi).toNat := by
    intro i hi
    simp only [ws, Enc.strW, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem hi]; rfl
  have gQ : Env.get ((kW, w0) :: Γ0) kQ = some (BitVec.ofNat 64 q) := by
    simp only [Env.get_cons, show (kQ = kW) = False from by decide, ite_false]; exact hQ
  refine specR_assoc ?_
  refine specR_assignI kJ (.op .add [vv kQ, dcK 1]) (BitVec.ofNat 64 (wpos bs (q + 1) 0).1) (hD kJ (by simp))
    (by
      simp only [sev, vv, dcK, gQ, Option.bind_eq_bind, Option.bind_some, Option.pure_def, wpos_zero]
      rw [bvAdd]) ?_
  refine specR_assoc ?_
  refine specR_assignI kS (dcK 0) (BitVec.ofNat 64 (8 * (wpos bs (q + 1) 0).2)) (hD kS (by simp))
    (by simp only [sev, dcK, wpos_zero]) ?_
  let Γb := Γ0
  refine specR_forI (K := fun i => ctxH C0 (kcH H2 o ws i)) (G := dcG bs q ws w0 Γ0) _ dcBody rest n
    (fun i hi => ⟨_, sev_lower _ (vv kK) (vv kN) i n
      (by simp only [sev, vv]; exact dcG_k bs q ws w0 Γ0 hK0 i)
      (by simp only [sev, vv]; rw [dcG_get bs q ws w0 Γ0 kN (by decide) i]; exact hN)
      (by omega) (by omega), by simp [bw]⟩) (fun i hi => ?_)
    (hr _ (fun y hy => dcG_get bs q ws w0 Γ0 y hy n))
  -- one byte
  have Gi := fun x (hx : x ∉ [kK, kC, kS, kW, kJ]) => dcG_get bs q ws w0 Γ0 x hx i
  have gK := dcG_k bs q ws w0 Γ0 hK0 i
  have gS := dcG_s bs q ws w0 Γ0 i
  have gJ := dcG_j bs q ws w0 Γ0 i
  have hHl : (kcH H2 o ws i).length = H2.length := kcH_length _ _ _ _
  obtain ⟨f1, f2, f3, f4⟩ := wpos_walk hW i hi
  have hsu := wpos_succ bs i (q + 1) f1 f2
  have hwi' := hwi i hi
  rw [f4] at hwi'
  rw [dcG.eq_2, hsu]
  generalize hP : wpos bs (q + 1) i = P at f1 f2 f3 f4 gS gJ hwi' ⊢
  obtain ⟨J, O⟩ := P
  simp only at f1 f2 f3 f4 gS gJ hwi' ⊢
  have hk6 := tokN_uk (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))
  have hd4 := tokN_dl (bAtL bs J) (bAtL bs (J + 1)) (bAtL bs (J + 2)) (bAtL bs (J + 3)) (bAtL bs (J + 4))
    (bAtL bs (J + 5))
  have hk6' : (tokL bs J).1 ≤ 6 := hk6
  have hd4' : (tokL bs J).2.1 ≤ 4 := hd4
  have hWl := tokW_lt bs J
  have hO8 : (BitVec.ofNat 64 (8 * O)).toNat = 8 * O := ofNat_toNat_small _ (by omega)
  -- kW := strTok(kBA, kBN, kJ)
  refine step_seq (step_retP3 (C := ctxH C0 (kcH H2 o ws i)) kW fTok sB sN sI tokFun (vv kBA) (vv kBN) (vv kJ)
    (cellA C0 bufJ) (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 J) (BitVec.ofNat 64 (tokW bs J))
    (by decide) (by decide) (by decide) (hD kW (by simp)) (fun t ht => (hsc t ht.sr.code).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (by simp only [sev, vv]; rw [Gi kBA (by decide)]; exact hBA)
    (by simp only [sev, vv]; rw [Gi kBN (by decide)]; exact hBN)
    (by simp only [sev, vv]; exact gJ)
    (fun t callee ht c1 c2 c3 => tokFun_spec (callEntryStateHOLFinite t callee) _ bs J
      (bytesAt_congr (hbt i t ht) rfl rfl rfl) (by omega) hroom c1 (by rw [show bs.length = b.size by simp [bs]]; exact c2) c3)) ?_
  -- kC := (kW >>> kS) & 255
  refine step_seq (step_assignI kC _ (ws.getD i 0) (hD kC (by simp)) (by
    simp only [sev, vv, dcK, Env.get_cons, ite_true, show (kS = kW) = False from by decide, ite_false, gS,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, hO8, show 8 * O < 64 by omega, ite_true]
    rw [shr_ofNat _ _ hWl, and_ofNat _ 8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hWl) (by decide), hwi',
      tokW_byte bs J O (by omega)])) ?_
  -- *(kKA + (kK << 3)) := kC
  refine step_seq (step_heapStoreI (C := ctxH C0 (kcH H2 o ws i)) (ctxOK_H hok _) _ _ (o + i)
    (by simp only [ctxH]; rw [hHl]; omega) (ws.getD i 0)
    (by
      simp only [sev, vv, Env.get_cons, show (kKA = kC) = False from by decide, ite_false,
        show (kKA = kW) = False from by decide, show (kK = kC) = False from by decide,
        show (kK = kW) = False from by decide,
        Gi kKA (by decide), hKA, gK, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.map_some, show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide,
        ite_true]
      rw [shl3 i (by omega), ← cellA_add]; rfl)
    (by simp only [sev, vv, Env.get_cons, ite_true])) ?_
  -- kC := (kS >>> 3) + 1 = dl
  refine step_seq (step_assignI (C := ctxH C0 (kcH H2 o ws (i + 1))) kC _
    (if O + 1 = (tokL bs J).2.1 then 1 else 0) (hD kC (by simp)) (by
    simp only [sev, vv, dcK, Env.get_cons, ite_true, show (kS = kW) = False from by decide,
      show (kS = kC) = False from by decide, show (kW = kC) = False from by decide, ite_false, gS,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
      ofNat_toNat_small 3 (by decide), ofNat_toNat_small 32 (by decide), show (3 : Nat) < 64 by decide,
      show (32 : Nat) < 64 by decide, ite_true]
    rw [shr_ofNat _ _ (by omega), shr_ofNat _ _ hWl, and_ofNat _ 4 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hWl)
      (by decide), tokW_dl, bvAdd]
    congr 1
    simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, beq_iff_eq]
    rw [show 8 * O / 2 ^ 3 = O by omega]
    by_cases hf : O + 1 = (tokL bs J).2.1
    · rw [if_pos hf, if_pos ((ofNat_eq_iff _ _ (by omega) (by omega)).mpr hf)]
    · rw [if_neg hf, if_neg (fun h => hf ((ofNat_eq_iff _ _ (by omega) (by omega)).mp h))])) ?_
  -- kJ := kJ + ((kW >>> 36) & -kC)
  refine step_seq (step_assignI (C := ctxH C0 (kcH H2 o ws (i + 1))) kJ _
    (BitVec.ofNat 64 (if O + 1 = (tokL bs J).2.1 then (J + (tokL bs J).1, 0) else (J, O + 1)).1)
    (hD kJ (by simp)) (by
    simp only [sev, vv, dcK, Env.get_cons, ite_true, show (kJ = kW) = False from by decide,
      show (kJ = kC) = False from by decide, show (kW = kC) = False from by decide, ite_false, gJ,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
      ofNat_toNat_small 36 (by decide), show (36 : Nat) < 64 by decide, ite_true]
    rw [shr_ofNat _ _ hWl, tokW_uk]
    congr 1
    by_cases hf : O + 1 = (tokL bs J).2.1
    · rw [if_pos hf, if_pos hf, BitVec.and_comm, show BitVec.ofNat 64 0 - 1 = (0 - 1 : BitVec 64) from rfl,
        allOnes_and', bvAdd]
    · rw [if_neg hf, if_neg hf]; simp)) ?_
  -- kS := (kS + 8) & (kC - 1)
  refine step_seq (step_assignI (C := ctxH C0 (kcH H2 o ws (i + 1))) kS _
    (BitVec.ofNat 64 (8 * (if O + 1 = (tokL bs J).2.1 then (J + (tokL bs J).1, 0) else (J, O + 1)).2))
    (hD kS (by simp)) (by
    simp only [sev, vv, dcK, Env.get_cons, ite_true, show (kS = kW) = False from by decide,
      show (kS = kC) = False from by decide, show (kS = kJ) = False from by decide,
      show (kC = kJ) = False from by decide, ite_false, gS,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [bvAdd]
    congr 1
    by_cases hf : O + 1 = (tokL bs J).2.1
    · rw [if_pos hf, if_pos hf]; simp
    · rw [if_neg hf, if_neg hf, BitVec.and_comm, show (0 : BitVec 64) - BitVec.ofNat 64 1 = (0 - 1 : BitVec 64) from rfl,
        allOnes_and']; congr 1)) ?_
  -- kK := kK + 1
  intro t ht
  rcases step_assignI (C := ctxH C0 (kcH H2 o ws (i + 1))) kK (.op .add [vv kK, .const 1])
    (BitVec.ofNat 64 (i + 1)) (hD kK (by simp))
    (by
      simp only [sev, vv, Env.get_cons, show (kK = kS) = False from by decide, show (kK = kJ) = False from by decide,
        show (kK = kC) = False from by decide, show (kK = kW) = False from by decide, ite_false,
        gK, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) t ht with hs | ⟨hn, hq⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hn, hq⟩

/-- The escaped string's fill for a name: the decoder. -/
theorem nmFill_dc {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS}
    (hD : ∀ x ∈ [kK, kC, kS, kW, kJ], x ∈ D) (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (p e0 : USize) (str : String)
    (hscan : ConLeche.Frontend.scanString b p = .ok str e0)
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hQ : Γ.get kQ = some (BitVec.ofNat 64 p.toNat)) (xs : List MlS) (hxQ : kQ ∉ xs) (hxB : kBA ∉ xs)
    (hxN : kBN ∉ xs) :
    NmFill (σ := σ) C s Γ D dcLoop str xs :=
  fun H2 o1 Γ0 hp2 ho1 hko hon hKA hK0 hN0 g5 =>
    dcFill hok hp2 hD hsc bufJ b hbuf p e0 str hscan o1 hko hon (by omega)
      (by rw [g5 kBA hxB]; exact hBA) (by rw [g5 kBN hxN]; exact hBN)
      (by rw [g5 kQ hxQ]; exact hQ) hKA hK0 hN0

end ConPanqueque.Front
