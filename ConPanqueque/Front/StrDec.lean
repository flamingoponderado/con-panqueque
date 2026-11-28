import ConPanqueque.Front.Name
import ConPanqueque.Front.RetCall
import ConPanqueque.Front.Const

/-! # Filling a key with a string's decoded bytes

A string with escapes has bytes that are not a slice of the buffer.  `dcLoop` fills the key cells
one decoded byte at a time: byte `k` is the decoder's answer (`strDecode(b, n, q, k)`,
`Scan/Str.lean`) for the string whose opening quote is at `q`.  The decoder walks the string from its
start each time; only strings with escapes take this path. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan

variable {σ : Type}

def dcBody : ProgHOL 64 :=
  .seq (callTo kC fDec [vv kBA, vv kBN, vv kQ, vv kK])
  (.seq (.store (.op .add [vv kKA, .shift .lsl (vv kK) (.const 3)]) (vv kC))
    (.assign .local kK (.op .add [vv kK, .const 1])))

/-- `n` decoded bytes of the string at `kQ` into heap cells from `kKA`. -/
def dcLoop : ProgHOL 64 := .while (.cmp .lower (vv kK) (vv kN)) dcBody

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

/-- The environment after `i` decoded bytes. -/
def dcG (Γ0 : Env) (ws : List (BitVec 64)) : Nat → Env
  | 0 => Γ0
  | i + 1 => (kK, BitVec.ofNat 64 (i + 1)) :: (kC, ws.getD i 0) :: dcG Γ0 ws i

theorem dcG_get (Γ0 : Env) (ws : List (BitVec 64)) (x : MlS) (hx : x ∉ [kK, kC, kS, kW, kJ]) :
    ∀ i, Env.get (dcG Γ0 ws i) x = Env.get Γ0 x
  | 0 => rfl
  | i + 1 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [dcG, Env.get_cons, ite_eq_right hx.1, ite_eq_right hx.2.1]
    exact dcG_get Γ0 ws x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]) i

theorem dcG_k (Γ0 : Env) (ws : List (BitVec 64)) (h0 : Env.get Γ0 kK = some 0) :
    ∀ i, Env.get (dcG Γ0 ws i) kK = some (BitVec.ofNat 64 i)
  | 0 => h0
  | i + 1 => by simp [dcG, Env.get_cons]

theorem packed_kcH' {H : List (BitVec 64)} {j0 : Nat} {bs : List UInt8} (h : Packed H j0 bs) (o : Nat)
    (ws : List (BitVec 64)) (hdis : j0 + bs.length / 8 < o) : ∀ i, Packed (kcH H o ws i) j0 bs
  | 0 => h
  | i + 1 => packed_set (packed_kcH' h o ws hdis i) _
      (fun k hk => by have := Nat.div_le_div_right (c := 8) (Nat.le_of_lt hk); omega) _

/-- **The decoder fills a key** with the decoded bytes of the string at `q`. -/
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
  have hplat := hbuf.plat
  have hpb : p.toNat < b.size := scanString_pos_lt hplat hscan
  have hlay := hok.heapLay
  have hdis : bufJ + b.data.toList.length / 8 < o := by have := hbuf.len; simp; omega
  have e0' : ctxH C0 H2 = ctxH C0 (kcH H2 o ws 0) := rfl
  rw [e0']
  refine specR_forI (K := fun i => ctxH C0 (kcH H2 o ws i)) (G := dcG Γ0 ws) _ dcBody rest n
    (fun i hi => ⟨_, sev_lower _ (vv kK) (vv kN) i n
      (by simp only [sev, vv]; exact dcG_k Γ0 ws hK0 i)
      (by simp only [sev, vv]; rw [dcG_get Γ0 ws kN (by decide) i]; exact hN)
      (by omega) (by omega), by simp [bw]⟩) (fun i hi => ?_)
    (hr _ (fun y hy => dcG_get Γ0 ws y hy n))
  have Gi := fun x (hx : x ∉ [kK, kC, kS, kW, kJ]) => dcG_get Γ0 ws x hx i
  have hHl : (kcH H2 o ws i).length = H2.length := kcH_length _ _ _ _
  have hwi : ws.getD i 0 = BitVec.ofNat 64 (str.toByteArray.data.toList[i]'hi).toNat := by
    simp only [ws, Enc.strW, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem hi]; rfl
  -- kC := strDecode(kBA, kBN, kQ, kK)
  refine step_seq (step_retP4 (C := ctxH C0 (kcH H2 o ws i)) kC fDec sB sN sI sKk decFun _ _ _ _
    (cellA C0 bufJ) (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 p.toNat) (BitVec.ofNat 64 i) (ws.getD i 0)
    (by decide) (hD kC (by simp)) (fun t ht => (hsc t ht.sr.code).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (by simp only [sev, vv]; rw [Gi kBA (by decide)]; exact hBA)
    (by simp only [sev, vv]; rw [Gi kBN (by decide)]; exact hBN)
    (by simp only [sev, vv]; rw [Gi kQ (by decide)]; exact hQ)
    (by simp only [sev, vv]; exact dcG_k Γ0 ws hK0 i)
    (fun t callee ht c1 c2 c3 c4 => ?_)) ?_
  · have hbt : BytesAt t (cellA C0 bufJ) b.data.toList :=
      bufOK_bytes hok hbuf ht (packed_kcH' (packed_prefix hbuf.pk hp2) o ws hdis i)
        (by rw [hHl]; exact hp2.length_le)
    refine retP_mono (decFun_sound (callEntryStateHOLFinite t callee) _ b hplat (bytesAt_congr hbt rfl rfl rfl) p (Nat.le_of_lt hpb) i (by omega)
      c1 c2 c3 c4) (fun w hw' => ?_)
    obtain ⟨e, s', hs', -, -, hw, -, -⟩ := hw'
    have hss : str = s' := by
      have := hscan.symm.trans hs'
      simp only [ConLeche.Frontend.ScanRes.ok.injEq] at this; exact this.1
    subst hss
    rw [hw, hwi]; congr 1; exact dif_pos hi
  -- *(kKA + (kK << 3)) := kC
  refine step_seq (step_heapStoreI (C := ctxH C0 (kcH H2 o ws i)) (ctxOK_H hok _) _ _ (o + i)
    (by simp only [ctxH]; rw [hHl]; omega) (ws.getD i 0)
    (by
      simp only [sev, vv, Env.get_cons, show (kKA = kC) = False from by decide, ite_false,
        show (kK = kC) = False from by decide,
        Gi kKA (by decide), hKA, dcG_k Γ0 ws hK0 i, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.map_some, show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide,
        ite_true]
      rw [shl3 i (by omega), ← cellA_add]; rfl)
    (by simp only [sev, vv, Env.get_cons, ite_true])) ?_
  -- kK := kK + 1
  intro t ht
  rcases step_assignI (C := ctxH C0 (kcH H2 o ws (i + 1))) (Γ := (kC, ws.getD i 0) :: dcG Γ0 ws i)
    kK (.op .add [vv kK, .const 1]) (BitVec.ofNat 64 (i + 1)) (hD kK (by simp))
    (by
      simp only [sev, vv, Env.get_cons, show (kK = kC) = False from by decide, ite_false,
        dcG_k Γ0 ws hK0 i, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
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
