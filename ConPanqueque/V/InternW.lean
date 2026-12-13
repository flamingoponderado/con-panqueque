import ConPanqueque.V.SideKey
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Interning into an app tier with side keys

`internVW` is `internV` with the side-key probe (`probeWLoop`) and, on a miss, the new key's two words
stored at `W + 16j` before the generic insert. Run with the key heap's end local `cke` at `W` (the
geometry's `KH + 8·kcap` is `W`), so the insert's own room check keeps the key heap below the side array.
-/

namespace ConPanqueque.V

/-- Store the probed key at the side entry of slot `cj`. -/
def kwStores : ProgHOL 64 :=
  .seq (.store kwAddr (.load .one (vv lK)))
    (.store (.op .add [kwAddr, .const 8]) (.load .one (.op .add [vv lK, .const 8])))

def internVW : ProgHOL 64 :=
  .dec lWa .one (vv lK) (.dec lWb .one (.const 0) (.dec lWn .one (vv lL) (.dec lWeq .one (.const 0)
  (.dec lWg .one (.const 1) (.dec lWh .one (.const 0)
  (.seq hashLoop
  (.dec lJ .one (.op .and [vv lWh, vv lM]) (.dec lC .one (.op .add [vv lM, .const 1])
  (.dec lG .one (.const 1) (.dec lRes .one (.const 0) (.dec lV .one (.const 0)
  (.seq probeWLoop
   (.ite (.cmp .notEqual (vv lRes) (.const 0)) (.return (hE (.op .sub [vv lRes, .const 1])))
    (.ite (.cmp .equal (vv lC) (.const 0)) hang
     (.dec lI .one (.load .one (vv lC0)) (.seq kwStores (.seq insBody (.return (hE (vv lI))))))))))))))))))))

/-- The side array `[W, W + 16n)`. -/
def inW (W : BitVec 64) (n : Nat) (c : BitVec 64) : Prop := W.toNat ≤ c.toNat ∧ c.toNat < W.toNat + 16 * n

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- `VRes`, with the side array also written, and the side keys right after. -/
def VResW (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (tb : Tbl α ι δ) (g : VGeo) (x : α) (d : δ) (W : BitVec 64)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨
    (r.1 = some (.returned (.val (.word (hwd (tierInt tb x d mkI).2)))) ∧
      ∃ rows' ders' slots' hu', VT r.2 enc rows' ders' slots' g hu' ∧ Inv (α := α) (homeV enc g.b) rows' slots' g.n ∧
        TblRel (tierInt tb x d mkI).1 rows' mkI ∧ (tierInt tb x d mkI).1.der.toList.map dW = ders' ∧
        r.2.code = t.code ∧ r.2.globals = t.globals ∧ r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
        (∀ c, ¬ inR g c → ¬ inW W g.n c → r.2.memory c = t.memory c) ∧
        (g.C.toNat + 24 ≤ g.S.toNat → r.2.memory (g.C + 16) = t.memory (g.C + 16)) ∧
        KWat r.2 g W (g.n - 1))

theorem vresW_locals {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {hwd : ι → BitVec 64} {mkI : Nat → ι} {tb : Tbl α ι δ} {g : VGeo} {x : α} {d : δ} {W : BitVec 64}
    {r1 : Option (PanSemResultExact 64)} {st : PanSemStateFiniteExact 64 σ} (L : HolFiniteMapExact MlS (ValueHOL 64))
    (h : VResW t enc dW hwd mkI tb g x d W (r1, st)) : VResW t enc dW hwd mkI tb g x d W (r1, { st with locals := L }) := by
  rcases h with h | ⟨hr, rows', ders', slots', hu', hT, hi, hrel, hd, c1, c2, c3, c4, c5, c6, c7⟩
  · exact Or.inl h
  · exact Or.inr ⟨hr, rows', ders', slots', hu', vt_of_eq hT rfl rfl, hi, hrel, hd, c1, c2, c3, c4, c5, c6,
      kwat_congr c7 (fun _ => rfl) rfl⟩

theorem internVW_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K : BitVec 64)
    (hn : g.n = 2 ^ g.b) (hb : g.b ≤ 56) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hT : VT t enc rows ders slots g hu) (hinv : Inv (α := α) (homeV enc g.b) rows slots g.n)
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (ldv : t.locals.lookup lDv = some (.val (.word (dW d).1)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base)))
    (h2 : ∀ y, (enc y).length = 2) (W : BitVec 64) (hWe : W = g.KH + BitVec.ofNat 64 (8 * g.kcap))
    (lkw : t.locals.lookup lKw = some (.val (.word W))) (hkw : KWat t g W (g.n - 1))
    (hWov : W.toNat + 16 * g.n ≤ 2 ^ 64) (hKoutW : ∀ i, i < 2 → ¬ inW W g.n (K + BitVec.ofNat 64 (8 * i))) :
    VResW t enc dW hwd mkI tb g x d W (evaluateHOLFiniteState t internVW) := by
  have hn56 : g.n ≤ 2 ^ 56 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  have hpos : 0 < g.n := hinv.pos
  let hx := homeV enc g.b x
  have hxn : hx < g.n := hinv.home_lt x
  -- the scratch locals
  unfold internVW
  obtain ⟨L1, e1⟩ := dec_word' t lWa (vv lK) K _ (eval_vv t lK _ lK')
  rw [e1]; apply vresW_locals
  let t1 := setVarHOLFinite lWa (.val (.word K)) t
  obtain ⟨L2, e2⟩ := dec_word' t1 lWb (.const 0) 0 _ (eval_const t1 0)
  rw [e2]; apply vresW_locals
  let t2 := setVarHOLFinite lWb (.val (.word 0)) t1
  obtain ⟨L3, e3⟩ := dec_word' t2 lWn (vv lL) _ _ (eval_vv t2 lL _ (by lk [t2, t1]; exact ll))
  rw [e3]; apply vresW_locals
  let t3 := setVarHOLFinite lWn (.val (.word (BitVec.ofNat 64 (enc x).length))) t2
  obtain ⟨L4, e4⟩ := dec_word' t3 lWeq (.const 0) 0 _ (eval_const t3 0)
  rw [e4]; apply vresW_locals
  let t4 := setVarHOLFinite lWeq (.val (.word 0)) t3
  obtain ⟨L5, e5⟩ := dec_word' t4 lWg (.const 1) 1 _ (eval_const t4 1)
  rw [e5]; apply vresW_locals
  let t5 := setVarHOLFinite lWg (.val (.word 1)) t4
  obtain ⟨L6, e6⟩ := dec_word' t5 lWh (.const 0) 0 _ (eval_const t5 0)
  rw [e6]; apply vresW_locals
  let t6 := setVarHOLFinite lWh (.val (.word 0)) t5
  have l6 : ∀ y, y ≠ lWh → y ≠ lWg → y ≠ lWeq → y ≠ lWn → y ≠ lWb → y ≠ lWa →
      t6.locals.lookup y = t.locals.lookup y := by
    intro y a1 a2 a3 a4 a5 a6; lk [t6, t5, t4, t3, t2, t1]
  -- hashing
  rcases hashLoop_spec t6 K (enc x) (by omega) hK (by lk [t6, t5, t4, t3, t2, t1])
      (by lk [t6, t5, t4, t3]) (by lk [t6]) (by lk [t6, t5]) with hs | ⟨hn1, hHI, hwh⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  generalize hh : evaluateHOLFiniteState t6 hashLoop = hst at hn1 hHI hwh
  obtain ⟨h1r, h1⟩ := hst
  simp only at hn1 hHI hwh; subst hn1
  rw [seq_normal _ hh]
  obtain ⟨hm1, hd1, hc1, hg1, ht1, hfr1, k1, _, hwa1, hwn1, hbr1⟩ := hHI
  have hwg1 : ∃ z, h1.locals.lookup lWg = some (.val (.word z)) := by
    rcases hbr1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ⟨_, h⟩
  have k1' : ∀ y, y ≠ lWh → y ≠ lWg → y ≠ lWn → y ≠ lWa → h1.locals.lookup y = t6.locals.lookup y :=
    fun y a1 a2 a3 a4 => hfr1 y a4 a3 a1 a2
  have lM1 : h1.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))) := by
    rw [k1' _ (by decide) (by decide) (by decide) (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact lm
  have hJv : @evalHOLExact 64 σ _ h1.toExact (fun a => Classical.propDecidable (h1.memaddrs a))
      (.op .and [vv lWh, vv lM]) = some (.val (.word (BitVec.ofNat 64 hx))) := by
    simp [vv, evalHOLExact, evalListHOLExact, hwh, lM1, wordOpHOL, wordOp, valueIsWord, valueWord]
    rw [show (g.n - 1) = 2 ^ g.b - 1 by rw [hn]]
    show _ &&& (_ &&& (18446744073709551615#64)) = _
    rw [show (18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes, mask_home _ _ hb]
    rfl
  obtain ⟨L7, e7⟩ := dec_word' h1 lJ _ _ _ hJv
  rw [e7]; apply vresW_locals
  let u1 := setVarHOLFinite lJ (.val (.word (BitVec.ofNat 64 hx))) h1
  obtain ⟨L8, e8⟩ := dec_word' u1 lC (.op .add [vv lM, .const 1]) (BitVec.ofNat 64 g.n) _
    (by rw [eval_add2 u1 _ _ _ _ (eval_vv u1 lM _ (by lk [u1]; exact lM1)) (eval_const u1 1)]
        congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
  rw [e8]; apply vresW_locals
  let u2 := setVarHOLFinite lC (.val (.word (BitVec.ofNat 64 g.n))) u1
  obtain ⟨L9, e9⟩ := dec_word' u2 lG (.const 1) 1 _ (eval_const u2 1)
  rw [e9]; apply vresW_locals
  let u3 := setVarHOLFinite lG (.val (.word 1)) u2
  obtain ⟨L10, e10⟩ := dec_word' u3 lRes (.const 0) 0 _ (eval_const u3 0)
  rw [e10]; apply vresW_locals
  let u4 := setVarHOLFinite lRes (.val (.word 0)) u3
  obtain ⟨L11, e11⟩ := dec_word' u4 lV (.const 0) 0 _ (eval_const u4 0)
  rw [e11]; apply vresW_locals
  let u5 := setVarHOLFinite lV (.val (.word 0)) u4
  -- lookups of the inputs in `u5`, through the hash's frame
  have back : ∀ y, y ∉ scr → y ≠ lWh → u5.locals.lookup y = t.locals.lookup y := by
    intro y hy hh'
    simp only [scr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := hy
    lk [u5, u4, u3, u2, u1]
    rw [k1' y hh' n10 n8 n6]; lk [t6, t5, t4, t3, t2, t1]
  have hmem5 : u5.memory = t.memory := hm1
  have hd5 : u5.memaddrs = t.memaddrs := hd1
  have hT5 : VT u5 enc rows ders slots g hu := vt_of_eq hT hmem5 hd5
  have hK5 : Words u5 K (enc x) := fun k hk => by rw [hmem5, hd5]; exact hK k hk
  let ans := probeR rows slots g.n x g.n hx
  have hB5 : Base u5 u5 g.n g.S g.R K (enc x).length :=
    ⟨rfl, rfl, rfl, rfl, rfl, by rw [back _ (by decide) (by decide)]; exact ls,
      by rw [back _ (by decide) (by decide)]; exact lr, by rw [back _ (by decide) (by decide)]; exact lm,
      by rw [back _ (by decide) (by decide)]; exact lK', by rw [back _ (by decide) (by decide)]; exact ll,
      fun _ _ => rfl, fun y hy => by
        simp only [cscr, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, by lk [u5, u4, u3, u2, u1]; exact hwa1⟩
        · exact ⟨0, by lk [u5, u4, u3, u2, u1]; rw [k1' _ (by decide) (by decide) (by decide) (by decide)]; lk [t6, t5, t4, t3, t2]⟩
        · exact ⟨_, by lk [u5, u4, u3, u2, u1]; exact hwn1⟩
        · exact ⟨0, by lk [u5, u4, u3, u2, u1]; rw [k1' _ (by decide) (by decide) (by decide) (by decide)]; lk [t6, t5, t4]⟩
        · obtain ⟨z, hz⟩ := hwg1; exact ⟨z, by lk [u5, u4, u3, u2, u1]; exact hz⟩⟩
  have hI : LInv u5 enc rows slots g.n g.S g.R K x ans u5 :=
    ⟨hB5, g.n, hx, hxn, by lk [u5, u4, u3, u2, u1], by lk [u5, u4, u3, u2, u1], ⟨0, by lk [u5]⟩,
      Or.inl ⟨by lk [u5, u4, u3, u2, u1], by lk [u5, u4, u3, u2, u1], rfl, Nat.le_refl _⟩⟩
  obtain ⟨a0, a1, hxa⟩ : ∃ a0 a1 : BitVec 64, enc x = [a0, a1] := by
    match enc x, h2 x with
    | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
  have hKt : Words t K [a0, a1] := hxa ▸ hK
  obtain ⟨kt0, kt1⟩ := words2_mem hKt
  have kdt0 : t.memaddrs K := by have := (hKt 0 (by simp)).1; simpa using this
  have kdt1 : t.memaddrs (K + 8) := (hKt 1 (by simp)).1
  have hwl5 : u5.locals.lookup lKw = some (.val (.word W)) := by rw [back _ (by decide) (by decide)]; exact lkw
  have hside5 : SideOK u5 enc rows slots g.n W := sideok_congr (kwat_sideok hT h2 hkw) hmem5 hd5
  rcases probeWLoop_spec u5 enc rows slots g.n g.b g.S g.R K W x ans a0 a1 hn (by omega) hT5.vmem hxa
      (by rw [hd5]; exact kdt0) (by rw [hd5]; exact kdt1) (by rw [hmem5]; exact kt0) (by rw [hmem5]; exact kt1)
      hwl5 hside5 hinv.named hinj u5 hI
    with hs | ⟨hn6, hI6, hg6⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  generalize hp : evaluateHOLFiniteState u5 probeWLoop = pst at hn6 hI6 hg6
  obtain ⟨p1, u⟩ := pst
  simp only at hn6 hI6 hg6; subst hn6
  rw [seq_normal _ hp]
  obtain ⟨hB6, f, j, hj, hC6, hJ6, hV6, br⟩ := hI6
  obtain ⟨_, hres6, hemp, hfull⟩ := br.resolve_left (fun ⟨hg, _⟩ => by rw [hg6] at hg; cases hg)
  have hprobe := probeR_toOpt rows slots g.n x g.n hx
  have hfind := find_probe (homeV enc g.b) tb rows slots g.n mkI hrel hinv x
  have uback : ∀ y, y ∉ scr → y ≠ lWh → u.locals.lookup y = t.locals.lookup y := fun y hy hh' => by
    rw [hB6.fr y hy]; exact back y hy hh'
  have hmu : u.memory = t.memory := by rw [hB6.mem, hmem5]
  have hdu : u.memaddrs = t.memaddrs := by rw [hB6.addrs, hd5]
  have hcu : u.code = t.code := by rw [hB6.code]; exact hc1
  have hgu : u.globals = t.globals := by rw [hB6.globals]; exact hg1
  have htu : u.topAddr = t.topAddr := by rw [hB6.top]; exact ht1
  have hlhb : u.locals.lookup lHb = some (.val (.word base)) := by rw [uback _ (by decide) (by decide)]; exact lhb
  cases hto : ans.toOpt with
  | some i =>
    rw [hto] at hres6
    simp only [Option.map_some, Option.getD_some] at hres6
    have hi : rows[i]? = some x := (probe_correct (homeV enc g.b) rows slots g.n hinv x).1 i (by rw [← hprobe]; exact hto)
    have hil : i < rows.length := (List.getElem?_eq_some_iff.mp hi).1
    have hcapl := hT.le
    have hne : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.cmp .notEqual (vv lRes) (.const 0)) = some (.val (.word 1)) := by
      rw [ConsLoop.eval_cmp_of u .notEqual _ _ _ 0 (eval_vv u lRes _ hres6) (eval_const u 0)]
      have : ¬ BitVec.ofNat 64 (i + 1) = 0 := fun e => by have := congrArg BitVec.toNat e; simp at this; omega
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact this
    rw [ite_word u _ _ _ _ hne]
    simp only [ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true, ↓reduceIte]
    have hw : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (hE (.op .sub [vv lRes, .const 1])) = some (.val (.word (hwd (mkI i)))) := by
      rw [hmk i (by omega)]
      unfold hE
      rw [eval_add2 u _ _ _ _ (eval_vv u lHb _ hlhb) (eval_sub2 u _ _ _ _ (eval_vv u lRes _ hres6) (eval_const u 1))]
      congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
    have eret : evaluateHOLFiniteState u (.return (hE (.op .sub [vv lRes, .const 1]))) =
        (some (.returned (.val (.word (hwd (mkI i))))), emptyLocalsHOLFinite u) := by
      rw [evaluateHOLFiniteState_eq_evaluate_def]; simp only [hw]; simp [shapeOfHOLExact]
    rw [eret]
    have hfi : tb.find? x = some (mkI i) := by rw [hfind, ← hprobe, hto]; rfl
    have htA : tierInt tb x d mkI = (tb, mkI i) := by simp only [tierInt, hfi]
    unfold VResW; rw [htA]
    exact Or.inr ⟨rfl, rows, ders, slots, hu, vt_of_eq hT hmu hdu, hinv, hrel, hder,
      hcu, hgu, hdu, htu,
      fun c _ _ => by rw [show (emptyLocalsHOLFinite u).memory = u.memory from rfl, hmu],
      fun _ => by rw [show (emptyLocalsHOLFinite u).memory = u.memory from rfl, hmu],
      kwat_congr hkw (fun c => by rw [show (emptyLocalsHOLFinite u).memory = u.memory from rfl, hmu]) hdu⟩
  | none =>
    rw [hto] at hres6
    simp only [Option.map_none, Option.getD_none] at hres6
    have hne : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.cmp .notEqual (vv lRes) (.const 0)) = some (.val (.word 0)) := by
      rw [ConsLoop.eval_cmp_of u .notEqual _ _ _ 0 (eval_vv u lRes _ hres6) (eval_const u 0)]
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [ite_word u _ _ _ _ hne]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hce : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.cmp .equal (vv lC) (.const 0)) = some (.val (.word (bw (BitVec.ofNat 64 f = 0)))) := by
      rw [ConsLoop.eval_cmp_of u .equal _ _ _ 0 (eval_vv u lC _ hC6) (eval_const u 0)]
      by_cases h : BitVec.ofNat 64 f = 0 <;> simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [ite_word u _ _ _ _ hce]
    by_cases hf0 : BitVec.ofNat 64 f = 0
    · simp only [bw, hf0, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
      exact Or.inl (hang_stop u)
    simp only [bw, hf0, ↓reduceIte, ne_eq, not_true_eq_false]
    have hnf : ans ≠ .full := fun e => hf0 (by rw [hfull.mp e]; rfl)
    obtain ⟨j0, hans⟩ : ∃ j0, ans = .empty j0 := by
      revert hto hnf; cases ans with
      | hit i => intro h; cases h
      | empty j0 => intro _ _; exact ⟨j0, rfl⟩
      | full => intro _ h; exact absurd rfl h
    have hjj : j0 = j := hemp j0 hans
    have hcnt : u.memaddrs g.C ∧ u.memory g.C = .word (BitVec.ofNat 64 rows.length) := by
      rw [hmu, hdu]; exact hT.cnt
    have hld : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.load .one (vv lC0)) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
      rw [eval_load_word u _ _ (eval_vv u lC0 _ (by rw [uback _ (by decide) (by decide)]; exact lc)) hcnt.1, hcnt.2]
    obtain ⟨L12, e12⟩ := dec_word' u lI _ _ _ hld
    rw [e12]; apply vresW_locals
    let w0 := setVarHOLFinite lI (.val (.word (BitVec.ofNat 64 rows.length))) u
    have wback : ∀ y, y ∉ scr → y ≠ lWh → y ≠ lI → w0.locals.lookup y = t.locals.lookup y := by
      intro y h1 h2 h3; lk [w0]; exact uback y h1 h2
    have hxr : x ∉ rows := (probe_correct (homeV enc g.b) rows slots g.n hinv x).2.mp (by rw [← hprobe]; exact hto)
    -- the side key's two stores
    have hWn : W.toNat = g.KH.toNat + 8 * g.kcap := by rw [hWe]; exact tn _ _ hT.layK
    have sjN : ∀ j', j' < g.n → (W + BitVec.ofNat 64 (16 * j')).toNat = W.toNat + 16 * j' := fun j' hj' =>
      tn _ _ (by omega)
    have sjN8 : ∀ j', j' < g.n → (W + BitVec.ofNat 64 (16 * j') + 8).toNat = W.toNat + 16 * j' + 8 := fun j' hj' => by
      rw [tn8 _ (by rw [sjN j' hj']; omega), sjN j' hj']
    have sj := sjN j hj
    have sj8 := sjN8 j hj
    have notR : ∀ c, inR g c → c ≠ W + BitVec.ofNat 64 (16 * j) ∧ c ≠ W + BitVec.ofNat 64 (16 * j) + 8 := fun c hc =>
      ⟨fun e => by have := hc.2; rw [e, sj] at this; omega, fun e => by have := hc.2; rw [e, sj8] at this; omega⟩
    have sideNR : ∀ j', j' < g.n → ¬ inR g (W + BitVec.ofNat 64 (16 * j')) ∧ ¬ inR g (W + BitVec.ofNat 64 (16 * j') + 8) :=
      fun j' hj' => ⟨fun hc => by have := hc.2; rw [sjN j' hj'] at this; omega,
        fun hc => by have := hc.2; rw [sjN8 j' hj'] at this; omega⟩
    have nKj : ∀ k, k < 2 → K + BitVec.ofNat 64 (8 * k) ≠ W + BitVec.ofNat 64 (16 * j) ∧
        K + BitVec.ofNat 64 (8 * k) ≠ W + BitVec.ofNat 64 (16 * j) + 8 := fun k hk =>
      ⟨fun e => hKoutW k hk ⟨by rw [e, sj]; omega, by rw [e, sj]; omega⟩,
       fun e => hKoutW k hk ⟨by rw [e, sj8]; omega, by rw [e, sj8]; omega⟩⟩
    have ne8 : W + BitVec.ofNat 64 (16 * j) ≠ W + BitVec.ofNat 64 (16 * j) + 8 := fun e => by
      have := congrArg BitVec.toNat e; rw [sj8, sj] at this; omega
    have lK0 : w0.locals.lookup lK = some (.val (.word K)) := by lk [w0]; exact hB6.k
    have lJ0 : w0.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))) := by lk [w0]; exact hJ6
    have lW0 : w0.locals.lookup lKw = some (.val (.word W)) := by
      rw [wback _ (by decide) (by decide) (by decide)]; exact lkw
    have hkd : w0.memaddrs (W + BitVec.ofNat 64 (16 * j)) ∧ w0.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8) := by
      show u.memaddrs _ ∧ u.memaddrs _; rw [hdu]; exact hkw.1 j (by omega)
    have ldK0 : @evalHOLExact 64 σ _ w0.toExact (fun a => Classical.propDecidable (w0.memaddrs a))
        (.load .one (vv lK)) = some (.val (.word a0)) := by
      rw [eval_load_word w0 _ _ (eval_vv w0 lK _ lK0) (by show u.memaddrs _; rw [hdu]; exact kdt0)]
      show some (ValueHOL.val (u.memory K)) = _; rw [hmu, kt0]
    have e_s1 := store_word w0 kwAddr (.load .one (vv lK)) _ _ (eval_kwAddr w0 W j lW0 lJ0) ldK0 hkd.1
    let w1a : PanSemStateFiniteExact 64 σ :=
      { w0 with memory := fun c => if c = W + BitVec.ofNat 64 (16 * j) then .word a0 else w0.memory c }
    have nK1 : K + 8 ≠ W + BitVec.ofNat 64 (16 * j) := (nKj 1 (by decide)).1
    have ldK1 : @evalHOLExact 64 σ _ w1a.toExact (fun a => Classical.propDecidable (w1a.memaddrs a))
        (.load .one (.op .add [vv lK, .const 8])) = some (.val (.word a1)) := by
      rw [eval_load_word w1a _ _ (eval_add8 w1a _ _ (eval_vv w1a lK _ lK0)) (by show u.memaddrs _; rw [hdu]; exact kdt1)]
      show some (ValueHOL.val (if _ = _ then _ else _)) = _
      rw [if_neg nK1]; show some (ValueHOL.val (u.memory _)) = _; rw [hmu, kt1]
    have e_s2 := store_word w1a _ _ _ _ (eval_add8 w1a _ _ (eval_kwAddr w1a W j lW0 lJ0)) ldK1 hkd.2
    let w1 : PanSemStateFiniteExact 64 σ :=
      { w1a with memory := fun c => if c = W + BitVec.ofNat 64 (16 * j) + 8 then .word a1 else w1a.memory c }
    have eS : evaluateHOLFiniteState w0 kwStores = (none, w1) := by
      unfold kwStores; rw [seq_normal _ e_s1, e_s2]
    rw [seq_normal _ eS]
    have hw1m : ∀ c, c ≠ W + BitVec.ofNat 64 (16 * j) → c ≠ W + BitVec.ofNat 64 (16 * j) + 8 →
        w1.memory c = t.memory c := by
      intro c h1 h2'
      show (if _ then _ else if _ then _ else u.memory c) = _; rw [if_neg h2', if_neg h1, hmu]
    have w1back : ∀ y, y ∉ scr → y ≠ lWh → y ≠ lI → w1.locals.lookup y = t.locals.lookup y := wback
    rcases ins_spec w1 g enc rows ders slots hu x (dW d).1 (dW d).2 K j (vt_frame hT (fun c hc => hw1m c (notR c hc).1 (notR c hc).2) hdu) hj hcap hn56
        (fun k hk => by
          have hk2 : k < 2 := by rw [← h2 x]; exact hk
          refine ⟨by show u.memaddrs _; rw [hdu]; exact (hK k hk).1, ?_⟩
          rw [hw1m _ (nKj k hk2).1 (nKj k hk2).2]; exact (hK k hk).2) hKl hKout
        (by rw [w1back _ (by decide) (by decide) (by decide)]; exact lc)
        (by rw [w1back _ (by decide) (by decide) (by decide)]; exact lcap)
        (by show w0.locals.lookup _ = _; lk [w0]; exact hB6.r) (by rw [w1back _ (by decide) (by decide) (by decide)]; exact ld)
        (by show w0.locals.lookup _ = _; lk [w0]; exact hB6.s) (by show w0.locals.lookup _ = _; lk [w0]; exact hJ6) (by show w0.locals.lookup _ = _; lk [w0]; exact hB6.k) (by show w0.locals.lookup _ = _; lk [w0]; exact hB6.l)
        (by rw [w1back _ (by decide) (by decide) (by decide)]; exact ldv)
        (by rw [w1back _ (by decide) (by decide) (by decide)]; exact ldv2)
        (by rw [w1back _ (by decide) (by decide) (by decide)]; exact lke)
        (fun y hy => by
          have : y ≠ lI := fun e => by subst e; revert hy; decide
          obtain ⟨z, hz⟩ := hB6.cw y hy; exact ⟨z, by show w0.locals.lookup _ = _; lk [w0]; exact hz⟩)
      with hs | ⟨hn7, hlt, hVT, hd7, hc7, hg7, ht7, hm7, hl7, hC7⟩
    · exact Or.inl (seq_stop _ _ _ hs)
    generalize hiw : evaluateHOLFiniteState w1 insBody = ist at hn7 hVT hd7 hc7 hg7 ht7 hm7 hl7 hC7
    obtain ⟨i1, w⟩ := ist
    simp only at hn7 hVT hd7 hc7 hg7 ht7 hm7 hl7 hC7; subst hn7
    rw [seq_normal _ hiw]
    have wI : w.locals.lookup lI = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
      rw [hl7 _ (by simp) (by decide)]; show w0.locals.lookup _ = _; lk [w0]
    have wHb : w.locals.lookup lHb = some (.val (.word base)) := by
      rw [hl7 _ (by simp) (by decide), w1back _ (by decide) (by decide) (by decide)]; exact lhb
    have hw : @evalHOLExact 64 σ _ w.toExact (fun a => Classical.propDecidable (w.memaddrs a)) (hE (vv lI)) =
        some (.val (.word (hwd (mkI rows.length)))) := by
      rw [hmk _ (by omega)]; unfold hE; rw [eval_add2 w _ _ _ _ (eval_vv w lHb _ wHb) (eval_vv w lI _ wI)]
    have eret : evaluateHOLFiniteState w (.return (hE (vv lI))) =
        (some (.returned (.val (.word (hwd (mkI rows.length))))), emptyLocalsHOLFinite w) := by
      rw [evaluateHOLFiniteState_eq_evaluate_def]; simp only [hw]; simp [shapeOfHOLExact]
    rw [eret]
    have hfi : tb.find? x = none := by rw [hfind, ← hprobe, hto]; rfl
    have hsz : tb.size = rows.length := by show tb.nodes.size = _; rw [← hrel.1, Array.length_toList]
    have htA : tierInt tb x d mkI = (tb.push x d (mkI rows.length), mkI rows.length) := by
      simp only [tierInt, hfi, hsz]
    have hpe : probeR rows slots g.n x g.n (at_ g.n hx 0) = .empty j0 := by
      rw [show at_ g.n hx 0 = hx by simp only [at_, Nat.add_zero]; exact Nat.mod_eq_of_lt hxn]; exact hans
    obtain ⟨d', hd', hjd⟩ := probeR_empty rows slots g.n hx x hpos g.n 0 j0 hpe
    have hinv' : Inv (α := α) (homeV enc g.b) (rows ++ [x]) (slots.set j (rows.length + 1)) g.n := by
      rw [← hjj, hjd]; exact insert_inv (homeV enc g.b) rows slots g.n hinv x hxr d' hd'
    have hwd : (emptyLocalsHOLFinite w).memaddrs = t.memaddrs := hd7.trans hdu
    have hwm : ∀ c, ¬ inR g c → (emptyLocalsHOLFinite w).memory c = w1.memory c := fun c hc => hm7 c hc
    have hSw := sideok_ins (u := emptyLocalsHOLFinite w) (kwat_sideok hT h2 hkw) hinv.named x a0 a1 hxa j hj hwd
      (hkw.1 j (by omega))
      (by rw [hwm _ (sideNR j hj).1]; show (if _ then _ else if _ then _ else _) = _; rw [if_neg ne8, if_pos rfl])
      (by rw [hwm _ (sideNR j hj).2]; show (if _ then _ else _) = _; rw [if_pos rfl])
      (fun j' hj' hne => by
        have d0 : W + BitVec.ofNat 64 (16 * j') ≠ W + BitVec.ofNat 64 (16 * j) := fun e => by
          have := congrArg BitVec.toNat e; rw [sjN j' hj', sj] at this; omega
        have d1 : W + BitVec.ofNat 64 (16 * j') ≠ W + BitVec.ofNat 64 (16 * j) + 8 := fun e => by
          have := congrArg BitVec.toNat e; rw [sjN j' hj', sj8] at this; omega
        have d2 : W + BitVec.ofNat 64 (16 * j') + 8 ≠ W + BitVec.ofNat 64 (16 * j) := fun e => by
          have := congrArg BitVec.toNat e; rw [sjN8 j' hj', sj] at this; omega
        have d3 : W + BitVec.ofNat 64 (16 * j') + 8 ≠ W + BitVec.ofNat 64 (16 * j) + 8 := fun e => by
          have := congrArg BitVec.toNat e; rw [sjN8 j' hj', sj8] at this; omega
        exact ⟨by rw [hwm _ (sideNR j' hj').1, hw1m _ d0 d1], by rw [hwm _ (sideNR j' hj').2, hw1m _ d2 d3]⟩)
    have hC16 : g.C.toNat + 24 ≤ g.S.toNat → inR g (g.C + 16) := fun h24 => by
      have e : (g.C + 16).toNat = g.C.toNat + 16 := by
        rw [BitVec.toNat_add]; have := hT.layS; have := hT.layR; have := hT.layD; have := hT.layK; simp; omega
      have := hT.layS; have := hT.layR; have := hT.layD
      exact ⟨by rw [e]; omega, by rw [e]; omega⟩
    unfold VResW; rw [htA]
    refine Or.inr ⟨rfl, rows ++ [x], ders ++ [((dW d).1, (dW d).2)], slots.set j (rows.length + 1), hu + (enc x).length,
      vt_of_eq hVT rfl rfl, hinv', push_rel tb rows mkI hrel x d hxr, by simp [Tbl.push, ← hder], hc7.trans hcu,
      hg7.trans hgu, hd7.trans hdu, ht7.trans htu, fun c hc hw => by
        rw [hwm c hc]
        exact hw1m c (fun e => hw ⟨by rw [e, sj]; omega, by rw [e, sj]; omega⟩)
          (fun e => hw ⟨by rw [e, sj8]; omega, by rw [e, sj8]; omega⟩),
      fun h24 => by
        rw [show (emptyLocalsHOLFinite w).memory = w.memory from rfl, hC7 h24]
        exact hw1m _ (notR _ (hC16 h24)).1 (notR _ (hC16 h24)).2,
      sideok_kwat (vt_of_eq hVT rfl rfl) h2 hSw hinv'.named hinv'.pos
        (fun j' hj' => by rw [hwd]; exact hkw.1 j' hj')⟩

end

end ConPanqueque.V
