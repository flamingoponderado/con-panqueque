import ConPanqueque.V.Decode
import ConPanqueque.V.TwoA
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Reading an app row's derived value from its record

An app row's derived pair is in its 32-byte record, `KH + 32·i + 16` (`V/InsA.lean`, `KD`), not in the
derived array. `derReadA g` reads it there: the record is `top − ((count − i) << 5)` (`KA`). `derReadE g`
is the node store's read: `derReadA` for tag 4 (apps), `derRead` for the other tags. `derReadCA`/`derReadCE`
are the checked forms (out of range halts).
-/

namespace ConPanqueque.V

/-- The address `top − ((count − di) << 5) + off`: row `di`'s record word at `off`. -/
def recE (off : Nat) : ExpHOL 64 :=
  .op .add [.op .sub [.load .one (.op .add [vv lDc, .const 8]), .shift .lsl (.op .sub [vv lDn, vv lDi]) (.const 5)],
    .const (BitVec.ofNat 64 off)]

def derReadA (g : MlS) : ProgHOL 64 :=
  .dec lDc .one (ldwV g 3) (.dec lDn .one (.load .one (vv lDc))
   (.ite (.cmp .lower (vv lDi) (vv lDn))
     (.seq (.assign .local lDo1 (.load .one (recE 16))) (.assign .local lDo2 (.load .one (recE 24))))
     (.seq (.assign .local lDo1 (.const 0)) (.assign .local lDo2 (.const 0)))))

def derReadCA (g : MlS) : ProgHOL 64 :=
  .dec lDc .one (ldwV g 3) (.dec lDn .one (.load .one (vv lDc))
   (.ite (.cmp .lower (vv lDi) (vv lDn))
     (.seq (.assign .local lDo1 (.load .one (recE 16))) (.assign .local lDo2 (.load .one (recE 24))))
     hang))

def derReadE (g : MlS) : ProgHOL 64 := .ite (.cmp .equal (vv lDg) (.const 4)) (derReadA g) (derRead g)
def derReadCE (g : MlS) : ProgHOL 64 := .ite (.cmp .equal (vv lDg) (.const 4)) (derReadCA g) (derReadC g)

/-- A store's derived read at base kind `kb`: the node store (`kb = 9`) reads apps from their records. -/
def derReadK (kb : Nat) (g : MlS) : ProgHOL 64 := if kb = 9 then derReadE g else derRead g
def derReadCK (kb : Nat) (g : MlS) : ProgHOL 64 := if kb = 9 then derReadCE g else derReadC g

theorem derReadK_ne {kb : Nat} (h : kb ≠ 9) (g : MlS) : derReadK kb g = derRead g := by simp [derReadK, h]
theorem derReadCK_ne {kb : Nat} (h : kb ≠ 9) (g : MlS) : derReadCK kb g = derReadC g := by simp [derReadCK, h]

section
variable {σ : Type}

theorem derReadE_tag (t : PanSemStateFiniteExact 64 σ) (g : MlS) (tag : Nat) (htg : tag < 2 ^ 32)
    (hdg : t.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag)))) :
    evaluateHOLFiniteState t (derReadE g) =
      if tag = 4 then evaluateHOLFiniteState t (derReadA g) else evaluateHOLFiniteState t (derRead g) := by
  unfold derReadE
  rw [ite_word t _ _ _ _ (ConsLoop.eval_cmp_of t .equal _ _ _ 4 (eval_vv t lDg _ hdg) (eval_const t 4))]
  by_cases h : tag = 4
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have hne : ¬ BitVec.ofNat 64 tag = (4 : BitVec 64) := by
      intro e; have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt _ (by omega)] at this; exact h this
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h]; intro e; exact absurd e hne

theorem derReadCE_tag (t : PanSemStateFiniteExact 64 σ) (g : MlS) (tag : Nat) (htg : tag < 2 ^ 32)
    (hdg : t.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag)))) :
    evaluateHOLFiniteState t (derReadCE g) =
      if tag = 4 then evaluateHOLFiniteState t (derReadCA g) else evaluateHOLFiniteState t (derReadC g) := by
  unfold derReadCE
  rw [ite_word t _ _ _ _ (ConsLoop.eval_cmp_of t .equal _ _ _ 4 (eval_vv t lDg _ hdg) (eval_const t 4))]
  by_cases h : tag = 4
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have hne : ¬ BitVec.ofNat 64 tag = (4 : BitVec 64) := by
      intro e; have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt _ (by omega)] at this; exact h this
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h]; intro e; exact absurd e hne

variable {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] [Inhabited δ]

/-- The record address of row `i`, from the table's count and top words. -/
theorem eval_recE (s : PanSemStateFiniteExact 64 σ) (g : VGeo) (n i off : Nat) (hn : n < 2 ^ 30) (hi : i < n)
    (_hoff : off < 32) (htop : s.memaddrs (g.C + 8) ∧ s.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (32 * n)))
    (lc : s.locals.lookup lDc = some (.val (.word g.C)))
    (ln : s.locals.lookup lDn = some (.val (.word (BitVec.ofNat 64 n))))
    (li : s.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (recE off) =
      some (.val (.word (g.KH + BitVec.ofNat 64 (32 * i + off)))) := by
  have l1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.load .one (.op .add [vv lDc, .const 8])) = some (.val (.word (g.KH + BitVec.ofNat 64 (32 * n)))) := by
    rw [eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s lDc _ lc) (eval_const s 8)) htop.1, htop.2]
  unfold recE
  rw [eval_add2 s _ _ _ _ (eval_sub2 s _ _ _ _ l1
    (eval_shl s _ 5 _ (eval_sub2 s _ _ _ _ (eval_vv s lDn _ ln) (eval_vv s lDi _ li)) (by decide))) (eval_const s _)]
  congr 3
  have es : BitVec.ofNat 64 n - BitVec.ofNat 64 i = BitVec.ofNat 64 (n - i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    omega
  rw [es, show (5 : BitVec 64).toNat = 5 from rfl, shl_ofNat _ _ (by omega),
    show 2 ^ 5 * (n - i) = 32 * (n - i) by omega,
    show BitVec.ofNat 64 (32 * n) = BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (32 * (n - i)) by
      rw [← BitVec.ofNat_add]; congr 1; omega,
    ← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The record read's in-range arm: both derived words from the record. -/
theorem recRead (s : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (g : VGeo) (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (hu : Nat) (mkI : Nat → ι) (i : Nat) (w1 w2 : BitVec 64)
    (hR : TierRepV s enc dW g tb rows ders slots hu mkI) (hKA : KA s g) (hKD : KD s g (tb.der.toList.map dR))
    (hcap : g.cap < 2 ^ 30) (h : i < rows.length)
    (lc : s.locals.lookup lDc = some (.val (.word g.C)))
    (ln : s.locals.lookup lDn = some (.val (.word (BitVec.ofNat 64 rows.length))))
    (li : s.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i))))
    (hw1 : s.locals.lookup lDo1 = some (.val (.word w1))) (hw2 : s.locals.lookup lDo2 = some (.val (.word w2))) :
    evaluateHOLFiniteState s (.seq (.assign .local lDo1 (.load .one (recE 16))) (.assign .local lDo2 (.load .one (recE 24)))) =
      (none, setVarHOLFinite lDo2 (.val (.word (dR (tb.derAt i)).2))
        (setVarHOLFinite lDo1 (.val (.word (dR (tb.derAt i)).1)) s)) := by
  obtain ⟨b', hT⟩ := hR.vtL
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have hle : rows.length ≤ g.cap := hT.le
  obtain ⟨n', hn', k1, k2, _⟩ := hKA
  have en : n' = rows.length := by
    have hcnt : s.memory g.C = .word (BitVec.ofNat 64 rows.length) := hT.cnt.2
    rw [k1] at hcnt; injection hcnt with e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)] at this; exact this
  subst en
  have h4 := hKD.1
  have hsz : tb.der.size = rows.length := by
    have := congrArg List.length hR.der; simp at this; rw [this, hT.dlen]
  have hix : i < tb.der.size := by rw [hsz]; exact h
  have hdl : i < (tb.der.toList.map dR).length := by simp; exact hix
  obtain ⟨m1, m2⟩ := hKD.2.1 i hdl
  have hdi : (tb.der.toList.map dR)[i] = dR (tb.derAt i) := by
    simp only [List.getElem_map, Array.getElem_toList, Tbl.derAt, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hix, Option.getD_some]
  rw [hdi] at m1 m2
  have hroom : ∀ k, k < g.kcap → s.memaddrs (g.KH + BitVec.ofNat 64 (8 * k)) := fun k hk => hT.hroom k hk
  have htop : s.memaddrs (g.C + 8) ∧ s.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (32 * rows.length)) :=
    ⟨hT.top.1, k2⟩
  have a16 : s.memaddrs (g.KH + BitVec.ofNat 64 (32 * i + 16)) := by
    have := hroom (4 * i + 2) (by omega)
    rw [show 8 * (4 * i + 2) = 32 * i + 16 by omega] at this; exact this
  have a24 : s.memaddrs (g.KH + BitVec.ofNat 64 (32 * i + 24)) := by
    have := hroom (4 * i + 3) (by omega)
    rw [show 8 * (4 * i + 3) = 32 * i + 24 by omega] at this; exact this
  rw [seq_normal _ (ConsLoop.assign_local s lDo1 _ (dR (tb.derAt i)).1 w1
    (by rw [eval_load_word s _ _ (eval_recE s g rows.length i 16 (by omega) h (by decide) htop lc ln li) a16, m1]) hw1)]
  let s1 := setVarHOLFinite lDo1 (.val (.word (dR (tb.derAt i)).1)) s
  exact ConsLoop.assign_local s1 lDo2 _ (dR (tb.derAt i)).2 w2
    (by rw [eval_load_word s1 _ _ (eval_recE s1 g rows.length i 24 (by omega) h (by decide) htop (by lk [s1]; exact lc)
      (by lk [s1]; exact ln) (by lk [s1]; exact li)) a24]; show some (ValueHOL.val (s.memory _)) = _; rw [m2])
    (by lk [s1]; exact hw2)

/-- The common frame of the record reads: after `dc`, `dn` restored, only `do1`, `do2` changed. -/
theorem recRestore (t : PanSemStateFiniteExact 64 σ) (vc vn : Option (ValueHOL 64)) (u : PanSemStateFiniteExact 64 σ)
    (a b : BitVec 64) (m : u.memory = t.memory) (d : u.memaddrs = t.memaddrs) (c : u.code = t.code)
    (gl : u.globals = t.globals) (ta : u.topAddr = t.topAddr) (ck : u.clock = t.clock) (be : u.be = t.be)
    (ffi : u.ffi = t.ffi) (ba : u.baseAddr = t.baseAddr) (st : u.structs = t.structs) (es : u.eshapes = t.eshapes)
    (sh : u.shMemaddrs = t.shMemaddrs)
    (ha : u.locals.lookup lDo1 = some (.val (.word a))) (hb : u.locals.lookup lDo2 = some (.val (.word b)))
    (fr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDc → y ≠ lDn → u.locals.lookup y = t.locals.lookup y)
    (hvc : vc = t.locals.lookup lDc) (hvn : vn = t.locals.lookup lDn) :
    ∃ L, ((none : Option (PanSemResultExact 64)),
        { ({ u with locals := HolFiniteMapExact.resVarEq u.locals (lDn, vn) } : PanSemStateFiniteExact 64 σ) with
          locals := HolFiniteMapExact.resVarEq (HolFiniteMapExact.resVarEq u.locals (lDn, vn)) (lDc, vc) }) =
        (none, { t with locals := L }) ∧
      L.lookup lDo1 = some (.val (.word a)) ∧ L.lookup lDo2 = some (.val (.word b)) ∧
      ∀ y, y ≠ lDo1 → y ≠ lDo2 → L.lookup y = t.locals.lookup y := by
  refine ⟨HolFiniteMapExact.resVarEq (HolFiniteMapExact.resVarEq u.locals (lDn, vn)) (lDc, vc), ?_, ?_, ?_, ?_⟩
  · obtain ⟨ul, ug, us, uc, ue, um, ud, ush, uck, ube, uffi, uba, uta⟩ := u
    simp only at m d c gl ta ck be ffi ba st es sh
    subst m d c gl ta ck be ffi ba st es sh; rfl
  · rw [lookup_resVar_other _ _ _ _ (by decide), lookup_resVar_other _ _ _ _ (by decide), ha]
  · rw [lookup_resVar_other _ _ _ _ (by decide), lookup_resVar_other _ _ _ _ (by decide), hb]
  · intro y y1 y2
    by_cases ec : y = lDc
    · subst ec; rw [lookup_resVar_same]; exact hvc
    rw [lookup_resVar_other _ _ _ _ ec]
    by_cases en : y = lDn
    · subst en; rw [lookup_resVar_same]; exact hvn
    rw [lookup_resVar_other _ _ _ _ en]; exact fr y y1 y2 ec en

/-- `derReadA`: an app row's derived pair from its record (zeros out of range), for the table's real
derived map `dR` (`KD`). -/
theorem derReadA_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (hdef : dR default = (0, 0)) (g : VGeo) (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (hu : Nat) (mkI : Nat → ι) (G base : BitVec 64) (gn : MlS) (i : Nat)
    (hR : TierRepV t enc dW g tb rows ders slots hu mkI) (hKA : KA t g) (hKD : KD t g (tb.der.toList.map dR))
    (hd : DescV t G g base) (hcap : g.cap < 2 ^ 30)
    (hg : t.locals.lookup gn = some (.val (.word G))) (_hgn : gn ≠ lDc)
    (hi : t.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i)))) (hil : i < 2 ^ 60)
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    ∃ L, evaluateHOLFiniteState t (derReadA gn) =
      (none, { t with locals := L }) ∧
      L.lookup lDo1 = some (.val (.word (dR (tb.derAt i)).1)) ∧
      L.lookup lDo2 = some (.val (.word (dR (tb.derAt i)).2)) ∧
      ∀ y, y ≠ lDo1 → y ≠ lDo2 → L.lookup y = t.locals.lookup y := by
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  obtain ⟨b', hT⟩ := hR.vtL
  have hle : rows.length ≤ g.cap := hT.le
  have hsz : tb.der.size = rows.length := by
    have := congrArg List.length hR.der; simp at this; rw [this, hT.dlen]
  unfold derReadA
  rw [dec_word_eq t lDc _ g.C _ (by
    rw [ldwV, eval_load_word t _ _ (eval_add2 t _ _ _ _ (eval_vv t gn _ hg) (eval_const t _)) (hd 3 (by decide)).1,
      (hd 3 (by decide)).2]; rfl)]
  let t1 := setVarHOLFinite lDc (.val (.word g.C)) t
  have hcn : @evalHOLExact 64 σ _ t1.toExact (fun a => Classical.propDecidable (t1.memaddrs a))
      (.load .one (vv lDc)) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [eval_load_word t1 _ _ (eval_vv t1 lDc _ (by lk [t1])) hT.cnt.1]
    show some (ValueHOL.val (t.memory _)) = _; rw [hT.cnt.2]
  rw [dec_word_eq t1 lDn _ _ _ hcn]
  let t2 := setVarHOLFinite lDn (.val (.word (BitVec.ofNat 64 rows.length))) t1
  have hcmp : @evalHOLExact 64 σ _ t2.toExact (fun a => Classical.propDecidable (t2.memaddrs a))
      (.cmp .lower (vv lDi) (vv lDn)) = some (.val (.word (bw (i < rows.length)))) := by
    rw [ConsLoop.eval_cmp_of t2 .lower _ _ _ _ (eval_vv t2 lDi _ (by lk [t2, t1]; exact hi))
      (eval_vv t2 lDn _ (lookup_setVar_same _ _ _))]
    have e : (BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length) ↔ i < rows.length := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : i < rows.length
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word t2 _ _ _ _ hcmp]
  by_cases h : i < rows.length
  · simp only [bw, h, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    rw [recRead t2 enc dW dR g tb rows ders slots hu mkI i w1 w2 (tierRepV_frame hR (fun _ _ => rfl) rfl)
      (ka_congr hKA (fun _ => rfl) rfl) (kd_mem hKD (fun _ _ _ => rfl) hT.layD hT.layK (by simp; omega)) hcap h
      (by lk [t2, t1]) (lookup_setVar_same _ _ _) (by lk [t2, t1]; exact hi) (by lk [t2, t1]; exact hw1)
      (by lk [t2, t1]; exact hw2)]
    exact recRestore t _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by lk [t2, t1]) (by lk)
      (fun y y1 y2 y3 y4 => by lk [t2, t1]) rfl (by lk [t1])
  · simp only [bw, h, ↓reduceIte, ne_eq, not_true_eq_false]
    have hdi : dR (tb.derAt i) = (0, 0) := by
      rw [← hdef]; congr 1
      simp only [Tbl.derAt, Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_none (by omega)]; rfl
    rw [seq_normal _ (ConsLoop.assign_local t2 lDo1 (.const 0) 0 w1 (eval_const t2 0) (by lk [t2, t1]; exact hw1))]
    let t3 := setVarHOLFinite lDo1 (.val (.word 0)) t2
    rw [ConsLoop.assign_local t3 lDo2 (.const 0) 0 w2 (eval_const t3 0) (by lk [t3, t2, t1]; exact hw2)]
    rw [hdi]
    have R := recRestore t (t.locals.lookup lDc) (t1.locals.lookup lDn)
      (setVarHOLFinite lDo2 (.val (.word (0 : BitVec 64))) t3) 0 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by lk [t3]) (by lk) (fun y y1 y2 y3 y4 => by lk [t3, t2, t1]) rfl (by lk [t1])
    simp only at R ⊢
    exact R

theorem derReadCA_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (g : VGeo) (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (hu : Nat) (mkI : Nat → ι) (G base : BitVec 64) (gn : MlS) (i : Nat)
    (hR : TierRepV t enc dW g tb rows ders slots hu mkI) (hKA : KA t g) (hKD : KD t g (tb.der.toList.map dR))
    (hd : DescV t G g base) (hcap : g.cap < 2 ^ 30)
    (hg : t.locals.lookup gn = some (.val (.word G))) (_hgn : gn ≠ lDc)
    (hi : t.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i)))) (hil : i < 2 ^ 60)
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t (derReadCA gn)).1 ∨ (i < rows.length ∧ ∃ L, evaluateHOLFiniteState t (derReadCA gn) =
      (none, { t with locals := L }) ∧
      L.lookup lDo1 = some (.val (.word (dR (tb.derAt i)).1)) ∧
      L.lookup lDo2 = some (.val (.word (dR (tb.derAt i)).2)) ∧
      ∀ y, y ≠ lDo1 → y ≠ lDo2 → L.lookup y = t.locals.lookup y) := by
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  obtain ⟨b', hT⟩ := hR.vtL
  have hle : rows.length ≤ g.cap := hT.le
  have hsz : tb.der.size = rows.length := by
    have := congrArg List.length hR.der; simp at this; rw [this, hT.dlen]
  unfold derReadCA
  rw [dec_word_eq t lDc _ g.C _ (by
    rw [ldwV, eval_load_word t _ _ (eval_add2 t _ _ _ _ (eval_vv t gn _ hg) (eval_const t _)) (hd 3 (by decide)).1,
      (hd 3 (by decide)).2]; rfl)]
  let t1 := setVarHOLFinite lDc (.val (.word g.C)) t
  have hcn : @evalHOLExact 64 σ _ t1.toExact (fun a => Classical.propDecidable (t1.memaddrs a))
      (.load .one (vv lDc)) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [eval_load_word t1 _ _ (eval_vv t1 lDc _ (by lk [t1])) hT.cnt.1]
    show some (ValueHOL.val (t.memory _)) = _; rw [hT.cnt.2]
  rw [dec_word_eq t1 lDn _ _ _ hcn]
  let t2 := setVarHOLFinite lDn (.val (.word (BitVec.ofNat 64 rows.length))) t1
  have hcmp : @evalHOLExact 64 σ _ t2.toExact (fun a => Classical.propDecidable (t2.memaddrs a))
      (.cmp .lower (vv lDi) (vv lDn)) = some (.val (.word (bw (i < rows.length)))) := by
    rw [ConsLoop.eval_cmp_of t2 .lower _ _ _ _ (eval_vv t2 lDi _ (by lk [t2, t1]; exact hi))
      (eval_vv t2 lDn _ (lookup_setVar_same _ _ _))]
    have e : (BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length) ↔ i < rows.length := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : i < rows.length
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word t2 _ _ _ _ hcmp]
  by_cases h : i < rows.length
  · right; refine ⟨h, ?_⟩
    simp only [bw, h, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    rw [recRead t2 enc dW dR g tb rows ders slots hu mkI i w1 w2 (tierRepV_frame hR (fun _ _ => rfl) rfl)
      (ka_congr hKA (fun _ => rfl) rfl) (kd_mem hKD (fun _ _ _ => rfl) hT.layD hT.layK (by simp; omega)) hcap h
      (by lk [t2, t1]) (lookup_setVar_same _ _ _) (by lk [t2, t1]; exact hi) (by lk [t2, t1]; exact hw1)
      (by lk [t2, t1]; exact hw2)]
    exact recRestore t _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by lk [t2, t1]) (by lk)
      (fun y y1 y2 y3 y4 => by lk [t2, t1]) rfl (by lk [t1])
  · left
    simp only [bw, h, ↓reduceIte, ne_eq, not_true_eq_false]
    exact hang_stop _

end

end ConPanqueque.V
