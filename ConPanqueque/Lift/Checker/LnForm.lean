import Lean
import ConPanqueque.Lift.Checker.LnRd

/-!
# the forms again, for the longer line readers

`At B l d`: the text `l`, of `d` bytes, stands at the beginning. `digs`: the tactic that finds the block `digT` in the goal. **`skip_wp`**: a number that is read past.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-- **What has been read**: `l`, `d` bytes, no zero byte and no end of line. -/
structure At (B : Nat → Nat) (l : List UInt8) (d : Nat) : Prop where
  ats : Ats B 0 l
  len : l.length = d
  ok : ∀ c ∈ l, c ≠ 0 ∧ c ≠ 10

theorem At.nil (B : Nat → Nat) : At B [] 0 := ⟨.nil _ _, rfl, fun _ h => nomatch h⟩

/-- A literal. -/
theorem At.lit {B : Nat → Nat} {l : List UInt8} {d : Nat} (h : At B l d) {k c : Nat} {e : Nat} (h' : Ats B e (bs k c)) (l' : List UInt8) (hl : bs k c = l' ∧ ∀ c ∈ l', c ≠ 0 ∧ c ≠ 10) (he : e = d) : At B (l ++ l') (d + k) := by
  subst he
  obtain ⟨rfl, ho⟩ := hl
  refine ⟨h.ats.app' h' (by rw [h.len, Nat.zero_add]), by rw [List.length_append, bs_len, h.len], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact h.ok c hc
  · exact ho c hc

theorem At.bytes {B : Nat → Nat} {l : List UInt8} {d : Nat} (h : At B l d) {e : Nat} {l' : List UInt8} (h' : Ats B e l') (ho : ∀ c ∈ l', c ≠ 0 ∧ c ≠ 10) (he : e = d) {n : Nat} (hn : l'.length = n) : At B (l ++ l') (d + n) := by
  subst he hn
  refine ⟨h.ats.app' h' (by rw [h.len, Nat.zero_add]), by rw [List.length_append, h.len], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact h.ok c hc
  · exact ho c hc

theorem dig_ok {c : UInt8} (h : IsDigit c) : c ≠ 0 ∧ c ≠ 10 := by
  have h1 := UInt8.le_iff_toNat_le.mp h.1
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at h1 <;> exact absurd h1 (by decide)

theorem int_ok {l : List UInt8} {v : Nat} (h : IntText l v) : ∀ c ∈ l, c ≠ 0 ∧ c ≠ 10 := by
  cases h with
  | zero => intro c hc; rw [List.mem_singleton.mp hc]; decide
  | digits h1 h2 h3 =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact dig_ok ⟨UInt8.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt8.le_iff_toNat_le.mp h1)), h2⟩
    · exact dig_ok (h3 c hc)

/-- A number. -/
theorem At.num {B : Nat → Nat} {l : List UInt8} {d e n v : Nat} (h : At B l d) (hn : NumAt B e n v) (he : e = d) : ∃ A, IntText A v ∧ At B (l ++ A) (d + n) := by
  obtain ⟨⟨A, a1, a2, a3⟩, -⟩ := hn
  exact ⟨A, a2, h.bytes a3 (int_ok a2) he a1⟩

/-- The text ends before a zero byte. -/
theorem At.le_z {B : Nat → Nat} {l : List UInt8} {d : Nat} (h : At B l d) {z : Nat} (hz : B z = 0) : d ≤ z := by
  refine Nat.not_lt.mp fun c => ?_
  have c' : z < l.length := by rw [h.len]; exact c
  have e := h.ats z c'
  rw [Nat.zero_add, hz] at e
  exact (h.ok _ (List.getElem_mem c')).1 (UInt8.toNat_inj.mp e.symm)

/-- **A line of the format** stands at `p`, with its end. -/
structure LnAt (m : W → W) (p : W) (l : List UInt8) (r : ConLeche.Frontend.LineRec) : Prop where
  ats : Ats (Bt m p) 0 (l ++ [10])
  rc : ConLeche.Frontend.lineRecord l = some r
  nl : (10 : UInt8) ∉ l
  nz : (0 : UInt8) ∉ l

/-- No expression has the number `i` yet. -/
abbrev Fre (C : Ctx) (m : W → W) (i : Nat) : Prop := ld32 C m (108447924224 + nw i <<< (2 : Nat)) = some 0

theorem At.line {m : W → W} {p : W} {l : List UInt8} {d e : Nat} (h : At (Bt m p) l d) (h' : Ats (Bt m p) e [10]) (he : e = d) {r : ConLeche.Frontend.LineRec} (hr : ConLeche.Frontend.lineRecord l = some r) : LnAt m p l r :=
  ⟨by subst he; exact h.ats.app' h' (by rw [h.len, Nat.zero_add]), hr, fun c => (h.ok _ c).2 rfl, fun c => (h.ok _ c).1 rfl⟩

/-! ### A number that is read past -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {p : W} {n z : Nat}

/-- The loop's condition. -/
noncomputable abbrev skC (C : Ctx) (j : Nat) : List W → St σ → Option W := fun x1 x2 => (((ld8 C x2.mem (x1.getD (j + 2) 0)).bind fun x => some [x, 48]).bind (Flapjack.wordOpHOL Flapjack.BinOp.sub)).bind fun x => some (if x < 10 then 1 else 0)

theorem dg9' : ∀ b, b < 256 → ((nw b - 48 < 10 ↔ (b ^^^ 48) ≤ 9) ∧ (nw b - 49 + 1 = 0 ↔ b = 48) ∧ (¬ 8 < nw b - 49 → (b ^^^ 48) ≤ 9 ∧ (b ^^^ 48) ≠ 0)) := by
  have h : ∀ b : Fin 256, ((nw b.val - 48 < 10 ↔ (b.val ^^^ 48) ≤ 9) ∧ (nw b.val - 49 + 1 = 0 ↔ b.val = 48) ∧ (¬ 8 < nw b.val - 49 → (b.val ^^^ 48) ≤ 9 ∧ (b.val ^^^ 48) ≠ 0)) := by decide +kernel
  exact fun b hb => h ⟨b, hb⟩

theorem getD_set {l : List W} {j : Nat} (h : j < l.length) (v : W) : (l.set j v).getD j 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-- **The rule** for a number that is read past. -/
theorem skip_wp (hr : RdOk C p n) (hz : Bt s.mem p z = 0) (hzn : z < n) {d : Nat} (hd : d ≤ z) {q : W} (hq : q = p + nw d) (R : List W) (j : Nat) (hj : j < R.length) {bad : PM σ SR} {bad' : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hb : wp bad Q X s) (hb' : ∀ s' x, wp (bad' x) (popQ (fun vs => vs.tail.tail) Q) X s')
    (hK : ∀ s' k v A, s'.mem = s.mem → s'.ffi = s.ffi → k ≤ 10 → A.length = k → IntText A v → Ats (Bt s.mem p) d A → Q (.norm (R.set j (p + nw (d + k)))) s') :
    wp (if 8 < nw (Bt s.mem p d) - 49 then if nw (Bt s.mem p d) - 49 + 1 = 0 then PM.pure (SR.norm (R.set j (q + 1))) else bad
      else PM.popS (fun vs => vs.tail.tail) ((PM.while (skC C j) (fun x => PM.pure (SR.norm (x.set (j + 2) (x.getD (j + 2) 0 + 1)))) ((q + 10) :: (nw (Bt s.mem p d) - 49) :: R.set j (q + 1))).seqS fun x =>
        if x.getD 0 0 ≤ x.getD (j + 2) 0 then bad' x else PM.pure (SR.norm x))) Q X s := by
  subst hq
  have hB := Bt_lt s.mem p
  have hlt := hr.lt
  obtain ⟨-, e0, e1⟩ := dg9' _ (hB d)
  refine wp_ite (fun _ => wp_ite (fun c1 => wp_pure ?_) fun _ => hb) fun c0 => ?_
  · rw [show p + nw d + 1 = p + nw (d + 1) from nw_add p d 1]
    exact hK s 1 0 [48] rfl rfl (by decide) rfl .zero (.one (e0.1 c1))
  obtain ⟨d0, d0'⟩ := e1 c0
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ k, s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = (p + nw d + 10) :: (nw (Bt s.mem p d) - 49) :: R.set j (p + nw (d + (k + 1))) ∧ ∀ i, i < k + 1 → dg (Bt s.mem p) (d + i) ≤ 9) ?_ ?_))
  · rintro vs s1 ⟨k, m1, f1, rfl, hk⟩
    have hdz : d + (k + 1) ≤ z := by
      refine Nat.not_lt.mp fun c => ?_
      have := hk (z - d) (by omega)
      rw [show d + (z - d) = z by omega] at this
      unfold dg at this; rw [hz] at this; exact absurd this (by decide)
    have e : ((p + nw d + 10) :: (nw (Bt s.mem p d) - 49) :: R.set j (p + nw (d + (k + 1)))).getD (j + 2) 0 = p + nw (d + (k + 1)) := getD_set hj _
    have hl : ld8 C s1.mem (p + nw (d + (k + 1))) = some (nw (Bt s.mem p (d + (k + 1)))) := by rw [m1]; exact hr.b rfl (by omega)
    obtain ⟨g1, -, -⟩ := dg9' _ (hB (d + (k + 1)))
    have hc : skC C j ((p + nw d + 10) :: (nw (Bt s.mem p d) - 49) :: R.set j (p + nw (d + (k + 1)))) s1 = some (if nw (Bt s.mem p (d + (k + 1))) - 48 < 10 then 1 else 0) := by
      unfold skC; rw [e, hl]; rfl
    refine ⟨if nw (Bt s.mem p (d + (k + 1))) - 48 < 10 then 1 else 0, hc, fun c => ?_, fun c => ?_⟩
    · have c : ¬ nw (Bt s.mem p (d + (k + 1))) - 48 < 10 := fun h => by rw [if_pos h] at c; exact absurd c (by decide)
      show wp _ _ _ _
      rw [e]
      refine wp_ite (fun _ => hb' _ _) fun c2 => wp_pure ?_
      have c3 : k + 1 < 10 := by
        have c2 : ¬ p + nw d + 10 ≤ p + nw (d + (k + 1)) := c2
        rw [show p + nw d + 10 = p + nw (d + 10) from nw_add p d 10, BitVec.le_def, off_nat (k := d + 10) (by omega), off_nat (k := d + (k + 1)) (by omega)] at c2
        omega
      exact hK s1 (k + 1) _ _ m1 f1 (by omega) (dl_len _ _ _) (dl_int hB hk d0') (dl_ats hB _ _)
    · have c : nw (Bt s.mem p (d + (k + 1))) - 48 < 10 := Decidable.not_not.mp fun h => c (if_neg h)
      refine wp_pure ⟨k + 1, m1, f1, ?_, fun i hi => ?_⟩
      · rw [e]
        show _ :: _ :: (R.set j _).set j _ = _
        rw [List.set_set, show p + nw (d + (k + 1)) + 1 = p + nw (d + (k + 1 + 1)) from nw_add p _ 1]
      · by_cases h : i = k + 1
        · subst h; exact g1.1 c
        · exact hk i (by omega)
  · refine ⟨0, rfl, rfl, by rw [show p + nw d + 1 = p + nw (d + (0 + 1)) from nw_add p d 1], fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact d0

end

/-! ### The tactic -/

open Lean Meta Elab Tactic in
/-- `digs` : the goal `wp BLOCK Q X s` (or `wp (BLOCK.seqS k) Q X s`) becomes `wp (digT C a q bad L) …`. -/
elab "digs" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOf ``ConPanqueque.Lift.wp do throwError "digs: not a wp"
  let args := t.getAppArgs
  -- the program is the first explicit argument
  let some i := args.findIdx? (fun a => a.getAppFn.isConstOf ``ite || a.isAppOf ``PM.seqS) | throwError "digs: no block"
  let m := args[i]!
  let isSeq := m.isAppOf ``PM.seqS
  let blk := if isSeq then m.appFn!.appArg! else m
  let mut e := blk
  -- `if a &&& 255 = 0 then (if _ then bad else _) else …`
  let c := e.getAppArgs[1]!
  let a := (c.getAppArgs[1]!).getAppArgs[4]!
  let bad := (e.getAppArgs[3]!).getAppArgs[3]!
  -- the last leaf: the word at the head, the place `q + 7`
  while e.isAppOf ``ite do e := e.getAppArgs[4]!
  unless e.isAppOf ``PM.pure do throwError "digs: the last leaf is {e}"
  let l := e.appArg!.appArg!
  unless l.isAppOfArity ``List.cons 3 do throwError "digs: no list"
  let hd := l.getAppArgs[1]!
  let some q7 := l.appArg!.find? (fun x => x.isAppOfArity ``HAdd.hAdd 6 && !(x.getAppArgs[0]!).isConstOf ``Nat && (x.appArg!.nat? == some 7 || (x.appArg!.isAppOf ``OfNat.ofNat && (x.appArg!.getAppArgs[1]!).rawNatLit? == some 7))) | throwError "digs: no place in {l}"
  let q := q7.appFn!.appArg!
  let W ← inferType a
  let l1 ← kabstract l hd
  let L ← withLocalDeclD `v W fun v => withLocalDeclD `q' W fun q' => do
    let b := l1.instantiate1 v
    let b ← kabstract b q7
    mkLambdaFVars #[v, q'] (b.instantiate1 q')
  let blkTy ← inferType blk
  let σ := blkTy.getAppArgs[0]!
  -- the context: from the failure's or the loads' `C`
  let some C := blk.find? (fun x => x.isAppOf ``ConPanqueque.Lift.ld8) | throwError "digs: no load"
  let C := C.getAppArgs[0]!
  let new ← mkAppOptM ``digT #[some σ, some C, some a, some q, some bad, some L]
  unless ← isDefEq blk new do throwError "digs: no match with{indentExpr new}"
  let m' := if isSeq then mkApp (mkApp m.appFn!.appFn! new) m.appArg! else new
  let t' := mkAppN t.getAppFn (args.set! i m')
  let g' ← g.replaceTargetDefEq t'
  replaceMainGoal [g']

theorem adq {p q : W} {d : Nat} (hq : q = p + nw d) (c : W) (k : Nat) (hc : c = nw k) : q + c = p + nw (d + k) := by subst hq hc; exact nw_add p d k

/-- The text of a binder's information, up to its quote. -/
def biT : ConLeche.Frontend.BinderInfoRec → List UInt8
  | .default => [100, 101, 102, 97, 117, 108, 116, 34]
  | .implicit => [105, 109, 112, 108, 105, 99, 105, 116, 34]
  | .strictImplicit => [115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34]
  | .instImplicit => [105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34]

theorem At.assoc {B : Nat → Nat} {l l1 l2 : List UInt8} {d : Nat} (h : At B (l ++ l1 ++ l2) d) : At B (l ++ (l1 ++ l2)) d := by rwa [List.append_assoc] at h

section
variable {I N T' Y : List UInt8} {i n t b : Nat}

theorem rec_lam (bi : ConLeche.Frontend.BinderInfoRec) (hB : IntText Y b) (hN : IntText N n) (hT : IntText T' t) (hI : IntText I i) :
    ConLeche.Frontend.lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34] ++ biT bi ++ [44, 34, 98, 111, 100, 121, 34, 58] ++ Y ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T' ++ [125, 125]) = some (.expr i (.lam n bi t b)) := by
  cases bi
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_lam_default hB hN hT hI
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_lam_implicit hB hN hT hI
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_lam_strictImplicit hB hN hT hI
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_lam_instImplicit hB hN hT hI

theorem rec_pi (bi : ConLeche.Frontend.BinderInfoRec) (hB : IntText Y b) (hN : IntText N n) (hT : IntText T' t) (hI : IntText I i) :
    ConLeche.Frontend.lineRecord ([123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34] ++ biT bi ++ [44, 34, 98, 111, 100, 121, 34, 58] ++ Y ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T' ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.forallE n bi t b)) := by
  cases bi
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_pi_default hB hN hT hI
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_pi_implicit hB hN hT hI
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_pi_strictImplicit hB hN hT hI
  · simpa only [biT, List.append_assoc, List.cons_append, List.nil_append] using rec_pi_instImplicit hB hN hT hI

end

/-- What the block of the binder's information leaves. -/
def BiQ (B : Nat → Nat) (p : W) (l : List UInt8) (d : Nat) (L : W → W → List W) (s : St σ) : SR → St σ → Prop := fun r s' => s' = s ∧ ∃ (bi : ConLeche.Frontend.BinderInfoRec) (w q : W) (e : Nat), r = .norm (L w q) ∧ q = p + nw e ∧ e ≤ d + 15 ∧ At B (l ++ biT bi) e

theorem wp_bi {B : Nat → Nat} {p : W} {l : List UInt8} {d : Nat} (_ : At B l d) (L : W → W → List W) {m : PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (BiQ B p l d L s) X s)
    (hk : ∀ bi w q e, q = p + nw e → e ≤ d + 15 → At B (l ++ biT bi) e → Q (.norm (L w q)) s) : wp m Q X s :=
  h.imp (fun _ _ ⟨e1, bi, w, q, e, e2, h1, h2, h3⟩ => by subst e1 e2; exact hk bi w q e h1 h2 h3) fun _ _ _ x => x

/-- A word that a cell or a table holds. -/
theorem le_nw {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ¬ nw a ≤ nw b) : b < a := by rw [BitVec.le_def, nw_toNat ha, nw_toNat hb] at h; omega

theorem xi_ad {f : Nat} (h : f < 1000000000) : (108447924224 + nw f <<< (2 : Nat)).toNat = 108447924224 + 4 * f := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (108447924224 : W).toNat = 108447924224 from rfl]; omega

/-- A word of a table with 4 bytes a row. -/
theorem tab_ex {C : Ctx} (hA : DomAll C) (m : W → W) (T : W) (hT : 2 ^ 30 ≤ T.toNat ∧ T.toNat < 2 ^ 37 ∧ T.toNat % 4 = 0) {j : Nat} (h : j < 1000000000) : ∃ v, ld32 C m (T + nw j <<< (2 : Nat)) = some v := by
  have e : (T + nw j <<< (2 : Nat)).toNat = T.toNat + 4 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have h8 := align8_toNat (T + nw j <<< (2 : Nat))
  rw [ld32_eq C m (by omega), if_pos (hA _ (by omega) (by omega) (by omega))]
  exact ⟨_, rfl⟩

/-- Through the scopes and the sequences. -/
macro "opn" : tactic => `(tactic| repeat (first | refine wp_popS ?_ | refine wp_seqS ?_ | refine wp_retS ?_))

set_option hygiene false in
/-- The loads and the guards of a window. -/
macro "lds " h:term:max : tactic => `(tactic| repeat (first
  | refine wp_g (sg1 _) ?_ | refine wp_g (sg2 _) ?_
  | refine wp_ev (hr.w0 $h (by omega)) ?_ | refine wp_ev (hr.w $h 8 rfl rfl (by omega)) ?_ | refine wp_ev (hr.w $h 16 rfl rfl (by omega)) ?_
  | refine wp_ev (hr.w $h 24 rfl rfl (by omega)) ?_ | refine wp_ev (hr.w $h 32 rfl rfl (by omega)) ?_))

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.skip_wp
#print axioms ConPanqueque.Lift.Txt.At.line
