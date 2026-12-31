import ConPanqueque.Lift.Trial.GtPs
import ConLeche.Model.StrCert

/-!
# Trial: the certificates of the strings, in the model

`stR`: the statements of `String` (**`str_runs`**), `ofR`: those of `String.ofList` (**`of_runs`**), `cnR`: those of `Char.ofNat` (**`cn_runs`**).
-/

namespace ConPanqueque.Lift.Front
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open NM.L2 (ClB)

/-! ### The terms -/

abbrev nlit (k : Nat) : Expr := .lit (.natVal k)
/-- `Nat.ble a b = true`. -/
abbrev leE (a b : Expr) : Expr := eqB (opE 5 a b) bTr
/-- One byte of the code point `n`: `UInt8.ofNat ((n / d) % m + k)`. -/
def uE (n : Expr) (d m k : Nat) : Expr := .app (.const uint8OfNatName []) (opE 0 (opE 7 (if d = 1 then n else opE 6 n (nlit d)) (nlit m)) (nlit k))
/-- The bytes of the code point `n` in the range `k`, in front of `t`. -/
def utB : Nat → Expr → Expr → Expr
  | 1, n, t => byteListCons (.app (.const uint8OfNatName []) n) t
  | 2, n, t => byteListCons (uE n 64 32 192) (byteListCons (uE n 1 64 128) t)
  | 3, n, t => byteListCons (uE n 4096 16 224) (byteListCons (uE n 64 64 128) (byteListCons (uE n 1 64 128) t))
  | 4, n, t => byteListCons (uE n 4096 16 224) (byteListCons (uE n 64 64 128) (byteListCons (uE n 1 64 128) t))
  | _, n, t => byteListCons (uE n 262144 8 240) (byteListCons (uE n 4096 64 128) (byteListCons (uE n 64 64 128) (byteListCons (uE n 1 64 128) t)))
/-- The bounds of the range `k`. -/
def utH : Nat → Expr → List Expr
  | 1, n => [leE n (nlit 127)]
  | 2, n => [leE (nlit 128) n, leE n (nlit 2047)]
  | 3, n => [leE (nlit 2048) n, leE n (nlit 55295)]
  | 4, n => [leE (nlit 57344) n, leE n (nlit 65535)]
  | _, n => [leE (nlit 65536) n, leE n (nlit 1114111)]
/-- The bytes are valid. -/
abbrev vaE (bs : Expr) : Expr := .app (.const byteArrayIsValidUTF8Name []) (byteArrayOfList bs)

abbrev cT : Expr := .const charName []
abbrev sT : Expr := .const stringName []
abbrev lcT : Expr := .app (.const listName [.zero]) cT
abbrev cx : Expr := .fvar 0 cT
abbrev cl : Expr := .fvar 1 lcT
abbrev ct : Expr := .fvar 2 l8
abbrev ch : Expr := .fvar 3 (vaE ct)
abbrev eqS (a b : Expr) : Expr := .app (.app (.app (.const eqName [.succ .zero]) sT) a) b
abbrev ofE (bs h : Expr) : Expr := ap2 (.const stringOfByteArrayName []) (byteArrayOfList bs) h

/-! ### The statements -/

def stRow (k : Nat) : List Expr × Expr := ([nT, l8] ++ utH k nx, .forallE (vaE bl) (vaE (utB k nx bl)))
def stR : List (List Expr × Expr) := [([], vaE byteListNil), stRow 1, stRow 2, stRow 3, stRow 4, stRow 5]

def ofRow (v : Expr) (k : Nat) : List Expr × Expr :=
  ([cT, lcT, l8, vaE ct, eqS (.app v cl) (ofE ct ch)] ++ utH k (charCode cx) ++ [vaE (utB k (charCode cx) ct)],
    eqS (.app v (.app (.app (.app (.const listConsName [.zero]) cT) cx) cl)) (ofE (utB k (charCode cx) ct) (.fvar (5 + (utH k (charCode cx)).length) (vaE (utB k (charCode cx) ct)))))
def ofR (v : Expr) : List (List Expr × Expr) :=
  [([vaE byteListNil], eqS (.app v (.app (.const listNilName [.zero]) cT)) (ofE byteListNil (.fvar 0 (vaE byteListNil)))), ofRow v 1, ofRow v 2, ofRow v 3, ofRow v 4, ofRow v 5]

def cnR (v : Expr) : List (List Expr × Expr) :=
  [([nT, leE nx (nlit 55295)], geqN (charCode (.app v nx)) nx), ([nT, leE (nlit 57344) nx, leE nx (nlit 1114111)], geqN (charCode (.app v nx)) nx)]

theorem stR_eq : strCertStmts.map (fun st => ((if st.1 = 0 then [] else [nT, l8]) ++ st.2.1, st.2.2)) = stR := rfl
theorem ofR_eq (v : Expr) : ofListCertStmts v = ofR v := rfl
theorem cnR_eq (v : Expr) : charOfNatCertStmts v = cnR v := rfl

/-! ### Their syntax -/

theorem sco_pi {d : Nat} {a b : Expr} (h : NM.Sco d a) (h' : NM.Sco d b) : NM.Sco d (.forallE a b) := ⟨⟨h.1, h'.1⟩, by
  show (_ && _) = true
  rw [h.2, Bool.true_and]
  exact Expr.looseBVarsBounded_iff.2 (Nat.le_trans (Expr.looseBVarsBounded_iff.1 h'.2) (Nat.zero_le _))⟩
theorem sco_pj {d i : Nat} {n : Name} {e : Expr} (h : NM.Sco d e) : NM.Sco d (.proj n i e) := ⟨h.1, h.2⟩
theorem sco_li {d : Nat} {l : Literal} : NM.Sco d (.lit l) := ⟨trivial, rfl⟩
theorem lv_li {tys : List Expr} {l : Literal} : LeavesIn tys (.lit l) := .closed rfl
theorem lv_pi {tys : List Expr} {a b : Expr} (h : LeavesIn tys a) (h' : LeavesIn tys b) : LeavesIn tys (.forallE a b) := fun l hl => by
  simp only [Expr.fvarLeaves, List.mem_append] at hl
  exact hl.elim (h l) (h' l)

set_option hygiene false in
macro "scE" : tactic => `(tactic| repeat (first | exact sco_c | exact sco_li | exact hv _ | exact sco_v (Nat.le_of_ble_eq_true rfl) | refine sco_pj ?_ | refine sco_a ?_ ?_ | refine sco_pi ?_ ?_))
set_option hygiene false in
macro "lvE" : tactic => `(tactic| repeat (first | exact .const | exact lv_li | exact hV | refine LeavesIn.fvar (Nat.le_of_ble_eq_true rfl) rfl ?_ | refine LeavesIn.proj ?_ | refine LeavesIn.app ?_ ?_ | refine lv_pi ?_ ?_))

theorem StS.of {tys : List Expr} {E : Expr} (h1 : NM.ScT 0 tys) (h2 : ∀ T ∈ tys, LeavesIn tys T) (h3 : NM.Sco tys.length E) (h4 : LeavesIn tys E) : StS tys E := ⟨h1, h3, h2, h4⟩

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (h' : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := List.forall_mem_cons.2 ⟨h, h'⟩

set_option hygiene false in
macro "stS" : tactic => `(tactic| (refine StS.of ?_ ?_ ?_ ?_
                                   · repeat (first | exact trivial | refine ⟨by scE, ?_⟩)
                                   · repeat (first | exact all_nil | refine all_cons (by lvE) ?_)
                                   · scE
                                   · lvE))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem stR_syn : ∀ q ∈ stR, StS q.1 q.2 := by
  have hv : ∀ d, NM.Sco d nT := fun _ => sco_c
  have hV : ∀ {tys : List Expr}, LeavesIn tys nT := .const
  unfold stR
  refine all_cons ?_ (all_cons ?_ (all_cons ?_ (all_cons ?_ (all_cons ?_ (all_cons ?_ all_nil))))) <;> stS

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofR_syn {v : Expr} (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) : ∀ q ∈ ofR v, StS q.1 q.2 := by
  have hV : ∀ {tys : List Expr}, LeavesIn tys v := .closed hf
  unfold ofR
  refine all_cons ?_ (all_cons ?_ (all_cons ?_ (all_cons ?_ (all_cons ?_ (all_cons ?_ all_nil))))) <;> stS

theorem cnR_syn {v : Expr} (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) : ∀ q ∈ cnR v, StS q.1 q.2 := by
  have hV : ∀ {tys : List Expr}, LeavesIn tys v := .closed hf
  unfold cnR
  refine all_cons ?_ (all_cons ?_ all_nil) <;> stS

/-! ### The rows -/

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {env : Env}

theorem Crt.str {st : Nat × List Expr × Expr} (h : Crt env M ((if st.1 = 0 then [] else [nT, l8]) ++ st.2.1) st.2.2) (hs : StS ((if st.1 = 0 then [] else [nT, l8]) ++ st.2.1) st.2.2)
    (hl : (st.1 = 0 ∧ st.2.1.length = 0) ∨ (st.1 ≠ 0 ∧ (st.2.1.length = 1 ∨ st.2.1.length = 2))) (hN : (env.find? natName).isSome = true) (φ : Name → Nat) : StrCertSem M φ env st pr0 := by
  obtain ⟨r1, r2⟩ := h.res hs
  have ea : strCertApplied pr0 st.1 st.2.1 = teleApplied pr0 0 ((if st.1 = 0 then [] else [nT, l8]) ++ st.2.1) := by
    obtain ⟨n, l, E⟩ := st
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : n = 0 := h1
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero h2
      rfl
    · have h1 : n ≠ 0 := h1
      unfold strCertApplied
      simp only [ite_eq_right h1]
      match l, h2 with
      | [_], _ => rfl
      | [_, _], _ => rfl
      | [], h => exact absurd h (by simp)
      | _ :: _ :: _ :: _, h => simp at h
  refine ⟨?_, fun σ _ hA _ _ _ => h.mem hs (ea ▸ hA)⟩
  unfold strCertGuard
  rw [r2, Bool.and_true, List.all_eq_true.2 fun T hT => r1 T (List.mem_append_right _ hT), Bool.and_true]
  show (true && !false && true && (env.find? natName).isSome) = true
  rw [hN]; rfl

theorem strRuns_of {P : (Nat × List Expr × Expr) → Expr → Prop} {p : Expr} : ∀ {sts : List (Nat × List Expr × Expr)}, (∀ st ∈ sts, P st p) → ∃ prs, StrCertRuns P sts prs
  | [], _ => ⟨_, .nil⟩
  | st :: _sts, h => let ⟨_, r⟩ := strRuns_of fun s hs => h s (.tail _ hs); ⟨_, .cons (h st (.head _)) r⟩

theorem str_len : ∀ st ∈ strCertStmts, (st.1 = 0 ∧ st.2.1.length = 0) ∨ (st.1 ≠ 0 ∧ (st.2.1.length = 1 ∨ st.2.1.length = 2)) := by decide +kernel

/-- **The certificates of `String`.** -/
theorem str_runs (hN : (env.find? natName).isSome = true) (h : ∀ q ∈ stR, Crt env M q.1 q.2) (φ : Name → Nat) : ∃ prs, StrCertRuns (StrCertSem M φ env) strCertStmts prs :=
  strRuns_of (p := pr0) fun st hst => by
    have hm := List.mem_map_of_mem (f := fun st : Nat × List Expr × Expr => ((if st.1 = 0 then [] else [nT, l8]) ++ st.2.1, st.2.2)) hst
    rw [stR_eq] at hm
    exact (h _ hm).str (stR_syn _ hm) (str_len st hst) hN φ

/-- **The certificates of `String.ofList`.** -/
theorem of_runs {v : Expr} (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) (hN : (env.find? natName).isSome = true) (h : ∀ q ∈ ofR v, Crt env M q.1 q.2) (φ : Name → Nat) : ∃ prs, TeleCertRuns (TeleCertSem M φ env) (ofListCertStmts v) prs := by
  rw [ofR_eq]; exact teleRuns_of (p := pr0) fun st hst => (h _ hst).tele (ofR_syn hv hf _ hst) hN φ

/-- **The certificates of `Char.ofNat`.** -/
theorem cn_runs {v : Expr} (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) (hN : (env.find? natName).isSome = true) (h : ∀ q ∈ cnR v, Crt env M q.1 q.2) (φ : Name → Nat) : ∃ prs, TeleCertRuns (TeleCertSem M φ env) (charOfNatCertStmts v) prs := by
  rw [cnR_eq]; exact teleRuns_of (p := pr0) fun st hst => (h _ hst).tele (cnR_syn hv hf _ hst) hN φ
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.str_runs
#print axioms ConPanqueque.Lift.Front.of_runs
#print axioms ConPanqueque.Lift.Front.cn_runs
